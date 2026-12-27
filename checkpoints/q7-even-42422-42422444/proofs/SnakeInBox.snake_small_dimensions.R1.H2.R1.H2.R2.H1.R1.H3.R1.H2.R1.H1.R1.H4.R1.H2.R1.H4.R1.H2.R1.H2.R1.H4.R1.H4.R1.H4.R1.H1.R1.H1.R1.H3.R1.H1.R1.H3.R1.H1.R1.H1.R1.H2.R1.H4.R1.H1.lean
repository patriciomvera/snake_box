import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s41716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641295883) (lf 8781623067663315697738) (lf 90117)) (node (lf 1318945) (lf 810742497369554988) (lf 1318945) (lf 1318945)) (node (lf 5570650179) (lf 1117021358502264922) (lf 5570650179) (lf 5570650179)) (node (lf 131407546245291) (lf 8781325796003048243212) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 42334217674757) (lf 1117004866834595916) (lf 42334217674757) (lf 42334217674757)) (node (lf 32438747504683) (lf 8855274923874838855732) (lf 32438747504683) (lf 32438747504683)) (node (lf 118761216049288) (lf 134700107366420) (lf 118761216049288) (lf 118761216049288)) (node (lf 811091) (lf 8781343814799604269076) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 774702705234247704) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 1053954470104891446) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948497) (lf 134702925938750) (lf 16174948497) (lf 16174948497)) (node (lf 3293453) (lf 909828289865531414) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 9150611964845915668504) (lf 48930482233353) (lf 48930482233353)) (node (lf 12416622745) (lf 1080969471202115648) (lf 12416622745) (lf 12416622745)) (node (lf 6510215200) (lf 7674539163777948139528) (lf 6510215200) (lf 6510215200)) (node (lf 3195211) (lf 101166478606372) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 1080962874132037643) (lf 1204359) (lf 1204359)) (node (lf 864779649611399312) (lf 8412553061706957799468) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 55531042021381) (lf 9150639028225121796196) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175177901) (lf 972854491231846412) (lf 16175177901) (lf 16175177901))) (node (node (lf 918820095555379332) (lf 1117009263874179079) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167055019) (lf 954862083089530932) (lf 129205167055019) (lf 129205167055019)) (node (lf 15705137346) (lf 1103473178908606496) (lf 15705137346) (lf 15705137346)) (node (lf 8121147447) (lf 8781415872393642328084) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801155093) (lf 8855247886883911794712) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 125351037239350) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 134704670769240) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293463) (lf 6494001596149522546714) (lf 3293463) (lf 3293463))) (node (node (lf 119309428007049) (lf 9150395794262824747036) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911211163) (lf 8486457149184428113996) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 7674593206973476683784) (lf 15504007331) (lf 15504007331)) (node (lf 3244399) (lf 1071967769371164708) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630683653) (lf 126452897726518) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 8855392013067104190508) (lf 15235113123) (lf 15235113123)) (node (lf 15369543813) (lf 1103490769484300296) (lf 15369543813) (lf 15369543813)) (node (lf 132507192090855) (lf 882806691430170636) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433735) (lf 131950455947360) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 1080962874132398132) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 134704133701668) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007261) (lf 6272586621870053474326) (lf 2007261) (lf 2007261))) (node (node (lf 117108257235077) (lf 8633913979596758794264) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 9150449853951027707962) (lf 12550840499) (lf 12550840499)) (node (lf 1728711) (lf 5534689829625983565832) (lf 1728711) (lf 1728711)) (node (lf 3211559) (lf 8781442897289941483546) (lf 3211559) (lf 3211559))) (node (node (lf 10470252690) (lf 8486367050803601473564) (lf 10470252690) (lf 10470252690)) (node (lf 11732417495893667069982) (lf 116554675732564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 7453376393276635529224) (lf 1892455) (lf 1892455)) (node (lf 83571944194072) (lf 7453340383171314171946) (lf 83571944194072) (lf 83571944194072)))) (node (node (node (lf 1122313) (lf 105562176700480) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 9150666019036560490540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 1103500665357533196) (lf 15503777987) (lf 15503777987)) (node (lf 62129789599792) (lf 6493929535256949604372) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14026940557) (lf 1117024658043895920) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1080966172666970166) (lf 4228243495) (lf 4228243495)) (node (lf 495439944778072134) (lf 1103512761998884906) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 3227907) (lf 6494001593950499291158) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 8486457120597125791768) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 134152768102548) (lf 9150611983537613340730) (lf 134152768102548) (lf 134152768102548)) (node (lf 16711885013) (lf 6272568599774962565128) (lf 16711885013) (lf 16711885013)) (node (lf 3162431) (lf 765699904562872352) (lf 3162431) (lf 3162431))) (node (node (lf 121506572230805) (lf 1026906483659112476) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197744817) (lf 8855473099850629562452) (lf 141300197744817) (lf 141300197744817)) (node (lf 130857387475110) (lf 7010429357724455305228) (lf 130857387475110) (lf 130857387475110)) (node (lf 1116978478555529244) (lf 7969930285327948841008) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 548871) (lf 864790088797028363) (lf 548871) (lf 548871)) (node (lf 53328528777241) (lf 9150395803058917769260) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 1080989262411497568) (lf 14161584323) (lf 14161584323)) (node (lf 129207851638955) (lf 828747003226963980) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 116554675683335) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 864790090944610356) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829040083011) (lf 1103486372377247766) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007267) (lf 7453205263087864905748) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 8855211858086892765208) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 116554675683382) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933443) (lf 134703328591940) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 7674728322658879438870) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 9150666008041444212760) (lf 101715094462613) (lf 101715094462613)) (node (lf 136902151184537) (lf 1080969471202164800) (lf 136902151184537) (lf 136902151184537)) (node (lf 7181475939) (lf 828750301493461000) (lf 7181475939) (lf 7181475939)) (node (lf 3293521) (lf 101166881308708) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597587) (lf 102258474139659) (lf 1597587) (lf 1597587)) (node (lf 105563922038928) (lf 8855301941074556616748) (lf 105563922038928) (lf 105563922038928)) (node (lf 11953940565911115702276) (lf 9150666050922397696102) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 8855504637150434525356) (lf 828755799320117260) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 139275) (lf 6443188235) (lf 139275) (lf 139275)) (node (lf 1053944579064430763) (lf 8634031088580233429044) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 42336231399437) (lf 1103492970118201376) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528373178456) (lf 909828289731313684) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 83417800140907063963435012) (lf 918817891968008216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460881) (lf 136347495694390) (lf 12953460881) (lf 12953460881)) (node (lf 48384216432660) (lf 5534653800828964536328) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244315) (lf 7969741122048971030554) (lf 3244315) (lf 3244315))) (node (node (lf 7969822190145161560200) (lf 954848888547098652) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104466155389082) (lf 1026932871938129996) (lf 104466155389082) (lf 104466155389082)) (node (lf 1876069) (lf 765686710423339016) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 7453340380972290916390) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 136347495350283) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275619) (lf 1116987273641672748) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 134699302060040) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175194287) (lf 7453340366678639755276) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 1053967664244621323) (lf 2214731789) (lf 2214731789)) (node (lf 129754184655018) (lf 8855464075059188760628) (lf 129754184655018) (lf 129754184655018)) (node (lf 8707854109071898132676) (lf 1103478676869480486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105535) (lf 8781343815899115896854) (lf 2105535) (lf 2105535))) (node (node (lf 117110136348821) (lf 864774697781821464) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 8412670162993851039802) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 6493920521460625080328) (lf 1777753) (lf 1777753)) (node (lf 3326247) (lf 8781532969282489057306) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 918820092333621276) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 1080980466318393428) (lf 12953575599) (lf 12953575599)) (node (lf 65427989127207) (lf 8781559980984648679432) (lf 65427989127207) (lf 65427989127207)) (node (lf 1035911486239457304) (lf 7969903260431649685546) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1188963496369373188) (lf 1026926274868150283) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1035923583015338118) (lf 954862082686631988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14564335815) (lf 1103469879568367636) (lf 14564335815) (lf 14564335815)) (node (lf 141303419363505) (lf 7969669061156398088212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879587985) (lf 6862891440528599253016) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 105559156588598) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 1103492971191943216) (lf 62128917192783) (lf 62128917192783)) (node (lf 3318163) (lf 6494019608349008805910) (lf 3318163) (lf 3318163))) (node (node (lf 10268893331) (lf 83569326899224) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 9150666026733141884986) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107578442) (lf 7453160220494521352200) (lf 6107578442) (lf 6107578442)) (node (lf 3350935) (lf 909828290536620064) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 1116978477548699676) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695649) (lf 9150666041026793046100) (lf 141300197695649) (lf 141300197695649)) (node (lf 66528037642343) (lf 7674512144379207122956) (lf 66528037642343) (lf 66528037642343)) (node (lf 864785690750451723) (lf 909835988728627270) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 286739) (lf 954862082686615563) (lf 286739) (lf 286739)) (node (lf 53330676293649) (lf 94564040228908) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1117019159478976608) (lf 15235342531) (lf 15235342531)) (node (lf 1062978719843958954) (lf 7674539165976971395084) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 95118293082253) (lf 1026937272333533268) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 8855301945472603127860) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 1103500666028621846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 765693303332306964) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 7084360455804573614104) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 1080980466318344246) (lf 11879702701) (lf 11879702701)) (node (lf 12470404363979179180050) (lf 134703462809670) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3178773) (lf 909809595080851478) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462601) (lf 9150359765465805717532) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638576115739) (lf 9150611986836148224064) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181459523) (lf 720650714149552136) (lf 7181459523) (lf 7181459523)) (node (lf 3277145) (lf 111063023042596) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 116557292929078) (lf 872488965) (lf 872488965)) (node (lf 3422855203) (lf 918828888426643500) (lf 3422855203) (lf 3422855203)) (node (lf 117111747289283) (lf 1103464381204840456) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929839) (lf 765688909446594572) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385035) (lf 128649974726667) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 1026919677798596660) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336164282380) (lf 1103512761327796256) (lf 42336164282380) (lf 42336164282380)) (node (lf 140754200461528) (lf 7674728321559367811092) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 117108257235091) (lf 1035911484024471576) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855301943827497320592) (lf 1117018059967332406) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834406036) (lf 6124949611188743929864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553))) (node (node (lf 50031738740763) (lf 1053928081825644572) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 1117004865827766348) (lf 35738356244527) (lf 35738356244527)) (node (lf 57181383442468) (lf 792708308187611144) (lf 57181383442468) (lf 57181383442468)) (node (lf 774702707851493400) (lf 909818391173873702) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 73735) (lf 102260621656075) (lf 73735) (lf 73735)) (node (lf 55528894275589) (lf 1080958476085887020) (lf 55528894275589) (lf 55528894275589)) (node (lf 1468216364241534982) (lf 1103469879031496716) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1080995317913796782) (lf 7969903243938975268876) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473609) (lf 1117018060974129252) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 9150620987438333214772) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1103512761730449446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105585) (lf 7453205264187376533526) (lf 2105585) (lf 2105585))) (node (node (lf 7822230220957885309074) (lf 7822338305145354944536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557179428) (lf 1026922976333479994) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769369) (lf 7674512142180183867400) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260715) (lf 909811794104107034) (lf 3260715) (lf 3260715))) (node (node (lf 17594132414484) (lf 8412670146501176623132) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356162593) (lf 1053958868151566420) (lf 35738356162593) (lf 35738356162593)) (node (lf 4353927054535982596134) (lf 5534689831825006821388) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 1116976278524854279) (lf 101166881767472) (lf 1116976278524854279) (lf 1116976278524854279)))) (node (node (node (lf 1187977) (lf 954875276826345479) (lf 1187977) (lf 1187977)) (node (lf 12416589961) (lf 1035926877187260468) (lf 12416589961) (lf 12416589961)) (node (lf 14027366537) (lf 1103478675661520916) (lf 14027366537) (lf 14027366537)) (node (lf 1153054011731837104) (lf 6125012668180596998164) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1204243) (lf 8486204919017992585240) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1053947873035026486) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192721) (lf 1103512762401538096) (lf 62128917192721) (lf 62128917192721)) (node (lf 3211529) (lf 7969759134248457289750) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1026904284635856920) (lf 13745439023113) (lf 13745439023113)) (node (lf 279253416822489110) (lf 954868680561950784) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 50033282596890) (lf 8781325793804024987656) (lf 50033282596890) (lf 50033282596890)) (node (lf 3342661) (lf 7453367399271520305184) (lf 3342661) (lf 3342661))) (node (node (lf 990878240020267148) (lf 8634112140179386712092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231053472) (lf 131948912312410) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1621361844068098148) (lf 5903633720499123699724) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 954857684640038923) (lf 7453376422963449479230) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 1106053) (lf 98962489376779) (lf 1106053) (lf 1106053)) (node (lf 88521223381137) (lf 1053936877918666796) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 8634112179761805312100) (lf 1613893) (lf 1613893)) (node (lf 15906726093) (lf 7305631306099873546252) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479093893) (lf 1053958868151468043) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 8412634130898297126964) (lf 102815948431523) (lf 102815948431523)) (node (lf 13691871426) (lf 134702523695130) (lf 13691871426) (lf 13691871426)) (node (lf 2007269) (lf 7453232284685629177876) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 810731502253277208) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 126450683035702) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 134703731245130) (lf 1728707) (lf 1728707)) (node (lf 3162391) (lf 7453205266386399789082) (lf 3162391) (lf 3162391))) (node (node (lf 101715094446217) (lf 8412526031313100505116) (lf 101715094446217) (lf 101715094446217)) (node (lf 34088820293658) (lf 9150666030031676768320) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789635) (lf 74773770305544) (lf 15369789635) (lf 15369789635)) (node (lf 3309929) (lf 909835981346619428) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 9060483126) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 954857685445673004) (lf 11476983971) (lf 11476983971)) (node (lf 15369609413) (lf 1103478674856214536) (lf 15369609413) (lf 15369609413)) (node (lf 110620845065368920025317422) (lf 7453277316283856453644) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647215) (lf 125353386082400) (lf 647215) (lf 647215)) (node (lf 26391299309604) (lf 1116991671688183860) (lf 26391299309604) (lf 26391299309604)) (node (lf 121509793849541) (lf 16443179044) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105589) (lf 909808495569223700) (lf 2105589) (lf 2105589))) (node (node (lf 86321931657349) (lf 7822257240352062128152) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187603) (lf 1080992560946430006) (lf 3557187603) (lf 3557187603)) (node (lf 1777875) (lf 7231754255613330292744) (lf 1777875) (lf 1777875)) (node (lf 3195173) (lf 7231916395095520575514) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957988797898440714) (lf 8412553052910864777244) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638576148527) (lf 8855473095452583051340) (lf 34638576148527) (lf 34638576148527)) (node (lf 134156258156770) (lf 7453340364479616499720) (lf 134156258156770) (lf 134156258156770)) (node (lf 918817891967762443) (lf 7969786166841337839658) (lf 918817891967762443) (lf 918817891967762443)))) (node (node (node (lf 1122439) (lf 1116994970222805003) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 134702523580428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129856716849) (lf 5903633724897170210836) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436219409) (lf 1080992560946429963) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 954865381221548086) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1103492970789290026) (lf 7449747535) (lf 7449747535)) (node (lf 17248952513) (lf 765694402843934742) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 9150503878454858579992) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1080966172667281466) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368537) (lf 5682272789415183171592) (lf 14564368537) (lf 14564368537)) (node (lf 3244337) (lf 909815090625413152) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 9150539909450900865052) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362469408) (lf 8634103163766457532500) (lf 4362469408) (lf 4362469408)) (node (lf 131407143297191) (lf 6124985642184786214924) (lf 131407143297191) (lf 131407143297191)) (node (lf 954848891969896476) (lf 7674755358550294872112) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 352267) (lf 1026932871938015243) (lf 352267) (lf 352267)) (node (lf 12349390984) (lf 7822257255745224917044) (lf 12349390984) (lf 12349390984)) (node (lf 972891882010476680) (lf 1103490770289606676) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1153054011597390000) (lf 7231817312605183361044) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1812127763) (lf 6641602569237720039448) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 112156226453558) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078755344) (lf 134704134553680) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3326217) (lf 7674638250666331865110) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1116976278525444120) (lf 48929945346057) (lf 48929945346057)) (node (lf 531458844581478422) (lf 8855392024062220468288) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 121510263619740) (lf 6272586614173472079880) (lf 121510263619740) (lf 121510263619740)) (node (lf 3260743) (lf 909815092638990368) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 9150666010240467468316) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1080989262411497562) (lf 5033730115) (lf 5033730115)) (node (lf 60480320979018) (lf 6493929530858903093260) (lf 60480320979018) (lf 60480320979018)) (node (lf 1026915279751708683) (lf 7969903275824812474438) (lf 1026915279751708683) (lf 1026915279751708683)))))) (node (node (node (node (node (lf 155653) (lf 98965106638900) (lf 1071967769371410506) (lf 155653)) (node (lf 53328528793625) (lf 8412526040109193527340) (lf 53328528793625) (lf 53328528793625)) (node (lf 3615931174303144902723) (lf 1117024657037197402) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217805837) (lf 116554273030151) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827026571307) (lf 9150422829054728552500) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 1103512760522489876) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 8412490000317058220056) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 1080976068271767606) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422757008) (lf 1103490773510832196) (lf 131955422757008) (lf 131955422757008)) (node (lf 3326221) (lf 972878684648833046) (lf 3326221) (lf 3326221))) (node (node (lf 396334361072533512) (lf 8855473066865280729112) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16711622837) (lf 1116998268757950528) (lf 16711622837) (lf 16711622837)) (node (lf 53332220182560) (lf 7969687068957837836296) (lf 53332220182560) (lf 53332220182560)) (node (lf 3244363) (lf 909820588183601188) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 1116991671687872519) (lf 1335431) (lf 1335431)) (node (lf 88521156264080) (lf 9150422824656682041388) (lf 88521156264080) (lf 88521156264080)) (node (lf 11953868503918561476612) (lf 9150666049822886068324) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676941) (lf 76972793561100) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828891648401540) (lf 1117009264881107028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167022243) (lf 954862083492184116) (lf 129205167022243) (lf 129205167022243)) (node (lf 1679437) (lf 1103486373048336416) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 7453277320681902964756) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465157) (lf 9150395792063801491480) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766673) (lf 126450683084854) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547396) (lf 1103512765085892696) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326231) (lf 7231871359099246788634) (lf 3326231) (lf 3326231))) (node (node (lf 7969714099905612644488) (lf 837755296490635292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 102816351084699) (lf 8634031101774372962380) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 6494019600652427411464) (lf 15772442819) (lf 15772442819)) (node (lf 3285391) (lf 7453250308979743342630) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 131950455947318) (lf 4630814725) (lf 4630814725)) (node (lf 1017911383730471075) (lf 9150539918246993887276) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 125908377247941) (lf 1103492968507588616) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175194347) (lf 909828289194442764) (lf 16175194347) (lf 16175194347))) (node (node (lf 11678122118) (lf 136347495694343) (lf 11678122118) (lf 11678122118)) (node (lf 130303739125901) (lf 1116991671688233012) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 134704670638116) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941725) (lf 6493947550754970746902) (lf 1941725) (lf 1941725))) (node (node (lf 117110136316053) (lf 8855274908481676066840) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 918836585008037946) (lf 12148170915) (lf 12148170915)) (node (lf 1728663) (lf 5682263782215928414216) (lf 1728663) (lf 1728663)) (node (lf 3227943) (lf 909828290133966874) (lf 3227943) (lf 3227943))) (node (node (lf 12483526811) (lf 8855301932278463594524) (lf 12483526811) (lf 12483526811)) (node (lf 11732412989545260630046) (lf 1026937269984641108) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273482279) (lf 7674755336560062316552) (lf 57731273482279) (lf 57731273482279)) (node (lf 83569326358539) (lf 7453367404769078444074) (lf 83569326358539) (lf 83569326358539)))) (node (node (node (lf 9739988966106397196292) (lf 105559156588555) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 837768490630168628) (lf 11745419427) (lf 11745419427)) (node (lf 14027382981) (lf 134699570495500) (lf 14027382981) (lf 14027382981)) (node (lf 62129386946608) (lf 828744804740546580) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10805715081) (lf 1117024657037197323) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1116994970222805046) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 134702523875376) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 7453232285785140805654) (lf 3252619) (lf 3252619))) (node (node (lf 10256632912558071889926) (lf 8634031073187070640152) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307680295) (lf 8855473085556978401338) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368537) (lf 6493929528659879837704) (lf 14564368537) (lf 14564368537)) (node (lf 3211583) (lf 7453277327278972731424) (lf 3211583) (lf 3211583))) (node (node (lf 121506572230797) (lf 1035913683048071196) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744801) (lf 9150621005030519259220) (lf 141300197744801) (lf 141300197744801)) (node (lf 1071983720075411622) (lf 7231790286609372577804) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 810742499986800684) (lf 909831590682116158) (lf 810742499986800684) (lf 810742499986800684))))) (node (node (node (node (lf 155659) (lf 918833285130780683) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 864785690750533676) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 1117018059967332448) (lf 15235326147) (lf 15235326147)) (node (lf 1071986469458690250) (lf 7231817308207136849932) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81000834017453136398098442) (lf 116557293027412) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831861283) (lf 8412580087702768582708) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979623499) (lf 1103489670912180246) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007251) (lf 7674566191972782178324) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 9150359763266782461976) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 1026937269984591926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933395) (lf 1103512763743715396) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 7453376400973216923670) (lf 3260687) (lf 3260687))) (node (node (lf 88520954929289) (lf 774704901438930972) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 1116998268757999680) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 7453205256490795139080) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 909823886718533668) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 112155286749191) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 9150666053121420951658) (lf 13758931139) (lf 13758931139)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 125351037190151) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 8855392017465150701620) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388872717) (lf 1103496268653133856) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121139304) (lf 972878684514615316) (lf 8121139304) (lf 8121139304))) (node (node (lf 83418980732527781374738436) (lf 954846689523843096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174817457) (lf 1035953265466703926) (lf 16174817457) (lf 16174817457)) (node (lf 119311307415701) (lf 5682227753418909384712) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 8781397861293667696666) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 85768349859868) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 1117004865827717196) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731139264549) (lf 8781415865796572561416) (lf 57731139264549) (lf 57731139264549)) (node (lf 3187075) (lf 7453367402570055188518) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 918836583665713163) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 1026915279752134700) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 1103512759717183496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943847) (lf 7453367388276404027404) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 1080989262411497479) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 9150611980239078457396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117504253868195217548) (lf 1103490771497566246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958079) (lf 720658406167543830) (lf 1958079) (lf 1958079))) (node (node (lf 117110136283269) (lf 8412580072309605793816) (lf 117110136283269) (lf 117110136283269)) (node (lf 837768498751226002) (lf 8486457139288823463994) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 66526963769429) (lf 828743704423596040) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 7453376403172240179226) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1117009263874228308) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 7969930263337716285448) (lf 57731273252903) (lf 57731273252903)) (node (lf 1053925884748972056) (lf 909820590197129258) (lf 1053925884748972056) (lf 1053925884748972056)))) (node (node (node (lf 1188963496839159814) (lf 1035933476472012864) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416589991) (lf 98962086740020) (lf 12416589991) (lf 12416589991)) (node (lf 14027382921) (lf 134700106809364) (lf 14027382921) (lf 14027382921)) (node (lf 132507191877809) (lf 675621314945531924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 7822122132363240767512) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 105559559241782) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 1103496269726875696) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326211) (lf 7231889371298733047830) (lf 3326211) (lf 3326211))) (node (node (lf 83573018345606) (lf 1026904284635807768) (lf 83573018345606) (lf 83573018345606)) (node (lf 65425170161703) (lf 7822338327135587500096) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107578394) (lf 7674521149379438624776) (lf 6107578394) (lf 6107578394)) (node (lf 3178821) (lf 972878685319921696) (lf 3178821) (lf 3178821))) (node (node (lf 720662262378037388) (lf 8486529180390187106332) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197630113) (lf 125351037239386) (lf 141300197630113) (lf 141300197630113)) (node (lf 66528037642341) (lf 7969660049559096819724) (lf 66528037642341) (lf 66528037642341)) (node (lf 918828887084204043) (lf 936859785516154954) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 548883) (lf 98965106933812) (lf 548883) (lf 548883)) (node (lf 87045020344130017658339344) (lf 94564442882092) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 1080992560946430048) (lf 14161633475) (lf 14161633475)) (node (lf 1071985919098699946) (lf 8781343810401557757964) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479126669) (lf 1026937269984591883) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 9150449850652492824628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 134700241584150) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 792714901499183124) (lf 1728691) (lf 1728691))) (node (node (lf 29138736029715) (lf 7527082313574408159256) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 1117009263874179126) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 1103512763877933126) (lf 1745107) (lf 1745107)) (node (lf 3195157) (lf 8781559988681230073878) (lf 3195157) (lf 3195157))) (node (node (lf 119307280507017) (lf 810733698457960476) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 8855473088855513284672) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459491) (lf 765686706262540296) (lf 7181459491) (lf 7181459491)) (node (lf 3318163) (lf 12348882980) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 116553870131211) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 8486421102795223040044) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1103469878763061256) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856897103) (lf 8781415867995595816972) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 647179) (lf 136347495645191) (lf 647179) (lf 647179)) (node (lf 26941055131661) (lf 1035926877187555380) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633050636) (lf 134701314785316) (lf 43985633050636) (lf 43985633050636)) (node (lf 140754200461496) (lf 7453376399873705295892) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 99516339626131) (lf 1053925882802389016) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 1053968763756265526) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 6272523563778688778248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244321) (lf 7674611231267590848538) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 1080949679992520732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 8486529206778466173004) (lf 35738356244511) (lf 35738356244511)) (node (lf 55531914428452) (lf 8781442887394336833544) (lf 55531914428452) (lf 55531914428452)) (node (lf 810731504870522904) (lf 8781559997477323096102) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 188423) (lf 1026922976333217803) (lf 188423) (lf 188423)) (node (lf 10773132750418740527108) (lf 1116987273641721900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736546106338197510) (lf 134699569938444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 909804097522712588) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 1117018059967332363) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 8855491096656953032756) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 1103478677137915946) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105537) (lf 7969714098252183502870) (lf 2105537) (lf 2105537))) (node (node (lf 7822230218758660702340) (lf 918817893310365720) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557179412) (lf 1116994970223067194) (lf 3557179412) (lf 3557179412)) (node (lf 1549304248486494232) (lf 7969660047360073564168) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3309867) (lf 8781559990880253329434) (lf 3309867) (lf 3309867))) (node (node (lf 17594132414476) (lf 8486457122796149047324) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362584112) (lf 1080980466318442580) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526599) (lf 5682263784414951669772) (lf 131407143526599) (lf 131407143526599)) (node (lf 1116976279532273688) (lf 7453340386469849055280) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1253513) (lf 954875280248963148) (lf 1253513) (lf 1253513)) (node (lf 101166882275464) (lf 1053941275965177908) (lf 101166882275464) (lf 101166882275464)) (node (lf 14564237449) (lf 134702523645972) (lf 14564237449) (lf 14564237449)) (node (lf 1085498367919390896) (lf 6272586620770541846548) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 8633778871607937433624) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1080969471201902646) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 134703329247300) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227913) (lf 765694407004733462) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 1035911484024815640) (lf 48929945346069) (lf 48929945346069)) (node (lf 531458844581576742) (lf 8412670166292385923136) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14832804045) (lf 5903651732698609958920) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 7453376406470775062560) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489035404) (lf 8855473069064303984668) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027619828400288) (lf 136347495694426) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1925227) (lf 675616912335618060) (lf 1925227) (lf 1925227)) (node (lf 94564040146955) (lf 7674755366246876266558) (lf 94564040146955) (lf 94564040146955))))) (node (node (node (node (lf 1204357) (lf 1026919677798285323) (lf 1204357) (lf 1204357)) (node (lf 106113677893785) (lf 1080958476085542956) (lf 106113677893785) (lf 106113677893785)) (node (lf 46734412128323) (lf 8855473108646722584676) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906726061) (lf 7453205258689818394636) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552835717) (lf 1080980466318344199) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 8633995059783214399540) (lf 129204227498147) (lf 129204227498147)) (node (lf 128656552321218) (lf 1103492969715548186) (lf 128656552321218) (lf 128656552321218)) (node (lf 2007253) (lf 6494019607249497178132) (lf 2007253) (lf 2007253))) (node (node (lf 29139004497941) (lf 8412526029114077249560) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 128649974726710) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728659) (lf 1103500669920936016) (lf 1728659) (lf 1728659)) (node (lf 3211543) (lf 792718200034066458) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007061) (lf 8486313007608072929308) (lf 119309428007061) (lf 119309428007061)) (node (lf 32438948806682) (lf 954875277229064268) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789603) (lf 1071931485487136776) (lf 15369789603) (lf 15369789603)) (node (lf 3342697) (lf 936859778536783908) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 125351036895239) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 8412670155297269645356) (lf 12013854883) (lf 12013854883)) (node (lf 13758931077) (lf 134702523547656) (lf 13758931077) (lf 13758931077)) (node (lf 13503521126143666798638) (lf 7674638245168773726220) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 81605370723245044590002182) (lf 125351037239307) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309580) (lf 1026919677798645812) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713566560397) (lf 134703328296996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 8781559987581718446100) (lf 2105581) (lf 2105581))) (node (node (lf 99516339658901) (lf 837753100017549336) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959873587) (lf 1117021358502264886) (lf 3959873587) (lf 3959873587)) (node (lf 1777863) (lf 7453115184498247565320) (lf 1777863) (lf 1777863)) (node (lf 3227941) (lf 7453277323980437848090) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 8855274910680699322396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 9150621000632472748108) (lf 34638576148511) (lf 34638576148511)) (node (lf 134155788370116) (lf 7453367386077380771848) (lf 134155788370116) (lf 134155788370116)) (node (lf 954846692946640920) (lf 792726999885283370) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1237127) (lf 918839882200645643) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8855473077860397006892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 1103490769752735756) (lf 1630403) (lf 1630403)) (node (lf 62129454063665) (lf 675621310382129172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940489) (lf 1117021358502264839) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 102261024309302) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1103496269324222506) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 792716001010810902) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 954846689926742040) (lf 30238650343447) (lf 30238650343447)) (node (lf 134152768102578) (lf 1116994970223116346) (lf 134152768102578) (lf 134152768102578)) (node (lf 2040025) (lf 5903633718300100444168) (lf 2040025) (lf 2040025)) (node (lf 3260721) (lf 87967909838880) (lf 3260721) (lf 3260721))) (node (node (lf 88521223397517) (lf 85768350154780) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 8855464092651374805076) (lf 106115691389105) (lf 106115691389105)) (node (lf 130857387704518) (lf 6272559594774731063308) (lf 130857387704518) (lf 130857387704518)) (node (lf 954848888546885643) (lf 7969903263730184568880) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 614411) (lf 1053954470104891403) (lf 614411) (lf 614411)) (node (lf 101166882275464) (lf 837768493180338228) (lf 101166882275464) (lf 101166882275464)) (node (lf 114362498449544) (lf 1103492969312894996) (lf 114362498449544) (lf 114362498449544)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 774702702415675416) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 112156629106742) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 134704671424600) (lf 16174948557) (lf 16174948557)) (node (lf 3178765) (lf 7969786155846221561878) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 8486529178191163850776) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 9150539929242110165056) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 6493947543058389352456) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293511) (lf 8781559994178788212768) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 810742494550982700) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 1117018059967332442) (lf 5570601027) (lf 5570601027)) (node (lf 60480320978986) (lf 7231799293808627335180) (lf 60480320978986) (lf 60480320978986)) (node (lf 1053936877918584843) (lf 936859780147445834) (lf 1053936877918584843) (lf 1053936877918584843)))))) (node (node (node (node (node (lf 286725) (lf 98959670804491) (lf 8781623070961850581072) (lf 286725)) (node (lf 53330676293663) (lf 8486313016404165951532) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 1035953265466703968) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 116557292978260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58826892337187) (lf 7527136372163099492404) (lf 58826892337187) (lf 58826892337187)) (node (lf 50033081294923) (lf 1103469879702585366) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 828750302298767380) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 8486276976612030644248) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 1117004865827602486) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1103496271069052996) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 7453340372176197894166) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 9150620972045170425880) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953526425) (lf 1026926274868412480) (lf 12953526425) (lf 12953526425)) (node (lf 1859683) (lf 8781343808202534502408) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 972870983906312228) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 1116991672695062580) (lf 1597575) (lf 1597575)) (node (lf 105563922071704) (lf 7822284272944942678060) (lf 105563922071704) (lf 105563922071704)) (node (lf 11953940561512599404548) (lf 8855491124144743727206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676909) (lf 7453232280287582666764) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828892453732493) (lf 1117009263874179083) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 837765199746654370) (lf 8412670159695316156468) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535388921925) (lf 1103489671583268896) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 7674638249566820237332) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 837753097467379736) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 128649974775862) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216547348) (lf 134706147213416) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162395) (lf 7453232287984164061210) (lf 3162395) (lf 3162395))) (node (node (lf 7969822186296669536392) (lf 864776894657511452) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104466155454634) (lf 8855392030659290234956) (lf 104466155454634) (lf 104466155454634)) (node (lf 15772442787) (lf 7453250292487068925960) (lf 15772442787) (lf 15772442787)) (node (lf 3309935) (lf 7453277330577507614758) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 131948911968267) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338083) (lf 94564443177004) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289221) (lf 1103496267042521096) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192090799) (lf 936849886958714892) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187857) (lf 136348502524000) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 8486529193584326639668) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 16442523684) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753864851676) (lf 7453178242589612261398) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 99516339626117) (lf 9150422813661565763608) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 9150503897146556252218) (lf 12148170899) (lf 12148170899)) (node (lf 1630359) (lf 5903624711100845686792) (lf 1630359) (lf 1630359)) (node (lf 3260711) (lf 7453340374375221149722) (lf 3260711) (lf 3260711))) (node (node (lf 12483518610) (lf 9150449837458353291292) (lf 12483518610) (lf 12483518610)) (node (lf 106115691405487) (lf 1035944469373599828) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616135) (lf 7969903241739952013320) (lf 61029942616135) (lf 61029942616135)) (node (lf 1026904286984699928) (lf 7453376411968333201450) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 9739988966106397196292) (lf 105562176749632) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 864790088797044788) (lf 15503515811) (lf 15503515811)) (node (lf 14564253893) (lf 1103512759985618956) (lf 14564253893) (lf 14564253893)) (node (lf 132507192107185) (lf 7453160227091591118868) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456905) (lf 6641530511643681980440) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 918839882200645686) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412365) (lf 1103489672657010736) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260675) (lf 7674593214670058078230) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856673923078) (lf 8855392002071987912728) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638307680279) (lf 9150620990736868098106) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711884953) (lf 828744803935240200) (lf 16711884953) (lf 16711884953)) (node (lf 3244351) (lf 792721502327144480) (lf 3244351) (lf 3244351))) (node (node (lf 88521223348365) (lf 1053928081825988636) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 8855491114249139077204) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243941) (lf 7305577262904345001996) (lf 62129454243941) (lf 62129454243941)) (node (lf 94561624227851) (lf 909834889216999492) (lf 94561624227851) (lf 94561624227851))))) (node (node (node (node (lf 286731) (lf 954862082686615559) (lf 286731) (lf 286731)) (node (lf 35736342700049) (lf 918828887084285996) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624729795) (lf 1053968763756265568) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690218) (lf 7305604284502109274124) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81000834017453136196747268) (lf 116554675683339) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90067113590792198824411146) (lf 8486367063997741006900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 1103490770423824406) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 810731499434704920) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 1035944469373550646) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586627) (lf 1103496271203270726) (lf 6107586627) (lf 6107586627)) (node (lf 3293455) (lf 7674755344256643710998) (lf 3293455) (lf 3293455))) (node (node (lf 101715631349911) (lf 8412490002516081475612) (lf 101715631349911) (lf 101715631349911)) (node (lf 1116998273120764056) (lf 8486529200181396406336) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6913024067) (lf 7674566185375712411656) (lf 6913024067) (lf 6913024067)) (node (lf 3277139) (lf 972874282441244708) (lf 3277139) (lf 3277139)))) (node (node (node (lf 873787397950718084) (lf 112155286749195) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2617548835) (lf 7822338316140471222316) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 1103458883646619656) (lf 14295802051) (lf 14295802051)) (node (lf 62129856929895) (lf 7674611223571009454092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385041) (lf 125351037190155) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 9150539922645040398388) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 43985633099844) (lf 1103500666699710496) (lf 43985633099844) (lf 43985633099844)) (node (lf 8121139288) (lf 7453340371076686266388) (lf 8121139288) (lf 8121139288))) (node (node (lf 86321931657363) (lf 83569326604312) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686353) (lf 1053967664244621366) (lf 16174686353) (lf 16174686353)) (node (lf 121510330671253) (lf 5903588682303826657288) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293467) (lf 6494019610548032061466) (lf 3293467) (lf 3293467))) (node (node (lf 50029859676187) (lf 1026906483658768412) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 1026932871938179148) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 7453277314084833198088) (lf 57731139018789) (lf 57731139018789)) (node (lf 3219847) (lf 7453376409769309945894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 954865384644313146) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1035922479141093420) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 7453376395475658784780) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 129753983303820) (lf 8634112153373526245428) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707800064226900869260) (lf 1103500667102363686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17181819070) (lf 6493974572352735019030) (lf 17181819070) (lf 17181819070))) (node (node (lf 6641530511650192507012) (lf 8855301930079440338968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 8855392020763685584954) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 7231790284410349322248) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 7674755346455666966554) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 954848888949997596) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935583406) (lf 1026937269984690260) (lf 105565935583406) (lf 105565935583406)) (node (lf 61029808365607) (lf 936823496263729160) (lf 61029808365607) (lf 61029808365607)) (node (lf 1053925882802143243) (lf 8781559999676346351658) (lf 1053925882802143243) (lf 1053925882802143243)))) (node (node (node (lf 1122437) (lf 1080969472745799744) (lf 1122437) (lf 1122437)) (node (lf 11879637129) (lf 98962489393204) (lf 11879637129) (lf 11879637129)) (node (lf 14564253833) (lf 1103473178103300116) (lf 14564253833) (lf 14564253833)) (node (lf 141303419117745) (lf 8781325800401094754324) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14027202705) (lf 702645111196188696) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 1026926274868150326) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395921) (lf 1103500667773452336) (lf 53331750395921) (lf 53331750395921)) (node (lf 3350935) (lf 7453250300183650320406) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 1080947480969560088) (lf 1253401) (lf 1253401)) (node (lf 65425170161687) (lf 9150503900445091135552) (lf 65425170161687) (lf 65425170161687)) (node (lf 6107512858) (lf 7969669054559328321544) (lf 6107512858) (lf 6107512858)) (node (lf 3195205) (lf 101165808025632) (lf 3195205) (lf 3195205))) (node (node (lf 990879889489084564) (lf 8855464061865049227292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119024) (lf 126450683084890) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621357445551800420) (lf 666609717644263436) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 954857684640038919) (lf 111063023288394) (lf 954857684640038919) (lf 954857684640038919))))) (node (node (node (node (lf 548899) (lf 98962086723595) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 1026915279751790636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 1117021358502264928) (lf 15235375299) (lf 15235375299)) (node (lf 16175177963) (lf 720652908609404940) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552868493) (lf 1035944471588290644) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 7822338320538517733428) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 1103512760656707606) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 134155586912434) (lf 909808493555646484) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 46730922074131) (lf 7822230218754297856024) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849709) (lf 6443188278) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 1103496271471706186) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 828750302701420570) (lf 3227925) (lf 3227925))) (node (node (lf 88520954912905) (lf 7822230220953321111580) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 9150620994035402981440) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 792708304429416456) (lf 15504023779) (lf 15504023779)) (node (lf 3178857) (lf 909831583300042788) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 9060433974) (lf 2483101701) (lf 2483101701)) (node (lf 3422871587) (lf 9150503889449974857772) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 134699301502984) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897071) (lf 828759097855049740) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385055) (lf 136348502523994) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 1053941275965472820) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 134701583253540) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153058410180837560) (lf 7674755343157132083220) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117108525670547) (lf 1080947480969265176) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 1080990361923141686) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 6493884492663606050824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 7969759136447480545306) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 1116978477548355612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211759) (lf 8855464088253328293964) (lf 35738356211759) (lf 35738356211759)) (node (lf 57181383196708) (lf 909828288926007304) (lf 57181383196708) (lf 57181383196708)) (node (lf 83571943850008) (lf 828759099868315690) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 319495) (lf 1080966172666970123) (lf 319495) (lf 319495)) (node (lf 10773348923200854310916) (lf 8486529189186280128556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229558381068294) (lf 1103475376589717516) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 62129856913489) (lf 8781559983183671934988) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288604689) (lf 1080990363466727526) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150639001836842729524) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1103489672254357546) (lf 5436465227) (lf 5436465227)) (node (lf 17249018097) (lf 720658410730946582) (lf 17249018097) (lf 17249018097))) (node (node (lf 7822230220957683957892) (lf 8412634115505134338072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140413874196) (lf 1026922976333529146) (lf 29140413874196) (lf 29140413874196)) (node (lf 1777877) (lf 666607518621007880) (lf 1777877) (lf 1777877)) (node (lf 3178801) (lf 8781587012478017601562) (lf 3178801) (lf 3178801))) (node (node (lf 15944663597068) (lf 8634031075386093895708) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584096) (lf 1117009263874277460) (lf 4362584096) (lf 4362584096)) (node (lf 131407143526567) (lf 5903624713299868942348) (lf 131407143526567) (lf 131407143526567)) (node (lf 774704906874748956) (lf 7453367408067613327408) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 106507) (lf 954875276826345483) (lf 106507) (lf 106507)) (node (lf 12349472934) (lf 1080962874132054068) (lf 12349472934) (lf 12349472934)) (node (lf 14564335753) (lf 1103486372243030036) (lf 14564335753) (lf 14564335753)) (node (lf 9445818464107209818288) (lf 6493947549655459119124) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812111379) (lf 8855139800492854706200) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 1116998268757737526) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540220432) (lf 134703463465030) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3260681) (lf 7231916392896497319958) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 1053925882802733080) (lf 18143619768329) (lf 18143619768329)) (node (lf 531458844581576726) (lf 8486457142587358347328) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832803997) (lf 693629111821877256) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 7674755349754201849888) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 9150620974244193681436) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 1035953265466703962) (lf 1597507) (lf 1597507)) (node (lf 61030076801067) (lf 6124994649384040972300) (lf 61030076801067) (lf 61030076801067)) (node (lf 94567060471852) (lf 7969903271426765963326) (lf 94567060471852) (lf 94567060471852))))) (node (node (node (node (lf 1335429) (lf 1053941277911760948) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 1116987273641377836) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 9150621013826612281444) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177957) (lf 101164465291276) (lf 16175177957) (lf 16175177957))) (node (node (lf 112711552966797) (lf 1080980467862077524) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 8855355988668131672116) (lf 129205167038635) (lf 129205167038635)) (node (lf 15705145547) (lf 134700510019610) (lf 15705145547) (lf 15705145547)) (node (lf 2007221) (lf 7453250299084138692628) (lf 2007221) (lf 2007221))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 131948912263222) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369429) (lf 134704133898320) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227927) (lf 909811792090529818) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349897) (lf 8633886960198017777692) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 954875277631717452) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619)) (node (lf 3162479) (lf 972888576092618788) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630618117) (lf 125353386082358) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 8486457131592242069548) (lf 15235080355) (lf 15235080355)) (node (lf 15369674949) (lf 1103486371437723656) (lf 15369674949) (lf 15369674949)) (node (lf 13503521126143398363182) (lf 7969786150348663422988) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187975) (lf 126452897726560) (lf 1187975) (lf 1187975)) (node (lf 24741830492172) (lf 1035926877187604532) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886871693) (lf 134703462531108) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105565) (lf 8781587009179482718228) (lf 2105565) (lf 2105565))) (node (node (lf 117108525703317) (lf 8412553050711841521688) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 1117024657037197366) (lf 3691405347) (lf 3691405347)) (node (lf 1777815) (lf 7674476113383164837896) (lf 1777815) (lf 1777815)) (node (lf 3309861) (lf 7674638252865355120666) (lf 3309861) (lf 3309861))) (node (node (lf 102814874558611) (lf 9150422815860589019164) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 9150639015030982262860) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260036) (lf 7674728314962298044424) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 954846689523597323) (lf 909828291207708714) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 1368199) (lf 954868683179196480) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 9150620983040286703660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 1103492968776024076) (lf 15503777987) (lf 15503777987)) (node (lf 62129789796432) (lf 6124994653782087483412) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10805715085) (lf 1117021359509012586) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 1026922976333217846) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 1103500667370799146) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 909809593067274262) (lf 3187075) (lf 3187075))) (node (node (lf 30238650327059) (lf 954846690329395224) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098979476296319124) (lf 8486529196882861523002) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777817) (lf 675614713312362504) (lf 1777817) (lf 1777817)) (node (lf 3309873) (lf 7453232291282698944544) (lf 3309873) (lf 3309873))) (node (node (lf 121506840682651) (lf 1080949679992815644) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389089) (lf 9150611997831264501844) (lf 106115691389089) (lf 106115691389089)) (node (lf 130857387704486) (lf 6493920523659648335884) (lf 130857387704486) (lf 130857387704486)) (node (lf 85767946993675) (lf 909823888732012592) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1155085) (lf 1080976068271767563) (lf 1155085) (lf 1155085)) (node (lf 12349472904) (lf 8412553066105004310580) (lf 12349472904) (lf 12349472904)) (node (lf 118760544960648) (lf 1103496267847827476) (lf 118760544960648) (lf 118760544960648)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622125) (lf 1026932871938015286) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432081) (lf 16443179112) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 792716004769005590) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233365) (lf 8634103130781108699160) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288703129) (lf 105559559454784) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510280784) (lf 7231817306008113594376) (lf 6510280784) (lf 6510280784)) (node (lf 3342663) (lf 972865487422292000) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 7822230229749414133804) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1080990361923141722) (lf 5033746499) (lf 5033746499)) (node (lf 60480320782378) (lf 7453160222693544607756) (lf 60480320782378) (lf 60480320782378)) (node (lf 1080958476085461003) (lf 8781587038866296668234) (lf 1080958476085461003) (lf 1080958476085461003)))))) (node (node (node (node (node (lf 548869) (lf 864790093561856052) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 8855247897879028072492) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 1053967664244621408) (lf 13624713411) (lf 13624713411)) (node (lf 131407411765419) (lf 6493947545257412608012) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 116554273030155) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831877675) (lf 7822284277342989189172) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 1103473178237517846) (lf 50032947060803) (lf 50032947060803)) (node (lf 64877763379250) (lf 7305631310497920057364) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12013723795) (lf 8633850929201975492632) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446929) (lf 116554273030198) (lf 62126769446929) (lf 62126769446929)) (node (lf 6107603027) (lf 1103500669115629636) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 7453367393773962166294) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 9150638986443679940632) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711688377) (lf 1035933474257371200) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 6493974564656153624584) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 93465468026916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 1116991671687872523) (lf 1335443) (lf 1335443)) (node (lf 105563922071696) (lf 8412580083304722071596) (lf 105563922071696) (lf 105563922071696)) (node (lf 11953940565910645915652) (lf 9150639029324633423974) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906480301) (lf 6494019602851450667020) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453707908) (lf 9060483162) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1053937981860438178) (lf 8486457135990288580660) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 44535388921869) (lf 1103490771094913056) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528440295513) (lf 8781442893991406600212) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46732801122309) (lf 864774695634255896) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030833297) (lf 131948912312374) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734747664404) (lf 5460866824533992112136) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195163) (lf 7674593216869081333786) (lf 3195163) (lf 3195163))) (node (node (lf 7969822190145161576584) (lf 918820090991263772) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454618) (lf 9150539935839179931724) (lf 104466155454618) (lf 104466155454618)) (node (lf 8634112179769926238370) (lf 7674611221371986198536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342703) (lf 909828290939273254) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 136348502523958) (lf 10000343173) (lf 10000343173)) (node (lf 55528357404707) (lf 1026915279752085548) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907840311429) (lf 1103500665089097736) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194343) (lf 101164465848332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 1035953267681312868) (lf 1140957193) (lf 1140957193)) (node (lf 96768634470540) (lf 8634103146174271488052) (lf 96768634470540) (lf 96768634470540)) (node (lf 130305886822541) (lf 134706147213348) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248936127) (lf 7674539171474529533974) (lf 17248936127) (lf 17248936127))) (node (node (lf 117108525670533) (lf 7822284261949826400280) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 954865382027067450) (lf 12550824099) (lf 12550824099)) (node (lf 118761350283414) (lf 6272559592575707807752) (lf 118761350283414) (lf 118761350283414)) (node (lf 3309863) (lf 7453367395972985421850) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 7822338307344378200092) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 1053958868151517268) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616103) (lf 909801898499457032) (lf 61029942616103) (lf 61029942616103)) (node (lf 1026904284635267083) (lf 7674755355251759988778) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 1188959098322862084) (lf 1026926277217255488) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503581351) (lf 918833285130797108) (lf 15503581351) (lf 15503581351)) (node (lf 13356277897) (lf 1103464382010146836) (lf 13356277897) (lf 13356277897)) (node (lf 141303419363537) (lf 7674521155976508391444) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940553) (lf 702645108377616408) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 954868679756480566) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434573) (lf 1103490772168654896) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293443) (lf 8781397859094644441110) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 9150539907251877609496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 9150639005135377612858) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 7231799291609604079624) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277119) (lf 882806692772347936) (lf 3277119) (lf 3277119))) (node (node (lf 121506840682637) (lf 1080949679992864796) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695665) (lf 9150639019429028773972) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755045) (lf 7453151215494289850380) (lf 66527500755045) (lf 66527500755045)) (node (lf 837764092583575563) (lf 936856486981271620) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 548875) (lf 954862086109429812) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 954857684640120876) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161600707) (lf 1080990361923141728) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458493610) (lf 7453178237092054122508) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 86321394720901) (lf 1026937269984591879) (lf 86321394720901) (lf 86321394720901)) (node (lf 90068884478223274941366282) (lf 8633941016587685855284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 1103492969447112726) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 720657311219318804) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 6862999526919656341528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333661712) (lf 1053958868151468086) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107586579) (lf 1103500669249847366) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 7969903249436533407766) (lf 3326223) (lf 3326223))) (node (node (lf 119307817394327) (lf 8855211860285916020764) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531963) (lf 8855464081656258527296) (lf 1531963) (lf 1531963)) (node (lf 6913024035) (lf 7969714090555602108424) (lf 6913024035) (lf 6913024035)) (node (lf 3342675) (lf 96764002959396) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1089541) (lf 116553870131207) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 918828888023990316) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 1103463281693196296) (lf 15369543875) (lf 15369543875)) (node (lf 62129856929871) (lf 7969759128750899150860) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647185) (lf 126450683035659) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 98962489688116) (lf 1417261) (lf 1417261)) (node (lf 43985633099788) (lf 134700912672800) (lf 43985633099788) (lf 43985633099788)) (node (lf 8121024600) (lf 7453367392674450538516) (lf 8121024600) (lf 8121024600))) (node (node (lf 99516071190675) (lf 1026904284635512856) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607889) (lf 1080989262411497526) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406084) (lf 630578717038575624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178785) (lf 7231889373497756303386) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 1035913683047727132) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 1035940071327137868) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383442500) (lf 7674638242969750470664) (lf 57181383442500) (lf 57181383442500)) (node (lf 702645113813434392) (lf 7674755353052736733222) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1105927) (lf 954865381221548043) (lf 1105927) (lf 1105927)) (node (lf 55528357404677) (lf 1053936877919010860) (lf 55528357404677) (lf 55528357404677)) (node (lf 56630151012419) (lf 1103466580496564236) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911023) (lf 7674755338759085572108) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731785) (lf 1117018059967332359) (lf 2214731785) (lf 2214731785)) (node (lf 129754184654988) (lf 8855473082258443518004) (lf 129754184654988) (lf 129754184654988)) (node (lf 8707854109071898132620) (lf 134701315325990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105593) (lf 828750302432985110) (lf 2105593) (lf 2105593))) (node (node (lf 7822122132367603810436) (lf 9150449835259330035736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 9150539925943575281722) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865689) (lf 7453151213295266594824) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244331) (lf 7969903251635556663322) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 954848889352650780) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1035944469373648980) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 8781587002582412951560) (lf 61029808136231) (lf 61029808136231)) (node (lf 1080947482513244184) (lf 909828291610361904) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 10268844169) (lf 1116998269764829248) (lf 10268844169) (lf 10268844169)) (node (lf 12416508041) (lf 1026919677798301748) (lf 12416508041) (lf 12416508041)) (node (lf 14564335813) (lf 1103475377126588436) (lf 14564335813) (lf 14564335813)) (node (lf 1153054011731837136) (lf 693635708891643924) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7674638256168252833928) (lf 8412417942723020161048) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 1035933474257109046) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 134701986414640) (lf 62127843418129) (lf 62127843418129)) (node (lf 3178761) (lf 7674611229068567592982) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 1116976278525394968) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 954868680159297600) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033282596890) (lf 675614717875765256) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227973) (lf 7453340377673756033056) (lf 3227973) (lf 3227973))) (node (node (lf 990879889489084556) (lf 9150611967044938924060) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 128649974775898) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621361844068098150) (lf 8781316788803793485836) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 954857688062918700) (lf 7453367415764194721854) (lf 954857688062918700) (lf 954857688062918700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106982964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 1035922479140749356) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 1117024657037197408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726117) (lf 828750301761896460) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293049477) (lf 1053958870097805396) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 918833286473154612) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 1103469879971020826) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040053) (lf 1071938082556903444) (lf 2040053) (lf 2040053))) (node (node (lf 29139004465171) (lf 810731501850624024) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 125351037190198) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 1103500669518282826) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 7305631313796454940698) (lf 3277077) (lf 3277077))) (node (node (lf 101715631349909) (lf 810733701276532764) (lf 101715631349909) (lf 101715631349909)) (node (lf 34088820293674) (lf 9150639008433912496192) (lf 34088820293674) (lf 34088820293674)) (node (lf 15772459235) (lf 909801896485879816) (lf 15772459235) (lf 15772459235)) (node (lf 3228009) (lf 909834881834975268) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630585349) (lf 6040240139) (lf 4630585349) (lf 4630585349)) (node (lf 6644097059) (lf 954857685043019820) (lf 6644097059) (lf 6644097059)) (node (lf 14295867589) (lf 1103473177297993736) (lf 14295867589) (lf 14295867589)) (node (lf 13503521126143666995246) (lf 7231916387398939181068) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 647199) (lf 136347495645195) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1080962874132348980) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 134701985955876) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153058410180837560) (lf 7969903248337021779988) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136283283) (lf 1116976278525100056) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 1117019159478976566) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 828739306377019400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293473) (lf 8781415875692177211418) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957989897477251082) (lf 7822257242551085383708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211743) (lf 9150611993433217990732) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099008066820260036) (lf 972878683709308936) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 864774700399067160) (lf 7453277332776530870314) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 581639) (lf 1116994970222804999) (lf 581639) (lf 581639)) (node (lf 10773348927598900822020) (lf 8855464070661142249516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1468229558850871302) (lf 1103478675124649996) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 62129856913457) (lf 7969930265536739541004) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436088337) (lf 1117019160485757030) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 9150666023434607001652) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1103490771766001706) (lf 5436465223) (lf 5436465223)) (node (lf 17249018049) (lf 747680004066017302) (lf 17249018049) (lf 17249018049))) (node (node (lf 7822230220957885309060) (lf 8855355973274968883224) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557064724) (lf 1035930175722487866) (lf 3557064724) (lf 3557064724)) (node (lf 16711885013) (lf 8781316786604770230280) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 101165807468576) (lf 3211569) (lf 3211569))) (node (node (lf 17594132365324) (lf 8855392004271011168284) (lf 17594132365324) (lf 17594132365324)) (node (lf 35738289045536) (lf 8486529211176512684116) (lf 35738289045536) (lf 35738289045536)) (node (lf 127008828350631) (lf 666609713080860684) (lf 127008828350631) (lf 127008828350631)) (node (lf 810733703893778460) (lf 7453376415266868084784) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 221195) (lf 112159246516300) (lf 221195) (lf 221195)) (node (lf 11812520072) (lf 1116991671687888948) (lf 11812520072) (lf 11812520072)) (node (lf 118761216065732) (lf 1103489670777962516) (lf 118761216065732) (lf 118761216065732)) (node (lf 1153054011731607728) (lf 828747003763834900) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5570207763) (lf 9150287705672744402968) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 954875276826345526) (lf 16040452263) (lf 16040452263)) (node (lf 12396716473473078771728) (lf 134703731900490) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3293449) (lf 7453277321781414592534) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 1080947480969609240) (lf 48930482233367) (lf 48930482233367)) (node (lf 531454995955236886) (lf 8634031095177303195712) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14832738461) (lf 6125012661583527231496) (lf 14832738461) (lf 14832738461)) (node (lf 3227975) (lf 7969903254934091546656) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 9150638988642703196188) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1053967664244621402) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 6272568601973985820684) (lf 61030076604459) (lf 61030076604459)) (node (lf 94564442800139) (lf 909831585313407038) (lf 94564442800139) (lf 94564442800139))))) (node (node (node (node (lf 1597573) (lf 1053941275965161483) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 837764094731173932) (lf 106113677861009) (lf 106113677861009)) (node (lf 55531042086981) (lf 8855491123045232099428) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177933) (lf 909804095509135372) (lf 16175177933) (lf 16175177933))) (node (node (lf 774704907479523460) (lf 1080980466318344203) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816082649251) (lf 9150503893848021368884) (lf 102816082649251) (lf 102816082649251)) (node (lf 128656552321218) (lf 134700912115744) (lf 128656552321218) (lf 128656552321218)) (node (lf 8121147495) (lf 7674611227969055965204) (lf 8121147495) (lf 8121147495))) (node (node (lf 46730922074117) (lf 8633886957998994522136) (lf 46730922074117) (lf 46730922074117)) (node (lf 11879686289) (lf 136347495645238) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 1103512764549021776) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277079) (lf 1071941381091786778) (lf 3277079) (lf 3277079))) (node (node (lf 119309428072601) (lf 8855247889082935050268) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276699) (lf 8412670172889455689804) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (node (lf 3211631) (lf 111057654333476) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2483200005) (lf 125351036895243) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 8634031084182186917932) (lf 12013887651) (lf 12013887651)) (node (lf 14295801989) (lf 1103489669972656136) (lf 14295801989) (lf 14295801989)) (node (lf 13503516619794991923246) (lf 792710507210866700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 128649974775819) (lf 1433745) (lf 1433745)) (node (lf 26391299260428) (lf 1053941275965521972) (lf 26391299260428) (lf 26391299260428)) (node (lf 114912724033677) (lf 134703730999332) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007277) (lf 6125012669280108625942) (lf 2007277) (lf 2007277))) (node (node (lf 99516071190661) (lf 8486340027006813945880) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405331) (lf 8412580091001303466042) (lf 3691405331) (lf 3691405331)) (node (lf 14564253847) (lf 8781280757807751200776) (lf 14564253847) (lf 14564253847)) (node (lf 3162407) (lf 7969786158045244817434) (lf 3162407) (lf 3162407))) (node (node (lf 102265051635858) (lf 8412580074508629049372) (lf 102265051635858) (lf 102265051635858)) (node (lf 11732417495893935505438) (lf 9150666036628746534988) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 134156258156740) (lf 7969876220142187741192) (lf 134156258156740) (lf 134156258156740)) (node (lf 83568923705355) (lf 101166479114282) (lf 83568923705355) (lf 83568923705355)))) (node (node (node (lf 1630343) (lf 954868679756480523) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 9150638997438796218412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1892551) (lf 1103496267310956556) (lf 1892551) (lf 1892551)) (node (lf 62129789796400) (lf 6272568606372032331796) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879456909) (lf 1117021358502264843) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1035930175722176566) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 134701583761450) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 82470351699990) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 8412670144302153367576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134152566751380) (lf 8855464078357723643962) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711884953) (lf 6124994647185017716744) (lf 16711884953) (lf 16711884953)) (node (lf 3326257) (lf 7453250305681208459296) (lf 3326257) (lf 3326257))) (node (node (lf 86322065875085) (lf 1116978477548650524) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 8634112170965712289876) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008761233574) (lf 828743704692031500) (lf 127008761233574) (lf 127008761233574)) (node (lf 1116978477548142599) (lf 8781560002974881234992) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 42334217707533) (lf 1117004865827602439) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 8633913994989921583156) (lf 1400875) (lf 1400875)) (node (lf 118761216065672) (lf 1103500665894404116) (lf 118761216065672) (lf 118761216065672)) (node (lf 974899) (lf 7674539170375017906196) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 774702704831594520) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446959) (lf 1035940071326974006) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579089) (lf 134706147819630) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 8781442895090918227990) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 8855464059666025971736) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184565) (lf 1026926274868363328) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510280736) (lf 7453178234893030866952) (lf 6510280736) (lf 6510280736)) (node (lf 3162443) (lf 909818389160312868) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 810742496966901804) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1117019159478976602) (lf 5570617411) (lf 5570617411)) (node (lf 58830449360938) (lf 7674521151578461880332) (lf 58830449360938) (lf 58830449360938)) (node (lf 1116987274648551468) (lf 972888577166475338) (lf 1116987274648551468) (lf 1116987274648551468)))))))
set_option maxRecDepth 524288 in
private def p41716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa422551c980ba05aa8e3c45f0a8d45b626b916ca22f445c14951c58cb613da8e1c5670d0d47062d68c1aa37f015412e470b8e1602ea8a8c05522a146f607680c2a37708b412d51b9862e030a8dbc319018546d607280c28e2f1e8c38b51b38cb213d28d8c369215146be03c9106a35b1dcc37751ab838e08828d4c0e10149469e070809ea1bb437405d51a585b642a28d1c0ed23411e063d68780a3430b9c061519f80a202ec38287ab0dde019c00290aca33b0c9c061519b81d2088a8ccc04b0141465e07687328e1302ec38287090f561ea4377877700ca001c228519581761c1438487ab0f521bbc3bb919508a11cce02e82e9018501ae0358733042d46460fe8077232146560038066a3270da485d519181f20da4883518f852600440d9518d89fa030a8c5c031011146261b58686a30f1734343518580ce460e886874ea303034426d90f0a1d3135402890e888a70144229517f81761c143d5878509e945f617982ac8e1f1c3c05d517b8e9e1ea438e9174a2f301448b4517782e201928bac05102ea05828b9c407094145c61d78212a2df44343c350f180a243c28b6c6e908ad0db6158830886cb0db41b28686a2d71c1405d516981761c143d586ef00cd42b6856825c8e8f1d1c3c9872102cd459e0289165a2be01aa8adc05122b542fe85f874ea2c744343ac516180a201948afc6ef0f561c640b0515d80a201aa8adc03500c545660ba80cf05aa42ea8abc051006e0192873c3d1061942ee02890e70f261d1c12d8011000a42ea873c0510dee1c8487350dda1ba097a8aac45f0bbd454e0e382148ecf1e8c3b3515181f207ec03c839306d206cc8a190df0e51431e00b80bb218e1b7a8a7c7930ea51dbe3d4876ea29b03f488e477d8ed21df2383c7070175452e1c990c9817643240d9502f817613dc8178704a2931ccc109514780a2031c0428065228b443437f514381f2057a5d9cbf509162eca146c079051945063d187508e071e2c3b48702a27f021489ec7530f261c0289dc23905de0ab289cc8f3123e2aa408e899c91e723cc08d812113a923ce4b1812511e544de28391358a9e1492899d0df0e9d1c3638680baa2630cdc1a950458e964114184512f866e0e6a896c23321fb43f4854512b81fe0712894c5e70d55449e06e909ea24b1c4c3d686f0a2470cdc1cc51218a0e1a1a88fc0db0dd9447602d816aa23706741ee80e30441446614791178176431c3a651158f561d2a889c17500c544461e7830ca21f1ea43a147338e6644363d486f2a2070154881510780a6441a885c33706a144260758228a20f02ec38486e38dc61c740b351058e9a438418551038066018a880c7ad0df9428e851830aa1ff01e402a823321d643f6147874121f71eb43a650dda1ba1d0a87cc05521d543de0fa81cb0176021c38287ab0df543d602580a2a1b3032c15b830a8ddb011404f46e98efa02ec376870e8dbb1cfc3a386dd0dd21bbc3bd90d8a1e71c2405d50f181761c1438486dd0dc61bbc3bb90d9a1b2019a877c7a90eed43b63a387930ef543ae119825ca1d30ff422c50e780c6000c0af50e5810a0c24871c6fd21c31eb43ab50dba1b602ea86fc7a90e3943763d48708a1b71c2c820815e8ebb1ba43ae50d9800e114a84fc1e5213d435e3d58718a187014c86150d580a600d406781752143018c05d90a10ddd434e3d1872aa1a3411c18450b7a16e1cfa867c1fb02bd43363d5873ea1971eb439347738f561dca864c727218f1eb438350c58e5e0852861c0f9218302ec38490bf8dc61c740b050bd81fa05aa38fc71f0f461d1285dc15f00c642e638c90b78f561bba85ac73121671eb438950b18dd21d1a857c5890bf142b63a380bb0dd21c32855c2f1055142a6119825aa14f04140e250a58612428e05d875521431eac382509f8092027a84ec6d10c8e1b3284dc69b086e15cc2975099847608f434a506b8aee41aa84bc21f06520fca84ac2090afd424e04984d2a12306bc0e8508f8a02030a846c2fb07a5422e34b86d50d614226283856aa10f083c1ea50858d36144c2ac8575027a14c2841c1590345420610583d4a0ff01cc23f46b58dae1a5c1c386b4a0fb13fc33a507b821a042c34a507981d60fca83bc6970d6141d61d383a9068e0a9a839d06f0d2941c61f8831b865e0c6c061506f804e00a42d3506d84820bcc153506b843a024c0f750698d124092833c2f105490836183820d07b1419617782a6a0c7141c28790618846417e00b876b0f561b6a2dbc6990b6e1b0c297505d8d9e1aca82dc2f1054d41661e383a6a0af15142a0810ea0ab103424c5053881a1282828c69d06f60d6a827c185209b03f40a6504ba0962ee65dc85e50bd62eea5dccbbf0bce2ee2825cbb7176a17a45d950498616411e39f90458f561d523b0c7ab0ec1410e36986c4a0831e8c38f503f86820d6a81ec0e30316088281dc66f0cf240e617680c28d6f1b5c35b503781c6062c1115035817a089a819c6970d6940c60748330a05f1eac3c2502d8d3a16fa815c407096a1262814c6a1204f154435650258aee1b12811c48b0ad11806300902185e60aa280fc2390549407624585fca037122c2b750198bb2402280bc10d0381405635086aca027145428b802ca0231ab433f8350a01f158c490500d8606198a805c33b075e0e5a804c23905de09a2803c3030571) (ReplayFast.packedGroup 6 0x11d423884c31f9214c47e180a30b5a148430d862517b1429602a8309214a1d643d486e10e761d0c00b825504ba113c2d68fc508ce3f0a8c7c0550e9e473c3a6476585ae01e41198765231e46ec7078f1905664796147874d0f5a1d5c8d551bb84660b5c8dd8e431ed2032c15981cb23c947ae1598e42a3d303c407e873123cf479c0e581c91bcd479e70d81cd1d1146ee119913f03220b5c03c839305261d343d687570e9e1ea439d91ab1c36032c8f281cd2376011c74451e580f20e4c14987530f261c043988003010946ae16b91aaa377071c70d81cd1d1203f40a6834d1eb200ec129518fa37608cc03c82d71e3a0ac48c7828ea37708cc03c82d707260a4c8dd873101e203d48f1805b1d52061c0b551e380b606440b551bb81b608cc0e386ed055e463a8d8cf6903923aa28d5c0d507a20c228c7c74d0f5a1d5c3a787a90e86015416b825d231e036406a8f7523233de423585cb1ee5463e16b830906160f447bc91778b96196c7b9846b1ee94596147874d0ea61eb43c987570e020c2404283cf235544fe15982b11c3d1d9602d818b02d603c411982d7206e071c3988764a1c33c747a882b10b9643fa3b2c2d71e3a3d4415890ff0b9615147a5473180f207f41c9876503650f0616b8fa31e4a07f41c983c11eba0f4406a839305ae4382393c0790e6a1cc43d187ad0ea21c9c8c750e180f23dfc11782b1208a0a4a7f8d0e10e990f0602d818b02d603c41e046e3a27e0a421e0d03700f21b8a1b6c3c106da3ea47e98fc11fe23d127d6cfad1fed43f61588f949fe301dc3a3c2d50e8e3e547fb80d905623fcc87f846b1f5b172c7f8474784660b547ca8ff7056243fc2e5828f1fe21d3423587ad1fe61d5c32d830a86db0db479d8fa51f6e3bdc03b81fd072603e402a82e104660da48f3436d85ae0db47d6874705ae01e411990fd1d8a37f41c982930e9e1d343d487ad0e761d0c3ab82b3019608cc02a8edd007643ac18582550bca3c4287ec369046601e402a82d722ca383c15990fca2cb0da4119807900aa0b5c1c991e29f5b0b5c7d18f251dc6389403c81fd072603e406582b305221d343a987ad0f261d5c39681b3038e072c0e68f5d1d32038c0ca8309079e088238ecfaf08d63eb21b6c2d70e3a0db43a3cf311dda07f41b480f900aa1d1c02a91bb1f050db616b836d1d8a0da4119807900aa42a43a187a90e9e450e14782b11e390db6119807900aa0b5c1c982930e9e1d343a987a90f5a1e4c3a187570e5a0db406c91b10466015416b8f0d1e2211ac12e912d8b963c2a1b6c39303fa015416b90a906d244b47688edd07a20db2896d19101b61bb40229113814242fe31382c88eef07f402a836922851c767d18f251dc6014c38e80af01b23ebc85f874f0f521ddc238846b1f563eb41fb8450a17f0e4c896472b80a642fa38ecee301f207f47d1839300f20b5c38e816d0e561b8e0e386e28e57036c16b86ed23ba0abc3a687ad0eae0c241e783d1044a3d7238ecee301f2014c0fe8fa307260b5c85f91dc8dc706cc39587a30ea245da1e0c6e307823ea47e98f451f8236e4782871d02da05d40b88f6f1d5a427e06e91128e3b03e40fd823300ee0b5402a917b1d5a1c748b28f6e8e3b037484f82af0e39478607c81fb0dde1c663d5871922e945ee07c81fb22bf034402a915f220545960ba80d100aa4592889c1e504451c7685f828e87831b8c1e08fa51f46367c7928ee300f20e4c0fe80f9222606cc38e8f5d22f644b616b91dc8e3b071c02882d701ba47743a787a90e3a44b40b051dd80f245de149822f1efd444e0688051072601e416b87290e561ea43d186f30ea20a4c1488005055e45dc8898f5ca2ef014489391771d3144b60b6822287831b8c17083c123b20da47628ef71ad23bb403b81fd072608cc149874f0e9a1d4c3d487ad0f261bcc3b1872d225a3b441dfc3d1077d44b606881fd01ba44b41e79191044205b40cb91031cc9464603b81c703ca06cc07a8e64a25b0b841df43c185c201541e08d7f1e763cc476280d100f208cc0ff9159215242ec78c874302e21ea473e874f224e0abc14743c185c2015403b91e503fa0b847db8eed1b4a45640688f5f217605b40b88e9d03ca0f0411246e3a3c21b8c8ec912d1f4a3e8c6cf8f251c4a0b5c03c839301a207f401882b305221d343a987ad0f261d8c3808085038e072c0e68f5d1d32065c8c883cf0449464616b83bea25b0da48ee8ec48dc7478489691e100ee07f48c88fa51f46367c7718e2505ae0e4c02880f905661b8c148519183fa01dc02a82e123223edc77b8393046603e48f3c2930dc71b8c3a7519185c2015403b919123cb0e4c11991e385261d3c3d487432151464617081fd1dda36948ac80d11ebe42ec0b681791f920f048c88228878303e4170805503fa0f3c1e051e19f523f4c7a28fc11b72392402a82d500ee08cc068803105664614147512d9e4a3cec7078f3100aa0b8403a82b322591d968a0829287830f043718764a32303ac7e3853b2322135c7e251dba3b61ca28efc61b059545068a0872aa3bb01dc02a82e106d23bdc6b48eed1bfa03441c982330062461414951db8f521bcc03351d99f4e0da478051d789f613228eac6fb23a71eac39250d1a1520a1c86851d180ea032c15b803b0109473e3d487ad0e761d0c3ab825504ba47362f2830aa397)) (q (ReplayFast.packedGroup 6 0x59e029816682c3014c0b0416380a6058a0b2c05302c9057e029815e892301ec248449580f61252043c075010d022e03a808a8f2713ac256429380f20a4a148c079052106e603b81b88d631a5c3584791831a4722370c7a90dc11e3e3d487968e771ea439d47158f521c523c6c7ab22d51b6e3d586da8eff1eac3ce47698f561dfa288c7690a211e2e3b487a68ee31da43cd476d8ed21e2a3b2c7690ee11d4e3c987a48e9b1e4c3cc473d8f261cf2375c7a30dd51d2e3d187908e6b1e8c39a46df8f5a1b7a3a3c7ad0ed91ce63d687388a231e3c28846eb8f1a144200bc6eb002d1b9e37380168dcb1b9400b46e18dc2005a36fc6df002d1b6e36d801680c7033c0288062877b0e4c0fe82dd07791cfe02a91a48e5b03e402990ce8e4b07d48c4471d8d2e417235bc6970d6d16e634c85b886bf1a741af471380ba4062134c05d04d114c634d85308b7f1a642df45bb8d3216ea2dec6990b7914de34d85368a671a6c299452f8d3614ba29ac69b0a690d7634e835c86c31a741b0435b8d3a0d6a359c6970d651c160c4914c8dfb1a7481f46f380ba4022371c1e5032a1d0a1b6c6571f6608de17c80c282d7016406182f91f66136426f871c81770db405d8fa91fa608dc7b78f451f8205ac6dc83bf1d5a45340c48fe28b93411414743bf81aa07d4119807705aa015407a817b039200cc88186ef0f561b6c392873f002e0efc8c4416b82d606447f1416ba29a016c0b581071f823f4c87e82d521fe415c7d643c18a121a1a11bc7631d5a3d1411b8db91fa603447e0823300ee0b5429e8ff502fe440c37787ab0e9643f414743bf836a43ac854858d0a1a0e5412ec6a30d0d08de03b8fc10e8e3f4a05dc36d00b60f043a680bb1e763e947db8e3900ee07f4170839304660a4c3a987930e5a1d947e782351ec64624751818902d508d602d818d02d502ee16b80bb046a3c947078f311e3201d4159823323c908d616b8077046a08dc6d28e2b1ebe034401883d1039647c2031d14900c508de16b805b04660efc8f4816a846b01dc16b8fa31b3e3d74712839301a2072c01882b30dc502ee85e8f311c563e8c6d287631d3a097411a8237228607347d18da501a201540fe8077006603d416b91030dde1bc437987ab0f5a1ea438287250e7e1bf43898759017606cc0da80870256141c8c2830d075e1a1c12f85c91f954616251865309ce3f1c1c8c0eb0a0509768a181cd01a201540fe8077006603d416b91030dde1eac36d87250e7e005c0d981b50a1a0e4412e50bd8ec60b5c03c90bd1cfa3c946bf8e0f006608cc06882b3230a0a3a85ec0790ec60b5c02d81fd072642f411982930e9e1ea48f9816b02da06348fb51f385ae01e41c9823305261d3c3d486f300aa03c439891db01a247fc6f3803100cd476e6a781cd1a7542f603c8e251d320acc07a81cd052245040d9476380b6061485e474d86da1d3479d8fa51f6e01dc0fe839305c208cc14987530f261cb47e787631ec64624751818923124534751518980ee03d40e481b28ec7016c0c6816b01e2476a3a6c3c106da1d347988fa31b4a07f43b18f5f07a2462474e914d03123ef2035c57b00d546ee2d1802ca31303440bd81c92292440a3b1c763031a3ef23b1cfa30ec61d0a8a1c17f0a7a3f223b1c05b02d603f474e81c701e214f47e4817f006603440fe807705ae440c37786f10f561eb436d87250e7e1c4c0d981b5025604a41c8850704ba08b4885425d80aa005c12d825d0b1a46223a6c3c106da46ec8fc91f3077e35fc78c91431cfa06247a143bf846601e416b81fd07264804149874d0f5a1d8c8fd8189077e3da28fdc39303fa0b5c8fd51f385ae367c7928f5d01a207f41c983d123e63a640c48fa6a3f3016c8fc91fd1afe3c648a190bd1cf9450e068823300f20b5c0bd91030dde1eac3a59142a3fb016c90090bd23f9480616b807904660e4c149874f0f521bcc02a80f50e6207246c580d123ff00cc03351fd85ae01e4119839305261d343d6876303fa47ee1df8e88a3f30b5c02d8d9f1e4a3d7406881fd07260f448f990bd1d3147ce0bd81c90e4e084a8ddc07905ae0f041b691bb046647cc0b6818d030a47dc3d4874f05260e4c7a151f78de636d475491f581a2440a8f9c23305ae016c0b580f101fa476c73e8d7f00660344119807905ae450c8c2c0552309476e06e8731038e088a8ddc3c106da367c79291bb031a3e9a8ddc05b02d603f474c803301e20e4c0fe80d100a201e43a181c723b606ca3a1c0dd04450f061b683c11e761d0c7d250a580b6062c0b5476580ee03c407e81b3039a3a8a3a1cfb705c201dc119839305261d3c3d4874300aa43ac7ee85cb0a8a3f5a1e0c36d05ae0f043b28f3123763d7c1e890a51f7a064402d90bd1c563a7401c8f5f1e62072c06a807723e343948f7c2b71f0542967af83d11e6207f416b8fbd00b6064485e80451f0608b47e580db1ebe035479880771d3a03d401f90a523db0abc376c6ed239f028c2bb81ec8d63156c35851bb83fa01dc16b805b031605ac07880fd237638ac74e80390196038c7c18fcb045a0adc85283cf045146ee81b81e7237608b47c151bb80b6062c0b5801b01fa042407882d71f7a3a740718cd91f063f2c01f8229079e0fa436291bb1f8e036432d90a5055e028c30c84c70c3e188c7e185ad183d46ee74e80e319b2) (q (ReplayFast.packedGroup 6 0xf341e78ca90e1a1d7490b830c8c6743ec65487068b931d0c05d816b07c6484c7bb8e890e0a3b4406891f9038e17241588f588b9303e40fd823300aa0b4c03c8797051e1724902875121f60f3c8698707036618cc1c780c1079947e602480d104660b4c04f82af1eb20a3c01a91f89eef05c40bf8ed10a7a3dda90cc0d122cd45060d991410525485e32d8f78a4271d0c1f191f11eb132a626c86cb1ef51d0e1f1816b01761d0c654806104f547ce0198066a2ef00d4033509f855e46223a1d09f0e85434606890d0a1bb42c437b915ca13f47c47c891f1032e063474a917b1db91d0e86e91f104660b4c84f87431d52071c8bb51f181a20b4c1589174a3d71a7434b838ca32303448ae4e4b84660b4c72582b11d2a45de07a91f500661bbc378911521660a4c7f6d10b0251392e068823305a645d41478e950e9e44348fa440b9d6a3e6c07a91f087c705ac119807901760eb41f18e4b1c360acc065840a9c973fb406c80cb1a76393c2388e4b04660b4c89f8e1f051e010c3a7873b04aa16b47294fed846601e41d68fed241634ea7f6d1771fda3fac23591eb1fd21e5a7f6d1eb0466481432d8feca2ef446c0e39202a25b393c89e8f9a87c705ac16983e31b1644b405780d91eea11c42358f711ef23dcc1fb85cb208a43e2896c2331eb23de4158879722ee48127ffc46b1fd13fe67ff85cb1ff13fa67f685cb1fd13ff68968f109ff73fec2e382371ff90f8e1f180bb04ea32a606e816d24210f8e05d8ca901960f8c70d8d3b0196390c06291f287c732a406c816b07c6362c7ba8f59056246443cb43e387c609da7cbc63b1b910f8e06283e303ca065411143e3808a036406280bb24260abc1588301060a028c157911f03ce3a5465f8f9b08ea130c25f8f9d0d8a3e5c29b83e30a422de45bb86670c1d484e05d921302d5485626180a2a42708cc169828f0e9e437c0559213031606747548f0101ea0582909c0c504ea48461ee8228a3c3186c1644ca982d602ec65491e0a41f386c905c2b3081548260fd80f902c1480e119913f240a0b4c1478797078244f4729918f0cb6010c72784711c9547861d6823307aa01e47d885c90566387a654c16b0176478402492031952362c06d92092416447c05181e91eb2483615889070c321b14363860ea41708cc1578797240a0b2430d862512fa17947bc511381b60124889520983323da2901c23300f2037489381e5055e17241e78221032a065c6da51e182d647849018d8aa40f13ec33c520585a644141475203a4063a22319c63301860be47bd520381ea480c88f81c723e23d62901c04501b63d6416491f10c4e071c05051f184660b4c158879723e20a3a8fcd18f1ef147860b580bb23c236d46a791f90562365a900c4d923ff1b2c6e451fda08205828fdc6190d8947e61ee80f504660b4c147874f21be43540c68d6923ef07ec0b051f184660b4c3a7873b0e2a453c02a8079007e463c8f851e1a3c202ec15891f71f2141a621c862320d216f2396c73f0e3e1cb28fbc0dd23e70f740ce8228a3c302ec8f0816aa3e300fc37382550256163420e85ae87833e7c32d85cb1f3611ac7cc434f84660b4c3a7910f04b61a8c39d8715229e015403c803f0dce094c095858d069e0f028f2ceb90cb6172c75a846b1d65478611980790b920eb41ea5159871e0db61e783cc82d70db47ae816b1b3e45647d351c9a21a01928d9c1f5039200cc0315159a2b23a643828ee302ea469606a918ba3c245728c4c28f230b1d3c886915ca3031bbc86b879ca2eb08bc01a916b851e460c032515981aa07d40e4817b01ea00cc03286ef0de2474c85981b5229304ac8a3c5070ad105ae1b68f5d01aa0b4c05d816b1c4a0acc0e58f7f227b00ec1179103810a43fe89e828e82d705ac7ae50e78e560a3a7d5d0df02c105ae06a81f51f563a640b58fa69f6301e4158822f0b9105ae06d82d300f21c147bf8ee3056208bc029828f21f605ac3834fab81aa0b4c7bf8fb1056208bc01f828f0e9e43ec39d875704aa0c2c2d68faa86db02ec1b68e25075a439c7bf50fd81d6088a7d5c65b1f5543de8c18066a1d7443403350e781960acc1008079045e102e1ea85c88813102c204869486db0db47d350d18cb2136427a436d86da367c06880bb21a23a64872c197213d434686e818d21a23b8a86ec3dd21ab037411450d1806603d40fd817122c11b8e37790d702c10db605d86e306da3a627d7c73b0e9d0db602c80dd05a63dfc7d882b1045e00fc1b6828f0e9e43ec39d875704aa0c2c2d680d91f573eac2388faea19f073482e50bd85aa4026065803b056e4022856c599005942a686f8166a0c71d148208166a0bb03d43985045a1da116281fc0f902cd406602a90d080d7014403545c985a61722804c07521c93fd602a90ac9fa7015486e4fcf819243da7d6c50d20c51eb606c91b28f5701ec8c046dd80ae1b723d4c1f721a91cc616e87308f4f0b5c87347a580ea451a3d1c05f23791e760fb91748f3707dc8ac445389ae114a3ccc07523151e5e16d90fe80cf0144033406980a201a2032c05100c906ce03b81b284b7015412d408980ea0222046c07501190a3e03c828e836b01dc0da41bb80ee06ea22ac05708a9021603a8084892701ec249445180ae114222cc05708b1115e02b8456836f01dc0db426180aa098212fc05504bd) (ReplayFast.packedGroup 6 0x1bb4382819b20920abc05184a301aa46947868f111e1e196c2bd915d22de13e2824c0d522c9400e07c879c8ddb0354100816d04661bb47ba5001877e3ad27fec16d1e960f8c7fe8d7e8e6f3f6c7a580bb075a3e6c39b8d7f1ff639f43828ec502ea3ff68f88f1c9ff708cc1698ff982f647d437790cd222a096c1498f9d86760e6239bcf9b1fb602ec1a787370036012488e8e4b02f605d47324f1385a60ac401a920a9c9747c472581c91d291cde39b87051e263c440ba91f11f3d3c4e38281f501aa08cc02a82d300f23e740ba8f0d0cb6481415780a3094645fc26b84d91e161d0c7894f9d8e0a03548f8918b1db91cde39b8eb9877e3ae239bc1f501aa080411982d300f23e740bd818102ea3adc732805b0e6e14fc7fa85cb1d653e763768f769f3702ec1f192111e313d2e7ce8f4b1f4a3edc16d804501b611c42358fd51fba3e2c7eb85ad0086172c1fb879721f20abc3a080a30e8e128c2124f4b9f3a3d2c7d182d51f353f7e16a85c70cae41248df4f9b88e211ac7e18fcb1f063f1411685cb07ee46fc3a4877d08a93d2e7ce8fdb1f360b4c870846b1e953f6e0b58f249f3b036c02c80bb1f3a3e9479d8fb71fb2015416d80771f423f7c0b6819d033206847b18ea31fb607d406b8ffa9fbf016406d8fa11e7601dc7db82db04663f747ef8f6303ea035c7e48ff49fbf036c9084fa189b23e827e4c5c71f4308dc7ef4f9d81b6016405d8f9d1f463cc47e3805505aa01dc06c8ff91f4205b40ce819903423d7c74e8fc903ea3fee0e4857b0f1a43127d0c0d91e6201dc16a8055008a036c02c8fcb1f06196c7d082af0146128c9088f5f03ea45fc7fcc4d901860be47e64fa1845a0b5418587590e76443c8df85cb1f8a119c7e180430b5a09527cecf9b1e4a3d3411980d91ea23c7432d91f29f3701841a74f998a4204aa1a7c3e302d602ec1a780bf01b603846e180d503ea08cc02a82d300f24804386914f0eba0a4c1c783cd079e444418643c18d921b121a7c0bb02d60f8c1a783c104ed1d5626b84d91b8237243a1c05f046d0f06382804903ea066488981e90e860f0423584750eaa1e5c1588edd02ee3e723aacff902ee3ff21e0c0d50466015416980790eaa43e47cc870d0f1a453c3c2828f055e0ac40518f9b078247fa3aac0d505a61d043a490cd21f61db43aa828f055e0ac40518f9f1f36128c32d84f9041e0c327ccc05901aa0b4c87c8ffb09ae13647d08edd1f3205dc2368f9c9f4308cc15892051ff6196c36590028e87071c06a81f5046601541698079200211ac7d0870d1fea453c14782b10e853e861698233241a0a3c15782b1014632fc7cc84c309be1b143638fa0a41b0354169874f221e43e43a18233056248143298503013a130c483920d0d121842800c0d5243a07d411980552002483a90ec23305a6000c07c8edd1e220ac48c7828ea41f035416980790e1a1e348a7872f0f0a0a3c10982af05620c0c0518f9b23ff128c27a500180b208cc1699001051e0ac47cd84d9046e3e82800c05901aa07d411982d30e9e1d4486f910f0e6a43e410a900108da3fec26b84e91f3247ce1589204a227444c88f51e583ea1d3c87d90df0e0e1b2c6e484df02c237042a28d688ddb0abc376500181860be48f284d90af640028f2c1611e191cde75a84d9046e3aea1a7c1f504660b4c1a780db01c2353c6e181c901ea45041c791f3017e03540fa83cd079e084c39b91118cb247fa39bc0bf05a61cdc397840b8eba44448c4434f84660b4c1a7840b23ca353c8f9c16f02fa35a429e8dc4a3cb0eb48f28e9502de05f476e853d1f394796169874f221e43e4119825b0d461d4486980d5056248148f2816f0e4a0e561ca8374869f08cc169834f08170a3c158840aa39f04ac6e3c7170dc9102e157840b1b2d1bb68e7809e8817080402286ec869f0b4c3a7910f21f2102c1a786cb1b92171c6e3434f85a61d3c88790f908d60d3c3a1cf9f0b963e621a7c2d30e9e443c87c80d504660ac490291e5039203d41a7440b85a6015406a807903ea43ec383840b2402370a205c23305a61d3c88790f901aa102c90282b11f3e171c3658fa088170b4c3a7910f21f2015406a807903ea43ec38387510e6a47940e4821509d2102a319c1e50b93065c11043e382d608cc03c80bb075a0f8c06885c9241e17241f180d102d60b4c05d8633017e47cc0b6821f23121bbc03287430062065c72151f381a208cc16991f31c860acc018920ba1ee0a3a8f9d1f301a208cc1698079075a0f74382920b046637f40fd80f922d60a4c3a890d30366071c11251f384660b4c8f98e430566487488a828ea3e7034416983dd23121bbc90e91f31bcd487637780d1243700c4033521780ca00c47215213a31247e6377915ca31308cc88a829322d70e3c1e6474381a247d403280311bcd18ce2e483e301a205ac11982d3017618cc3a1816d032e390c654c2b3006245aa3a1c2330e8632a28bdc0f922cd45961198f7585a64622319c5c907c605ac7ba816d0c6605b40c68f770566379c8bd8dfc9eef08cc169828f0e9e44348c84f7582d608cc1f180bb0e861724654d2111c851d0e06882d300f20acc01891648c6708cc1698e431d520acc8fa9183051d17261f180d102d602ec3a192131eee3a247b485c9017e03847ba87051da207ec119805505a601e43198293071e)))) (q (q (ReplayFast.packedGroup 6 0x3e8c2708f631c4a3dfc7cd4e999e4a367c7d280c700623a6407a8f7f016a3e9c0324f7f9e4a3dfc6cf4fa98b0e16ca7d3c6ef0de2474c88081b3050202127bfcfa5018e0f8c7bf4fa5838e072c0e68f5d1d3203a41ef8221032e3e9a7cdc4e11b3e3d8c71280c71f463c947d48f9b1e4a3e8c2708d9f1ec638940638031011601940e58f5d01d2073474c81c71f521bbc3b08227077b0f3c1f283bd0ec647627c5c6d30d993d8e04580df09c2367c7928fa31ec63d740678f8b1f363ea41758fa5006a3dfa7d2c0cf00ca1bbc86b8fa120063b8a7d0c05b01853e7e2b986c49f373dd43778065000600143984f7587260b748e991151eea00441494f8b819e037c0e381c91d323dfc024809f055e45d416e82df1f521b2c7d94f778da21b127bac39303fa06ca7b1cfa71e4a3e8c2708f631f52367c7bf803509823b8c0fd80f91d6d3d8e6cf8f7f006a0b741c991dd1e971d3c886806889c313847d34f1385d646f277bc22f051e3ebc12a4797829e055c080835a8ddb1554289909a89cf0fdc22844e184e2022a0cdc0310396018a0b5c2d50b8e195c31c40bb8b2e1842045c2750176066c0458fa51f6e05ac71c8fa505b63cec7b181cb01923e2c1f1c2b5227905ae7db8e3907ba05ac6d680c700623f7416d80670dde43348c490f9018202fc7e443bf856a3fb20b5cfb705b638e488d8f8b038e0ad489e80cd1fb211ac7ee87970b963f5a045c19b017605ac1f1808b01aa3cc411982d51c1e0acc1478f1d0076463c7a8408b81160efc71584e102f605d474e87051dd9138601881cb03ea03541d6806300ca1bbc37891d32166138474e87051dda03e43cd900b0365138607a86ec877f0b5411983bf006213821dfc3bf1bce1c1406a8dfd02ea462a045c0d5011638ac0e584e700763e0a3aac4ab010d139e16a8fcb1f0608b415b80850dfe1c0439d910f0eba09548e691be811707d403b80d505aa01541198ef71eea139c0458f4a89cf3dd411981f500ee035410082d500aa05dc2738d3b1b8a0acc01e828f1b7643ec383846f01de1d546e144e7846607d403b80d505aa0154045cf130566072c01e828f21f61c1c06a82b304660b54147914f0e02022c90284e709593dd611982d509c234ec16a823309c23c4e70f80d51f62081c9014f0f817e0f3277bc0d504023c4c77b8f4b1e1e1c146fe81cb24053d2e69d8d6900721c146a74f138466035416a80551e963c4c89f920308d61e5c0e58e4d0b96394a787c2d523ce3c3c70f80391d293d2e07c807701aa34ec15991e5051d3c4e11980d505aa44fc9028f13039644f4896865b1f3d3c4e7278e1f0562481432d8e529e1f0ac489e803f1bcd3bde11980d505aa138470f823305aa0ac4147918f1ca5138606a81cb0566440a1f1c16b05aa066c05d83e31e62383c78c82330566032c147874f221a138490d8d7e89c3446c78e81c722790f8e0b582d500aa066c05d83e31c563d7c06584e11b4a3bdc7878eed0e0a450c74e4f0f82da0f7403b81fb221238ac0188fc722d213643658fcc9def13846d280310196019437891011dee3bb43828e9d039a47bc0424ef780623ace03286ef21ae4822270c0cb05aa446c7c181c7045a0adc01d80850dfe1c0439d910f0eba09548df830b0bca3f2a0b5cf2502d63e8a0cdc0bb1e96066c7d28f3b1f6e36b47598f631dee13847ec8ef7019e07d416d8233075a3c3c03286ef219a445439f90f905260cec351837501f24582787c0e105b608cc01780371faa12fc84f80a29def05ec0ba8ea30e0a3bda270c0cf03ea45ec77b87051d4600cc06781f500ee0b6c8d98065079e1bbc27080bf23113ace7db84c121ca3bdc751817100663aca785c1611d7341043724eb387ba3acc7ee4eb78dc601a2759c0dd05b601a437790cd231243e40608fc889c3034c16d805500ca1bbc8c4878d01823e820cdcf4b0176066c7d18f311b4a138474e87051dda07ec07c90e51ebe05d438292191dd9392e371915a89c33cc41d680f5006613847af81c902f647d437786f123a642cc376c725025213e619b839689c33cc407a84c11dda07ec0b8915e89830f7406e840b831a08a21a7c0e103d21304050419b833603847ed823305a63d2c05d83ad081603541a78d7f1ff639f402487051d8a05d43cd836720920abc05184bf1e8e00dc03286ef222a0e64149434f8336038420580d51fb60d3c27c870509c205d478887050dda0ac476e46ed84660b4c14787970e9e172c8868f0b00ce118c01b8f0689c31c1402481f501aa0384271805505a601e47bb82af014612fc8d28f071e22455c37790cd0f1a43e42e585c709c113e6725817b030205d475b853d1cc9102e7fe8f9a8337066c06e8fdb1e9602ec27c86ed1afe3d347598e7d0e0a3b140ba840b1ea13ace11982d3075a3fe2376c19b01ba13e47ed80bb0dda0d3a39bd1890ddd1bb606282330dda1c1439b81751e263b7239bc6ed0e0a1cdc20591a51e211cde38280c523163c32376c1f5018a0154169807920021bb40bd818102ea3adc732853f1d66135c8ca46ed9d72102e06280bf05a6196c8ae86ef08161bda27cc3e31e31066e39b816d1fb608cc7a580bb075a3ff406a84f91afe3d347fd8e7d00921c140cd8ec51e9e07dc2bd8f7522ba0abc37a809f0e6a454a27cc7371ffa05b47ed834f09f2012472544f982da) (q (ReplayFast.packedGroup 6 0x36d20c2c4e1011603ec06280ad030a3e942708233011603ec06280ad030a09c46dc905d1a9d0e56227827106db08cc6dc8d6907261ddc8998292830b0e548d883951b6a071c0c2836d207a3d746cf8e4886db08cc1b68e43223e0abc147874f1fc63dfc7804395872a09c46a781c91b150e560e3844f04e20db66dc8d6904af0da439640fb811603ec12b836d1f7a3cc41ca8e9d0e0a3bb407c81fb1c963e0a1cacf310066019437791d3077a0e5477643bd87b63ebc1c787251ebe03a420543958066019437790d701ea47da1b6c0fb1f7a03ec270825701163cc47e0836d1c5600c403286f1216644040fe805500ee0b84377878d219a464c7768f83045a46fc1de87051d390db67e08f3101be0b840fe91931dda016c7c18fcb045a456c37790cd237e171c81c8fcc84af03ec0458da5033709c47de40fb89c2022c07d825703363d0c1ed8f1d05d60b6c39b915a8337066c0fa82db06da0e5474c8e1b0062019437790cd21f21b2c7bd85cf0a8a3dca1cacf4706db066c17582db072a037c1758fa11d31066e1b68f5108520eb417d8e431ed20f4c0cd4f5186da3d1e21482eb05b60f7c8c486ef242d10a617583db05b61cdc8ad80650062387a1ddc2eb07990db61dd82db22ba1bbc1199115051e0abc149838f0dea1cd42148f6906da3e9c754436d85d6037c024809f038e0db41094429a2ba1bbc16d8233222a0a4c1c78fae87770bac16d839587be484a12bc0fb072a022c27082571c1e0b6c1199185051e0ad478e42579e8a095c1dd86ef08510eee16d8233219a445439f83bb0525095e7a28fdd1e320b6c119825708521bbc37a90cd222a1cd439f9171052510a68ad8f1c84af037c16d8233038e3c748ba915b055e1bc4052809f0e721d1c2518049009639f47a38f51006a16b412b812508513f767a183e501be3d1416d919308163b127edc065228a021a7ecc189029913962728e429faf37f48678e64889f0f9420dc18d04410ef68e9841a872b138407d83bd089e05641ca8f949fab1864308439585b608cc8ad86ef219a445439f90f905261a8c1ca4fa7846601e402a80f50066072403286ef23a61b6c0da850d0ad1113e16d823307264614149441b81ea073436d81b5010e04ac2c6844f0a1a106c2014d9f8466390c3b184e5a19e3aa21dec2db04660ef4782839305261d3c886915b1db90ef616d8d9f21760da407c8e4b1f2903ee270808b01f606dc16d8233077a039406f80e91a76362c0e581f509ca35a46da87051f5e353c1c780f5228113960fa82eb05b608cc07c9141071e13927b1c2eb09cb3e9c6da43bd85b608cc1de84e51b2f35a46da875187b61c147d78d4f071e0a4c3a890d30e4a102c6c544e59b6a0b6c2728d3b0b92362c0e583e31b2d17261ed8727038e17248ed44e587b603e40fd82eb05b608cc27283db1faa03e40fd82db04663d8c15790e69fab1c9c7e4c1c7044d3ede2cb85bc9f67071c0e68221032a3aa27d7c2eb1f4f0f6c1e64fa38c2a190c3074f9b85d6030a7bac46b1fd53a660fa81fb1da125061e690a5020e0eaa393c3df05d60b6c11981fb01f213968b59140877b0bac72640fb89c20b6c119807900aa022c07d80e501be03a40768d7f1b72362c69d8f9b1b860e4c0e5872722820a4c7ba8215000643ec37d870709ca021a07dc08b01f606de6bf82711e8503ee27082db0466022c4a083bd1f363a647d18db907261cc414980fb0ea2434c2b481b69f470b6c1f182711f213a6603e82db0466071c0e591e71b163dbc023839305261d3c86f873b0eee3b448f48187029a3d641a6803b056a094a1dec233030a0ef46dc90cf22a2353c3b18d68877b0b6c1f18f9505b608cc1c98731052603c43a7910f214a37020c2c07d05b608cc0e381cd1b9236e48ed839305261d3c3a890df0ece1ddc1de8d69030a08826e4cfa305b608cc1c982930e9e1d4488787671b8240f41f283bd1d51370613891d90e7d250627082db046601e402a808b12823a647cd8fa71b720e4c8a882931ad243ec02d87070a8a030c6e082ed09be37227d3c4e101163e8c16d823307264544149874f221e3e9c13890f90a8a3fa27d3c2711e013a664a084e105b608cc0458e991b7234ec1c9873122a20a4c07a8d690ea2353c0c2876703ca0ef41104e99928213841198e991c921cc48a880f1214a37f274cce4d011609c44a084e11d3207947d2cfe304661cc407a8ea89f4709c47f14f5d863a447a4a0c94109c20b6c1198e4d1b720e4c149874f21be1ddc7d08d689c9b01640614d9f83fa07ec7824941838e138416d823301160bb474c8d9f1b7234ec6c583931ec6072414982c51a9e1d3c1d4860f21be25043bb8d69031236d26cfcf9b05da0b6c119807900aa367c7ae8e491caa0e4c14990fb0e0e137c2358e4c9b3f0bb416d823300aa3d746cf8e4e9ebb071c7ae4f9b83fa07d47b74f7fa1be1dda7b1c1c7223e027c6c580490392353a74cc08b1d32089a7aec311223d3a6618983e51c86447c6da4d9f80f2392472a839303fa136488b44e181163c947d184e11b3e3d8c7128f9b1f4a3a647ae8f7f03ea031c01880650dde1bc48e99101010a0a040d981b701f615a274cc08b1e4a3e8c2708d9f1ec638947cd8fa5018e00c407483df1d323dfc05a80650dde1bc48e99101010a0a040d980f91dc606141144f7f8116) (ReplayFast.packedGroup 6 0x389e01980650dde474c8938e271e5a3ba40e680f503f606ca896c0f3039a3eae0fd8fab0e5206ca893d115224e3bfc16f8df922363b6a893c77f21ae44540798161016a02dc0fd8f41224e0a4c31f82330b8209a479051278be617dc8298f3aa23708bc15a828ca22f35247308ea51bba3a9c74d8e7500a201d401884d905be07ec8504ff185a60c247f8828ca2270b4c11782b1051d444626f85c508b1440e32c830ca1cf0e84872c2f1079943861d09066a19f020c25942c5858a037c05150c58aee02740f950bb894a15f285bc2010afd42b62c385b0a14b0c741f9509f82760d7282ec38106b941260a1837d06b9055e07f81be82a3055c00d8150a07b10e42de50038a5e1a3c2de50018c2a1b127ffc0e10a053ff636a86c49ff701d403c8ff9849a0af27fbc61d0cf13fce07080a29fdf0cd41a84fed8d2216f27f4c07500f23c427f1c4430a693f7636c832b0ce13f5e21e8fcd8a2614ca7e2c54b0d593f0603981a89f7b144c2984fb3888616f27d7c29d07553e9e2f586aa9f4b165c3054fa18b3216f27cbc4190a5d3e562a885828b6f10f42db4f918b3600b27bfc07309013dee03b807b1b693dd636c832b07e53dce36c86c49ee314947b7c67d0d593d8e10785829ebb19ec2d74f598b3642b2457cead115d3d4618a919c9e9719240614f478a921ab27a1c14906bd3c4618182ba83ab04940ea4f05870a0fca780c29d0c193b462cb85b89d6f0a741d24ead80ee01ec2b64ea98ac2422a74cc07b00ea38ea744c07b00f23702725c31d07d938ee27584ae9b93082c0e94dc18b1217fa6dcc1490a6136d6283856e9b3f01543bd90ef216243cc00691be9b2f01ec26e878c9b1703740614cd987260f0a654c0eb044d326e06980c701a238ea4a0c3fd0f4311643bbd1ad00cd1d4607580c28e6f073c0424731806e1cb606880668e5716743054727806e1164319d1ad00c9172670d84ab1ee1139602280a089c3189c268444f83fe0da40af436785b608cc8fa86ef219a445439f829306ce0da41cc441181a20b6c1198ca88177185c05d440b856208bc90243eb87be08a21f0c5a523750ef687c86a306e90e562e9869486db15d4362425785d60cc20cac411081e1a520c4c07905ba452a0c2c07905ba0e4c88b40fb8e7a1b9a045c08b09c203ec06280ad030a33640c48da5019e034c0638f5f1f8e38ac12b8f311f063a74019822d032a0bac3d18fc51f9606de2e58069033742dc8df4195845a3f040cd8eed032a3ef20cdc3690eee1c7c12d41898116066c0c2c0fb015602b406284e10116061406780d3018e062464d8f191e9a383c0db8e7d04af01240f28395069e095c11341b7806606dc17583df06d906de7a2818b1d8a3d0c0cac3e50815062e1b480f30e7e1c7c0af418981f6061406380cf015a0314270808b0312386c0c581951c92390c1ef8705032e37f411081c70e4d0656119839305261d3c86f87770ec637f20c5cde701ea062c72483df05d600cc1b6418b84660e4c3988293038e1d3c86f87771fae113c272418981f6061406780ad018a1384045818b031206547b48f59006a0ef20cac2eb07be18cc8c48f910dde06520c4c18b01f6061406784e1046602b4062808b036e3dbc1c982930e9e443486f873b0eee3b4407e8f6903120f840e38731000601a21f0c049013e05347ac82af069a00d412941b78466449c0f282af051e1d3c887873f0ec606dc8ec8fe2836f0f940cb8224831703ec0c284e10116062c06780ad036e3a247b48033077b0bac1ed836d8e6e01a20dbc0ad07be0bac8c486ef036e00cc03441b79d2a065601a8068831703ec0c280cf09c208cc056818b1ede3a241c980330329062e07d8185015a1384045818b1d5200cc0db8fe284af0fac362418b818a0f9420580ad031603d401981b71e0a02ac75b41b784660e4c0cacf4b0525062e75682571cc9061604581b701f60314270808b030a062c1b681951a7603246c58db50e0a17246b4419584e20ef413882eb018a0f7c0ca8221038e1c9c4a083e08983144c29743e1815a390c7c88f11019a00ec15a8feb1dee11c42d68f0686db062c1b68db5018a0f6c3828d690c66362c06b8dc301f20bac1ed8233015613021b6c36d01fa061c88e436d818a02b41b6827101563da406b8feb04e201241a7839507c20bac1198f0101f23eac3a7828f055e0cc4368872a87c30f84395ccf70d890e56162921486db07941b6418b846602b406283950316476c69d80c91b161c9c6cb418b84e2062c1dece4301923da20c5c271018a0f7c1de818b04510ef61ef80c51c863ecc3938f00872b0e546a78db5018a02b405583bd1b16035c6e180f504660bac1ed87511ad213067d580af015a03143a787a1051e0abc19886530cd63e5a1decdb501ea13046b482331ec60e3c3958292872b03141ca8271015a03147b480d71fd6011411983bd0e9e47b414743bda21e3ffc87c439586da071c39383df05d609c44a08f0086db0f7c1134185872a061427080fb015a022c1de8db50e0a0db2214c18922390ef61388fe3046602b41c982930e9e443c05690f91ed2035c7ba8fe8872b061404584e101f602b40628395077a36d405684291c923e547fb80cd00760ad477b8ff30b5a11c47f7442984660e4c149874f221e1d8c6e043bd815a09c43b1836c872b04440f28dc9072a))) (q (ReplayFast.packedGroup 6 0x130e26e90c086df00bc3488693033e06342a383dd0d96017c1488c9b06ce1e7c0fd80f902da058438d90cb02d638dc0cb819d073e0c1470085311b160bac82086f521661a343648227038e1b146af836f006645221b7cea31d5e03448ab402f87ba1a4c0cf818d0d96151c02f829119361a441b3879f03f603e40b681610e36432c0b58e37032e06741cf83051c0214c43908753216643ec86f802f1a9e3714700868d0d92089c0e386c51abe130c6dd416b9f9206d2017c05f1b160bac17a82d101f207ec03b805319361b2c0ce83330ace00bc6ce8da31b660dbc2fb84dd230e18fa017c05f1b160bd41688c9b07ba1b2c0cb819f033a34fc87980d9005e36846d38dcf0bee05ac6e6402f80be362c1688e0119361b2c0b6868d19520f040e3804b07961b2401786c49a7f017c64d86cb09ba12346d591131b3500be05780d9005e36f46e58d51098701047cc402f9cba130c00e801b005e140c1a58653069a04a46a38d570bee18ea64dc2f101850c160b680f903f6058439087530e3643ec86f807700a61b2c11381c71f560e3c1e682d105ea0bac64d8daf1c5a34fc6988d33046638dc69d85f709ba0a3c31d830521e538de82990551c6718643064e2d81f207ec0b090410dea01dc06890c11c5a00dc0198def1bc613748158de69c5b03440324c9b82c21c6c8598ddd1c7a34d4019812b0a4238dc8b084631935381e37a80649b5f058482086f51b5e34fc69e80d91c5936be64d90c91c650d9e3cf83dd0d26067c0c682910a8e017c0cb819d06ce0bd4061436786ce0e741cf86cb00be05b47038f9b1b5d381e02f83cb1b150d9e029839f0d9611340b6868d079a0b4417a82eb05e21b2411381c7210a36bc70086c51abe0d9c72d815d1e5a3c8473a8f3f1e723cec03c823301e600cc7034e5b80a6350c6bf8d791b0635dc6be80f300f608cc0208e078a420fe48e74367897a41520aec0d100a60d9c73c8e811ce639f4738803707f201e411980650dde365c0ae86da86cf034407980331c0e47d437890b306ce3cbc09585211e690d9e06880f31c0e47d4377803300a601e411983670bea1b6c7a983f91e91381e0198f291e46148473680648beb01e401980f300a617d42fb8f251e9e47d411986ef0de21b6c859812b0a4214742014daf9c0a381c6e98d2b1c26380c78f8366873f042c1cf81c48f3f1a4c0cf818d0522151c02f81970f3e36bc72d8f9b1bf1396e1488693033e06342a3805f033a05b41ee8d8b05d6358c77d80331cb6034c77c8ca9038e076c76180f50782012c77a852100d239b6892812a8783380434683c11cbb130c05186210a05396e0c6819d0d26067c2a3805f1b160bac6b180330d963bfc1788ee905ea3b84168816d1be938060f382269beb019437790cd21f2171c77e4daf9cc237441758d8a8f3f1a4c0cf818d0522151c02f8197033a05b406182d105ea0bc43cf8e5d1cbe350406886cb1cda36bc01a8e5a9b5f019437790cd21f2171c735479f831a1a4c0cf854700be0a4406182f105ea0b441ee86cb033a05b41d68daf0d92089c842879f1a53042c0e2479f866634a4737879e9a5334a46fb83bd1be91e7e0e386930a8e1a340f386c50f3e3bc46b08ec10066432407a86f1216604ac2908eeb1abf101402584c701461894225479f8d26151c199879f077a3b9c86486f11abe17cc2fb90531dc5357e87d91131dad0ef68fa86ef219a0ef23cfc6930a8e1a446b68d711abe38046b5865909b21e7c2f985f720a635a23cfc63b0f3e43ec8898d5c9c0338046b84e6f8d26151c348868d01b203446b68d711ad635846948d5f03ce1b14700c4c320aa184c6b4845f08c617dc6b78d670b8e14845ef4daf8d26067c0c685471aeb017c1e580c28e031b7c37842918d26067c0c68547032e06740b683dd017e031407580dd01d20f34365838f073a0e7c1a38daf1aea0a446e88df71a5237fc70082d32192196426c86ef0efe18ec2f985f720a637f2148ce6f00720a447778d6b1d8e0acc0e687a4852300e41488d611d8207343d282b71db10a4601c82d305663a7c148874f229e44343808065010a07346ac4e9f856617cc8298e9f1ae217dc6b44e9f8072019437891010f32021425381cd1d8939be72f8d4105a600c403286ef222a446c72d4d759aea38cc03a8e6f1d3e39fc75e82d3056607ec07c816121821c6c26e90fb1e6e3ad2737c0751cde39cc75081fb01f20b647164e6f80ea0b4c1598ebb1a8600c403286ef222a446c7374ebb83f603e40b090c10e36136426a90fb1d763cde14885f320a538ce6ed8def1ba637a403c82d303f603e4716c4d9218135d60798d751e6e38cc7168e0505b2136403b81fb21813cde079807905a63cdc0fd81612182410437a90c91a7a136469f50c98066019279bc2d31a563844709803300ca196426c86ef0efe18ec78fc5f30bee414c7074d759e3e3cdc8968d791b0a0b4c1598659220a446c6ba50c180a6430279bc03901e6369c8648d809e3f3c7c79b50c9839a07ec15981b323aa021279bd12d1eaa3ccc79b82d9056608cc8fa918305193cde793845f04d13c7e01c80f300ca1bbc37b86f9222a435c3ae876d02c202d40fd8e271e3e446c79b4e278cb2434418584a3094e0acc82a8f309b5f445c7138d7b1a6a36bc6b18db31b4601dc0e680f503f6014c26c82df2191) (q (ReplayFast.packedGroup 6 0x15d4297449189aa129424884230edf1dbc3c14ec589763b0e20384989d8307ec81f4ebf8a32105434a4ebd85b60982295c04d089614ac23f46738ce61aec33b4ebb83fe059a759c4490b793a9675286949d4f08041ea4ea58c06105424d47d98fb23a94477812113a13a9608d812512bd1f6648d8999023a2a923d7c7af0f7604943d947d79d4a1f5c09087d89d4b047408d880e9d4306bc2b54e9f8106075a74bc69f0d513a062c485ae9cff19f42924e7d8bd639e62d88e778cf61aaa36bc3870dad39d636181ef03da01240514e738b2a16f2738c5870b5d39be1a2813706bd39b6316858b0bf13996313809d0595397e21784410059396e00d91ca9c6f012c053419b8336019a716c07304f938a6351858b0d0d389e1d6909c9c230eb43664e01856e38a26ffc1110a4937ee2c386869beb37d46ff84a51bf537d625384a91e11373e275857c8daf1b5c3594dcd883e16ba6e5c41f0a45133e2bb84ce9b8b0bec15d4db980e615746d9c45f08f936be7428e770396377a6d6c12106a536ae09283529b4f04446be4da18d421aaa6cec3351b37046c1a94d97866a0d4a6c2c6c3059536062428487218d35fe2c485b09afb152c7b84d7b891617e26bcc54d06e135de2c482871aeb122c2ff4d718a0e153409085249ad31b0c0f7455f8abe1b3c1c590329283136c4a04d678676350a6afc33b1abd358634e86c49abf06bc1cc4799806201948a287989abb0ebc1ea4d598a9640526abc1cf039238426a7c5eb0d5135362a583709a8f13ac0418e448d6f157c35b45678ace16143434d43850e0e5a11fc23f04821a5269fc69504820eaa3cfc07905a61c323c0c0ed0a051c6e02a822d0db51c5626e83fd0b9e116231fc5cf08ad17d609f8360837f0e840df44c381d2030a24ac69f0d5510462f585b4878317a435543bf8a2636e21dec5890b650e7e379827686f31a3c2ef43718a0e14921b7c4a7094a378a182c30307a50a463198450851f37ac0bc8dd082d7184c30c849882bb03ac06e8de8811b135c3bb845681170dc433f837881030ac4146407f8bb209a2004c00907ba08a405f83cd06820e34017c6cf0d6100263488693033a067c0cb818d0a8e017c14886cb073e326c0178e3702ba00246bf8d431af2361401c82df0bee01fc1b782f505d635dc6bd823301960acc87f808880ff129c2548d8108c635f2004c16d033a067c0cb818d0d26151c14883dd0d960e7c017869100be326c71b815d001207ec07c81610e3643ec865816b00fe001401c8d471aae353c16f85f7060a0204147407f83f603e40b0871b220201f402f8c9b07ba1b2c03f83bd1a9e36948ed912d011a0e3c14383cd05ea022a1dec1fb01f2058438d90b322020c1489681cd071e021c04683cd01960bac1df8da2860b07ec07c81610e361e0487d80751a8e355c16f85f709ba124c860801501960a4c6a4838f077501fe02f8c9b00fe353c25384a91aa2118c6a6407f81f207ec03a912d039a0e3c1e682d105ea0bac03f8da31b4a032c24290c080ff058438d910121f601d403f808521820acc2428dac80ff01fc0658dad1b3a122c119828e8013017c64d8d691ada35046b88d611ab200e407a81cd001235ac1de83c109520c121e0c08d056a35721dec6ff0e2a04ac290830588c6359a004c4dd0bee0b7c06684a7010e1bec88a87690926125400480151b2e06c4149415d8d221a4c0cf818d0a8e0f74365805f0522326c0cb802f1c6e05b401880c702ba0c141de8411078200c473281cd0f4a0ad476e4411818e00c472f8eed039a129c7ed43bd852200bc0ae8693033e06342a3805f077a030a1f1c50720450ef606380310d220f74365805f193638dc0c6819702da0ccc1d682d105ea0bac1de8eff1dc237d477443bd82da104465483e31cca3bb41de8ee28823399c77783bd1dc90f8e063803102da071c1f191c90dfd0f8e0638031010e021425482b31dd6118c77743058d221a4c0cf818d0a8e0f74365805f19360e7c71b816d1d8a3b2476085f71aea0f3417a82eb1d7e1044761415d805e031c0188693033e06342a3829107ba05b40ae83050783129c03286f122023f24043436f8d26067c0c6854706cf017c0614305860a031c018869107ba1b2c02f8c9b073e38dc7988f5305be019437786f70df244543ae876d06ce0f341c7836e86cf3cc416f80c705d6389c79d415d82da067c0cb8693031a151c148802f060a1a441ee86cb00be326c1cf8e37089a0d9c05a8227038e35d41e682f505d605741e08e7d1ea6022c2fa8f3a82bb1134796815d1e650f06063803107820f8c7408f411e560acc8fa914501090f8e06385f707c63c6c226815d88c605721e0cf551e4e3cf42fb841086df3cc488d8f1c86cf031c028807506ce0dbc37f86fb21be05840798e811ce639f416f8d9686df32a40e380c70062118c04380650dde435c0b080f31cf212a473e43679cfe3d347998f5501e60b7c26143058062031c759402f8d26067c0c6854700be0a4464d83dd073e1b2c0cb819d02da1a443cf836700ee07ec07c81610e361c8487d90cb0ea60c146c582d102d600bc1b78d3f0c7e0f0406890c109ba123475091131d2d0f0602f8d8b05d60b4464d86cb1d4e3a6c75284dd0bee32a41e080990c76194c281463f82da058482086f5006618fa69fc0d309aa430231fc16d00d1) (ReplayFast.packedGroup 6 0x146c34a51dd841615fa8edc0d922fd3ff634b8ffca3b3152c29451d586460b3a8e9c31d059d473680a89aca3972cc44f791c9824a365a8ddc1250a4946ce22385bca36327e40928be8a3570c948a851a58d0636aa8cec62b0ce146562c285fea31f04941ab51418d3e1ab2881c54b1a9d42b634085fea0db08244a5506388be178281fc1250a51407e10581d09ff701cc0d14fcf84162e627e5c3210cf13f0e18f82ce9f5714947d2c68506a53d7e2a5854d124539f610585829cbb1544357418983fa06220c2c1fd030901ae069806a9cab179c24a449187f21242729c0d922050236069808c99b30b7466c418b83fe062a3d6c4d90f593926074918e9c4b186c8a043eb81d20faa706c0f5207d369601d8fce91b30154831487d81c2397231fc4df0c7d1d5606687548e6f0bac26140f981f23eaa01cc0390e6d216e30f92068f4f03543d344d38aee134a425c5e5215901fe17b807e88530414214482186820e9235bc6171f490e261c486b6869f01241a7481b8c0a41b23f9c6cf0d991c26177901e858b0b1430a87f30c2e2334384861b0ffa093403a8079057a1ff23fdc85b1c191fae2e786dc8cef1a042b744c18aaa13022f8c07700f244ba162c7f30e1201d403c82c511b21fec30e8ff911910b1638487f3109621f440d807b00f201d471587eb094617c406f82c5003246da2f8c07900f63e0c03a8e2b0c3a1fac41084a30d7617c407086770c5617f22f8c07500f201ec71580771e6202a40078001014a028c87a81db03be01147e18f5f1d3a36940bd80650de21bdc7e587470e9a16b421385f1107e148480a481b90fa1c243f9884b1042419471280bf05520cb430e86bb00ee01ec03a8e491c1e387c1d0881b01c609da724c0db04ed389638487f31042419443e884b1cfa389417382a700464682712c07500f63894729827700b238e472a86730b8e22bc23585e09c730bcc061481b80f601d47248e391c360fc41e8881b0fd139f683287eb0946028c00e8045054e0b9c13b487d8e121fac251849c90f3162c2ff485b8b9e178c457484b8fd62084251862900f601d403c84b10bfe10642c285ba904318943108e8911991fee46c86210ff51fce3f987088fef093473e47f38fe61fac74c87f690370934434481989c612ba3fbc07500f222fc30d86170fee3fe445d47f38fd6206403d80791d1217fc34087f3204622b23f9c62520461fca40cc07b00f217f403d807500f20aec32c84ae8fd71aec03d807500f2206c30b86250c3a188c43d887d0fd617f42ff862b0d061b3415d83ad0606216c6a188189037206c35d807500f221e4313861f0c321fe446688c905760c0c434807700f601e42fe85ff0c561a0c366839b078e214a40dcffb1042186c313881a90431fac30c8e890ff5206e744887a90330f1c425480b8bd61aba384c8191036208474c880b0c461864384481f8aaa14ba40dc6150c3a1c2640f8e8910350a463848001001e0a428c7c3e5044d462e34885dea313165c30b85b882d705ac306518781a21b728c2c341074d460e1fb8454a3030ac48d5517b85e6181c32846dd8f421b7275ec2331d792d762f585e916b945d620f83bca2e3107c867495792fe255c20f8964a2df16542ed516b97c6107c5dd47a580621e928b4c10d0389059638f8164a2cb08b4170825a89cb036c27251618d2a10248afc5a10059454e2a586a8a2a31b6433a5065847241928a5c3a1214d4526082911ca28718642d184970c15450614e82c8a27f086c36983eea05f196c817513d80ee03e40fd90c6a2670cd434347c18f82152c01787d28f07173c3c1512d8aee07ca893c5730a6944960ed80a0a237152435751178e8246fa87fc1f721fd1e7e146914f0f3d441606080bd070a0cc2712c07500f638921bcc3790a8d43fe06a90c0a1f307dc868c0f302c1432618183d8a18705ec019806383ee018a831c07904661b7a81fc039039a04aa819c5cb05aa03546cf8459001e005476b4fe380be01742ef4fdb86d21e6a7e7c2b701110f9e1f386c49f930a1c8054f9b8f1a4304377800300c93e661198ff49eab09341ab4f5385b643e279bc05d1e6d1d5e39c87569e9f18843624dc380ba016477a421782ee07dc10b4d3d9b8612a469e4f4d8ae613027a4c67f06a53d062b985130a693cfe8c0915a9e7b16542dc4f398d1e151a79bc05904ed3cd634e90249e6701dc7e74f2f85c2464a796cd97108d3c9e2b98fbc9e2f02f47934e199e5a3c5c0e68e189e5b073c0e48e0c9e57144c2b98fe289a7189c04e84d29e5308b476b4f27833e08a26b9c1fb218534b628385229a5734ac69681cd1ae534ae0e781c91a5516d612685b48f43005400287a09e4b0cd47144f238c3a16f2790c4250e8e1bc277cc05b00b23be278fc62520851c9e1fb87269e37458c1854f098d9e41da77fc05f00b6144c2a34efb9b6e05dc6b24ef99df23bec6a5805b00b205bc6b24efb80b63be402c8d889df33be40ba817b1cc53be674281711d9d35ae83182609aa335ac0b78d509deb0bec13b4e6782ea05ec7334ef180be017432385e09ddf0f1c1f847d7891612ba3d7c7d70f5d3bb63dd888b041e2172775c6251dcf3fb41ad4ee580be0174771c5950bbd3b86228800700c93b7630386090bb53b5e16a8ff48dbb1b748df4ec98d1e1a4c1214ec7845a1e0e17191be89ab))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac416854b0a0e406c3569305261120ae20c85a9141a20ac416c1ab26a616ea415c82b105a152c6da83f9084a1dac36d8245202121de9b58507204621da9bbc45f0bb521de9b5850710ee2bec19a86a10d0e38a42c29373175d4dae2838b25066a1a8434383530b0a04442dd85b908821b0c9b291cf835615aa438c61d1e791fb69a181c726d621c43f693769b8f18ac36647ed89164dec2a891cf0fe21fb450783351fde0d4c01f90230d02143428785ff025608bc6e351cf8916473c19a8351215a10642dd935326fb06ac2b651cf89164dec41788332046154434086850bfe0d4c1a882850496473a9bdc6ad0cf64d5c2fc92658b2a117c9325377961e40542a8896326ee0f1c9b45377912e4ddc2cd85990b2a4cf4983844117ca4de630e85bea6ef225c2dd85b9088210bc30e933d17ca4ddc1329306a39f15b42b480f50a1a473a9bbcbe5260e4dd62ca915490e70e140d44871a6d64d0c0e38a2d10e221d457b83350d4240a41a9835104960914439850d0a1e473a439c87317461a1c714858517424dce2dd845f088210bc9b8c5df04ca4cf29b7c95126db083c1ec536ba68616a4446888914722f445ce848b16120cd41a8824b048a408c340850d0a1e17fc36d82b50ed6109c2585369870a44fa838c1dd20e142b624584b1056a42b42b4536797624d445f9901b18294d960f681f101ba028a9aec61d26b94d8e283901aa6c32e745e08bd1091619da9afc6ad0cfa148a9aed3530b714d6e24584ac9f43166c2cc933c853f188c21c8fa120d24d5414f85bd0d221b241d25359886616f29abc6a10d3e2c329aac5770c46007c04c8447265d4d4e348859b20b54d465f9850717a94d3e02e906525a34cdc1d2429fa5a2030414f933ca69b205c99e534b80fa12ca9a4d01514d54d1e2c5862d0bf54d1602c805f017a140c23d45578aae3c229a1c43d103d4d0699b83a6a67f144c34a533da66e00b499dc1bd20b54ce62458792a66f0d1c1a4802ca66b2bcc5788e6d15dd4cce0d590d583da43540f85331803a028a997c4a109a14cb636983c720ea0ea4995c2f30d994ca635d86cca16b0e9440d8694842b04ac85a8214a64f1a6430e8f76a64b101c24d53238d320d1c2cd8694903f144c2ba881ea64315d409e85630a6d4c7e10e83f0a63b152429b52bda57a0d4290dc62324354c6e31190248adf06ac2b753198d060d4298bc07d03e14c5697b8a4ea627020c8f953118c56197a987c30325294c362758083095d4c2e1818660a6131a7c3508b32a60f28fc5bb8ba317be0c0c27585e90cc54c162ca85baa60700b41a39160a60313ac73e52ff856e0d5a97ec5491e9110461268410a5f7110c97cc6230b794bde1268fef16494bd60888fbc9f67187c7d952f3a4e62cea978c24d07794bbe12692d6a5db2c7c9398a48a5d7168434a52e9841e15fa82dc3ab20b60e9a973c3a904fe17fa972c1111e914b8e34883a4a5af0d5496b85b2a5c304446cb4f499e921ab296fc69f1e8d4b762cd85b8a5b7046c0e852d988320ef296bc419022214d296ac55913014b4e6cb90150222152429852238c3a488a968d2c5054d4b3e58592b3141d46ae31091aaa4eb49d41e952cd85f64a1a849c57721254b2e6ac8a6ea593405453752c7883e34b2962c59b0b794b0e12692c19fde2c7a95fc24d20214af619983a49ee304847b852bb883e149a95cc027054d4ade2a58b20a56b0dc45fd52b3849a35fa958c6890bb54abe34885daa55b138c3158672946728cc93f8a0ca5571d343bd52a98d0a0d52953ce5514794a965898b0b1caa2c32951cd9716614a861968678a53f1ab480a929d8d3e29c294dc54b15793e462df85b9088e3e42846c3ad21194a6619583eca5231b64948529785f64a5610583d8a5272ca49398a52a5230cac42d528f865a030a946d01513254a2e126918ea51304947b8854b1b2e2c82943c20107b14a1680a8a70a5070eb41d251b7865a46da940c4fb0cdd49fe35191289f5309347d4527d8a3a0d4a93dcd97160949e66cb8aeca4ef18ac93ac2fb0ce549ce1268feea4e314841de526f883e370425882b522e907560d5808303a949b636a86b0a4d7152c934d01514cd499e2a5901513f51ace359826b0ce1499631585daa4c7206c2ef526182221414293525f8a0a149292ec0830961496e17d82c8a4b3365c5944e978bce3a5a92bc3210591495607080a0a4a70bec1eb5195a32a16f2928c3ad07a5493e0928d7ca49b1394167524b80fa0b3a924ce551599491e0928fa59f4a149a922c1251ee1490e206849aa48318ac85748b181360b2a44cc8b11b6a226291fd13106a60cd456e523d8416081c4b8506da0da26fa91dc029094148e6605901516413e5e2a48f96a46f04448985235a02a2ce2919c519005948c617d83d8a45f048489b522d82220d4a915c5eb1b41105620a84a0a45310642915227835e44ba912c125226119de33b85fea44710549095221848216e290fc51b0059487634f83c0a407480c4fb521b887239ca90cc1050381485e4f3854b242b40544d95203824a480a909c4070b79483e554854b241b4054539520b8a96202a903cf490d55480e6cb8b3aa4033afc25051ff8a0e46ea8fbc4390b7d47d609291f38416075a8f8c5870bca16ba8f7c5070a4d47b62c3825d866a09728f4c20b0b01479e016834923cb) (q (ReplayFast.packedGroup 6 0x10a69d88b7a86cb290c5bd8b1306822f9c2c486fd06be4ecc09d83ad12ce461410783650852077c0ec83d91be20adc765539f8da24e7a9d9c34127630d7c09d83d5275f083c4b353ad84fe18ac2fd53ab868241429d4d01514d94e9e29083568a131b4428492b30c3e40542f38aef274b191c9404509849a14248ba901515e14e8e19685010ce50fd62a583f50bd6454c95986a115e14e8660a8bf314a649bc5d8539f8c3e40929cec4eb1ec54e6e4b78a492702300a9ccc64906364e4e98f80c2a5ef4bdc55f4aafa7264e648ba926f049a2aba9ccca9724e62bea9c9d39315454cee013933aa72f15948455395813244b29c9ca39272349cc584538f849a212a9c6c1ab03d949be245926ea71714a49c4c11106bd4e1e2758582a70b1534963537d8a9a04847d5537387564dc613f9234a4d7120c18182bf00fa401c1de85f7083249ac985536f80fa3c429b3c4190b654d7691681ec9a7f34fc82d533d891a123c8635307828a167c99e526b89c6132a91ac5890bf5417e2bb918d20be030a89ac4372641417e04984ca9f43122c8574eed849a0d426d3d08512352f1e842891e978304846cb4ba387061c725cdc41f1d012dbe0f681ef110b01240a9440f8452038c884847a86ff188c81e429f8a961aba142c29f06fe1b4420786b10509103e1bf932706824d740f0835e86ff2f1c1a09051081e0dfc1a09343110a2f4458ad3710d422c92442c40f068236fc9a1888511162f045ce8bd31f42122c736835f179e04cc2dd8e5f11c309948aa4885881e0dfc44286fd07022c544b4854f20292216207837f0682141c44286fd06be0e04088913512a522161bf840f110a0d0437e835f0702044451688e1226e2402516d13712912386181905e910b0d041af8111027644dc4bb440f868241441bf83411b7e4d0c34c8885145a238451f889717462ddc7d084eb26164c1c31585dd0bb61a54132840e945b4d0c5f2854b246922161bf83411b7e4d0c9358a2d11c2221451b8b9b16de3e84275930b0c5618b45e285dd06be16ec13281331cbd28b6935837f2686369c7768a2d16d60c0c37e838126dd3bb61a08dbf2686122c37e838126ce3bb4507902911f94d9e5739029128d3bb69a183030f2610641ec85bb1dda3e82935c37f06824d0c6d3835f02762c44932d02912c9369e1bf88e18682369c1af437fa6862384932932d06fe06ac9b3526591c20d049a19265182e294c5c5830326e64d9a470c34120a223841a0934324d62eac5e58c03170613ac9be935312dd103e207933c91c30d04470905106824d0c9358c2b17ce2ef45cb84eb26fa4e0e9a98986a6fb15347b148e186824144470437f86fe1c72470c34126864df44709265148523869be834126862384935935312cd23869be88e106824d0c9328b7b27030c0c9b6537fa6a6242a9bed37d11c20d04935937f26a625629bfc48b068236fc3c98419268a3e842dd537d86824dee1af81111af123861a0934311c249945f448e186824d4c47050718a321a52470c3411b7e49ac47089891f4215348388d2ca6e706ac9289184a6e31ab42a7935312e94dae28c845b082d4d4e1c0909ea0bf0f4c1d6905f26c54c261be909ea4fb1534974526b868249961c1835aa0e310642dd505f835646126dfc14506bd360e9b28bed809607c25e3c02f05092836181865e916b11042dd46df85ce0e92285c6bb07e5142680a8ae487eb40545794285850a0fd455c8aaf26862a842a5934887eb4d0c14283f5155a141c56a829f20462a7a1fac29f050a4d0c284850b0dbe22d41e38a95101e4cb41fa8aab09d615f42a8936912291b7e554881d1536152c99683f51b9e2b4a285c5092686142c36f88b587c649aa453d01514e91b7e54a89fd150e122c36f8aab09d60c0c736866124ca2a9a3f6c59526ed1b7e245937d26b9142e9a1920e8a134d0c2848aa287eb0f1c36983f48a13141c55f9023152d0fd68389326850b4d0c14f83f5050a2f2c6008a4917e62eac284854d12de2c7c19a850b17fe49f4714450b8b2a117c2ed862b0c8e300c275866105f60c0c5c186d3078e086c1f84509a6860a145248c0117962c7c3f685052646142c2848b1f066a22d445b88b3038e0e3c7f7835304960914090851f0dca1b7c4b790d30de201cc2ae81b900d236fc6c181bd1cbd1fb619a85231c5210649828bfe8e2f117c23f4285850a141c38b902311022c1419a8e290fda2eec220842f0b2a117c9b8488384ca177a38bc50716760cd438b85bb0b72110436184190a0e149c0889365105706ac84447eda60a2eea38bc5850b2a1a1c3518c26850b4d0c2d48bd517ce228452188a5174e122c38b84ad095e00f43f686810a1a143c2ff8427050a417a3f6d02317cd1c5e27184eb17d21874368866f0c56191c2fc858b17c50fd614f87ed07e9127e11786e10e9e0a321fac8a707ea152c7b790150a461064356869f260a2c621fad343114e071c5cd8bc7110e220c51b8885160e0cd4350902906a60d444ad803f048a20ac039850501ee4c8c09587110e2e1b6c37a83f507f61224034849f267a11046dd482b910a2f1c714868710562f12453d34317822fbc4538b15066a1a8480a83530a3a38a4343882b17d921de2a78f70905716149b947ed853e20ac3f6482d8db61dac212482b90ee152c28390151a5a10642928119024e) (ReplayFast.packedGroup 6 0x473c8c240f9807a00bc07c82fda5262b0a07cc03d005e2f5401783c717161a741d68a5327420c149cf8c16807b00f407c82fd07ae152c93383f5101b152c8088d2d0b5a1aba1fad01514210f5e01e82fd0a9603e41eb880d07ea4afc2a5882f0a9634b420f8e97202a29cc9429269213a229c51f857e905f3a5c559909d10162ada406c3d7007a0bf407c932d1f1606ac406824d1fde42243698b1b106a4acc9cc85eb1639203699681ab211218ac3698813156a4e6455b85098bd61e7a1fac54b0a1249cc74b83f5213a2bba284c0f90a9629943508d4f114e427474b8a8c87af00f417e854b01f20eb41b28509257e152c74b8d2d083e40545398a67250a0f5c45386d10c3e4e921ebc303147e0f5a284c03d05fa152c1e3880d07ea49cc2848af0901b00f407c82fd0a960f1c1b2880d114e20bc9638a84905f0f1c53286a1100e152c30f86a90bce3b2c942480d94ca1a848814365a57e4d2217ec03d01f200bc1b2880d1412297c52485890a0e35c44858a1d22661a8c52e909d14c2157422f807308fa106474082fd267228d217ec7ff087610ac99b934f05fa0e92406c365005e00f407c880d254a4a3c6f8926f24d64a9c1269273077a1064417884720be187c27d86d1212640ea953cad7153e4e7c346882b074d49ae283926f254e0934417857724d54a9e9378303153e0f6451fc5770a0e080451f526ba4d615a2952c03d101a141c8e7932ca51f00bc07c8a93049a3fbc57a526380e611f2406c02f01f220321b2c02f007a03e41d683c706ca28ac5048a49143a0cd46b883d306a6242c17d811107aa482e100909f8aba01cc13b81a304b205640454365805e00f407c880d1be20eb41e383cb06ca417c2c4926f105e187c84f824d24e616cc4238419231a424c061509f8da22094947885aa0bf2b5c9398b3c9f5b1d440d44ecb8da2191c3388f130cdd20369768ab886cb0d944068df1a5e62b52406c507101a0c0c93783d7040220bc2bb8a3f947e2be62928111105607b251fc2010a0e15ec8448569261606ac2fb936f03dd20be54f927316092036549886f256635c493785e5129e2db45ca80730aba117c8c6847e86cb0c145c140f98682414407c920b0a960d0434e9015048e0d94210c507271214921b2cb1d273e2be2123c41f271503e601780f9230a091c0d5908914910bf62f28a5d08be498c2f0424781f2208413f9185035600bc12382fd246a18ac36686d12112300a123d1850356091c17ed0891801091e410906506824cec17e84210bca091a17ec653230a06ac1a0835f027642249cd4247972a091c22f926281f30d0434e802f01f2292417e8a61273e28d49c2937e85fb00bc07c834126fe03e40178a5f14920d943ff83cb06824e147408a3508320bf452e862d26e606ac6da848320bd0d962f28a5d05fb117c3ff83410d96176c1af85a1260d03e601783ad06821a7417e80f906ca3a0420f835f02760f54182820f147e20321b2c69d06ca1086210879f9afe197c158923488430d0499d862b0c5a091a17ecb9707aa083c9c140f9875a0d0434e858901f20d941e983d5105e0bec17e820f0bfe48d431584dd101a4e7c33984e3084216b415b835f096604ec4ac4421a2ea0ef415e879f10fe10847999088901b2624406909e947f4e7c4ac482f868209fc1d581ab0d3a0f4c158917521121e7a406c38113111e7e601939f17550d965c18b99273e49bc5b640f98bca03e2123c86f172a117c2ed85a10b3e36fc01640f9875a0c1434e834124020f2c99d8b8310de2e5422f80f903560e846da848b16da417c21d842b260600b43478265048503e61a0869d1a7e0eac34790650bbd00f6017828506ca00f407c932d0da60f1c0d586cd048e283c3f786a127323e9c5204247848e1b4c5348831161e4b3c9cc882e848f18ac9398aa1101a20443cf85eb155242bc7408d7f0916010c1238fad0ad51e7e369880f27322aaa07cc0f90f3e395451e909d148217ac35586a1141d1e7e3cf8a69161e4a94967909d105f17ac588479f8d4249fc93986ab154e17ac84e8aaa81f30eb41e580f9161e2ddc3cf8a3e81f3162407c89fd141e0cd435092a7202a1a1c2a4850506ea05648e340f981f21e7c53492a5049a421c80883bd1256152420c80731b651e7e93f830507a60bec939880f154e2aac323908f0ce503e6543927315cd00f61a0905106ca0d0407c882120ca1e7c410827f230a06ac34e8df115ce2c3c4178833160e37042458af70aee4e7c58885eb1e2249ac2b58e81007a091c7d64df18d4237c493f8bdf0d5642742f58be49be31a84410827f24fe1aac91a85eb0c561b34368906317c103e61a080f90f3f283c3509353204e23f2180c2d30f3d03e61d68341060203e480a855126a6258a180cae707aa083c9a9892a81f30d041d68df10d3a0e3c35090291d1203e428286850a1e3b2c69f837506e60f4c1ea81ab05aa43fc246856c81f316243508687067a3a2481481c71caa3b2c1e983d5060208142b5856901f2123476b808a9d974d4c4a34df1960e40542a8935312b50d960178a4306ca2ab4450c24d1fde2c4a1b2cbcb17ce0d9436983c70d9a2084214c62b26e10d9658983410d3a2f9c2c488a51142290c5bd83650a0a143c2868429075a0ed41db8821216a09fc36685ff0da212345f490072192093c1238211218d))) (q (ReplayFast.packedGroup 6 0x1f2c01e857506ca0ccc51f47cb86ca0d041de93a9005e0ef41b2834115861a4c01e857514a60ccc41a43bd86ca0d241a38693005e0ef401e857513fe1524298852f027a051c46e8551085a1f2c99b48dd91ba29124ffc365077a27fc527833306a209345184a4f93fe0ef40178a5f007a15d41b286930ea927fe1de8365068200bc9068ad4877b0d941a483470d221a3434983bd007a15d452789fe951b106425649ff8aea25a636983c70d8a1b3485b83f105da199432883291fc6030a1dec3bd06ca00f44b4857506661a4c4ff8549245a14c24ffc5750d261d5484289fe92d30d241a3869312d22a262ba8a4f8a923bfc298852f028e2916216802c92d342141a0901512d22992123c21b048d0ef652783bd007a0d941998693151200bc01e87ff0aea29141b24a898aea20d2527ca4f07792a1623085da949f0d941a0802f104a00f42ba8a458d1a0a1441cc6d3078e1b147c593990dda18a241ac58925dd0ef601e90850aea0d941998693005e0ef441c824d145620d448548398aea162496b43bd86ca00f484283410d1a00bc5048a9312462ae410783d5075a0f641818ad7273e1b4454f86cd091649021b2c03d077a0d942ba883914260cd451fc555245a3ef241cc03d0a2620e41de4a2d8d2a241e2cf915e9107187c21b91d6902f168444143bd920e15241de8365267600f434d8575077e205c2898fbd0a5e051c8b08e5515790efe2ba8549077d241e01e83bd06ca13cc9d44703886214d21dec365005e2b0c7a1803c86cb0ef43818a2d0aa20d9401e890724e6421449943bd8e0628b42a8854906ca4cec01e869b0aea0ef47de8513210a051c29787b122c215b672a8904877b15241268357077a04442b64907a10a241a518d015143128b601e857506ca1c0c97283f493ff405450592e911f523fe48f90851551143e8148a7286cb00f434d850f0e06142447f85510a9627fc1b28bc7007927fe4fe908511f10d962c4870311fe15442a483650a1200f42ba90850a2614bc3768419122642b42d948ff807a1c0c284908511fe40544b4d2e9121923fe842891120522992447c6d92531222e289875486cb1c0c01e8365210a222c508902911fd222e28988398aea1d521b2c03d0e06142484289ff122e15441b24703807a1c0c34d850f8a26143a3aac24d0ea91c0e01e8513210a15d434d802f0a121c0c2898755049a28ac50e890b066a20d6107835302223ef42a4857e8eab0d5c1a881110d064d9c29a470394122a4c491820f07aa0eb41ec90b506061b343688ad68adb106429b450f878e42d47c54509807a13ce0a484218aea0fd62aa8fbc87af167c22e85de85fb120c2b4424f85f20bd42f04247870a3dd207cc5190b3e1a52066cd79170500f6142803d01f22f34066932d035642245f540cd807a0a1407c80cd179a093c55d8b8517d62c841428c070a0e1a8480a9133066a48bc2a485850b1625c48118c05175a117c039824708fa177c1d6843b08564d3a127c341050a4d4c4b8854f049d03e6066803d050a03e499681ab05fa3f143509089162d0bf6142803d01f20f1c0668b0b20524da44af40f9819a0a1401e80f905fa152c80a8a6f162e1ab46968d710d3e10644978db916550bf62a58285049f40541a08421162d03e65b98bc301f22a945858bd91476224c44786a1066a3fbc814824b048a257c0398247075a0ed41db82fd0356093c1ec82fb06060ac45ed86770da2122c42d8b9e849f08442b5856d0a1e143412742fda0ea0ea4173906504ed091e1b983d304b23bd207cc341161640a49a9895e819b00f4017828517ba033499681ab21122fea066c285005e03345658c0b14b230845fd850701f22e4446988cf16620cd47f78e2906a6092c1228c1d0222046484e8c2306060c141ec83b5076e0804108824703564cf46da424f891a431a123c1ed20ea0ea435e932a81f32e4446883ad16620c1419a8c231c523074765861f20462eda066c285005e302c1a080cd261226049bd8bfa819b0a140178c0b17222fec1278341075a0f541079353130100f601e80f905fa033499683c71f1606ac9d5824721122912123d2f70c561b4c28483d72732205c9398838819b0bf407c803d019a091c5278a01148a16242838a130d4244ca123c03d019a0bf407c824725ee13cc5368e550d422af4355909d0bd62b02123c0cd007a4bdc01e80f905fa03341238aaf075a0c141eb861f09e639541fa44f3849a3d54938901087eb205c7658abc87af2c9c9398ac0848f2a249398aea819b00f40668a1301f200f40668a4506821a7417e922b14a24e7c51892c70a9e4d4c48040cd85fa03e401e8247230a06ac1fa80cd21122fba066c589104209fc0e385fb0c561b3436880cd17e2093e28383d6819b37042c485fb09ba17ac18190071e223a04331824f019a1d5420f870309e5091e1a083f5162a0eb41a0869d060a20d49cf82470a9e222a123c247202a2bea445c88b24de4d4c4a9488ba6a625a241acb270d421ab42a7935312ed0fd65be834106be044409d8a2c85fb03e401e888b05fa1b4c1e38f8b27320fd2417cda116110bf601e8a3905fa4e4455142fd807a28e407c869d05fa461441081ab04fe4d849cf83f5961248ac5e942fd96e22c241e583ad111649fc1828bcf17a6191c847927481f300f40178bf326a203e401782fd07af) (q (ReplayFast.packedGroup 6 0x4fc6026852ea7cf189479e5275853a0ea4781d275074938f62ce8e3c9c134f9c7818e08a7df188c2df53ed8aea14d29f5c6410e554fa61798750a7cf073c704425f85c2097a876d0ed23053c8616a8e878b964f2a1ebc81707ae00b23f5c4df0fd539ee01b83f909523c8464bc0c700cd31462b98536989f314464b81cf189d31460e681c918a1385e6f28e87039639ea704ce1703923822822c23309be4112781c1cd1e293bee77d818102ea3c0a9f2c02702994f8e19b8354a7c304040a653df847e0a929eec23f20cd458e8b183089fb303f47ec4e6187fa136c22c4d638106242a6a4ce611ac635229edc75d0f4d381603c80771c093fc611782b11fe14f666ee8dd71f62376a9ebc16f1bbd4f56169830c9383278c478820f13814136023904ca7a7011c0a953d181c608a29e7cc0517ae152c60e53cd8b8e3b1c3a487710bd94f2e6cf8459001e4f2600a8ff49fbb18747ee533d8c2e4cf288bc05300aa0dda46cc8d9222d4f1e35d82c8a78b18841644eb986ee4ea40298eb8a787437c86853c1870a223a9dfc14306c13c6e0688f1b00cd4ef62a49014a777030c280807108fd4ede32393a3276d4ee622f86470bb54ede22f85e104ce030a9dad05f005a04bc1ae53b380e64b229d8c1430ac614ca9d4c37306ee07fc0b04901a75224042a588fca757290c529854d12154ea62a8854f14714e96071807304454e862ce85dca737404c297539984fe13e29c8c4ff01854e2e28d8546a7131d441f853838bb211f29bfc32526f71b641f85373896e3ffa8c3c2d5230d4dc6150829500794d9e0f386c48dcb0fe402186e4a6c3135c2734e4d81ce3932228c4db07fa11420dac0f503ea06d29a7c2a9054a0904305534d81c212dc0509349803e1262730c17b02ea398299ec5970c194cee3218670a65713ac2c053158c861832984c62120850ec61d883d2918b167478048c189be08b482248bd8be6194245cc43d1e4519b601788c50cda230445c921d117921962aa8efe8cdb017402c88650cda09da432c02f118a22e496f88bc8cdb0cac43282fb00be016423f866b0cda494436648b9805e231402f805b1fc63b9479c88b90a923bc440588c0a60f05c40b78d908e031c04033530386760ebc1b952ffa46a4bde13f82c8a5e7188436c83250ce14bc605082cea5c73c0414e92e29e03186c7804e5385b2394a66cc1fd19b143e60b790f89c7b185471e43bf8da20efa5f7c09d17dd220e2b98882a5df189c8d952e58c4a16fa6d2c0cb1b4900e60648038a1b7189496e4d8180f6360280cc05321b5133614490188997133436184caa5af1ddc22850458b9e41143c152d58e8a1bd40328005237d4b3e97f83d8a593117c2ae847ea54f0c8c18980c2a54b0f1c1f8832326594a6632786cca527099c2ee528f9d964272942c6cd05e60d941d4927582160702938c507023a1492935c2ed098549a61e480c29d5715740d24db79d5636dc0b88f02a3ab02448ea5161a66e00b409681bd0a364582933c0db014549062cc84350b79358e0bd816f1ac548e630e84490b7d063e99b85752026063c016522f809a054a916c59b1c5d484e01681bd268145860b4810e9f7315445ce4fb5850e0ae27c6c51322c13e1615883d29f0310d428a85349c7b19043064e2f8c3a16e2700cfb51c023e02710ce211f7238f415a8f8c9c43388415882b71c5d388671082b31f093cce17382ed0c193a3617382a49cd30a1c8974d6d894e3cca6a9cd6d1d1a354c0ba8e68a3af0584005878ca2bf0c941674ed38a9624e26b6cd8f1ada05ec7694d8f82de05c46c75093a1262822209c4130931440e28d810e831f37c409a81bd021e07b40c790d4a16f00d404650ad85d21772849ca83050e2b52847c5b90d2216642cd835f20eb04cc016505f86860d14016503b85ee09a27bace6f06be0d0c0164e9782920d826f8c575202600b409a85309b4f07140f84d79813a133a6a7c13b06c10a4602b8290820304040818694843308640614bef8aee13825e3c5970c3616e25bec1070a8d06161198184959f2b3c58dc61b053a2c5604e82cc959f0a742cb861b0c22484c24c4aaf878a030a544c09106460b2a527c45b08fd291688e85469463179c2f58ace93ff09fc24185fe92d329741268ad08f3f0dec7ba450994c2093456b43bf8796192436643bd8bca18b43cf436587964cac1d242858aea14c201ec50906ca0a141de802f181600f41df8abb164223762ba88d18a264b4a284c365050a0ef40179238877b1424349803d0aea0ef42a48fbd0a5e3bfc0a3842d266d0ef6284803d0aea0ef4346869112d120e62c585fa8feb405458b47cb8aa2257a1dec509068200f41428365077a42141a4834706661a4c2ba87cb25a60d4c58b892f0222154486a86ad03561fd23e5ca89259114262848285007a1a6c2ba83bd06ca144c8428d3f03561f2c969892f0aa21ab43fac67d0ad51f2e58b902912d5142601e83bd06ca0a142848a6f202a15446d343bd850a0d94017803d0aea1a6c468883906ca00bc142850917222b2c01e85750a260ef429892e116610ef62a492e925a90d961de836506821f2c98a8abe8f970ef41b28349068e1a4c01e85750f961524298852f028e106446e92f10fea291246ec03d06ca1a4c2ba87cb0a9214c40a3852f077a0d041a3842d269920d62f58b268f97) (ReplayFast.packedGroup 6 0x5b40478545285a1484624803300d21bbc37b90d70eba3424649846321a2347468086cb0e6e349467783d51ca550b6a1680330d36117c0b6942d00d21bd43a5855326ae023c35550d183fe4342a16c073011e3122a0dc0e9059d3eb64f4812517a9062e04792a100e63eb40c585492889062e0b686b90d7e0c6433882f305ee0be466f8ccf04f634040c5818d19253eb60b6808f00e6312401980690dee1d742a492a10ca6044435c86bf034632bc02d80c3063233bc33887a705f23402047c5490d321a5c34e808f24de1f2c7d69439285a506aa1cc6990d2e1a6ca184fada87202fc2a494250d721afc7d654398a9249bc3e594390a924a84a22d42501851f2e34c94450f9551264bd94478bd225faa22c54f0a9650ec2f389708f971a6434d94430bce1f2c5e65443979e15444b0544182e60ddaa16d42d1596179456b543f924609344c0543d8d2e1a6c34e8aad12ce046c4ec543b8a96153c4b954398d321a5c34d94310d2e1a74a168f5f158550de4ec8121134150d62a5854f12ed50c65ee8be90bca2f8aa16c6990d2e506c09089890bca26029ddc8f713b215344f452c9a23a009c134526fa84a1a64344869b0d16117c2ed85df0a8e0bdc88e801b0052030c038847f08fa4634225408f8d12023c937845f04ce177a937c111011e02fc2a48073284a1ae434b86bf25924eeca16926f13ea21cc5ca94311f5a30a2a18c6970d1a1ae435f836516ca0ebc182940114b950b634c86970d3650b4a11854b279e17ac607542d80e61ae435f942ca7771a5c34d8b0d166e152c59152c9811e01cc35c86970d7e4eeca1885e5259250d4a168b3ca59301cc35c86bf285a4b22a1ac6a300e6023ca1885870d2e1a6c34e943513b250e44d0543580e6023c08894310bca152435c86970d7e1a74439943515ae0c6433882f727f550d6088854900e621cc351808f286217942c3943b286e30dc2e39435189550de0b6803300d21bd43a585530a3a50daa1dc6b90d2e1a6c35f82f705d219c45f494398a3a44ca439c21b10e550de19a86a300e6023c6fd9430a86b1a5c34e82ed27f550ce3248670a86304442a486990d1a1ae434b869b0d3a2f745658b31024a1a8c4f79431070a2e441b28b61075e50cc75381a2a8670ebc19a815906e950c634b869916621a3435c81a90402086c5c883651aba2d82a17c15903494eee2a48073284a179c2f4942f0a9602fc34c86b90d7e4eeaa17c6b90d7e508ca16c3190ce20bdc13b53bb98123eb618c8f4b0ce1023e088808f1f5a117c2a494250d32030c95094230a9650b460485e7277550b634c86970d3650ae2f485eb279d508e34c869b284650a62f485eb17ad508e34c869b28432f6c2f38be0a5431ae435f92a0a77701cc9dd52a18a024a829ddc45f284a1ae435f854503461d442618679181d3eb62a48073284a044434d868b0a8e11fc061942127761d4406d94230bd63eb4a13c9e70a96275aa11cc331f5b48646274c338d321a6c4e8854b13c1023e0398549284a044436086990d2e1a6c34e8c3317ba2b2c09289ef043207cca1080c308b60384049808f08961202619c0730a9250940888c331f5a509c22f81a30d2e030c10c93a32845509e2a485451f5b509408886890d2e50842ed93bb284530ce2a4942518663eb2a12c68b00b6017c2a34fad8a923eb403981110d721a5c35f854503461d4426182190cf2508e78292c98d2e1a6c34e926f0bca2fa40928ad6a4df1a5c34d869d17c604945684fad80e60444345854708fe05a4a1087510d2e030c9dd80db0382313c782c9f50bca27e2619c0730a92044434486970d3a3f8c22f92c909c650847828c33134247a45614f0582221a5c34e8f0524de04947d68a92a8430864a10526f938a3eb61c28fac9e0b1ae434b869b16f61d448de8f049867152422f807325921a242ef8fe302da044434b869b0ea206a4135942124de27642a981230e96030c37a80c517aa01941058c32a4df04442a486891fc6117c3a894210d2e1afc09280c3231a036c4e582cf13221a5c32589df24de27daa10c6c103e6036c061541fa4d619baa0ec5010cf1506e34b869d130a048456840db81c2036c23f54198b3a1832a0bc59d282b192c3065401875e402c1e9827f24b51f0e04882ce8b2316444b887c312ee00bca008978a82716248995411875e0f4aa07c2fb25fd0db634d836ca81b0404016540b878e0fb2708c62b1c2139e61268e78a80317aca0054098b3a117ca01540785320eaaa01c64b0bb5498602480a692eb093488547c38cda4eda2c8d21b0b2a19b49308591123216eca01835a8b2316540178979125a501c4ae859112ea192c30b85db20aa1caa2c8c3350d421f0c2c852618b2a00bc4bc87c3125a1a84930837b12320cd4a03895d231225d42c8d01506a6049c28e81190d0e117c2c885930bbe096475c5407887a16ea930c38d0d3219b42dd8419088210bc21e905f12ba1a54930835ea80b10642595403888210bc82f54019b4224b29ffc6250b714ff62b984430a5d4fee13a827700e60e329fcc64b0bb94fde06882d3045e00d415883090eae094a9eac0d10cb64f529cdc3d105ae4022011c02b004600749685163a2c6456a10ac5eb13d503ce07981f70429499e2ba939a8edf0fe4249876f084901160229266a7eb144c7de852f009a3f629f9c54b1a59)))) (q (q (ReplayFast.packedGroup 6 0x42c4a3c547b9bba09c46ef51c581b24712a3cc0c305a20bcc17b8ddb1bb208cc2e591bea8ef0fac6f652ab85620c2a908c4df08ad467e95585ec9f3301e47cc51938a7a37423c1c459002a1e0a8a5cde3216f12d49924e4d89ae39346f4478b8b8e3d4c3a4878b1fea17cc2fb90531bcd3fd632b85c705aa18da31cc6570b8e0b547fa807900ee00346ed8dd31fbe46fc1d082f1055e1d24154878b0be618e27fac2d500aa3fd438690a3045608cc3a982af1bb618e487090670be60e7482d419b8b8e066c8cf50459baa03bc0fc82371bc1066e000800d03353b862a28dd08f5b374414791928eeb06446ef463b87a237821f5c65905b2171426b84570ef61d4c31e41b99bda171485b8dd6832306446ea8235031a00a40788107020a0fac6e98ddd03fa378482b83dd2422379436580bf02ba37bc1e68659071e08940e390d50aee12646f384510eea1dec87790cb0ea61e1c0dc863b09161eb20c8c1f503f2374c6f0914902da06442a28d271bca18cc877910d1dc118ce8a58ddb22921d3c3198dd905ea09ac1c28dd71bba0f3411782b1071e0a32319c5452296376c6f291490322349c0b686330c7f1b2c6f74633a08a18fc003863287d745246e981f503fa37541f58de0a8eb1e0c6f254738b9e0fdc26f8458a8e302440f9546f865a19e4073827c91db23ac476854b11ed4eae2a785511799495e5a7854d16b53dae31092569db72e142a58b729b5f38246d74ecf8a8242626c4cf6b1b1205e47674e59803a09a26fcc17902fe060472c4df39be60ad41588df89be737cc1598eda831731cc0c58cfa9d632dec4e281251525240648093aa86df0dbc7584eb5a8de3ad42548de8a8df12ac2528de6a8db00ac11e8e2f089551ae661808f18d551a61fb9110a8cf45ac60e546589ae15ec27b47999a4a34442e78cce8e97031c3cc404b80961a6434d874aa8c701340aa474b880e1d2a8cfc2e3233d332e66585c70b96344a665ccd10b8a332aa30c4b724854e8632093a0a8bf104c24c944b0d2923c647889d30242266aa2ec0e704ed516e34a839d0c21191630a8f330c8a19c225cc4b91d8551662c58d7aa8af082c84854558aee07baa29c4e31fed51461d78d429ce710f473986c30981513e08d8f48a89b18948e952818da2187c9404e93850e48d270cc2b505663a4a70bc3210ce1365631390249a6b386470b4d339a6634be6ca8d2f056234d26cac2b3056a36526d1c26f0bbd364e6eb85ad1bc534ce6998d93056e368aa01c59d28053e463118f90a89700ac014834a9ffb18847fe543d8aea4c9aa16c29d1c4a509616680df01414e4e19c811706a549be2ae8fc0a2531a7c48e50d192f213ac4ac4c9999322ab285ec6b90d7e19e2859c5e71305394e5188ac50bd22b22401c69b0d3a20c43da81211005326620f8a9e91fb034c0688cea8fb31ccc2ee4405880a112a07ad2a72725023e3ec808f01ea148447e81211932152c729859112e5394e3ec808f01ea148447e81211932152c34c8e5512e1326634b85490d3226049378e711309313e06c830891fb152434c86970d3a23f4565926f1ce22b4247ec69d0a921a642a78e5312351f6607a86970d361a743ec891519ee2ab23ecc549284a023c47e87d921a205f464c47d981ea023c2a486970d361f6462789668fb31a5c859869b11fa023c0be817f0aa22fa46778cfd0d2e1a6434d8bdd21661f640e380f5011e32bc624826f27a2333c66283cf049a42f49d58c63013a4cac5d348fda16603d404785490d321a5c34d82fb11fa43440be855117ba2fa49378be3271e4eac18e83d916f5434607a85490d321a5c34d895f12ce49bc72a896091fb1a6434b869b064243444af89671cf223f2868c3210d321a5c34d855117ba4eac1268cc4a167152434d80f50d2e2f549378bcf0d3239545e64c998d721afc65786710cf219243a84c4fa4de12544b045118a22005a3ecc0f50d3a1a6c34c87d90a921a5c6278c992166049447b88e70d4249bc89488f0a167326434d869d0d321f642a48e538d3a1a5c491926f1c1b395448e4c998d2e1a742a78121023a2682627c0f50d361a74a1e8c99189e245467bc55115453266a1e869b11d615444e74c4f81ea50f434d808f023636844954c3384b209da07ac0f5070a062a3d2c22d05aa46fa0c5c08f19f904a604a82ce81eb062c09480f48e9712ec22545b588fa11fc06d8553897e4662094c16d011e01cc624803300d21bbc3b985490222068c2a28d1108fa11fc22884bf1d86346207ac073011e31240c581110d8207cc0398549034648640c58c4f02da00cc03486f12166023c0888c9d01ea04a436081f30aa614843a58c630b6a1e923a5c6990d2e30cc4f74553806601a437a874b011e1a6c2a98da11351062e039818b02da1524088868b284a394c2a38169031a434467a8c3b006601a437786f10ee642cc2288cf7285a31647068c9928964862a16c0dd26e650b423c50d180e6023c8688033189143462a4868b1ca6151c0c6807321a230eaa25c2190d821a3435c83651b4d43462a4808f031601cc729852102da01a4377877321a1511634c86970d3a2b2c09289eea85b1bbc3b984510222089c061942d1d8633daa16c6c10d1a1ae4a1684bb03e20d94853542d8ee6114467b50d19a1211fc68880eb0a06114425a8d189ca71524a12820100e6) (q (ReplayFast.packedGroup 6 0x37ac8ae856703020f3c1108dd488370dac6ec83951a4e01440828dd302120bd46f082ef1bb652640fe80bf00ee02d407884df0e1a06243ae81c70ace0f3c1e88dd50836377a2b3d49925ae37b21cac1051ba604241b58dd905ea37841778ddb072637841f58dd507a252647f88dd68337066c6f6436ba92a52640fe8055020a374c03b80b5295507f608480bf020a374c05a8021015607d40fe8dd51bc208dc1f582f51bde349c6ec85450fd63792084d48b021237bc01080c3018a17546ec81051ba601dc05a85cf09be0dac6ea81f51b3e4f221b5c0c506c70fac3f58d2683770414083905682130424a534185a1de1142084d4af296a04146e983ad0baa37640848107004e31340c285c1072a3794a5d81fd016a00a411983931f323d4c26d87411bce43ec25085f30525061601080c3295e52d40828dd30baa3764084810700523a940c28de7297212820c2d4af296a04146e981fd0baa376408381090042030c752875b0ece434c1d680f1004e31340c287751bb60e4c66c869503760dac1b18566830b015462685f30d2a18140c254bb9bb641143ba54b980aa17cc3038185830a376a752cc4d0a8a379426b8de91d4a136c6f34ea5a97213fc752475ba96a04146e981fd0baa376402a8077016a1c2c3ad84d7291715146f2475b820e0424a5786f5020a374c0fe8077016a17546ec8055296a1c2c01080c30eb61d141d68027189a37a40ae91bd1baa37741e8830d0ca6522c6f284db1bce52e42e08f531bb6181c3ba54b98ca2180e3018694a96b0084a5a54af804252bca5ac0c5018552be6f781051ba607f42ea8dd900aa01dc05a9495295743cc87785451bca173c9e4d3c908b15256083810509be415c6f24775874e0ab22eac109020e009c62682690baa37942ebc5d70d2917566268109020e009c13485d51bde008406187751a4e09b40738de88eeb008406180c50212041c0138269020a374c05a8c4d0baa37bc26f85c100ee1dd487840b5804e313416894ab295e37bc13480b51ba2041c08485d4816b0b440108027295609a406185c1296a379405c80b501e252540388d2702c205d422b8dd50efa1be4a41d4831bad52561688027295609a42e094b51bca02e4a4a54b79bd205740738dd51a4e05d48ae54b5a95652cca578deea967009c03f54afa95e52aaa58c02101ce030aa57c2d9291d52b613485d58baa1a52a55cdd929530b8c1708def294f1b2c6f050458c0a1a5239ac4d909be37a43d18de48c7717042ec84531bc90b9626c82e521e5085e3be8de300d64d846f2406b8af637b48e284d91bde0804271805f05f6085c822806a842f37b402f82171bc201c411b42178cb615ec06b83d10f4e1d6c39a82171dc101ae10084e305f6349c0778181046e18ec03554a585da46d2a51c0cf03020192a50c4d903ee014c06b857b0caa1e1427b416586d2059412f549fa1623af2a4ec46d1bd5525e0bb8dea81af034c06b949683370b8c0cd549b847e0ab2a4cc0d501a2525e6ea83eb1a4d4b5e16c92d6a92b1c8c3be8456a927137ca48c53b1bc9523ea328ddca2c7349c6f083d105ae033c6eb803522c60abc1588ddb04721c4c37982a71bca170430389411bcd51961358ddea5af195c186478b80be030c64d82f505d6376c6ec878b1bb943b605c80ad07fa375c01a92d69b2700d46eb4d6b85ee1942136c26d28ee37721f5c3eb0eaf09bc6ef43eba8ca01643ab8de907d64fa46ed43eb9bb237b46b58de50b960fac6f190ed1ea535ae3ab846b1bd11d5e1f5946501c601646b58ddb018651946ec8ded05da377406c865b04660b6c6f18dd71b26010c15892ab0eae0952a32d46507d737b423884671bd20fac6f254659bda37646f794651bda195ca3d54659bae364c9e64d6b81c6016471c4261846e37ba008c1ff00a60da46b590f3220e443c00882609ad7002c0068d6aa08f196406c82d105ea0bc46ec8ddb1bae3d4c82392aaa3b701e41198ed69d830b4417482eb1bb23784119836904c21c7c76051938cb2476a3d4cdef09be117c6f2475f80f217646f280571bda031405f87a91a4e039c07191b51bd237546ee84d70cb60b4c15890a306161d7c3b6919328ca37aa3d4c22f0bb237946f685c1018a00d403389410dde1bc437b8de7222a1ea439c875d1bba0b4c158911304aa0c2c2f98d930cb6101c6f484b509351ea60768de90f52135c26c8de50bb237ba3d4c0ed1bd200d42e087a9011a37923d4c0e91baa01e42ec8def05be1ea47704ecf989a135c7678de4a2b30b4c158916322b20a32a46c7730e261bcc6f285c108ad522e0628de902ba039c2348dd51a4e37ac0c0915ca1ff522c6ec82d5074245a41788c4d079a1b2436593df047e37bc156861b2086070c0e290a703ba40940788dd11baa415429d8de71bd601ec26e817721fd522e1d082f1189a08e489d87090c3601fc37983cd0e56410c82a85770385475e2e38dec8027004c00a81610e3e46fa3bcc7790ef641048588161002246fa3c2c7870f0a437c8eb51b580b246d2a44c07905ba43caa43c18d1bbd468e16a82db1bba468c6ed519383ee464aa42c5cb1bd9520e071815d1a4e520601a9478a8ff13646f7547d87ca377aa3cc0d300cd467e8cf845887d7038c02c83eb28f251f42e58dd905ee030aa3ec4d708ad0fae6f783eb28f551e607180590ef6) (ReplayFast.packedGroup 6 0xbe41798de11bb607fc1b491ae83fb07f41778ddb00f202d41748ddd293204246e8805305ea37840ff90f321be03c41368dd521821e749eb826f1a4d09b60fe82e91bba52640848dd105ea37840ff82ef1bb601e417b80bf016a03c4860816d1f1608a20fec0091ba604340858027189a07f4a568dee83fb07f41368d27000a06e46f2426d800a09b46f241fda96a04246e880211bd21d446ea80c303ee039c6938175000a379405a829082c7173c9e5415ba90a4f2a004c00902c637bc0848dd100ee00146f280b500420bb4a5a80c3236a03a40768d271baa37a40ba84d71ae500260848dd1001237640ad83691bc2058c31f415b9bba07f40048dd9000a37940848dd10042056c26b8e4d01860574693879b1ba9056e6ee949902b507f6a4c81631bde00246ec81091ba200146f2802905f237841b4815b09b6379c32684a082c700246ec81091ba207ec0028de5016a173c26f836b072a3774a4c816306d207f46f0439586d600146f280091bb2173c0848dd105ce3b046ed436ba96a00146f284df001237642e781091ba207ec03b8053016a1c3438790b10efa1e0a0b1c0051bca137c0848dd103f602d403b80091bb2173c7e94009804e00240b194991bba085e174826882c700240b181091ba207ec03b80051bca02d410b8def1bbe09bc6f68d270b8a43c210bc009004e40ea0b1c0051bca009c26f903b1bdd00260b18de900120bd4a5a81091ba207ec07880210ea2030c6ea94b701ce1bbc38c8d2682c7002417a94b50b8204246e881fb00ee00146f28053016a45b20adc1091ba201dc0fd80f1016a441a004c1ab000a37940848dd10042002417b815b09ae030c6f4815d01da039c6ea8ddd1a4e05860ba916282b7042400281ab00120bdca5a85c1021237440fd8077000a379405a8ddf04de43c46934009a55e176c347810e800b04246e88053016a313400485c102c200146ec85d91bde37b40ad8dd300ee07ec0b1870d0ea651946ee81818cae18f20b1c009000a376413394b482b7042c08685d6800b060469380090b8200140848dd106d2058c6f08ddf015607dc0fd815b1baa374c1ee90e71bb643747a941638052008400d81091ba200141b48de1016a00242e0816103fa377c0b18ddd07b60f3499b87a31bd2035c7cc8ddb21ce440a0b1c1091ba200146ef83691bc2060469380090b8202d4078949902c60f746ea817523fa4b520b1c009042e174c05a81610b8204246e8800506d237840fe8029003600840138c4d02c5085ea4c81610212374400283691bc237bc31c8dec83fb0bac1788ddd1bb652647cc4181800a04246e881fd037600240b081091ba20fac6ea81f7030252c46f480d70b8231346ef82711bba375c6f68f290c7201dc6f78dd30ba641ea0c0c5c105d6099c1788ddd1bb2376ca4c91da82c305846938005021237440c081fd9bc20da40ddc7571bb106060b08d270012008403880c305f21ea20b0c009000a04246e88029003600840138c4d02c20a3c0ba94931bbe37546f7807f0ba637641b48de105f20f740b1d1e7079905860b080af22b9058605b81091ba203c4371415f821237440108162801304246e880f102be37a4234846b1a4e0a3c00480b7015e058485c81808013057c6f480050212374401080091bba058e78980ed1bc21ccc1b48dd88013057c6f4846b1a4e37b40848dd10042526400481f703fe37546f0815d046e1e2c6f7415f82123744010853b02be349c147816303ee07fc0fd8dd51bc2374c39b8ddd21fe376c69380d71bda457437b875d07aa4f520b1c53b0212057c693828f01ae3744078916682bf14ec6f581091ba202d407883eb03fa37546f681f7294205846f78723294a1db40358ddc801304246e880b501e200240b081bb2181002628d80050212374405a828f02ea11946ef8dd51bc600dc0b18dd906d2057c6f08def22f20f7400482f900f20f3408783a11bb5058e05a86f31bb601e48bc415f9ba207f40cd8d26800b04240b190410dea085c69380051bb2057c6ee8221051e119412dc7311bc50886a4c915c830311a4231828f22ae378a0afc15f05d21cd40c04005842e349c0b190410dea1c8485880b5044200146ee80af02bd085e0b187230eda0fac235846708da37546f48deb042e37740af94a528fd001605a800500cd08863968005800a096a0b1c1091ba208840fb8dd507d6349c0848dd101e214ec1478162844304246e880f102cd07f61f5846d292e37520afc1091ba2014c05a80f102be0bb417482eb05ce37bc6ec8de11bb607fc03c90a921e6035c6f484691bda171c75e90b108d61c84693828f089d057e0848dd1016a03c401080c3236a03140748d271baa05d40fb815f203206ee82080011c0d0626a328dd8830352cc6f74109a91604240c08def05ee37641798ddb046602d40c49485237d062608481811bde0bdc6ec8055020a374c17c8de105e6376c1c9823305da3774a4c81fd00ee02d40148741221e43ec879829309b617cc0c4418184421d0408481811bba0ba46ec82e71bb608cc0dd9474844304146e98109030237741758de105ce376c1c982e91bb208cc05a802921f60a4c2f985f7031312846f34181883637941b58dd9072a349c02881051ba6042417a8de105de376ca4c81fd017e01dc05a80f1292a1c34879818902d214fc3ae910d038e))) (q (ReplayFast.packedGroup 6 0x1ac693949900a201e487980af80d6349c00981631bd244340c88de30006379423280ae832300dca3c416380ca000c6f2805f0026035c6ec82d500d6349ca4c805102c6030c1798ddb00f20644879910d0e62118c6f1419182c6000c6f2805f01860be40c8419b83ee37520c8cde102cb07fc77041639bde000c6f2801301ae376416a806b1a4e52640b18de108d215140554163800637940b0c78b1bd901960018de500be004c06b8dd905aa01ac693949902c2058c055828f1bc2326c6ed81911bd205946f784631bc600dc03286ef1bda43342e38f528323004c06b8dd905aa52640358d2702c2058c0558de10006379402f84d904c1059600980d71bb20b54a4c806b1a4e05840b180ab1bc2000c3a18de482c7000ca484161a916000e0b080b7000505860358d270026526406b8dd905aa0582001c00300b6030c00980d71bb20b540358d2729321fac6f78ded05e6172c6ed8f530e9243343be86ef08aa001c396400382ca37a4226801301ae376416a806b1a4e52646e88ddf032217040b18def0dba00240018de1046e0f7478b8f391fc5000e1b4825f0e8a433482086ef1d76000c39641638026035c6ec82d52932058a0c8c01301ae376416a9499032237bc0b1c4df02c506466e881651bd2004c06b8dd905aa01ac693949905f637b42e591870f56379c00481911bb63d4c86686ef22ba1cc4147846f1bc506469f4917b0c0e0094333885b0935059600980d71bb20b540358d272932135c0b0d4850db9035e06b82f71bde004c0b08de900d6349ca3b8de508be02b20b0c0d705de376c17b8def002652640358d271bda195c6eb840b016617cc2fb87591bce443485b825a81af017406140b385a64aaa009cddd1bda062400985c70b9637bc6f282ed06cd004e0358d270166016c02e805f002637646f28dd7045a00d403386ef0ee643348df80b908ad02ce0c490391bde01ac69382e32342030c6ed81611ea6433437780b31bca137c36e40b380d6349c8ae806702da00dc0b28de308ca0a3a035d47b016637bc02c806b1bd2039c0618dd7037637b432b82d129320fac6ea85c7045a46fc7ef910f05621d646ed87a705e23782059c05900d637a407380c329320bec1f58dd5000a0bdc17982f91bb2376c6f083d11bae09d49ec8ff1099a0da48f18dd080d706ec0358dd1000a478c6ef406b85aa52646f683eb1baa07dc0358de509ae3a1a035c0d7293a02cc1f58dd503ee37b432d949900b201c40c884d91bde08dc0358de127b61e220c8c2d500aa40ba059c3eb1baa07dc16a8055293237b4059846d1bd605dc3c291c481af0fac6ea81f71bda15ec6f580d7016614ec8198de481af0fac6ea81f707d637542bd8deb293237b46eb822d2922135c2e58ed6815b519429d8deb00ba01446ee85451ba20a3c110910d01ae02b406140d781ae0bd417782f71bc2376c6f781ff00f20b92056c1910a9200146ee8ddf015a056e6eb86f70eba1bbc88a8005033637840fe8dd10f22056c0fc8dd483fb1bbc88a819b1bc2375c37b875d03fe056e06280bf02b609a43798ecf1bb605748c08dd4833702fc6eb80c504d21bcc11591591bb506466eb803502cf031403340afa9320014886915d015b05b488e828e815737440ff87ac8027059c6e894991bba035c6f4806102c21e8c6f280af015602b48de805d1bb2172c009877908b1059e0678dd52932377406b8de902da51f488441619a4e033c6ea8161290e0596002911c82c3033c6ea94991bba035c6f48dd11bbe0f940b0816d22110586a4c8ddd05d237641758de105da37bc2e380ab02c9056e02886f31bb6375c03c82dd006a4282086c61b059d01a62318de308d2349c02f80051bb2468c0348def0022377413d87310dde43343658de1021a37549f48ddb0e7e0da411a8dd0821b52640fc85450f5901a60868de700be37648d18d2708c6378c01b846909c6137403480c30f4603140ae827b00ce066c6ea910d03f207dc0fa8de11ba218cc6e940699bda37642e384dd1a4e00dc05f878b1bc201a46ed82e71bba09eca4c819b03fe06446e8406984663d4c2fb8741219a43ec377829300d20e3c1c9828f214e374a086cdd91a4e118c6f1803708d237ac6f6810d1bde171c0ad80bf1dea377417383171bb63d4c86686ef294601a46ea815f82da08a20adc4631bc600dc6f6805f01861e8c8c680c51bba490c03385f30dde1dfc7fa410d881a017c086918d0931043669384631bc6017c0088ddd0e621bbc86682f905e637846ed873f06d23b82084c4130d2900266ea8d2702ea0024a5380af016e017405acf2f1bb10026004801185da46f2004cdd51a4e37740088dd90d96349c004816080233f6ca53400985ee0be46ec8fdb1bc100166268029000a37940048dd30216043400884df09b637bc6f386030941004600894b503fa37640028de50212374405a815f1baa07dc0ad415f800a37940fe8dd90042057c6f7926b1bba0fac6939485230d057e00880051bca07f46ec85cf296a04246e880b5279607dc1b18dd4802307f46ec80051bca04246e880b502be09b46f785cf0022378417582f11bba376c8238f531bd21d243be871528e6379c8158de282bf07f46ec80051bca04246e880f10156035ca4c8de91bba057c17682e702ce37bc6ed87210b9e527a136c1fd1bb204246e880b501e2) (q (ReplayFast.packedGroup 6 0x87c3c4834b2132462a3c4c6d325491d5e315875715a51d4e539838915521ddc55f86b515aa154448f9085133a3e2c3a98ab48d6b1ddc2a486b487131ddc55f854b0a9a0e223bbd20d0eed1e1631383a311624cda3c1c6d906563fda3a4c749158e1e0c7ee477f8db21dfa3c1c81d1e961b643a48ac70eff0cbc3bcc61d28391d269368ad50e92191c92447498ef2267420d83ad078e29cc3a48ab48ef31ddc3bc877f15521e0c9488a9a8f074d7c20c841f26f22b1a3bfcabf210a143c48f4779957e49b456a854b0aa223fa3bbc6d715a90e261c48ad480df01bc04880ee8eeb050421f85328edb405c2a343898712247a3b3d09904ed1d7e2838af88eb704449c6475782ca19723a9c3ad078e1d266af8a7e8e8b189418e82c88e871c5437983a48e8304940e8473f81060afa39bc64b0e56184c30d87088e6b165c21c8f228e67507c33c47318ae614ba393c0792231175e2eb8df31bed1c8e2a380fd14891c6615182428e2b0bd41344713840e424237ac5871b991ba630c90248dc70f1c31c46dd89d6198a335c6171f6d19a6369940a8ccf19642c044f589ae13d21cad3190b61015e02b839486370c6c9bd406382ea018a332c6690cca1b1231fc1bb0b4e41bc00e814c8c7b1b5470b463b88724fba31cc6d307de0fb431bd26b0d9918ce6de84a71b75180e6fa8f068baf01f46f98ed9056e3ba22eac07d056638022e9c01d004e053a2e7c2f50799167e478859f023a049448e459f92c2046c55344518eee11422b3cf0f044d14fe1439346899b040c91944598b7a3edc2cc932e88af012492a445581fe0702227c0dd0092028206bc6c301ae3fb41af444d8aba471a222c64308371b44366440b8c223b1416643eb80560a9415582f322850e56a3484df0dd10dae1c08d4e86cf3d642dd43638c360a74166431789d61972173c55d24c50b960a2800a85c718549f58e3d20aa3b72168c6d1063250ca149d2dd1cbe16fa148c64111890a3e36c8621064a19e2136d05f06bd09862dd825f8d220d7a12dc445224d08862ca88b483fb0c7c13b41fb8b3e2a120dfc627059d06ee014801f029906e65308a5309d628d20cdd43b288501960328e3f1c460ac4718419193f2046c56b41898d760fb20c0cdb70302398c0bf8d64830305e40b98d4a82cf25444a9854b12b1059656685e915a5058e77d8d8882c30cdc1268e69050e3fe40e6835482bb144c9fe415b8ab23ef206bc435089214b47ba40b9868a04cc1af40b7887a14cc3478f22816b18942de40af8c360a7430840ad8c32189c01e40ab8d7a1aec26491a709a101ae3138d7880d3073c9cd406580ca3eec15a8f8e80cb0adc1598f86802b1af40f9401385da19ac19840098132484a002c4bb21e9000e0328dd928ca01946ec80131ba201ac69380151baa05d400280b9000603146ee80ef05a600246ed8de50de643b42e08de70e4e3b748a54065a952001200ac005000603a46ee82d31bb60b646f782d51bb202e400a948d0ddd0056a418002801300141698ddb05b237bc16a87131bb100160098003018a01ac693800500123794032815d09b200546f78dd90a7602aca534065800a01ac032800301de37540048de500d2375c0098dd100d6349c0ba80651bba000c06280bf22b61bbc37b91150eba02b46ed9181016a3782056c6f70eba1bbc3bf80651bba00140048de50006031437987130b8237bc6f6865706160abc83285f30c6d019600280b70026374400180c5017e01ac69380ed01d21cd46f48dd51bde00540ba8dd90d963cbc6f04015801237940358d2709b237bc2ec80ac8013004c6e8800300d6135c26f8de902ba00246f7400b86820d7a002c00b000a000c0098dd100d6349c0ba8dd502ba0a3c3658def03725242002c0131ba202bc002819a801f043489d4005800602bc00a86ef222a004c6e881fb1ba6002c032800f1bba031405f806b1a4e001406b8ddb016a375a06bc1bf043a439a05ac22f22b102be0058065000603140358d2700a2364c8504065800a01e403b8ddb1ba60e840e2401580060314035915d1a4d003e0098dd1000603a46ea81f7018a01ac69380511f35002e0098dd1000603140358d271bc207fc0058ddd01d237540ba80b5291e002e0358d271b26004c6e88de103fe01ac693805100060314005878d0dde0052005cdd70016004c6e88de1001e37641b491650e8a410475d400f800601946ea815d01d601ac69380791bb6003c00082fb0026374406286f30b8202bc0bc8ded0cb6019c37786f70ee61d3431d85ef0ce6405442240af8b8201ac693800f000603148ad86ef0ee61dfc31d8def030237b2032c06b1a4e002c0098dd1000603140ba8f3e802b01ac69381670005004e0098189291600543b98003002603b46f484d7290a115a00ac6ef00c9004ea458ddd0026376416a80650dde1dcc8669485237e005422a406580d6349c00180c5000a44740b6915c8027001488e948b02da000c062806b1a4e47e40b68ddd000603140358d27000a1dcc6ef879101de11446eb8de722b6056c2e084572306137c6f18def216e1d7c3038dda8007004c6f080031bca017c11b81611bdd004e009800302ca3792009c1631bb601940018de500be004c06b8dd905aa01ac693949900a202bc87980c305e637bc22f80d71bb2475c457416380ca004c06b8dd905aa) (ReplayFast.packedGroup 6 0x5562f585e511ad04f691882768183030443687b5106204f445186a102be008400c838102aa3d1c433413d8ac63bfa060d08510de03041908f36818321bc418886d11461edc6e187b5027a3bc444a80c1007a462472a889081831edc06083cd109a11148058287112d21be437886d02be42141c588a290df21b43da80bd00be01644378d610ac644d4281847e9ac31a8444e86ab0bd617a444893e7112921be0af91051e6d04f602d80590fde158c09e9287034506fe04e81be90db057c418886d05f601741c093fa90db1edc943815f070220c43da866d0aba017c02d8059034611f4088841923b2365c4124867817a016c02c8227034520c61c5815e8f6b1ed4336805b00b215740d1802f0222211c77f8d7d10611ed6336815f00be016c78b8f391dfe20c401788471f8a1a7c7f1884082bf057c3da886710ca1eea433c8670f6a02f42ae886d1d9e089c088813b101e365c4184867817a016c02c85631d9e069c09e82268f6b1c743da8867104a057c3e9805b00b221bc09d8eaa90df1c743da815f0fa640d443647b58cda1ed42a5857e8f6b152c0af82010f6a21b602d80590aba069a433c15f0e3a016c02c886702223aac3e0c7d30f821ed680a87b490cf1c7479681639afa19b20afc86702be21bc436883100b601649de816290db21b43db486f90ce1c743db88a310db49f4336486ba4be1a520afc0bd02bd219e0b680bd0452016c02c855502c5218602e805904f121763108d60900f152c33647b78cda1edc77a886d1de221ac02f8059211621bc34f847d1caa219c21e8ee88f6f15242ae85550cda1edc42e8ef510da49b443788611a5a35c420c88071df63bc443585e710ce18748164efb9dea21b493686af10dd3bd6017886f1dea19b488d8efa9e1b18b432e4f07887a19aa77ac5e91dea21aa77dceff053e217277ac05f00ba17ac77188669ddf1aec3054ee99f8a21725f6c04d17d93b8634a83a327bd0df62ac837c9db349a431c4e3d870a425a1bec14306fa38f4767c05900b6069271ed0490d260df47678e3c9daf182c30882f327bd3b561788a7e9c7b1dd49da842d1c793b3e1a190489d970cec19b8a6c8ac310f42b090770d761af48014ec58aea14da6f9c62d1be61972760c6992646479a05bc563016d3af61df86d10cde46f43384a019e9649a420d49fd9402152c4fe400f801e0b1a75dd13b05913a9604180029d1f07ac01e81c49d0f0ac470e4e0f80ea01ec7074e63883e12ca726c45d255d38fe09885329c7b404c9d84e31889a146490f4e23967a2e641d78b689beb0ebc4de46039bea180c6fe84ab1e19386678485491b9d131626291989c2f0a748ef4e079c0a130436185130d36184411f936b026138162d185a5026137de24c85a31d7e18341ce945e9be712942fc4def8d363e7a6f6c059008e50326f5c12d03d537a60658fb09bcf13648c94de59c32000a6f1d0050cae3f826f0ca5d14c2179452c4ddf8da63bba6eec6d12675376e31285bf21b6397a6ecc6931e85375e2b18f269bab44c44de4dd38a9a49c26e8c1af211136f609083709b7701f41634db79b4a438c86c4dad8906367e325872a9b274f9c5384d8f8b0a02d26c4c4190cd502d620c80b49af310e43354721875e0cec350837306ea0f541e986ab02e643e406a82d50e421d7418585e90e3d35ce19093791fee154c1674d658906183a6a0c3af1abd2b660bb8d4094f313941634741835e1d024dbd0550826151a4d1ca631346049456c490f94f226dc4874a798236047453c4d4b835e4b6a693d0911795336666c9437023a046c5564cd992ce23dc0928922992f2d642f48b56969b2d342f48b4a832306444c44c4d875e3e7257cc3371b592b5674793071da92b4e8988d9715c12b362a78fb8958f305c2a68be8936f2b1c4db812111d12b1e092811b12712afe37982c6956b46641634aa992ee253410588f49537305c7e789f8951f1bcc13482f726792a1653e8b4916aa26e49278b6094ff1a34349949a8e3f3e741cb92090e3e3d4a098c131028200b239bc59d0e6d0e26374838894e71a6c99f47a38f4642723bac5630ee9267631391f692c317646b5401381da004a381c5730e05254e0c3904c923f16749fc48ffa84650e2478c325278922d60188c96836b07240da48b18c2a4c5240ec5551fad1fae310915e889f079422747ad80ea38122a9c0e10aa51eae34d8f8c8f530f2c94247a780a644f23d1cef11d951e7606889408f3705cc6c740e981d209f23c8c0dd23311e2e06e91248e1b014c0ff870c8f1303fc0f081c08eef051c09a89068eaf173c84e47538d5619ec33f85af06a6106408885328e93050c0ad450f8a0e34b485d856882cb20740178ad502ca2b4c3a4850f0c3a2b1c2f393b71599143e0b28ad3005e2b5455f881d251e2b3434f850f1f8a2aa2287c50f123e1d240b28ad3005e2b5440e928f159a179c2b18ac7016e04c4149450f805e2b542878abe8e9300bc56a8da114e50d2e17f86350cbd059655f802f15aa483c329802f15aa0d2c0b285eb1ce62b1a1a5cabf06962a3c3a4891f210a267410586ed153613ac33186670cb91d260178ad51cba2afa35ac62106d90e266ca803c86972afc3a48ad3103a1ddc2a4838915521a6c28986ed153613ac35a8ad50aa2247c84287750ea61d5c22f844d0c9e05a490c80c3145a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a3e2ce8a729d170274a2a4e778c3e3cd272fc5770add0f86321861507c21112725c2f106d13916197907c9c871d4439948078d6a1a6c2ba88069c8310640888fcc9c4f389c8404e3fa59e075a71cc6d1200138c60e28d8287c30f841b44e0786922912702c41902224c726f8c3851c95200e40182c69bbb19443664ddb9c7a31d26e6c5511015370e2898a2c9b1b082c73e865b07b1362e1888d61863e030a69ec0bf044d34ee1e386d30aea08747de81d9075232143664d39863a377a659c5750a62145c6d346378da60f7c31b44a981de225a253c4a91966129c2528e4099673f942558e428033006469e84a5095634ea254ce451fd612a47f34ca38942512c9004ca18c9a030a64dc5d306bd323e1c286e2918f0ca44634c89a02e07041a490b4990f037c05244cba402132a002c0051c0d32160028e3898eb001476c4c69800a3af2633c0051c7d30f60028e30986f00147024c31800a3b0231bc0050c6d04c60028130962b00146ed4777800a1dda31cc0050c711b8e00286e28e6700143994785800a1e12557c005236d09b6002826c899b00142664907800a241a516c0051459035e00280d68637001418d4a01800a2802004c00500110046002801081eb001407a48d7800a3d6246ac00523cd231e00291b8918b001493343d7800a0f5a460c00527d1228e00292d0913b00149534897800a49a244ac0051e950a4e0028292912300149c44881800a484a43ec00522c1086600282188f5700143d5486f800a423a0c7c005031d21b60028aae90cb00146f84861800a417a426c0051ee9211e002918c9087001499b4841800a4d0241ec0051f2120960028e5e898700142614813800a326a407c0051ea1200e0028d8a8ea300143a84237800a08da3ffc0052379030e00280c2805b001401647ef800a404a3f1c29d06d11f8631087a28fab18543d147d389c6398a3e7c5a320e11f261a087c587020d6a3e0cd9702221eee0df92cd21891ece0518f008f630bc422247af8d3a400239bc11b22611cc631390428e3f107c7ae915289ff0014192861f0c86454427f9269088919be19081be8cdb0ab48be82f10d9918f600286d10642399430f8643052e4e4433a456f813a2fbc0f884830add18ce0d5827f225d148e2d68522898f1864a0a444f8c4e2c52218d40f0cbd10467ae86aa87cf0cec1d786a1260640541ba854f0e3d0f86178934f08264f721edc62b0c4218f21b4cfa300ba22c21b3c0050c2a190c368866f00b63c4c22241819cee37320b9d403123e415439b41638b3a192c309414d8c964ca46cf40cf883e47c2060cf3301be0cc205ec695014700141f040638c96231202fc3cb0c9a1b3202ec5a30931016e30a8ddc80b3186c362404f800a0d9a019c4310e61009622781e5029a0544081909a804300140a29074803318cc69c4005818200141c38860800b030400c884110ca0084002886d02a5001602788650182058c79b831d017a0094010801900660014051844b23123a3a002c0590066001402780c102c63cdc2bb912d098e0f9a02cc865108200cc77c87c10f7500ce0608f3707ca2182002cf370182017402c800507ca09e2002cf370182017402c800507b609e2002c0bd1e6e030418e804f0d82058c0f980050d321a7420c832b10820164019805b00be1f243e987cf0f621f1420887b280bf31a465183691005016e0608163038e0f3c02e805900b5013e43280c102c6071c79b832b10820f3c02f805d00b2008400c886106f60f941ed815308f6138c9a2857727de44b40b9887d096e0f9c019804f06d2016e6508c37196600d4031404f81823cdc43083e507b60064420886500420dec0a9805900be11ec195934502c644b425b857710fa0f9c01981c7079e328c63a90c3187900ce02f805d00b601640278c8f190a319c6468c31191201ec26d80cf006605ec0fc90a105c2321a0b9cf3701820cac17d8847107a210c2f5866282c703040b1837b1082008400c836110ca053a0b1c66d00320084420814d017a3cdc060831d013e058c3e987e1104a046c001808311021bb44518bc1108d058e432817310821eec3d7816282e721040b988650f5e203c89b881282e7219479b80c100320084420814d00b601643d792fd030221341f281728cdb00640108841029a3cdc060831d0ffe1f8c3d887d5023621bc42685550cda35f43f7486f8a92153c77f87ee90db0dec430486787ee2302426c0c100b601640c083e51aa52106060805d00b20e1413c48318c3e37ba29ac53506bd201e800803c8f9305d40b78c2e82e737e456c817286f305249f6413d9a6638840bc85d681831f241bc80c1027a152480a88408f93030496f813c8a6b1a4c29a47b78c4a0db21bcc379018304f42a480c10f6e156c3e992e90cd90de609e8ef11dca0de42aa88910cda3f14350883c86f315244058555113a19b47e286a11085055674581711b1904f602f805d00b60de4403813d1e12235c02c805f08fe11f446a80c10f921edc05e866d0452140c107855108723df40aa88c6900f04f406087b700be01647788f090f92235c23f84e30cda083c7ca413d9e12201c06087b70fa604f4107866c827b01643db805d027905ce02d80591bf2356c0b98d44900f395434f80c100be0164356847d100e19b42a887c5087a1eea3dac3af1f0a402a0afc5872265) (q (ReplayFast.packedGroup 6 0x43642718e7d0a92144c22f854724321524654845f0a26151c03f86a521ba205c23e85b5087e10b4016816901fa0e346d789e70aa223d273ec07f0d5a1a845798b271cfa26ca86cc4e321b2267484bd09721ea17ac876895f187b117c1738817085610ec016816918794366352910327ce4b942a990d900fe1e02881d103212f01fc352909721d9440e271845f21da43d42f5895f05ce106487f854b13c2491c55d50ff97b22e7c9ad8bc2a1f72c845858a6f249e26b287ac07f21da1a9c77290f121ea43e6560854b155543d66cb83351fde16ac343851d16f2275c8f48bd2a1e343042a58b26a1db43b46c6c5eb0d5a1a845908aed1b1a26b2876c07f0d5a1a848608a75164e438e92789b2a12f425ca158f8f0bce3b9286fc43d25c943760388502a1b30b1c37993fa9dcb3b9460450c3866a2b82860cb110bd62c2a85dc43f085a213285cc5551f99429e21e937887af117c1eb507f90424dc40614405a0fe10147bf5097954e179c847cabb0a962a9283ac6a11f6f1a7c5954f5da7f60c6637982c880ff01fc18c85010da23d4279bc47f090211742254319863201fa432c3210c4221947b54ebb89ca09da432c6f31f6d1d9e75d82768b3f007497845378052006c451829501850c663688621101e2254338407f80fe167c18c8501065a01c42ba869b0aaa144c2608537085a1d9c43243198b3e01fc84286a51402293c83a80c3071a0c6417a82748ef318743bc8b4a8b3f3d7479b807f0dda167c112908f0a020cb403880ef0aaa38da847c07f1e6e3d742cf90758186192418c8f230a26155434d84c107ea10b478987232132119c82fcaaf04ed167e2cf902c9ebb3cdc03f86a51eba0cb4038859f071a09f22cfc5010da20cb433c86c300e21bb42b18e3701de0fd40cb859e9ebb3cdc52786a501860c6417a93fa9e6f292c81a905f20ae01fc76586c31db71a6c2aa851307ea3ca431f4ecb8da228042808f3680ff01fc368877900fe18745a5c2d101852d2609682190aba05a47fd4a4f912a106a525c77f140101fe81a807f20fa423a03fc07f206a429c123803d149e2d2c5a48edb1eba152c7658c07149641d46a14b49a12e152c5a45075a0ea0ebc84b407fa06a01fc8538a4f20f9429e81a908fa1522a16356867d0d421a7c9ab908f15fd293e1c0859f80e62abc13e407fa06a167c853854920fa2a1485480730d4a0efc7968aaf0ce63dfc83f8a4f08964fec00e807ea1531b44557885aa14f40d485386ac950b40d42cf90a70d5a2a145a58f5d0a9627849128aba9ebb2c2c5ec8a3b1f922dca5a5c5e71eba418c553854b24e628f2542c6a5150a425c2f3854b1695429e350869f26ae41d44d7924f14e1167e81a905720be41f42cf929ea1431a8494e509796aa179c5ab508f9b962caa845c92d0a9e2c22482c9050aa2293283ec19b0bce257a527c55d149d41ee92190b708f940b61c0902ca0f330142a8897aa0eb2c8c2f38b20954f4a6c55350639646152c586495fa756257a82bc073070a415a82fc79f06f64e9482bc32b04f9414e2ba9085209141361ae843f085a2182824c45f0aaa144c39183f49ee7187434c8f72a08f0dac820835f028a133439150418d260d14522503b86b60d840a28860a073117c40b81fb255e00841af5035a026191c9d19033077e030a819c6470eae418a817c45f102e416c3b6d1490ed940b603981430ac640ae11381a899370d0c64d50138c8e404c84e5019870a38b2809c32b07923cb43394f8da7662432441c4fb086e3e344414e37a35238da802c9931ee2239a2fed0af0bfa0a1c56e4fe181063f82801c44327dd35ce36886211ae5144624584890a21400680a8b349feb0cd4a284fdd8c563f727f8d01516553e3e5f08f8f181d39be16882689b8739bc6e14fed8c4e37ba7f5ca1b1606433c4d94fe7a02a29d449a944f1365370e34d8dc29fcb04c40ad4fe3942a26b48678afc9fc304740014fdf875a18e27edc15100053f5e09292a923753f3e7e793049fa740fc4d94fcf88324d7a7e5c6d31be23f1671e88969f7740545974fb9920e17727dbd24d04ed3ec621992f8820304040a74f9f843207ca7a4c09d03e1167e1a68f492282167a7cdc19b0bd23e523bcc32d0ef120f6311883c9e8f3d1c0ae4f99824235f27cad43517a615444b24f91953a05942458ab69f1f493c4f94f8da0a611da760c625059d16fe2dd85bf0d1e3b022cdc5bb04c216642cd8f129f0f02fc2814f858f0241e428149c1887a4c824b9c9c1040e082c4b9483d8b7e10cc41e4f7d8b3604c27bac55902b93dbe83781009c6f38dc02284809ebb179c55e8a4d12ea2d5a60ccf6f1b952ece5d98c189eb30c84712495f92e2152c4af4f53885a21927a8c6211f953d2e2b1907e8c7f18fc9f04f3fa69e183a79bc32f0cf13cd63f786949e6715542994f2f887e3cbc2404537887e120402385369e5f011c2994f2d8a02030a037c2190186203c0374f1382963c4a3bbc5750d1e1ddc2984f29a7e214c2791c6c30d7a19c273fc11d1cfd148e356867d0a46404278bc3ad1be13c4e09b802c9dff193c0614efb8532220277cd387209507f603881fc9deb0c145254ef1981217a46024ed99db22f5a774c11107e93b964f68bdb249e2b2276ccac5249e27aa767c4cd0d293b06361852e9d7b14645164eab84124e1a079c16f01e5) (ReplayFast.packedGroup 6 0x1436352807f2096039c87683350d42405428685e7181e309445785510b12365c343811702463fbc5fe824911b1143603f86a5209643b419a86a11836302460f88cd0b1638a42a88d97022e048c7f78bf9091614342fc85ff0b8e08bc75c442782ba1bb421345ab8ac63dfa213c15d084e1a9c03f90150a920cd4350801724e6365c7f785ab0d0e141496986c30f56279c2a893b311e91eae08885050a6610b400b8f2f00fe1a9408d845f0f561c5c2a3810509ca40dc0b48e091212474c1c648d9891614346e090af1d720b7c46c46a780fe005c59388eb0aa21a9a475c07f1366005ca2786a7a76624d2213c01700fe2cbc4f683351b364ecc4bf415d80fe3b942f3815d181e154c073924f17c1057603f815d036f2aac560854b11d5057603f8ee502ba437c03f9015162226cc7eb85ad207d057603f8ee5002e057480a93b31f2905765888b0321e23062073c9f30bce27b200bc01700fe06dc0738a3102ba17a455e8a71158a10f481482e11239057603f80170aa629d4560843d2052403c2df40e7836e005c07389970d4e05742f48427087a3d1c3b2d0e3135e2c8c57f8a1716661d9458c44278bd217ac03f86a5165630144f58a551952412c5d9930c82bb265c2a4801701ce138c03f89cd087a05748718a1b13662c0c59c84271639273603f89970d4e15240db801709c643b43768513066a3e1c6d783530da604446ee8fcd075a118c1ba81590a8d265e0db8017132e17a44e3843d09c6438c2be8b22938f17ac2f48ff0932f06dc372c07f0b6f450480042e18ac616fa0dbc0170dda005c07384e300fe06dc37285b70bd60b844cc80e709c62a6455d8a03219e154420c8db9123516de54e8a07133e020c2db46e5802e39cc03f81b70dca17ac54c8dcf15751b9627186e48b6f3e4425741b780fe039c00b89970d4e06dc2f58e730a9216dc19a85491b2e0444289845f1f9a151c23881590f0230cc1bb476589164c322dbc4e31fc6106422f90dd08f906de4cb80e700fe005c17081b7131e26cc93989ec85c315242ca85130b6d06de27180e7132e01fc3b286a70a923e1c00b8d971fde044408d8123066a46a4271851308be3f342a38751083211c40ac9219176a0ddc1ba8d2b1a6a092417081b68ecb01fc50d8b271606020c2a8845f09661d9449a4997802e39cc4cb85eb202a2bf46e78b20932f01fc90a80171ce6138c073807f1cfa513c80a8fbb14362ce449a838502c21b8c57048eb80fe229a372c57d1581005e00b86a50dca23ac4ca85e90bd618ec9e749958c76437a475c4fd09c6486c84b86d3112e4a6442346e5802e1b9441ac7d70bd217ac80a863b16551f5e03f9001202a179c31d8b2e8dcb005c03f921b09c63f9c80a857d1069109e04187d6802f1b942f480e709c6005c0b28427154e27f447589950a96265a475c8eb152e2a8c867854f0832117c173859091d7152c54a930d09162a82436ca6d0a9629a2213c017202a138c2be8a6c802f1b942f480e709c6109c4368017139e27544e989c70aa223ac22f89cd05ce122c546401789c617a44eb83350d4e17ac6cb8fef0222046c01f8117222e276c5e788af147a2f7c5d08245261a433c244801693b7138c2f489d70d4e152403f89db1e7a4c1411086bb085e118c2388ee304b241941b983770f02140c1d6815901d6228c1f881a312720ebc4a349db8bd62e7c51d8bd9179a4c342458bc293af2bdc5868b09141e1544867892b139310646dc486d884e1b9480a8af71b9e2c22213c6e50bd2039c27184270a9621b44d589c913ca0cd41a989db0a424d6a436c54b024a365c831908b15f6284c041845f09661d9620c82e6884f1b9492284270bd240547e789ae884f43643724017802e1d9421346e580fe1b94375cf8514e91b9603f886d01ce138c4eb8feb1db61a8480a83351f1e445ca13833523924e4c5d28a4117ca227c0418245219e38a425783f909161bac3724feb89c64c1420c846308e211bc7f58ee30d42405419a82591f2a365c2818377022203ac84150ed965e179c59a486d81ce01fc271886c93af43b490b89d6a1db3fbc7ebcb271622152c7eb50e3a02a15242df4f85955635645604edb964e438c5884ca9a02a152476d4bb5976a3e144f6486da1da32a45038a9d159221b45554ca9866a3fbc654824d0b5a263c9238a40a1db2cbc50d90c1136645c45814f85a19e295a76dd2e11e4d21b68b8899e8a6f21b429b4ca997b636ac4f6455394622b22073c0e719524b942a9944c9953039c03f8ca90d36144c3768f8721da526c7c2831d21ba09f41c28edb0d860b227c2c6d30dda144c2aa845f0a8e1e042818f8501c236149fa50ed8da63e1c1e387510f020fc286fc07f1dca3e542f38c3d1f1e28c2654c0e7195217ac86f8fcb12bd437e65490d98bd63f9e80a90fa995301fc0738ca91f963e52654c07f01ce3f2c7f340e7a1b21bb486c90df00fe3e1c86c84e301ce36bc2f485eb158a30144f58b2b171a365c8408111075a32a41fa4daf80fe1a9482585131b5e179c5188c25166a2ff47f7848b0b5a12b26d7cc0915922e3c4f68b2f21024b4c1d68ca98d7a3772073c07f0d4a436487685eb1b1a1524289845f0a8e32a490c850301c2039c23e843f085a1eac0b480fd21ea0e342a88daf13c11eae3d5802d04ca462a87ac16901fa0e346d788eea1db))) (q (ReplayFast.packedGroup 6 0x5c11083e7a4364ecc9ba845f1f0e099422c4221a02a04ec9f38215002e00f490d86a10d4a24049ba87ed04b218ac11083e72052059c49c8963050e40744ad43e79546257419a94411b2d08862a5854f0b21085609d81a98b6e0d7c11085950d324dd41328ece827704ec0aec43d21c504ee0ae807300fe03a42f4813b002e40542a48aa7066a365c088887303522dd41f3821517bd0f9e15790db27fe4b943908599088221f45a642158bd201fc01e8a3d1fea2d320d4c0e900fe17a409d80170d42152c28e8b870d0e0f9c2c28c9727fe00f20aec07f1f36405209dc07f0d4214342cd8f9b0d5903a603f815d01d204ec0d4801714ea42145978b1121e2148a0d4c15d06d601fc074813b02ba0854876413b80fe03a40ae850d002e27042a989c116221ab47e786e4825730f42e3854b284103a6074815d210a01fc0ae80e9025604ec0d486a1202a43e461e845f27660b9c27184191b2e16ec2a58be5174a12b42458bc88b77304c6048bd30a3a504a0d4c5c71ab24214a10413b825603a40ae807f02760e049a9903b0b761174957918b05ee40540398549043206a22ddc3811d2e1f12095c0e902ba04ac9ba845f04ca099c22cc2e716922092095c15d01d240542a4812b0872188c2bb92f905261a3c348812d02d23fec08781db08b104ae03f85bb02ba03a44e0901521f20cd42d481c70d4205b46cb8fef007e1a9c5f2889f174a2f842c58e2901ee04ac38890d727521c6c9e684890bf11a9e2a5851d182638a460740e982ba085400b815d00e60e04353856302860df481680e903511a9e353807f0f8b171c6ac94208f571b4c6ed46a782ba143400b45bb82ba14362db87c482bb01fc286815d0d4e16ec353850d02ba15d403f90490f56171a353c50d268605722ddd05321d9057603f86a71f2a057403f85bb114e2c9c49a8f9914e9229e7ca90148b7701fc7ca86a70a1a16ec59c90ed165e162481c88a70c5617ec13f844f167200f450d828715c1229e03f8b2f18322c0a353c07f0d4e2c442ddc6a10b751b9634f8b348d4f01fc7ca86a70dca21dc45346a78b6e1ab41af867d1bfd16ee03f8f950d5916de3488343068a20942dd450d802e16dc2cd807f1f2a143490a459b887a166a286c07f1f2a40542868b108b6f16dc03f86a691372e3c2f38b928b6f01fc2db8b27126a08242a8857e8b6f01fc35085b70b8e409c3b245b78b6e005c41ac5130aaa1f5e22f90410e460d7a380c5130aaa1c02353c8f513ce154435347aba0521d96859897e8e03117c391904106b91b9603f901512691a9e03f92148b6f01fc7ca85b7242a01fc80a850d926a39fc28645b7a18249945e9450da04e2c9a277c9e113a235644d64215a76601cc00b83811c5a465c13c41b78a362df434a40e781ce17a410a41a58532090a0aed0152181005e0db8017034a13bc21e815d0bd2143455e8a71205216ac48e450d834a39cc277c1b702ba17ac2f48017157629bc56290292766246a0dbc1a502ba17a40db84ef0dda10f4972876489df06dc0d2815d0bd617a400b807f0d4a30145958ca9202a412c83c85ab08322ecc3c941b7836e39cc0d241b7834a1bb40ae85eb002e06dc27789e10aa24ecc47744ef82ba17ac00b84ef1642365c08d93b312e113be0db8549034a05742f580170aa213bc9d9895509d6144c22f87170a8e13946cb92191aae1602277d3b3125d06de0d2815d0bd6005c8e6944f1b1a06dc18e8329014a40545908a1515fa24bc04184eb0ac6395a0dbc5eb00fe40545908afd125e13ac2b18f4b00e60e146f1896104f506960ae85e9034a06dc53886a1154e1ab20dbc15d034a17ac0db921b050506de0ae81a5002e06dc28684ef251914360d2815d002e16dc551854f27662462277d01514da299c9c382091f190a0e55292cb157506960ae85eb0bd2005c03f86a50506069427786a10d5a15247cd93cf08723dfa277c1a5050605742f4906310690696141921b03490a0e0ae85e9002e01fc14184ef0d420cd428686ad0a923e6c7bf84190d4e2f3c5d0879309162f12353c54b1b56278a286cbdf13e2493c60644ef961a26bc8318f71024a24c429480730aba10642404283836e05742f4801727ce143419a90150a9238dc2db86a717a222244e7888d173a28e40418fef1b2e00fc122811702364c144ae841900e6497486784890cb613bc37382bb0e0242c41418d371a5e46fc1358d308d4f1a942a793b31b5623b22dbd3e70a9238dc352854b0aa24dd49d98717120223b44a8826f1a8d143600b850d27661446845854b0aa224aa286c0170a1a26a49d990048a1b143420c8017289e4ecc81f892a8a1b4c140dbc15d0bd617a435281a5279e271a0d2c15d0bd6005c87d90152766257a0aec15d034a10f487181b702ba069421e801700fe2c9c37285490aa23dfc49a41b782ba39cc0d2c07f036e05740d2921b132a1f5a213c4e5073d069603f8427284e01fc21385531fde0cd41a981110a92005c7ca850d1efe10647c7815d1b56045c0918ba511362f9444f8e29034a290492e82450a21069603986a521b618944128169034a068c1c28e491eb9154e593854b1621143603f84271f2a005c9d9442780fe16dc0ae807f0b2a16ec20c90151fa62c420aec07f02ba29d45608553002e40a49d9892082bb057421386ed0a19171e60485e7181d) (q (ReplayFast.packedGroup 6 0x27ea4e6c0170b261d2449ac81d02221aac903869f1b2523b6532920711b3044440e47e195ee152c57d47498fc2164c00b86ab0d5e1a7c0d480170b261abc2a486ab0d3e1f8424781430e923f343618419126a1e8c47641a98352418a418d2b716151f862c9848f002e27343f086ab0d5e43ec34f8e811392418a3f0c7e10b2620c44e6848f002e1abc2a488d9126a10647e68111240e264c53689fb261e29d246cc6ab0d3e23644c98a6d1c4e29c246cc5130eea1aac34f869b11b2191c22f844d255e05a451647e18b2620c44e680170d5e15243f0893508323f340889207132629b45338a7513a3082c18b866707b124d67408b2115fa2cbc99c8b168fc31aac34f87e1126a2caa4e6c593002e273435586af0cfa19fc4368353139e2bdc8118b06939f152c2908e810d4d2736842848e9063164c247801715d62b945768a650e3e4acc5738a0b139a3a0420c856315d2122c7e68db910624cd24e6caeb0e3e42145734725a1a61c92074c3711a5a044407449c78c4e0d7c4e3869126b1271e1af826d0d224bba4e1c5730e9126ae2ac8f4c80df3cb403748738c4a0efc24fc80f0f86030a16fce89215e370416f849e909b45f443986cc8a6b3e0429a84491099265e22b82ce932b0d1c14c898d88aa0eaa4a4c43310c1123e28e848f0b2624cc2a88b24891f14742c985110b26252428e8017091e1524355869f126210f422c448f8b26252428e8017125e1aac2a4869f091e24c24a4c5930a3a144428e85510b26152400b8949087a1164355869f1645252628e85510b26152400b8b211d021aac20c869f08b22c8a4a3c9470a9625224b1c9150a9624624aec4191e811c46103871091a3081c4684135828e04d446b495b9ede053a49cc6d11ced2176368885c926b0c8431086d1233a4bfa496c555120d20c619086210da24bfc16788310c56115c33a492b8da23d3a483d04108b62182477c091018521be6df886e817302e458a43799bb20de2476cb2b1d022cca475c6d10d69236650b8e7916551c4638889a491a3270c10789e68f3f1e7c91e906d1709229e30f8e448b3316647d8488f80ee383a439c39d1da91c0e28a870290770b646f34825806e11422eac2fb0ba91ffe00e946c8faf186ca1647c5889e27fc5f7479f937e23bc10789e08e2326ac10788e687cf24bc08d89ac85cf01343cb41a987ce0e041b0813f0352166c230842b05cd099e133831104e506a60d483e727ce0e041b0813f277e01cc716855d1e6e1c443ff45918c4e02547e143e78b220f9c005814b0682370a3b5c62706c20d6c1a187210f2e026c3abc2cf0e360b32390c44f037e1c6e18882ac8c731a4c1ac863887cf005c1f3836106b61a4c22f911b0e451c46133831104e90f9e0d4845f102e0f9c820835f0e461a3c2ef913b04d609bc16390470b6917868be85e08813102436dc04d089516de22f85130aaa29121bec5b706b506a60d4837c8a47152438b437d86fa148c388832b0f3e0e0436d47118a461f24819837c8a470df4291837b06561e7c36dc88f0c8e0f243a886728a47164428e852306f9123e2478e808a471524323845f20a641042f0902f0ead0df636d837d07021eaa1bec52306fa005c3578da10aa5148e36d90850a451b964838f348db714741be88351f2918e638186388d4f3684590468788c2410231cc3431e26096c43045fd8796030a2ddcda308f5166e1c0886106b5164e00b8da086fb0df400b838100e64ecc271866305f609f21bec37d0b23005c28e856f9b421442298c45f08ef11f486e847686fb0df42ba81491bb214c41f3c5490a390df61f3837b06fa1c021f3c3e70a47050c2b18215205a03ac9d943e7802e0f9c357451d802e1aba1f3c54907ce123e20c845988be144c3918fcc87cf005c110867b0d4216bc22c4221802e1aaa0d2c8971f1504ee1e38ddc823f2d8c2f38b5e822b09940d240e98832397a03fc5750aaa0fd42608f29026a10b4421802d05320eac0ef82c6802f03a42f4813b002e045403f863b15fd01fe07485e90276005c08f90631b9e2c8a00bc07f022a123c00b83e70441123e110850d0229088607485e90276047c110848f161a2c8c5388f991261123e110811501d204ec08f921b091e14446e78af714ce3e64494448f8a2224b45368f711611088609d811f0a2203a42f4811504422c8c49885b70c76414457f939d15dd08860d48114823f045408f9343002d047e2cd8115827603a42f581150bd22cac590811f187a148a08fc115027603a42f5854b0a3a2c2a08ac0e90bd604ec2f48b2b125e045400b8a6f16423e648298b0a822b04ec07485eb164217a45958459125e01fc2c890c1044242544d690390c562c5c2bb84a3027603a42f58b2d16421164497883b107e35342838d2d0222047c08a84190ade285401e85fd15ba123c14384250bf61dac2c986da84432c844978afd270e083c1048aed135a0dec11090388b231bb4291cdcf15f911664978551164104ee09d84590a3b421428980170eea4ec40a1842d10c2417209dc4590a46005c2ba813b00fe414c28e452388b204ec07485e90bd6144c2aa90150fae41e228ec8d11ca5116680a813b01d217ac4af85e90d4a4f3c22f82e7083230f49d984e321fe152c6038bad095a122c5f542218d9618e210ac3811f810576864898c8277057403f813b042a) (ReplayFast.packedGroup 6 0x2cfc5af8b5527022882388c37b03525024542448f92be3e54915851083a31ab434f86a11656057634f86a110162cd205ec14b01790426084860a82930d9c0ae814903a240ea0a4c00b06821a743e7815d06824d4c247811102921c440ef81450266028c01686df0e320a8c13588d11476019472e8a5091a324243b28064891f05740a2814906824d4c1bd869d091e234448188f50609240e480880a91a3123c1a081450d3a234447ac3ad10421f3c44048d19206421c5eb448f82920444247880b170a35f45b9471186821a741d582a30f9e00820aec34102ba0d6a0e8c69d06821f3a0aec3410e220eb41c0837b074a0a8c4a6815d00160d041d683a7074a0a8c0d5869d022223d446881d11aae3e520e8c1d1242923d647a901f12ed05761a08711075a0e9c1d282a3070205740058341075a0e94151869d1aae17ac2b7880a82bb25341c0837b0f3e002c08881ab03a205724a6c38106f62bac579894d20522e22575c37b0702002c5548aeb06821a746abc7cf1e252bae247880a95532e14576902912951c461bd8aa90f921c42554c37b0f922baa388caa91aae1c4446883d48e2317ac1ea8da10e21355e3cf83d49553240c1ea8aa90bd60c146d088fa920725fc182890295d735546ab8af315d637345764d57a0521a845eb8fa7171135564a6894b2456249a6a6c20f040e27a26a3d401126d0de621b83789a6f2c74695820f13d134d61b88529083e2eaa698c98d048234be22a905a9a57253c58e89c4995309fc9a34c97969e50045894c33972e0ef451547538ea6313251dca3b0eca2d2489b8bfd0bce2fe254aca9d152929e635d82ce8bc344ec2f045a184e229e208ac5a1022930965f38a43169e2c4c7e48b7a95372a6c1ea4c19840e2642301c45f20810dbe2ce8e330e12177200cc36f003205c430146df8dbe00821ebc02104ca0f5a36fc59d1831095e07682570dbe0cc260fcd8b04ed306e2eb81711a65306613287189827308c1828b90981b26045ee8bfb24e227ba603c989060a253a57fcaff11ed276e105897882f705ec4ed8d5497cb15cc8fd4bdf8f3e0f545c84bd980e615748154b3996720d725ebcb851dea3022174c2e91c5a03b49d94bc588e6085a5dacb61050e29625d2cba516892ece7468272975b0d1456a81c526c92ba60388ae8974b2db45828a351f922ef25d0ce81184d23b65f388ed169d2df623f8f8716fa09f24a3c693128d10c62f28430973f368441843eba076168c1f58aa6973b11fc5c9c78104f90a861508aa696fb03b4198471b97aa2fa42758ba6814317d42a98625169a0d6c1a186930e3602825a6d42505912d26a108be896730d0c10b42e980e638b4174827896672f2c0d789d8842f09f410b827893ab1a744ea86191dad2c76104820717152c0e2f28988960317ac3b24aff92f2082c4a742e985d20cc2577cb4517561c4c5b64ad5868221841f58ad495d30cb413e4ae590c21a52570c84b18152b563488aa710c124d634e8555126a241c3e74ac78a0e37ea562cf8708f12aae59e89f91806357c5b44aa7892e3f52552caa5182d280e2aa842d1405184e2d18612940f281c5de4aa597aa2ec460580cf18212a864258980953b26145f1854d18212a5e56389888337257c72a819a952b27d44c28be324e22ffa546cbbf184630a437a8be894172efc5058c231483107c5f44a3b8bd617a44bd8bd7226e2fd2516c59d02d528664fc8be9180626246e98c1694172fa46968c029407116c23e437b86f6280c0388c74940f2f9c61380cf1841280e1bd827d06520dec63a49ff858e0b3c30d949a832b06542a349fd806a11424f8c69d026605141ac89eb91ae1a520bdcad502f605d473549e78b3a278a4f2c6150cf1278e8f28ebd00590dbe75a836f1d5d14d66cc8db1056236a206bc0d70a69208601e82a31041276e9838d6e926b218449a49d78ae613424eac4970b35274e30d91d2939f1a4430642f385e60a924e6c0a30c190406026810081431894050414f8052007c0a749c78f2e0d82435c69d02220d6443549c3817e088a4d8c62308663b9a050c361027e1bf434e85531d820b2405080bf293525263118dee928f1a4420b49359e260d72476c2871485236617686508fc33bac173c2e706c11d4e4f681af17f1123e4a385510a9e2dc20d4c59303522c9424787530fc2270c46c47e18ea6164c0d48b25053e26c40b2924f0dda2c3a3a9c59303522c9424787530fc223b446ccb0f0a9614723f0c7530352164c578829f13622c9410580170fc2286486486ab16721a7c4388b328fc306a42c9829f0ea62c944d88165249e2c3c00b89348ea706a42c9848f165a1d4c00b8b01164a1c7c58781430a261564299841908211d4e0d48593002e2c045928b2d0e3e2c3c24781650a2615643a9429f8b2606a4592848f002e421414f8b0e8e930bdc3664553938e3bac1ad813f129106a63a485530b26005c0d4851c8aa71f843a485530b26005c35786ab0d3e486c83147e18e92164c24780170a3a20c44368e81240e1aac20c89cf1b724d5a3a4c6ed0aa71d242c9801711b214743f085530b26005c0d4c6ab0d3e06a22a9c86d0d5619ec33f869f06a2418c9f388710fda154c315865f0bf60c5c1588a1291b31d2424788d911db050c40e48d9802e123c2c98749210a273447688d9240e29b453389932626)))) (q (q (ReplayFast.packedGroup 6 0x9dc9e8846b1ad219e2435cbad1a6a4ad2266c3e10da235f420481110d2a14142668ec904de098c43585491e5a1202435c5251759146e06b8383021e0a9409981450c2621bc1bd83810c9a2a844358aa50a36083c0518d5690d72a5c54e8901060a28ec1078d871762033c5ea451b954a21ac9d7440f8a3641ca152c381054a1b4406b837b06be0d0c1a28749038a103c022905e8e670cb4061440f8da207ac6d386c322121cca152c383021e184c437837b07021934550839f054a355c5d2820f1aa2294c3da8b5a873f27c41078c1115c2305a152c37b021e0e0c309886f0c9a2a8410080d707020d7c3488343068a103c0228aef0d760a94060839e95df1d240e2827703da1b0c0604aa187aa2d7c711464d8c9a2e624f8c98915422612207c69d0d261a441a28da70d863b5c0e290551d86103c0f5486f81ae0dec2dc8133028a0d648c488d713e221bc71784cd0d7635f476482631ab116e6130835f0d220d142dc86c31c61184e27980d787020e0c087837b0d3a364c06b86131b7e1b441f08aef0ba6256c3a4804720bd2bbe6d18d5f1b4635341ea8bad174a35445778df49b47368c4a74dbf8706035c309810f06f60e046df8dae967f2cfc50c461381ae0e0434e85131b9a0d9c2a1861306b204dc0a586950aaa3ce40ca802d155e08f413b807108d622543394dcd8706043c1bd83810c2604445758b3f16b9370e20c90b881af035c8538579264d035e087838323120dec1c08d5701ae36fe6df8b3f13f2388c8408c169b7f27145bd811d16b927ae5218ba70106276206bc69d0a26035c1ac8137029627aa54aca95154935de32a85f883d30c840f44d5195c62cc450e8b1f1aee2cea5d6cb1317ce290c7e48b4e94ff0c843108f6b00b60b4453f42a586be1a4400586bb0d7a18341528bac94f3399c6a844578b4211ec22b8781058d213613885a109ca29e4426474984d21c543a44db19d7627fa577c11d00061c4c0418aee877b26444fb89f5077a27ba6d7c98912b226144b380cf130136a61d78a229b4728ac4e28b6d1fc22dea6b7cd6f1721364e643911f014a029c13b80bf1cb1363631691f10cba42bc38d84a524fa2ec242ecd871b1907a642e862103d20b3a5d0ca070b122e84a338d351be62e9a6c6d2b517b9361e5ee854d18152e868f88ba098672e645c88c331729150e34e8543223a0d148394d7da04242ac3664d6f97f627bc5b08d411661357e4bc88f7147642026acc3cd1bb9355e4a2890b126e253c7e489869aab2e0c6e88b7a93b735240eb8d4d13b535264de9401136930664e28b41170634ac8484b87938a253c5c18b7b1ba62e2a5aecb5d14552cfe5c385e2952b160c86481b8951b2a3454a8c19167e193260cca351486033c52c45e3860a178c1ea4b3f967e40325ebc65d141a06e25c4c305170f2e1c5af4aeb93f22da44c48aeb17312e1e6a68a3a8c9b19345c84b5f87aa432451183af14392d764e28b6d1a563a7a389ca2b1446242c4c8871314912cfe8688d4d21912bae3898c029557388c555464d972a2db40678b7a854b007c00e864d054a2b7e24c861095530bc402ec60d00ba183a542c6a3067637ea51dc945075e24da2f1cc191215043e1bd81a92812043a0cdc591144206fa087c10f033616442f18a218622030a2f1c10f033616441bd81a90bc647820cdc10f0336362c1bd810f035209d437991e0932f271c4bbc047042d24d60a58934929b3ebc0ef8362920709ac8f0419b8336043c6c5810f06f606a43a9c61b059e478404885e3852e030a0cdc10f06f606a430d87530336190c3688321132e19d20e8c7d700920d8a0cdc3810bc6240c0cd85e303a1240e3a9837b017a06a2468c61b169a4d2430847538c260e042f1819b1509184e85d835f0d263cca0b8cd491d06361c0b88ecc882b4cbc02491a7082a1322087c10f0bc70dec206d189035105766f28e90821f043c1bd848e8293469c264410f821e0dec0d486a502921d4c0a6815d07d623442a4879f0d563e6c81d807308b62df20a6c37b0c96167444d903b0bc600ac206861320ce0532468c37b03521a940a4815d021e1d4c1f58a848ea71d4c1bd81a90c96167435281490bba226e2ce864b0e1218342e793288ea70dec0d486a5029205743a947af965e17a4595475383a21e7c35286ab023e097c3d793cf106217a43a947af8bd6179ca108c0f17fa4fcc2908d7c8f3f1a7c350906284bf226c2f585e9171905760878e970dda043c9df815c823f2d7408f415d86f606a4352814902e607440ae8aa91aaa154472a8b8682bb057412f87af0f3e51241ea8551075e2c823d7cb011caa17ac388c551181d097e3558da10d3e2c8c2a8893082bb057448488d082bb1aac6d0869f15bd043e1bd81a902ba097c368810f0aea1eba087c37b0352097c30a864302ba1a9434e81490836144c1f080bd27ba096c31c8f27038614f408789cc84bf0dec352815d12061c440d481490a9206a434e8513017a3ef47e686c31d86097c76b40bd8a261a741ac81370179240e1bd81a90d4a05243888902921317ac08f4903835205cc0e848f5a02a3edc35647118dda05761bd815d091f0d9c0d4415d86f606a438883810d4a05240ae895f03521ab434f86a106de2caa0aec381091e1c441bd81a90d4a0524356815d06df192c1b747118702123c38848d1927a) (q (ReplayFast.packedGroup 6 0x2ae05c806d021e0dec055835b06661a441a1815701ae154c2fa859b1ade189c555810d0a1a13cc8f8841900e6157422d936b08f2125c9a68756821b2d945718b4f16a6161c351912081af02e40ab835b0686265c1b040ab84e6133409f806d021e0dec05c810d1556146c34986910686275461980d709e647c42f2841900e60854055811d090639b452f451b81720d6a286cd55138904361ad89b10219133605c8360880b2e445ca884b173109ce1208272877b26046c38c0c823b043c088806d141a13cc316835b15aa0ef45b38c0128ae3052086c6230d2246cc43040b986f6043403686270702043c202816b0172357c6a4811d192d10161bd810d00da189c1c0810f0c720d7c088816b983205ac4ed839f85f6492a1bec9f718022f9c9388986852f15cc1fa410d86f609041c0810f170e043c0368381052e1b4442d82fb02190d763688d7d0f62150a097c10d025d0a5e120838104e7043c1bd8261967e27145a08d2b170602e484842418dda01b20f4c63b00d904be4e2894f16f649c45c140b9938a253c08e8b7a80db02e437e812f00da02e41b0835b1a9e05141a1903b120e116c5e2849d128d04be05c869d03d204bc1f041e980da02e41ad836106d604440a2871d00da02e474b810f06f646244838549154a36bc2668243041e160c69a871a83a30e7c550412f94fe0d6a036c0b90dfa01b2050c43d0b7d01b605c806d06b60d0c1b080a100e604fc6c582730de61d2435d8b4c814301b409780b902ae02840f48360814302843f0415786c20d6c9df814b125904be05c806d06b61a4446886f3052e04bc0398d6104e504be03680b906b61a4446886f306c204bc1a1869d029e37b413c412f86864efc49a406d80da055c097869d07c2074405c81e900e6157409f8405155e1404796827b05ea293a0f4c69d12b6174c4bb406d825e1a741f0849d01720dec0368ae917b101b61ae8b390d220d0c1a2806d005a241c5e2936a82af055c0a1814b01721554483835a82af02e40ab41d18da202e430e946f169504be05c871d021e04bc120837b03d207446198bad174a107c13081110a4e141c27991f11805098605c8360848307a405c850d0482174c10b80470f2d09061ae8b3904c21a4c1a2847308ce291210ac74904e623641dd86cc83d3043c097837b01720df461981570222050c3898b8915d5055e2aa8513209a14ca097c37b0172043c309918917461d0c039855d1ade19342798215027e49840ab812f0bca09042028b7d08c607a2097c37b021e184c5d180b923121d0c2ae8d6f0c9a13cc10a812f027e028c0398e7108320a945eb862b0ace069c3a986bb139a166c015851a8ea71b342a28ac50799159e2b387630d9a26dc777421580e60dec10a8d3d206209f23a1c61323122e8c1bd810f167e1332309c0b90d3a4efc289855506c204dc0a587230146116c5724543879a111228dc6f3176513ce5b2838393ea2ffc6a08b36854b29045df4241a8ce412c2f28a4083d3300c4fc8bbf14c22da404181af1c15077e5b083af166107466108c23183a07449a340d781ae2e420e8cbb51841035e5988c21017b2d847e48a588173035c05c8341001602f40e8874303fa030c1e5907e83a30a641d581df1b160b1a05ec0d701720d040058995131a1d0c14a81fd018502e60878383017a035c1c0837b048202e40f4869106860d6453f849d09e613340e88271054a146c2a18613058e025c136890708e64daa309c33304fe19b41cd86bd2665150e5b28b4516ce2d3c2f28b9a854b2edc4c08c0b184613ac6c38f6283a3035c05e81e90686362c0e841e986f60e041208383021e035c05e80b906be3d0c0f484cd0222090c28d82a512b2261406789668a372efc5f48a97258e300a152c243140e0a9454e85e51b190a965528ba1041e3be2121c85d13010906087838307020dec121835f0222090417d810d1831090606b835f017a0e0434e82410d2a41c42898c9b1bda0742120c2a50b42139412082cf0d7619b2152c1d1047a09da121c10f017a0e0c06b886507020dec3488343109a12749ff822503a20bec0868b9917222e545b68b83172e34ac2f2848b1ef107463b382770d761d2205ec0d7017a0d04005894d03a104366af8d4d07b102f606b869d054a0d643e780bd06b20514099802101460a6c4818242817b043c06b91890706186c15280bd02220e041bd84cd13b605ac03e82fb02190a9606b83810706043c1bd869d06be29fc1528d8b0ea50a9634886932312186c46886f3052e36c417d816b17322e445ca8b6d171613ac2f2866282d735246af8b1d07b1035e06b834107021a74152816b007a0766698933f0ba634ba0b5c3670d3a0dec08783830702035c1a082a5017a1f3c8c4851b028a04cc01080a310420a8c38c83cb075609ac13781df03b21934061816b01de18ac2718543152e4c2c4804543954a3d8c6d7451b86f6043c1c18381054a02f48c48111151a36bc5ae8d4d0a362a5c54e85e51b0d146e54a8a0a854b002c06b41958f52030a06bc69d054a0d64309886f0812035c0a2811107020e0c087837b0a360f84266886b032a15240228ff3090113365c8894f16da2dec5c193851715065628d869d07c2035c15281330da207141c0886f0a860d64309814502220e0c087837b099a1a3c43585491e7206540108aaf047a) (ReplayFast.packedGroup 6 0x176423f400f863a04cc22f800f02e6205c15682c70b4216d20b0c36102c1105e325872b1bee1b320b0c457077a404c0b080170bd6085e2138f9482c3115c1de85490da605841e386cd0c964cb48a49017238d058622b83bd2026105c10b855102e6058220bc549001614c420c81731d0205921dec41708c2005c30d83bc88c3115c20b840508c215446d08e551261105e00581e908f2005c2f585e706ce105a23cc36108f2115a205c587081511e6230845d0aa239e42b6446184c21aaa0b0cda111f6239c49281611265085e73c821688bb002c1ef43eb870a38f46f883eb07e510161c2840488af07a4357801706ce502422ac5eb202a43b2220c3351b2e0ddc088942e885f26642178eab123510be4b889e1289e2aea213c5490a26471c2db81071d1d105e7298b35081b49cc52d440b849a16c2202c31d04fa09d42728abe801f09d413e84e5001d0fae409880287bf428435543d792fe27b45648d9d165d0ef618e91d3084e0b221c0c5a50e31013e00e804e86fb167426342a18b460a821bdc69b17c90de636c88a686e3168c55340338a2a00ca03fc51300fd0016002819a86d7002c9fd4361870a1eaa024c3cf12e50096024802486bf071c4874345868a30221adc7d70036007c1ac869103823eba1acc499015d0d164f6924f17b50d0e9b1816486831b6440342f985f20fc2133c51304cd0cb610d83f2826b1a3c09a93ec863f1554050429f8aea006c0a38da683d307a49a1829e85d34bd490342e78da60db214fc29f0c4a077c79e811c853f09040f49189053e077c34c803d023a1abc2ca85490a223cf422f81b7038a086c6b480db1ce90b96220842f110109ce092920684cf158c63342618d3e1a845914243878e111210bcda1142507a62068a4b03d215241219189081a002c0ef8da10a220e14039827d04c21fb410b801d004e013ca31926f07be3e2a130c27912c22e72121c1e90a920282120c1df1b41089e0d78ab6842b0a7420541e98d5e077e8c4801683b3020c52141d1908e11fa0d3c96f091625620d1c01503d60e84366419b8ab23f320b5c4e50f16068a0abcbb717f6122c610414f96da2e5c2458b82829b0a1c6a18e110bf5052e2a88ed2828b188424f413f827e111208ec11d0d5d04fe7258542826f08fc33641338da60f2494c411d8f3e1aaa08ac54f1275043e5d88ba70a9a2562080c621062a0bc416440d788ba28b2066c4450c860f2479691aa81733d6c76f81751b3102ae60589ef04162e42036c6d309520fc2005cba301560d04036869d01f202e406681150042002a066c69d00da02ac1a080f90172002c36f803c81731a7403680ab068202e407c810f06f60334088914d131a035c9f38115052a3c4c080868f018611542c883a708120eb45ef845f238e01c423d854909c615f408e812f97aa107c5d8411d8a5215f45ea4101822a03e408086951bda117c29c847c81af02ac1a0869d00da02e4a0481d8819b002c05540b98f9202ae5d180ab070202e46c58e2c81730dec036903301560e0417440ab817201b4087837b025e044408e835b0d261a441a180ab01ae04cc81d80cd0d0e118439085490bb612743158417083211cc13e82fb0a522fa438d8660826704bc08e80b906b6035c1bd806d0d2202ac1a186930d3a053c4e382e71bda0124133845f13fe500c23d831f0ed6140a08ec12f0222043c05c806d06f61a7406b811d029a40ec07c86870a9230941b88b1f16a62e0c5248fc91801047608780d7023904be05c8360823b0dec036903304c1035e05c870100d902e6036810f06f61a7405c835901f2035c097811d27ce044481985d302d6117c313861b0bc2102422b412f821e035c34e806d01f20dec8198261023b04cc0a283d681af01b434e8513026e052c97586e4817301b405c835f0d22035c22f93772316193c13588ef001d035e05c835f06861a441bd806d206604749f3810f14320ef422f860326ee500c2f0918b0a92193c135800f025e0df485f807d0b12030c07085bb083216bc32d84b30afa2ec205cc37b021e01b4819811d04c20d7c199813f0172055c61280d70c06152469490d50aee2e946e793511b95055e1bd809900d904fe036921b0b71047641a806c821b35fc32b8fb4819b01b43258e4d06b502e652c810d182502ae84e86470b9e177204cc89b123d01b65d1806d215201b4055819b00da02ac04c803d06821a7430c87cf0dd2002c17281330042208415186c7139902ae0f48099068201b434e80ab0f92189c2c8800b01721bb44ad809b14420b3a05cc29d131902ae04c87c9021e0dec1208b87021e02641bd800b015611548c240ab875a178c54d409980da02ac0cd80ab06d602e40f4837b00da02ac49c8099021e055c0888d571866033408e8685027d055e0f4837b013201b405589390172043c1af83331aae03366198aa1041e2ca46088c1526a238a204cc06d015624e405c810f06f61a740cd83eb0702462408e809902220514099835901461a54282813f129e2e2c0668b7a827f2a84121813f0a4a149c48085ad152e0c148068a3b0af6495c3da8b28827f2d3c58987b51485026604c835e823b074420240d796d229847118d43185502662bb834515aa02646d340b980da0de4055c06d01561b4405c837b01ae216c27d80730aba0cb423f82270a8a069a086c1df1721))) (q (ReplayFast.packedGroup 6 0x17ac2d4849f0952085c38887648953036c00b8455a812115224fc105090f0e143698fc5227d11562d4845488f31bb47ca444d8b5230f422a442f837a04b40f6440da4760712202c6d3078e0d9407a432d863a0cb21f5c0ff245d0f7e44e8e16870304e49ca42618d5e1a944808e790297258c2a78cf681b71abc0a580da82cf1a94566816682970414369831d065a052c2ba82610aa21aac72a86a1209224c2130c1050aea1aac824826082970414369831d065a15ba08ac14b022a2d1a06dc0db020a1abc73c8381210a3954829890487031b4c352890106bb231c19640db8d5e04146d0886d14da421406d432d870a0cb2113d1310eb6448a0e9c3eb1101045e1ae88b0820b002c0e981050352001404d8381044e074c0d48117089a50242f385eb08190e060e981a9022e11342024379849a0ae2082c105044e045c00281d303521134a0485e70bd61a942d480e716c61cdc5808d97022204946eb8b48844f045c2d485eb000a074c0d4842f0701041608b85e70bd6074c0d4800506f204142178226820b041453a43798352267c3ea899a84e70354902422795222a041138c4c822f36840e983df1cf206a4002811708f2026c139837881370a741b1809b012a0dc42fe88a286f339e41bc8a0e88f3074c0d4898b00c612544d74117889a074c1ef8117090e00140d4861906f2481c09289a3160e06bc355912f08f24d5a243c005240e104440581110a4210642a48c511351045e0028117136636ac1bc8b1087bf11340e981a9000a299453a848714c6127c4fd806307bd127e4c990c9041629b2243c9930c3229ac35581af0cfe42841cd847984fe505a230c33307cd040622281010799115e14e837125c63adc1d486650f0911360e98005088310bc0d443eb8546228a0e9c00b03a50e06a0490ec83a700141c080170c321b4c6f785a90bd6001400b842f2812074c1f5442f8c864a021f5c5e70bd628c45fe89f323fe2f821c0c3451b421abc1b0851086f315cc1f543458dda0012141c64306f2280212fc4190335074e2e3855106c21d9208bc3372185036e2a8890c800b00140f4811701b606a4352842f2812412a06dc11703d2036c6d08afc827f1b444f2411f868e0e0208bc00b0506097c1a281d301b607a4002811706b6186c09f8441089a3684a009409023d11365908b2f08f22742220c9ad280226e208bc1d301b607a434d84570882045c50a8da1089a295c2f4940914a9110622b80db03d21a6c1058b211b421134091cc090bd2110208bc0830d36075c0888123022e046c230844d08f243240418c09119623344bf819b17f2106492e84b32102121c24284ed076e0ed47f78245218d11e6a0487ae88c30f5486483ad088a3684597445781b607a434d89ad1b4207a4226940901cd0d160e9825f01b607a434d8a6f068a368422694091ca5113630a864318d20f821a2c1e901b60d6c53e899914de31340d78ab084bf097c141c0050351097e0f4800501b6097c141842f068a17a422094091db11106a048c04885f18543218c69027d097e21781e901b6097a217c1e901b613ba20bd0750d55097e12f92891b422c2a12fd08f0d5d074e0058005035200140f481d306b6105c09f817304bd105e00281e901b6110420b842e83a707a406d8005170a10bc4df8a8b0882289c20b8aed1b2e2a2c57683350d42020c0b688690222048c08b819b08322dfc80a925d219e121c275857b1fde2e3c0e982450faa470c75c85c31719105e545869b240e04440ad86c30d7a105c24a8b8c885f00140f480db137e2a2c4a5811b085d110600581e9000a036c4df8b7315160494217c00503d2036c93c44279e5a3dfa1f5c6af0822381490343e79d6e4234712418d950e39e451240db800a06a435283e7031a036ca048bb881b7063400580db1b422bec4d3924f0822481c57b84190222046c0cd8928831b00141f3800b035207a41f585eb0bce109c220818d085e49cc226845706b642041d781731211115ea048a5a889b17ac4c7861b06b650044dd442f8bd607a42e39273085e29420c6c441000a002c2f581e9084e06a48768b271366493c860818d085e286a0c6cb271366082c00281a9055e093495f80830a92085c71b8e1d1c2a144c0c6844c8883001400585eb03d2109c0d4825f15e649cc514842f86b605ca213c1a9080b502451843eb9b420f9c0028411083e106400581a907d6101490381111caa109c08d9409161a066c4984427a81226ba202c00b14ea29b44c9820b270e152429883de87d729944d28ae7240e046c088819b124d0f9e002848e87af4a5c02d410583521f5453840db9b42299a007c25906e500161b081e9001e0014809813300160f5c2a4895f0d3641242db845f0a26471c3619403118e030c0828107002e036c82c8da123a6526c0328a1487af0f5c356867f0d42109c1f38352800b0fac1c281e9001e002c83a842f0a92415c0028e530f5e01cc13c8259088100160f4800f07d6101421790570d4e36844188afd142a2cac4d68b2f09d63c3498690cf165a120c20c8004885f07a40079075085e1aa480a87ae885f415c1f54427885e2a621f5c1e9001e41d447a83eb0d5651242a88ef087d741d41dec6ab02c30d9c00b400f877a04cc3698161063a0fac1de816108ae1524007831d02661b4c1e386cd07e21d4411180e303fa) (q (ReplayFast.packedGroup 6 0xe7445842e185320a8c01e41bf87a60bec0df417582ea05645ca8b3705c21b0ca0042e182b22e540058ad105c22cdc189c3af02e305c41ea42e182b20e0c5ca425f875a1b34315858107a2198211dc6bd0d760244a0d947083bf0f4c27c82fb04fe4f120cdd2371d4e43120baca5d00162b440ac8b9522161ed459b41718402089a0acc171033605d45b2815903be0a5418983a90476076e0ed82c6847705640ef831302ea377c5b241df8336056436980f4833705d41e38b6482eb002c56886d302b205d44fa8b371b3a261478b800b15a205d44fa9123035e2ffa0bac0b902b205d431286d305ce2f8c6088bff1ae2261410d819b075a0fc49bf8313231237720cdc15902ea18941738be318222ffc6b889850436066c614937f07923cb4147419b966e05640ba862505ce2f8c6088bff1ae2261410d85f517760cec27583530222448c27c81ab04fe07ac164807d05f612bc33084830bee02ec6134175833626140058ad102e22ffc0ac81750c360b9c5f18d711821066e0cd817193ea002c5688b371b3a05c20cdc6d3065a05620bac175183a309c0cd8c2917fe05643698fed1776122c2c485ff04fe0c7460887931c76106403e8d850981066e0ac8bff0c420c9459b833b05ce27d40d792f70735056605c819b02b227d459b8d9d20ae26120cdc19b02b227d46088a5d166e30a40ef8bbb010613ac0058ad1066a0b844c2823b183a25a41aa811104be12ca170c11b0412075a11dcb3702b230440cd8c2903be2eec275800b15a229744fa8bbb010612cc20c8d9d05c226120efc19b02b227d459b800b15a210dc6ce89ab1309066e05c815902f714946cb8b3682b305640bacbe300162b4459b8bc102e30d844c2415994ba002c5688b3702b246242ba8a5d00162b440b88bbb18222cdc613803d16ca0a1c89781ab1b2e49cc0888c1d214e174c0f68c290a9208049c3417194ba02e459b85f502b349cc60e41558832066c4c240b980162b42045c9b5024a2c4a027c0b90116002c0178ad1009e022c0aa800b0c762a7c0ac8ad70da21d220acc00b231205942c5862d0016022c0278a932312059413581590bf6282413f86250591056698584eb15850556005918902ca162c5498239047608f486d8e2f14122b5c181862d0bf60f4c94190928173022c00580b9005e036e2768aca81731b44135885b00161b4402780b9071a1d24131823b047a157453987ff084d02e636886971e121d2429c9098811709ac005845d002e077c02d8e52809f013c24f85450b8d013e3798387070a09ac005804f0116282406d83e902aa05642eb92c9017e02e20acc26b070a013c06d80dd07d202e20aac00b04de09ac1c28387009e022c06d83e91412248c379815902aa05c406e80b99f160bdc05c822282e3306c0aec4fb02b905560058f8b05ee1d2405c801d27c902e67c5821d149e02e206dc6d307e102e66508ddc81170e1c0058ad114ee1a8c379826b04b223c43a291e115ae171c0b2858709da18b42e8404f870e002c1c289230de609bc1ee8715003a009c11d823d223a013c50490db11e2171c276817b14e6054a027c3850e2a009c88e83dd070e002c49186f3079e09ac137804f017214d40ba864e809f0eb41c3800b14ee096404583850e2a009c88e823d003a0f741c3800b124609ac13780db009e38bc56b843d02a6154c0b8846f0cb629e40aa40db80160e1c53b83ad15a21a8c12c85c706e6002c06d8a7706760f1c54141758c9a05d429a45c7870e002c56590a10b8e1aaa327cef327ee3bf22e3c00b04d6005c72986430b8d19366c88f5b1eca4fdc7b046398a36282218dc31b0c2708740614147828e1fba2e3c6d90b8d180e35b905522dd17d634c86d32635111e223866b26a908563128597042a19aa2b3c11b04124242288c5670a222c4c2a68b288bc707cc0f780ff27a5174e2ba82851d8a145c71842a9807a0aa22e7c49f0351171e30a86708b7f3a0420c87c48b7b3ebc34880ae88534bcc21488f08b730e1485244318c5a10c22d8c513086a1124618459b849a166a2d0c1ab1cd1166e0058a768b2b242c14389448adf117c391456d92462b0c2a68aac8acf144449b455981b2428c8bf82af094601122a9cd531bf2154c3cd817d1ab5154e6fc8ad91a89153e75f84988a8b18ec0f442dba87e242a119c05504660b6c3934543a1a2262209ac43d026a16f2286c5430c4a19ac3ab43ef8a1a0fba2a1c625258914ce34b86cf1b29027e04f801b10790296485895902a233640528ea511ed02de30e88b9016e49047be453189061842292cbe3024a27d228dca43024a2642286d19b07d913ee0018de5056e3a6a279c1bd0146025c1b144ef9322046c48541bb83761c0a23cc55508f2051c21f93ec89db2b5c2f28ad0899b08fc5a641498ae605244eb40238532008a254c68d1b290a7e04b829e892f1a4c79444799ea6231208bc68f022d11363688aaf13c904ae095849f08810fae04e8577218a0fac0f74261837a0eaa095c00b04c217ac09584790899115624b802c889b127c0d4800b08aa0982095c5a9020a002c13085eb226a04ac005844d04c3041424f826103521abc2a484a921363c9c0a3844f05361fba263d145116909863768261020a1abc89a84a9893e06a435594090f3d127e00580da842f1b4c19640db81b6058406d80170bce) (ReplayFast.packedGroup 6 0x174455e869f0d56174455e85e906ce2b022e8d4090b27164c53645c78da64c7c77f44798a2611e20e7c24d06060afc1ab81cf219116f634c8f1e8b37512c3e745619d2638446a14181801629ec56d856101e6166c56d8181202a157c5ad45618ac23c1c5aa855716b616f45ac8181101515862e88b550b8e15845ad45d18b9e17420c0c1810a92171c7848b5a8b8f164c56d41818302171c7838b548b8f06042e385d18aae2d6a2e3c5490302002c53d8adb020a365c2ba92f4830306045ad85491e1106060c0841b16a906062de8b5901e617ac0958181168516f62de8b5524da2d6c2e787d51caa2d5a2dec54524da2d6a2cdcbc11275156e50e8da9145514e64858a090242290a29acd9b13bd13b665087b287f72ae44ef8d9d163d0f6e2768a1c879b046c4f441739fde052e1ed83fb02e6248c0a58535123505ce1e6856102e50f6e1ed817382e6246a1edc1e9005e248a1cdc5971f6505ce0a589230d9e41dc0a5855b1245052e2e7849f029623e44888173124217ac48c83031016198c2bd90c882e70e6c6d0890c8297052c490839b07b61f8c0b991290d550e6e2f3853882971a9424f812b1226248c70689230bd6052c48a871f1231052e48b891909d6248c2f585130b7a052c2cd86bb0d7a367c24187931f2e0e6a2dec62b0c963e840b2459b924617ac488814b0d9a0eb4840900d11ca23e430d836c8b3336ec6e4414b802e059435586af0cfa052c37689132046245a29cc7d5123914d690d891d0d3e1aac2f485eb123a486c48d45259b3a2c1227dc9f713be122c4e541a7834e261a279c9591ac623da276c59b166107ee0fd8842892f117c2db85552715117666c8fda884f2cf42f28b30883735e40f4440f881e1baa1e2c295078a0ea2207c6ed000a103c9a18ac8881f2b0484289210aa21abc2d490531ca50fee1ed892087d34474083840e87b74a4424789231d520f3648a8919005e3d7c491901512190e6e357892281d3141c07442198aee027410c844e81b7394c06d439581a2444c01a90f681e703cc36786b101e7002c551839514720f6c1cd8063179e03cc10a8bcc81e72f5424f80f287370f6c2f98bd51612002c5518395168e0e6c5b88da1075e442c12083d507a62f3406a900b0bd60924902439b96122f5424f824117990e561f4839b16e20f345ea849f07290fa61e683db97aa005c41743cd87361b5c5b8439b805e002c55183cf17aa06a45849273072b46245e6434b86060a1c2f980170cbe0ae435586630c5e18c433d867f219217fc15d839b007635b2183cf2d101e3fda079c0f317a60c1c2f3926d17a90c1e1ca824d147239547ac862106422f545e883db25fd03ce5b88b090bca0e541288249049a47c42c38889111a0cd435191331b2e0fec07b86e10e9e0d2c5a383af1f3a0f4c1ea8375060e0724079434b869628e41c7828d268e2f441f38e250d220bec9888f0082a702fc17687d8808f03f4023818702a50f2e1e5944713010f2e2f38b02873f3e5454b41538016054a0c2c1850dfd0e7636783cd0d990e0e64086c486f31a5c3678388843318cc0f84207875e066a0bdd1c913f105d633682c882ab2f1c0aa415983522e5c59d83af16cd05560aa85990941055621c8bee8173082c1ec839f23e501260058ad1009202e40bd404982b22e5405c89f5009230a460881550a924c043768bba8093056460880b913ea2ffc34d8049172a05d45b2892b0ae62eec3f18c27091642041d6841b0c5617e40ebc6810ad105560aa8bbb02b2304405c89f5172a05d45b29081075a075c0d5901f02223c9a0ebc0330ae60e9c24b884082ab05645ca80b913ea3044098c20b2655012605c8049001605ec56841099b123e92024c159172a297408483031852002c56880b913ea055460e821902623dd40248e3e826329740058ad102b22e5408483031852055460e92390c3a4b7410c9241017227d45dd80a70106000c09881d7040e261210cc0b913ea046c05b898482ab002c56880b913ea25a41a883570d06044408d81550b6504260ac8b95017227d494a8c10817305d45b280b902b22e540848c2914ba0c0c10c8c1d00162b444b4837907a60d9613f83ad257902e60ac817516ca2e5405c8365037e0eb421d842b1df6113a1b2c365184e2eec05c841907390d96608810918522eec05c841906c902e60848c29182202e45dd83830796309c1b2c3650f250f2e05c838317760e760848c29182205d45b2839d015e13cc2de439d89061e4a1c1c219183a207c8b54219982204246148219177613ac0ba8b65231200f41c1827f184e2ffc245935b1b1e17fa10cc17516ca462410c438382ea2d948c4803d089e05641ce8b9524a20e0a1cec17516ca462401e862524b50e0e5dd810902ea2d948c4803d1852309c60883a50d222ffc24580b50f250d962458bfe843300f405cc0b902b22e543e08b36821305d45b28219183a0424439803c82131b440ba8b6504323074834861d0d32165c3218355021108660058ad10da205d45b28365166e08641c487e324e6297210cc00b15a205d45b28365088a2cdc19a83cb18221b444038be302b22e5434486c124fa22c44c283a104324d721b2c17516ca0e0c60886d1100e2f8c0058ad1007a4df44c2836500dd0e0e0ba8b650da2201c5f1868d07122eec1aa8c2707c62ffa1aac691088a))))) (q (q (q (ReplayFast.packedGroup 6 0x7342a8814b0a961aac3508105210a29a20e6c49f0016164c2478e791caa005c2f59409181d05ae69389d882d331f463886591905053e1ab910b128a04845a741378d4e164a080c00b0b3501fe36987a9113a030c10f8dde80db18ac7dc401b8a261a6c376855502d209b420c843d087e002c00d90530b6e15bc824849708be009c36186bd22921b7c08384b913ce1ac42c287a300fe06a4036407fa0b2227409b82cb09ca16d2036c1bb044a171c7b48f151d0a055c0a784fb032216bc11f83d9039a196c259401b80da0404136843f085a1bb4289869b0da601fc36184cd0e9200b400d81fd0e21006e376807f00da09b421f842d087a1a6c013801b02d501fe08086d300da002c136843f087a05a434d83f500b218fa036c1010d6a0404136800b005e01b424f831d0092144c2aa82850222106473885e500fe099a036c10100da186c017800b04da10f40b485550dda144c34d82e7208603342e982eb000a302c4f7820904f10bae1e58417130109e656589ef17f62d84175909080db040418e81010da609b421e81690aaa144c34d83e90a8e118c2338279069e0fc40368091112d0d3e2898555050a1a6c08086d31a76079409b82c684f309b42aa85130d3605a421e810104f20fa42a384670da6002c21f84190dda1b941a7863f0aa6270c1ee8ddc869f040428986d304da05a4376869b07de0fcc37183c90f2227fa13cc1010da61884a0e8a00820309e447586ed04f209b421e8621087e10b4289869b069e1af41e08101026e2d321e0c62110861f8c2d38694869f188434d8f7684f31bb413c834f020a06a40c38478869f09e4017800b04da10f420c816900920d3c8f88b3d1ce21a0c6cb434fa3e2197a13cc02f02d209b421e800b0aaa144c13c8acb13022cc419a835305d7044408d828513dd09e613c82ada0ea30241e08c0484f341d4356855107961aaa136c4c10d7a1ac40b484590dda207c1368279044a00142e381bb1eae4b9419082250376171c7b38f6d079616b433f829b80162cc46ce8aca84f30c74136c4c10d86207c37690b90aaa0b3c272834e84cf2b4c32f423f93962a7c292895882d301cc501823f02d2130484280730d8609b485c8267132a1d9a136c1690b561bb41908780847f08fc190816921721bb40c38c3704ce4dac26086c304da181c164426d82d208fc79184c0830f00ac0c3423f82d215543768513047e061c633423f82d21554376845b08ed05a62898775210a1bb421681690c3608fc136852d030e1c8413c87911a7a130c16742798aaa3fea0c3c61b0b4a061a136c1690c3610b42898775210a1bb47f2829b169908fe11f81690d7a16e410f8710847f05a430d869b2085061e14d8ade82d71b0c0b58b4c82d310b4289877502d2050c13641698aaa144c0c381690d36151c84c8467183d061e84285550dda05a428987750d3608fc84c8b4d0d860fd49fa818704f105a62168fe505d610b42898775210a1bb4361852d169a1c6c0b4816b8d861d5c15680bf098905a60b485130eea42143768555108205ac1ddcd8b059d0bae84286ed085a10f428987750d360eec22f850b05d60d8478742eba332030c17582f1058d142e00d81c10a150eee8428555085a144c3ba854702d248641dd850b805a210ca0343bb8a261554364854700161dd484286ed0d3604dc5a686c307ea4fd4827850b1e1e0eec55a450b913a142a390c16900591ad636c86b48e3742e421f802c8b4f169c00e84cc8dab1b544e5434f869e1202323c46708e64e2a2e3cd3715fd15b666c83568047008c01e424f8b9e257a0e8c03d19b2365a0dfc54908be06fc369813320b2074407a876c83a3117c2a4803d0eda4cb20dfc6931c0d043e08781d10b8e24da087c96f08be0eb438d9403049e261c08786472746030a087c979129e259c2838c07120242049dd81bf2046043a0e8c96f12ce117ca0189870a0e002c0e886bd0ada14446cb811119b220ac86a41d188be152436692991dfe01c481181d1021d171e005856d066a259c38d8f8b118e171c6d593ba8e3704cc2a4845f280625e444b807108fa1c5c0e884190a02043c0d38793073d1c6605f832f1e5a04fa389c6d306524c7a388cca10349051e76284d51d92051a380cc730d891086210895e89df13bc50446fda4b2164a375d10b05d11b964aa897f12e225ac99c897c8dbf041c8f2401b804e006c83788d48dab256454f8bab1a962d12359c2c7227609da354c00b0cbd1a9e89881808d1b15d42c0857d040215240f98ec50d0f01f4a0246838796002c06d81210cf6046c08886830842039a341c4210cff3c144f7467b969250a4a1843cb8796260c4bd85fd8bd60122221c5fd07490e763f98aa90739105689181c922610e36275825f07a50d7e00585e281030b4c117808085d300bc08a41bb80160e3208ac9450016052c0dd893d082a0d7c3578549022a15d4174435f882a23a4002814b0d5e481c2a481111e4e0d7a20ac0170bce17ac49f87d5128506ee4a28241124905262b981bb1e56110c25084151d660522332c3d305f64e6416446418b2e4bea2e8c6410ba1197e2078ad682cf32240e1410f82ce043a327d3ab1b0d11662aa84588c9b26740f44633824a3e9420c93ee8baf0f1c75b45d3853a0f1c1ef927503c60ea22e8c6d52742185435945938b2600bc56145938b26) (q (ReplayFast.packedGroup 6 0x10cc0e940a98152400c4c040a98212002c2d482db0152052a084cb1b00ef002c0a588f70212259c0e28989039a26040e7890b00ee0f9a0e6c1090c82259a0e2c10912ce15cc34d800b02960f3c0e2890b0736222c4c041c588ae0eb403c410991ee002c0a5810913024a2c48581b788c236aa084c00b02960494084417d822208620b7c7c1126d04066cb893681f34f9c02440c18016052c058c24d01533fbc49b407b85b6442a03cc94f0b8e0f5203ac97912b226044c3807912ce107c03a8989034e1e4a03cc981130e0d342c4801b05b60d5c2d981111b8501d64c0834d22ea0b6c3108321059e0b2403e827f1cc64ab491a4003953e26840418a08800301d4000807b00061a8435585e9281222ba001c07b00f201d400180a9107e08547f487e481530414000407b800201ec0548105107d02a603d884500ea1854768407b80ea0d9c000807b115e395403a841b119901ee000807900ea01ec0058063081e1ff49398241119901ee3ea807480f30004001807910521a84355807500f60f4c1d680a910aa42748c488af1caa214a054c001000601e441486a10d5601d41e785eb0bd2214c45793e7013101ee03a800300020bec02d8855060617ac3f38bc710a501e603c80032016002c2f8880480ef1a4c199835302221c0c12d884280eb000400183cf0351000e03b80010006127c41f86a1077a01d4000800300ee127c46640778a8a000203ac0010006127c03b807b00ea3f2c3fc407580ea01e46e2901880f720fc00087c7205222ea03bc00100ee1aac2f488af0d5a02a400b86990b3a1524149845f036d01de00086a10cfa01dc03d8571106d02a6000861704410176195805a8043488c2504003800200848c48002804306a40004003820a21a2000c2790aae002c03b807b000220546da800280030a7c000802100ba1ef46ce883280bb3dec454886324fa1efa000c00100ee01ec3ee8db50fb500862af82788007002c40840018002212400081fd0002000c400800100ee01ec03c802111be19dc45b4021800217c442c8335159e234c45b8063115e1a8c01088e31bf647c41a985050a0e106408893ed1149008631e87e28007000403b8079039a0abc01e800124e646244694001853e0084005871d0d9e000445482c506da221c93e838b0f7d0006367800b00ee01ec162836d000600046da8832800701dc03d8db51021000600186cf001600040108379058a0db403d807500f23dec3f8887524e60aec78884af11260beca29889e8043218c00582c500423dec42f40218d9e0db2006c4b71fe5000e02e87f3001a000400180210f5a002c34b8ca319420404049849880bb000c00586971946000c000800d0d960084367800b0d2e0b14374805c80431b3c34b807700ea1c246be86090c0e1fcc9ee88130826024c7018e130a821fea006c0030d9e1a5c694840d0dd2153a001c6cf0016000434b8003001a008400086cf001601dc03d80791e6235f417880a9058a3cfa054c6cb0043000400186cf00161a5c03b807b00f21fcc0108f311e8a35f41798601103611149b380c11e3a3c6479d83d10fd22024126922110d100860008267000500360f182c50d89000e367869700f601d403c8e2b111e35f400187f322d2180440d8ed6800701d403d80791c56439c44740018006000434b8533001a12740808498801b1a5c03d807500f238ac44781c51a5245a4013869500161b3c33682c50c0a0e72001c3790abe0004006800100ea0084001807b00f238ac44783a1053a223c34b807b00ea01e400586cf0fe618ac16286c503ba386c05487bf0f7240743e640a980f601d40b7817d1bfa14f4728402180021a5c03d807500f202a4715888f07460e8414e829503c23ff401086cf01f23772010c0a9000201ec03a80791c560a6401082c5077502a6000800d86c61272000c0010d9e002c133809d0d2e01dc03d8079001a15d41b6805905861274798400d80ee01e40068f7b10a244bc40a400d80ee01e4136884e8003099c0488097013a0abc054800d000202c403b807b00f20bac24e8f3105820b2c78e93e71e7616a445782550e761d64185934710f63a6445f42cb84ce025c04882eb00ee01ec03c82cb115a19dc46442cb812e024417586cf013a01dc03d8079093a3cc4161836d05950bae7d7834909d90b2e03b807b00f2370444c42678d9e078c34b82670d890a7e36b82799d5a22da136d12f1021099e00582c483fb002c41341cda25e2162016c68f0a2e14540c38359053e00b2082c12b0b9e127ca0481fd020a006c0e6826701e609b420f8afb24fe2eba136ce55181e17ac20842678b9e07f4082801b2812099c005849f0b9e04ac0e6826d04f21c7c40685e70bd62ff213cc49f0b9e04ac0e685a90d4a047633d811c84db428451886aa84cf1a942d4849f0b9e502409581fd020a0734825801b02390736321844500ba1f8c87241058b9e502408281cd025628ca082c5cf2812099c0e6800b020a3954502826d147a1c7c2f5836714b509b646e8a1684cf073472a8a4c83fb07340fe423f8832107c40f8a3683fb173ca04861b0c2a395452d922b142d07362d486a5039a07f41268e79002e0d9c808854b047e502433d423f839a07f412690110aa239e400b83670b5204142f5908520a61d920fec00b0d4a07f400b85eb06ce197a0fec6af0016) (ReplayFast.packedGroup 6 0x2ea205cc111017103e607c82b5056e334a07cccb5056632da060ce010baa0ad47c440b18d720fc48f540af98b6335c1598ce68153041c11a40a587960e7c83e864f0bca012203dcf03038500b64bc80a5131201ec4ac802d00f2069c3c984191c76006c40f84f2814b00b403d81a700f200844a7801b140202a42aa80a48153242c016898700f601e4010894f0016052c03e84f3068215d410e82e90b4207ba052c00b014a00b403c801b1216144c4c389810042253c03d895902963fe4258859508324cb47e687890a5d029603c80a50b0a22e2052c07b005a261c010894f034e3f742fc407b8dda01e603c80a90016052c03d8cd9014a0d5a03cc0a90c4e00844a7802d130e01e44c0831d0b220b2413f92350c56069203cc0a90946002c03d8cd911ee01e44b3814b0fa216a40008fa506ae36ac1fc804304620ce4416407b80f200b40d38577015e2624005814b005a01ec01e8021129e3dcc16d814e815f01ec0168987007a1654174800b0296259c89781ab268e0124054857712de02bc10081ed16de1d7c07e81030a92471a057c02d130e01ec01e859512f24d1c024810f0afd01ee03c802d00f605540d3407b8152002c04e857700f2120c27083eb0402106403584e312f201ec0168987130216242d78583021e0f2a054c079005a069a03dc9810042253c0168429130d01e603c80a9131201ec13f802d130e02bc010894f064a188436c802d0efe2c5401386710a6e45f2054c07b04fe01e401689871b824d1c07c898080f700844a7807912ce23c403d8981063a42fc16389590a8601f4731407b8042253c3a28079805a261c005814b121601e40548595056a01ea054c02d130e002c4b380a905b617fc340858b00924c1408792288153002c0a580a90dd502be6e08980815300b4005814b00f700f42b640798016052c485802d130e00844a78079007a165403d8ff90bea260203dc07b005a127203dc02d130e01e401e8595001601ec70f8e2b05b60aa4155922d0a863e1c727407b805a261c03c803d0b2a01ec7c1802d00f201ec4ac8987007a165400582db103200844a78fc70f06150a03dc03d05520aac05f933080f3242c016800b19b2054422e807b00f2029c643801f09363a541588ea280f3002c66c80a9097601e49f782da80f7002c22e890b00f602a425e84bb057a00b44c3800b232a0b6a054c00b02a2336474a80a58c760b6a03dc00b02a2336401680a5014e02fc00e801f054e126c74e407980160d5c0a5402d821200844a7800b029616a403c8937005a04541e3927505b63fba016c93700f223dc010894f0da600b44c4807b0c961b341d680af01522562057c07b0042253c369864b0d9a0eb4005814b27320df2054c00b029625e42758581226207247ce407b809200b42d483cb0016052c4c48021129e4e3c48589d300361c444b380950dea256203cc021129e0304485861b23aa1c4203bc3c707be4b8c0488ca0805b002c0a5802d12164624058402d805a00844a7800b029601dc348910b0bae045203bc021129e0c9401686d90016052c14786452216045403ac3c7112100b68c486150042253c36c800b0296260416d83251c4a1fac47882e900fa09fc016896706da23dc913896e805b00844a7802d12b21f4c147402d8042253c005802d231213fc16d402d926e002c0b940218016052c016802100f601dc0b7807480ef008400d83cf0016052c016807b11ee01e42e383d905ae01d4251897900ee259c66c918f1b6e47ca03dc96f00ee26240108621005a261c005814b00f604d44b3850710e20124792893680f7008403b8d731311008603b8989005a261c00583cf121602a44ac81a700f623dc279925d095e106427180af004225e42e382250b9247cc053923919b102be485800b13020b6c85792770e7d01ee03d802d007901ee01680a9034e261c03b89890b2a01ec43c898110e20122054c02d130e242c005814b015200f417483371476350a054c00b029600b403b89890152260430f88f70c6605244b340a9805a261c485800b02961624126807b007a23dc94583570b66259c088895c80f7242c005814b12ea0ba203bc02d130e002c0a58077130202a403d890b05b60c0c0e78fb511ee00f408a40a980ee00b40058075029501ee03d8111001602a414b8cd88153002c0b7814a80f7002c080814a80ef01dc31d895880ef00b44c3865312de128c2458e6d00924c1420c8543095900b603b807b022a02a4057918900922564005898913020f2c42591f10dea0b6c20c89670aaa0d6c2ba802d0a5d02be0578109a3122602057c59d0016052c03b80a9131201ec08a83cf0b52500c82a80af12160b6c6038365200d02a603d81150016052c0548291121621c4058c0b1130102a6024807b022a3d6403b91891216002c0a5895913020b6c7d483570832107c08890b912cd01ee005814b2312442c16d861b1a8d01de03b82e900f628ec4b788f7035e002c891814a80f701dc03d8a3b05d2002c0a583cf0336301c485407b8e6a01dc174800b0296357c337807a80ef002c1e780770aee02a44c4873502120a7416d8e39037632e2084c077015226244588689273d02a603b861912de02a44b38109038a113c48541c5860a0eb41d483a503561a442988db4821301dc005827f053a242c18182b9060a0b6c1d6866b088e))) (q (ReplayFast.packedGroup 6 0x2c8435086ab02c2048a073c361039a01740e69409093e002c83a86a50d560f2c72987af1b3a039a0e6c49f002e14741a28b9e82771b4c3d4813a83930bb417c40758da601d2094c32702510636164859f22f901e603c802f16f501e60e48b73005e2dec03c8b790bd636845734079a4da2dec0c6807903930904573418da4da2dec326810516e501e60058b7300f22dd42f3818c80f321c45b98ae7020a2dec2e887a316ee187c31093970be606a4079800b0392073403c8aad041e07446ae8b4e839b03cc9368f090a924ba44b28dcf12a107262f981a901e62dec5b581c91c322de20e4c5f3035249b45bd41c592662bc4592927d161d070e3688778834f06ac98b419b8386069c5bd800b155a0abc0cd803d169e442c3da8b12838727640d38b7b01e6082c0058aad261e2fa41ec86d105f616042718ff711422f720d3c1a714021c640d382af17ce01ec5a7800b155a0cdc50080bf1a8639a41d6831b1665069e1578be90336069c03dc6d3265a0f1c01e87a903824ae403d41a797ce1b4c0058aad055e2d3c47683371a86158429f83ad17ba01247c58f3d0c562f2c311901d174d066e0058aad162649cc8c48bdc800300047854187800215620b9c00120c1015e000805682df000441d414f8002431a0a4c00122f1051e000870e826b0004385412b80021c1a08ac0010f19043e00090f281af000437340b780021b8203bcbbd146a0a1c5a240338d763cf2010c03300ee008460186d717e22e042ab8bc91e12159493e896c80430d9c0198077016e00849368bfb00162ae43108a49049a187c5d58c0101ae002c55c86211492093460086c325b2130206bd175179500860198077016e1b449368bfb004215544418bab01ae042633c86710c923cb206bcc0100162ae436882fb064229241268fb50e7e2d4c40389de80432f2c0058ab917e63b2c5c1937d00420b4458f91c924e6277c0378a48816f292c1b3800b017221c4368926d15722fcc0248a4918022e0c2c580d7004202dc5e5810116a600f431d89df01062eaa080c3370299020e04191f481af2fcc93e90a7179502e630e80b90da20c1a05cc6d10c920c54338407781ae01dc52580b92522001205cc367093e02e206bc077093e2fe40f4800b156e1b4c2fa894913ba2fc49278bc880ef01dc06b81e9020a2fe206bc10503d200141b380b997d6005c35586af0d3e15242a58bf517861ddc9dc40778c7611040958bf88067035c019864d01ae00cc082801b17d62f0c2a587f48067035c017803300ee2d4c1e380b917e61b4c36684050c5612a45d580fb89d603de2c082010cc20bec6ef40b9878e1b4c00583fb1be200b203bc109005e1b4c05c8fed00ed02e6017810917e62eac2758337017214d47e5802c81730cdc1a98111071e1b4c05c8bcb02420cb401640b98aaa3b143438cb280ef2f2c19b83531b56044410c89de80730f1c03b9274806700bc06b8033170600e45a9861b28022c7a01ccbc717f6018c712809b0622061c13480630092179404d8bab053a47c437a8419179615540a3835a806700bc06b8109258200bc600810901ee2fec2c48b8311660944124803904fe48d42ff80331756122405c801b179502e600086310c5e2e6c20f86550cae3e9425983d307b204640fc80c9218d00ce60085890c4e02e42df809d0f7615dc2d6803302223e945e540b993be02e45e591c9163d02e63138555086e314405c8bf28067155421b8033265d00e60178109170600e45a98b1f066e0d4c08883af1aba313410084150356277c0f686c30cc900e6000802f1802042407b8bfb049209442c48b83055e0e3c58f83351b2e03ec01c85f91b8218bc318828d0e9e453c877910f1d8e040433e837306ee0edc9e1820d0e190406128858911660abc908801b1796046416f841d080500e600080491802365c07b8bfb049209445c188b3055e006c5e58bc1024a046401089df27661f042718bab1cc6122403e86e1058e1bfc17d803907b103ee2f28e710c5a39b4714865d0a3e124207bc001180222cc15785a927ce01249a38e6d163e0cd47f78d971c5200fc117825501ee100407d40d7805e035c080810f170604548c48a4917e600f498789de822b00bc52481350211043e06b8109021e052408a87f703522c5c3258da10bd22fd208ac1a90c9604520a4c7f70352052458b8da10bd250245fa41498352165c35b837f20aa500c08ac2410229043e0878545148d043e2f586ab0d422842080c02f021204040878a49026b4b0c5fd4101805e042408781350fee2dfc4558b510292040424a8bf506de0d2c5fb4149802e17a404c8bf482030c0c3fb8100826b291c50f85eb026a0cdc20883530d5e14843768a36826b28bc002823f0821043e2a28a4916a62e0c1819411163d035e084802f01ae043c09a9189007904d62a28a4913be462431d831f265a2eac0ea8bca822b487458c410f81ae043c2a28a4916a62c7c8c4831f18022f2c19b8d4317820eb49b4802c821f035c0878b5313be0cdc18f8dab1795043e2a280d7821e2fec06b8da1162d035e00b85e901ae2fd2087c49f25d9035e369864b123e500c36680d7078e1c22084c00b005e2ae4087800b002e17ac2f4810915622acc90d8602821f00bc0058ab9021e1a84535410f801600bc3558ab88213002c00b85e90c962aca080cbeb0dba) (q (ReplayFast.packedGroup 6 0x3940008cef198a11f468880d1006a019c37786f10ee643348808e610f4a346466790b701d60722072c04d189201a4000846319de331401b80d100ce1bbc37890cd22021e9466780eb19be0e542f9896101ca34942fb8d1881d733140008cef0d7e08e440980eb01c232bc1678c6321c247440e58c9c81cb0004677907b28c2128c6d28c62809b013423180371892000467780d100ce1bc439c86ef21ae44542e080690d821ae435f808f070633140008cef075a09f413b86f30e2a1c1466f822b19260ac4169828d02f248248918252809b312400086c10d721afc6778cc508fa34440688035011e11441c18d19009a0392012c1970049072666f81c58be60e520dfc4c71b4906a6616839518a905ee0008ce519ce32dc4338cc8818f000406880c718ad032e000827680d3000403480371a1231246778cc501a2032c07587510a06128c03386f122021d1c6d28c6326e634641fc842302f611a44128d1082f7000436086b90d7e1a746908521070607940128d3d032e0fb2065c00119de312466280d100d200dc65780670dee1d7413b800119de34041e882d72302032c66f8c6305de03840614149849a2a4a01bc037187e010c61a406988c600046248cef198a340468880d1006a01a43a88f8700ce128c25f86f118c644046d24069989200d40008cef05ae1b0434c86b90d361afc65781f90292136c68c804b080e12d463186db00d20e0a0a4cc49000233bc068814882c3332c3cc41538d321a5c21341478b96012209fcc790b9631b2072c6990d36101c25a844a806300c4228409d8d721d2201bc037006a32ea046c24d288900463be81468003231c00080110d7e1e8a008cd8b000217043448011013a0cc407280df08be45541358cf91876316465c8cf50076023204ec68902a5004634480ed002242b41984001918e1a5c0ca8049155e1a6434e809d01b623fc34b82fb0002179459e86a3066a2b1c60140018d2e1a6435c88cf1846302c5c8927d16621a8c19a91c913de2fec283838d027e058452c83d31b2e44cc1a8824b048a0edc08c858d0b8600041bb409d8d2e2abc34d819500920bec34c86b90d3a33f41358ccf013a057c6118acb18162e441c68bb716621a8c8e489ef17f6141c0b08a592266173450641618d2e1a6434e87c11595027667e82711892331434b8aaf0d360654024869d02c22fa432f8509182e2e6437a840b24fa2efc3a58c63167a02740bd416199fa09c434b819500920bec8f886630832138c0b041958d36024a0c8c093005905fe19b83531cd204440d5853f00923cf498286c30c46360a0b3d3e70e8a32a402440cb81960adc184415f812600bc5ee411d82be0474049816713ee05fc04983850dc62d9c005922502c905fe00581650126059c4fb802d1b3a2cea0b3c6d70239057e08e80930dae2f9a08ec00b02ca0474587815f2272365a0afc0930abe2f9a08ec00b02ca024c901800b02ca04742af88f2823b002c0b28d970abe0712049c05d2812047402e40138126186422a8269099e004ca2e4091853a186c1668091012e0bac0de84ec823b106c0ae8105055a041483a815d0d5a1a942a5811c82bb0d9c02e413d8afa04f48a3413f82be2eda02ec05d035104f6274876e8277027c6ef40f58b0e162c61040a98da616e204fc09f043e086c3698194813f006404f801b00f5027e36b805d078e0064100800b00f6027c87e828f027606fc2bf859313d203cc9a891ba813f006436983c71f1618dc03d821d01ea32140ed83c480331b5c00c80a9043e017404f802c81531b4c32586cd07ba31d204fc0190da6192c36683c70c6e04cc3a8813f040201740058711043a02a4005816d04021b5409f816700160804995815c8033027c1c3805d070a00b41f283dd0402002c38884451f1602fc071821d01ba03ac315813d00720064054927b00ba496407d8167967a36744fc40a98cbe164c9958a9e8033017400583dd1f1600b4024811103223364277869b0a26059c85a83a90d2202a48bd816b02fe2a7c001801909d650120bfc11102364e3c4e589ef0b6200620b5c3cd0b2504f60168201001604f40aecbf30302164c6a589e8827b002c10086d5005a074409e8cd9039215340b58b4e827b002c10086d5005a1a6c00d851327be075401081dd027a34cc3b1817f02b90776511899109de42420eace21270e29820e8c00b0daa15242aa81c999b24e1c5b489f92122300a073cdd5134103065b0824d1505027e073809f0c2e4b7454780c104f5027e04f831d04fa039e0718710813f17cc1e7809f018219a47e8827d04ea3e4c02287091c8e37a47df409f813e03061948710813f01741b3871d1bc219a413e8275008a1c2470080c11d0e38d202ec05d0c9a017407381c9013e10e40388161890214ec23d409f8392017407381610bea188c34c8439207a1a4404f84ca8393017407385f50da607440d280c303920d8411141d189fa039a0b0c0e71af20172073c1e900bb039c369805d02c20d7400b824f0d5d058602e849f01ce005c0a5c6ab20a641d2091c21d20d6024c895912c80bb127c0e8800b024601740b08a6f20520d840a5416182c2127c0738add0e220d8410e8713125e0eb443b82270aea2c2a0e8c0e7039b0f1c389871082c31a84091849f01ce1a9435686ab1b2e152c08894090842421433d4123893e) (ReplayFast.packedGroup 6 0x114157830b061e0b5c8434035800601cc67d8cfd0006000434c86970d361a74345818b27a603f42a391c708d642f4052403180e6000e018800300021ae435f92a1046e19c2018c00300021ae435f86790a02293a003c22d00aa1a6434b869b0d3a001c54c800d81263262003c6970d360644090811302e5000e0658007000600040068ceb198200c415886f319b500c60008003000e003468e86bf06320132006c0010006003447e8007006e00d437986990d2e1a7404e804b01b6065402480311fde054a018c1950d3a1a6434b80db00a20004a40824d221a308c32d8cd30002065434b86990d3a036c1268c230cb6195467882f70092054c134802700ce0e140188c0b060a13a41db948880cf000434c86970d361a74341888518e1012e0008cef198a0ac466f40358002000c00688fd000e1afc02583cf0de60b240268cef198a337c01a82d3189e43ac3ac404b800e1bcc00080070d7e0b24026800d198a000c47e91770dde4454025404d8d321a5c0ca8de08097000435c8cef198a337c889804b010217cc692838f05ee356201bc00104f900c634c86970d3a05245c8400d800e31240ca86970d32000461c8003188a196c611869d0d7e30d418c8508800f001c62480010006003401880070b821afc68e80671a4a1764688803708f5003601880070006013400685d91a3a3494033ccc5009700d434b869d0cb2197c16c86990d363c6c1268093184500360008003009a23f401880070b82347468892b108f6135c31587a1198a00d439686ef0de21dcc39c8e611a32012c0068cdf00ca0e548578254809b001c6244037859e331402580350e5a34648d690e88063001c0008cee802f07fc0874007802e00040038c39000633ac2e08cb729021bdc3a68036802f00040038c39000633ac06985c10d2e1a6c35f865519e21764673847b08fe135c2a487a1196e520401a86ef0de225043b991010e7233a4229804b07fe315c167800d013a09541298089010a17ac8dd81d8801b181c83240078b82000c00680070cae196c68f85d90006343423d800111fa1a6435f8cc1006a45dc4a086f11a2a4404203804b18be0b3c6d291d10946071c29580312649001e00685c10006005c16c8037000223f42e087950ee21dcc37c806722ee001c6608cc708a6176465e40178b820034001800104fa000447e8697002e00de2f781050bd9005e3c787710eb21be41869191079e05b40dd400d8b821a6c0068093188e000c622865b00021a6434b86bf0d3a17bc61187950ee630d4057850908ca0b3c620804b1cc2310a006c5230007005c001847d08be00040268003006e30e405782770d321a5c0ca8c230cae00346254037802e013400180010d321a5c34e803719da33946d980db11fe065429080491b2e054a01bc00104ee000c00b847d08be01a40018037009a1a6434b869d01b623fc0ca808d0cae0b646118f1b049a03aa046c04d0d2e1a6447f869d01b601a4001808d01d74e9c65d40d18bca17f2046c04d0d2e1a6447f869d01b601a400b800308fa023437980c71a1633540e28960818f1484898408d800600dc06880670dde445404086f3001a3382034c003006e034402680670dee1d343ae801708fa330c68385ad00d2345c065808d018e195c691896122f617cc1ca8cdc818f02cc3798cdc811b17049c185ed0cae348a034c017198601340018d070b5a00dc06880670de21d1c73d83f918c2109407084a30a0500c600281848007000c06580e108c601a40614003811a000c0758463018e03e401880c70d7e000416786990d36396c34b869d006a1cb4378910108a2316c15b91d1038e518c002863918f103e600080f8811b000c075804d08c6032c0348001094612fc063808d01f3339c4fe8cb6811b031c0468031997a00c4629408d806a1cb437786f10ed244046d28c5b0f3a136c1fe85c10b8a124c45e8c64800703ac0008003094612d425f8cbf19d206fc62e40039ffe1a6434d8e5b01d6118c065806900021a5c35f869d059e03e4a31800502f242dc0d48cb718ae31c44f58003011a18e20d4c5f30d7e000416780cb0392314c0d48edd0de507260268005002e51ac0c2c5f30d321a5c34d869d072a0adc31c8de11dba31ba0bcc6bf00020b3c34b869b0d3a32fc6748c5d18f60adc31c40f9818e00040e380f9197e33a462e9177228a474207cc6c10d321a6c20386db02f103ae23180cb00d21b0434c869b01d6310c203804b096a1b6c07c81798ea207ca034c68905ee176c03440eb81d63ffc0758463188230d40008c39185a03e40e3818523a103e661a8001187230b415b86bf059e1a6434d8e5b0d2e1a74a3180050c7230ba075c46318820ff426d8c35000230e4065804d094612fc6168da50dfe1bec8778769222239842498c4b0b8217cc6b540e58b5a327a057cc350b5a30fa04ec00101f2315c62982b118a9003617b804d00021a6434486970d361afc32885f301261bcc13482c90c2200746f0800d01f2315c0d48c5280d3098c04e401788d2032c0268069002e0bd407240178d12176c00086990d2e1afc06186f301c20b2430680170092378407c80af0b8a3192072c6b90d9901a606582f70aba1b2c3a88001016209f2026c00100d20134234846f006e34246248cef1a221cb4377877309ce137c3658d24809b34846248069009a)))) (q (q (ReplayFast.packedGroup 6 0x1545b080e39ba2008206cd30f1721034e5ee800b26fa2b2a033cb611302159c4f783371ae22f742ba8a3e80af010401e405580162b2c59886d300a627bc03d837b23922f72020c09114b2010436983c71816090c3668055184618ac07d8bb6808300840058acb00ae308c368835500821854321880700ce126459882e317ba182c02485070b0a097202bc00b17222b2c02b8b31060a365c1d6811121920ea4100827f26de07aa02bcb910016302c56581ab00ae2edc27580cb16c2034c13f829d07420e8c52c806721924c2c78881d30402083c315807d130204e40d140d381222964182930b075a097c31583a50d76273a065c4eb0be6442c8979131224600fc16e825f0d763bdc13f82b5261612bc3158d6480af02c40d58b9100162b2c02b8b612216023c62683da80af302c0de80cb14b243241828201041e0eb44c0838103a6028c150851900ae0dc2065c00b159602f63e08b3081632e4460589ef261e29644f7800b1596006c057cbdd024a4a8a052cc0b166217cc5c8800b15960cd405286ed17ba36ac4f787c1007a02f2052cb9100162b2c1a98111014a057c00d85550a262964142930f13dd02965db809d87c60082047c17d2261000600086de80b3000402c408d80021022044c00107c1021600089e281030004495406980024c22033c0010f9d0186000873080af0004770405580021ba2029c001071101460009044809b0004a2d404b80024f72023c0011b2901160008d3e808300049cf40378002409201ac001213100c600086c4804b000434a401793de02ac8488b6080234dc42274007a20204aa002c3a903561662001c0050dda024a000c68b0d7e1a6c34b86b90d82000c00380110a9201cc000846b2562005a000c0070d124ddc001800700021ae435f867500e6009400886990d2e00c46788d0b1a3e349432d87cb184616b466340318d36000c00380010d721afc33a807300221a6434b839f014a33bc32c8d1c804b000c0038467256200442a486c10d721a5c34d86bf0d1601cc00bc547011e011c6418c7907061f2c00b4011800e000435c86bf0ce2004400380030d321a2434b869b004a3484039804719f631fc13785dd0d0500960128007000611b495881930d821a6435c86970d361afc67e8683008e1c02012c00308da11cc0038031004a3492018c007000611b4958847308ea064c00086990d2e1a6c341826f008e05840b48c6b238231da012c0031a223424662826f10ce333a008c00700021ae435f867100220094656800301c61a5c69080610d32030c018807300a100c600386892525009600380111a4600046768d210cae324402982d9000607dc012846708d6341c68d84d902de12ac0c38c60804b34840038d230d2e343c95885c5032a012200bc5c50091004629d80072562000c00086bf0d7219c423a803108e6004410080e3045200946928c9319de34746888d0919fa014c16c80d909ae4d841ee90ef002e3402012c6970006018434c80508023001c95880010d7e1ae433880030d821a6434b869b0d3a00443418035004a341463b8ce519163294681865909ae054416c805303ee061c2f14035800e000c0008cf11a3e325467f8cb11a26036426b81f704de3c846684025800600040128ce304de05ea012c6970d320f2c34182d90cae00d406a8025191a171402b8203181d00d66558ca709ae0fdc2e280e5233d0096029865705b2000c360869b0d3a03540fb80571a1a31e426c818706be0542008c007000234946498cef1a3a34446848caf05b2136402980d926c207dc0084007800600dc00086b90d7e11d433c847308da00d40d08025032a1b0434c86890d2e1a6c34e85bb0d0633bc66280070a72012c8bd82b7099201146314007800600dc00086b90d7e11d433c80250d321a5c01a81a10d1211cc23685bb0d0609bc6678d111a120fdc02081951a3a331434d869d19b20b24269917b000e129468c4037804a023c6908195006a000c01b805504de013202ac08f004900de0128195000611ac233808f00021ae435f86790d321a5c6768055198500960ca80350006000434c86b90d2e1afc012826f006e33b46618d21009a11ac233867900ab346c683865b0b5a308a026cccd1a421a2434b8d0f0bbe051a01bc025006a00dc033869d00061a6c9e980ff008e09bc000847508da11cc0268d0919de331468e8ccf19263274688804301b20b5411683f709ae1e9a026c035004a00dc02a804c80cf000c01a826f032a1b0434486b90d2e1afc1c18c7f08ea11b423985bb027e012201bc003034200da012c031004a000c34d80710d7e00041678697190a027448040258d2e0654018802d0d321a6c03380690102009463585ad0c9d00962a480350d3a009402640818006152401a86c10d721a6c35f869d070600940238caf02ee324a033c0030d821ae434d86bf0d3a019c1c193d3008e191a034c0030a9200d434d869d18ee00940238ca502ee322a033c003006a09bc00086990d121ae434b869b0d7e11c423386790bbe029202ac00308e6000c0ce820100c2000434c86890d721a5c35f847508da19e42dd80518d06060c1e5404d806a000436580b0806f066463f40358006000434c869b19c633f401a847508da11cc85e8cf919ea33cc06c865b09ae01cc9b0877b21de1d743c384f509ee128c255895718b2) (q (ReplayFast.packedGroup 6 0xc07341878006066a0bfc00302fd059e001816682d7000c0b54077800601da016c0030059061600186fc8307000c1ed417d8006156a0bdc0030a71022e001808a8093000c02441798006424a0bbc0030a1105ce001851a82df000c8d8412f800604ba0b6c003054905a600188ec82cb000c7114161800633620afc003037105760018eb082b7000c411415980061f7a0abc0031185054e0018b4082a3000c5c5414b80062e620a4c003174d051e0018b04828b000c51a413f80062a7a095c00316d904a60018bbe8247000c5d8411f800621fa08ec0031395046e00189e8822f000c4fc411380062642087c003152504160018a828203000c53b40ff80062ab207ec00315e903ee0018b1281f3000c52140f78006298207ac00314a503960018a2a81af000c60b40d380062ca2065c003168902fe0018a22817b000c5b440b580062b8a058c003169d02be00188568157000c50e40a980062cf2052c0031389025e00189bc8127000c504408380062682040c003136901a600189d880b7000c5f440158006016c5cb801516ce01a403d40158006005402d8b97001605944fb8337010200b401081af070a3f7c1cc40818006002c0b28337002a366c4fb406f8006159c0164069802a006c08e405b8006002c0b2801513ee2cec02d91c917cd016e0018b3b182a006c001800b02ca297c033800300b6297a033c003066a3bb400b405b800600544fb930f038630aa00ac05b00ce00540ac81c30006016c0338b970016059400a8b67066e005c77681df14bd016e0018067172e002c0b2801502b2016a033c00300ce01bc034801b17cd01be10b806780061b4c0338be706ba01a60018c15001605949be802c80cf000c52f800b02ca00545b38069185650f40334069800601a460a8bbd0016059400a8b67066e13ac1a981110d1901a600186d3002a2d9c00581650bea011c52f806792ea005a00ac003002a01a40298bbd182a30ac2758067172e0f1c366862b01ed019e0018069001605940108c15002a00f403387b717ce141c3128053177a30ac27588db04be2cec6cb83d5071a0464093820504220bec17f82cf27ce01f40248e3b04ba163c6c040698006005460a803d001605944038be726fa0efc037802c802b000c0108c15007a002c0b286d10da630ac0338b9702aa2cec5de833509d60d4c088801b17ce35c4016801504020f541d692e500460b9200ac6bd002a10bc03e80970966235c05a40678006005c01e801b000630ac0058165004230540338053177a13ac01e8be70a0e35c420f92bb005a47c40888c8f00922e5c59d93b31b16097c1c8909e80cf000c0108c15007a002c0b286d3172e2cec19a87c106a6044411d850300362f9c6b88507005a47b49d9804880bb06ac0f682012655016e0018b6718560c141ea8a5f0402199436182268007000c082800b0a8a024c0ae805b0aea1a941fa9085209204440a5923f01b5016e049805d00ab144c23c8035023d012e39e80d6800f001c043404185fe0ec201cd0cb0255005e0058acb007227bc00b810e8073012c5b08041007200f2025cc0b00ce00e600b802d00162b2c0108c0b1ae203e200bc04b210a00e405589ef0096005c5db8c0b1722002c565805b0ac6006c52c815700aa390492e405b807227bc6058b9100b60f5c611405b807202c2025c00b15962f748e5805b184600e40258b6100820294610404b8072005c5db805b17ba002c5658b910042308c6058507009613ac898811100ae03ec06581ab03da07c4100807d270e031c25940578d861af412f86648097302c02589ef00ae03f202dcbdd0042141c00b8bb700b6408c610405b80b627bc00b800b159601042228b61075a4e641b4405b97ba012c0e380170af20202025c00b1596005c5db8c0b00722e440418a58802f00e40058acb1722005c02580bd00ad012e0058acb13de012c0574055a59e47ca025c039015627bc0058acb172215cc00d815b14b2044471f4017804200e40058acb16c2012c4f780ab002e1d040888dd717b9012e5b0803900162b2c5c8804b040e2cc2025cc0b01fe0154842802100722f74283804b05fa3e8a025c445022e012a02acb611816002c5658c21210a023c52c80550da2187c08087a301ea012201ccc0b00d200e402d86ed00a901a601c836100d1022604f8d3880731b4c04480210072002c565801b17ba141c2b48157008e472a044cc0b16c202244f7800b1596006c9128bdc8113008436980470112055c00d80e48113002c56586d3008e008400c80590aea2f746b880a9130101a603489ef079e034c0208b6100ce302a034c29b0059016e02d80690506090c044405b864a016c034cc21079e17cc50080bf02262d840348123028a034a089ca01065e02fc368807b1bbe1884721406980162b2c4f78021140206bc7348a59003601a431081290af1043e016811b254503fe842805481fb019c5b040fb976e30840ab901b034e12ba07cc01b17b9019e07c838f00162b2c2438067004103e652c8b911662002c56580eb8f6a442a072d14717b9034e5c88c21176e034c173809d17b9034e02b8b611816002c56586c30c5244c4088824713020fd406940d986060e3202aca5900162b2c069898100aa27bc2bb805716c20cdc1a880d917221ed459840d984360e147ef822680ab2f7452c8c2301b2) (ReplayFast.packedGroup 6 0x8c02a8047017200f400f848300861a4c34883470c161844026862b04fe0e8c01b80510166004c2bb888100122fb4268405180860d2414940378da600dc463813a8087023402880430da600dc09d4043804600f4046827f003e120c02a8047017202441d380430c561b1c01b91890165010e024800f00161adc00b80db01be053c425818323da010c04940df81ca052c9c7810e811b008c02a8047239e0eaa028c01f0906008c02a80470172002c01e800f26e200a412b83312062037c267809103d6014435b860b011a06446f581028323028c09c8103805a06ec25380cc80a309fc31580510166040c14940918046015402391ce8053008c0e6803c803f008c02a8090802718ac00f8029004600f4151937104fe015402380b90166004c650414f8152197c0bb8fee81b7035c07a938f0b2502ce024800f0016005c05991ed0156060c054900701f902e602a8023007a367c2418021012315a4023c507008d015601180550079010e02486a3001e002c32f830302b6005c06d8dfb23e2212c2b483d9141a0cfc19e83f90086137410882050c6a053a023c18701f1008e05c80230d92011a011c01b01720f1c1d680230122002c008800f0042063e00b8189028e04ac066819307aa00b417d8d970402044484f4189891606240a5815100f2062e20f87928313122c857818501ae04bc1e986571d01061624590af210e00b40be817b8c5a1e4c4e480488173362c05c829502f61b3406186bb0f8505ee0118017012216249d680b98046005c0488589075206ac0108d8b1cca4f1c366862b1af602e2048c091002902e600d90890291008e01092e50046062c05c8acf002a05ec2458e6d02fb0f8c02d417b959e05ec00a402382fa1894567836d089210d43648023031d05f60aa808882f7055405c812927ce01249a3827f03222c520bcc1451eaa04fa0b3c0f71eaa197a0a6c48b0029042e6c481828213013c1a940ef9b2e0202074cd97015101ae0059403002a16242d9935b032901660418059021e0084008806b020901660108011020a020c0d786d301ba04fc00d857901fe01641a140dd80220414041862701ba1b4c6f780211ba203fa06ec021021e0044082808300d706bc626810080c71b5c0b3403b805a3d7c7b1401180c6164c01d801b01fe03747af80e900d600448b984d2802313f400880c280d72fbc035842b087613f443e884305c2110a074c5930042006c07f80dd1ebe141c007865f007600541c782af02b6020c03f810f041615ac2b48581035a123427184f1020203a49d9804881d34d1c71483d9067a0c0206ec59301ba020c07491dd021d03a603f909500590376010801b01fe03a4031c03b001e018c00b8593003604fc00a80210cbe13ac006935a80c7062c09f800f0cbe00ec00a862d28b2008201dc09b007618ac0318215016704fc007865f01b60c5c2c9403b853a186c780860f0b46026c24c4007807600840248007016635e400b40b38dda03fc2838105150a040201dc007055e0dba003c105002a02cc31580070da61b3408083ad1acd001e059865f002a18c431782af02f204142c984a302b6043c18182b9057600ec182930f21920ecc108800681670abc0bc8015246a005c41c80a7a436012204fc4eb027d00ce08d8113261618b4024811306060204939801707a600cc12f4035830a000c2c9403181a21b742c94005869a0574105908107b20eb417d800504fe0a7400a934700924f9c00b8667246900ae6cb8146804b49cc069400f801e009436880351ea100963688035004a40d43498031155e19cc0598894804b00d4226802b206a00f404f802520b5027e01a83bf0da21ccc7fb402ba45a00ac00e8035089a00f436880dd0cf219cc361861f014e225403880ef04fa027c112819f032e12041fa844a81bb0efc3994035877e3cb2012c1c1202e042c8378024801f49b40074031806a1d22007c00f06ce0052007c031001e0cac50080b380e209da032c0f902f624042944031806201940e1801701ba0cdc0598eed015502ce03280dd001600c481a80490da2194c084817d01ca03d435183370336442ca088d5d0422083c1028375201602cc9e1875882130cdc2c5814c81bb002c01881a080cb00c40058105017e068c0e18016806300c4190800f06d5013e19b83350169003e00581090c2a188400a800f0202041404981a10676013c1d68d42809f0cac310800b012640d437986d103120fc4027806501ba2802007c109033a005c00781a3066e06747768016834749cc05a406f80ce02d2007c1a30c42096481a8049017e02ac35181a7066e1b4400783ad07e24f0407a8a01004208740378112801f40d402480ab0d46003a0d3c0bf066e02ac0be83728347185400a8621033a005c17d832b03450426005819d002e40d437982d104d208f445880151ed6042417d832b0342068e0d180e502fa0f4a0d1c24d24e63ed405a41a1820204140498fc9021d04263688108833b40d430e92dd1cdd066e04981999b2e02aa0cac13f049a05120c9c3d3025506461a48260831b03cc03c908100d103360a4813f26fa048a03acd9701f500c601880cd002900c636c832510b64bcc2f9828f064a1b643108501112e4dfc01882c9031a0a5403a40318062079c4608d8483174f9c024400380063eb200bc003002d030600180c081cf))) (q (ReplayFast.packedGroup 6 0x3c046813f00424d6c00a803b0062004a025d40101f5010e0bf8144807b008400e800b001e197c0088337071e052c1a88129000200f40218017049202a40b2900b282235740c282728087003c01e80f700221894a0080a8807b0044005800f0cbe0cdc1a887b50151007600780d70016004401e82af003a00542c9812302ae44c4885803f0086012c00585930022442c091801d002a16242d68021091635dc9ad404b8016164c008910b226200fc01e801d002a012c7408001025d012e0ab8123055e010e00b86251e7a01249a38e6d0516122458a825501e2012a01ec021003a03d409180150916004414381d71ae900c6007800b0062043a00ec01d007a01540248bc7002e0344000804280ab00440a8861b0c96506413f900b01a500f60058593003a1b4c00c80010e2203cc19183f3070a00b45e080d2804b121c57c802c803b002c2c980f52312009400b4011802200cc00e402ba71e005a013c00f0016197c02a813e803b0044007800b017a032c08280bf0042060400e8097004e01ba00ec00b020a0604010801d005a35c404f401d890e0072013d189029a4c3200ec00b020a0044065800f017a02fc0c0802102a64c3c181809726da00b40d180171382462402390230029004601e8011019600ac0078015030202f4275801d00924d1c3168f0d04fe198406882fb002e4b9434382c6803b003c0a98181017a13ac9f3801700c6097c35d801d083e027a00ec4b300fa0b3c3ab82fb003a009c132806d0cc1018e00a84eb210e00b401089c926b500ae01e80110196003c05e8015030213ac015803d0022018c36981330c260c741f8889711de01c43594063812e002c08280b51b3a00d67e5802c8057012478680d100c6005a008c0890021008e00780e880230004010800b0022008c00a8035091600aa01ac023001600440158023001e002c0be9147006a01e409880688057020c0154099883e033c3c98dad009100f65e3803c810b02d404b91c9016100f600b803d0196026404280490dea027e00080b08133186c00b803d0196060400780bd1b3e120c000818b0161021600780bd2812034201ec61b00120d6a014c029004600f203dc15d1b2e03f2035d305009100ce0198029007900ce007803301520004022816f1b2d00ce03d803301560204069930f01f900ce022800100d6011401983351dda18ec00b4033808a01ec19a80850236029408e84eb1dda00cc00d8016810b00046d5818680f70214022807b0042066400081871b2e0d5c08591ee810b0114000834d191e0582041c149024a0472035c1731b2d0116005802f008a08044638dde808b00bc00080ff0dc6164c2bf83851ebd00be0418093021e003c32f930f0b25001e007824d000d006e8c480148003003c00085550a26006c2b7814320a6471c4a981411fb21bb45c993b28037155405085550a26002c02284d5005e006c00b80490002044437680db00d6212c0bc818309d61604042808300aa0824048c36100590216970800080d7059c00b4045883200bc02480170b0e16cc00d8419005e005c0058044800300bc00d8555103a3f3400b84190016000402485870b6601168f88176800315540108fcd083200bc40e801700361bb422f80012766138c03540018a2615548e3845f050a00bc00d800b0042207400b8fcd08321bb401685b70eda000408385850b3a005402285b3032a05dc245879302d604da02fc34d029d017631282e700b61b4c010832d005a0e7c6de403180ae04fc32f809300620e3c1e780990342005202bc093071e001a01dc1010b2603fc251800f011a00a4082803b0cbe0f3c00f8021189a141c02e8111027204b495d80a327fe005a014c0290c2e002202ac10f0262020a00fc05f0aea002c35e800f0122015407f807901e6016c042825f00ae007a02ac0210d86017c007914707c6120c00a8d9f0092015406b80cf0025015636180210016451c241805f07c600546cf8049090a024484481b10a0e15dc007850f013e043c00a800f0d7a027c32f8055020203641c6932b04be0cec80586a301aa08cc1b9409f818e462400b91ed23e202a2048c0210aea1b0c004800b00be003c35e8153020a02bc0c080b1017a42248a3838d26560bfc24280d503ea04d43928108811b01542c9408581e613ac02d405f8d8600242bb80cb0256017c032d401028d017e2bb80210aea002c09f86c30012032c095800f025205248988127066e048c35e814500a60c14864801704be05fc2bd813d1a59010e0978e70805300240058023007a1854014801d006e005c0218479030e017ca04804880bf01940678195109500a6011803d0052167402f88e10109017e011803d0052192c0fd4029801e002402f83470051017e011803d0012023401485a514e500a601180290016012401b8043002e1b0c04687ef01be036c048884b00be0652048c7550cbd02360058023002e01242c38037011a05dc0b685b2811b00a40248037002e010c068840b021e04fc018c3030061019632f816d1f51017e18180d10db9015604f865e80a704fc0ca835080a347b4024404d8046186401e4043804600240568145007a185c00b800f02be002c04986c30d76010c07c841f00be3e94032811126963e7a021c0230012002c3618ee9033500de02986bb0011007e18280f88027462400b40098042) (q (ReplayFast.packedGroup 6 0xc005800d00c215dc06e4007800600240078011017e3f2c003400980660024001807f000d00461578033001e0024042400f80120d3400781612261003e001800d001e189c44e82cf0592025464281a4801f00840018009000a011c2b48ea10906044c1c28fdf066e13e46a1827f002a058c05d802b0091002600186d306ba001a002c00f0006003400280370016197c003807f0065001635480bd00b6007405e800d000a023c3544005800a005c05e800b0cbe05dc88540058c760032001c00f00061aa4004800f000605bc0114003800a0d34004807b001200640028003001a186425180110036044c18183052192004c1268ed1002d004e8858fef0025006e006800301360064004800d000a000c30c834d012e039c33283af011500660018005002204949239131083236ac3358017039e00640db804e803300cc05f401180060044006809b00650046002800900d2000c058800d0c32004417d830301f2008497b922680234a5407940058016002402c802e80070024007800b001a000c02c8011008a0412001c00d002a000c2c480170c46162c79e80488007002400a8019000601a403a80f3031a082c98783d901f20bec33380050bf602c413f83930b31000e00185070041000e0038009002a00640018111024a046400d808b02b2007c1d683b5076e00844158033071e0ea49738295091a030c84480c5007206ca00fc3d307aa0bec905401b8012049400c800d012e02041d780eb0226189c3324003801203bc00580090032149c20c8d970036000c01094570169006e0038015001a00cc31392e51b72005c21880488033002c004810f014a01e48d2800b0012043c052807900321a146d5401980160024087800702ba01e429384191b72012412e80fc802707e41ab82b9057e049c16e80c9010e0f0c3b086fa8023002c02b400980520044004800f001a004c0a580a90032005c103805e803302a40a5800d02aa03ac07b4013801a0044004801900f203ec10380f9201649cc00981688033002400680110032006c04780e48037002400c80fd00ce006400880090036003401880e50a7e012400f921b002d007e126810d1d2500660048011001a007c010802500320c4c0558287004e401a00cc00d0c4e055400b84310031009e157853f014e060a012c5070012003400f80150c320094013827f225e06ac01680311da2060a018c08f001900b69f1900702223d240554027801a442c22791890305009600680150c320ebc7f7900b1b2e0104182803f04fe3bdca0b8050803301240048007187a0032008c00902a602d4006834d002202fc7f7863b018100463e0800c80130064004800b0209002600c8009009a004200cc00b021e04041d78f9d0356402c13f8019001a3a2c732820124a500660878101001e197c1d783050125000e0018136800f00b400381211f562f0428840078016061c07c800702c201d2003c00d02aa005c006800b005202c4898910b0222001c10c80f8801b002c00780190cbe000402d8025001a1b4c013832d00ba00b41cf8017024205b42944027801e000400c805b0016197c008801da44a045a00cc025001a1b4c0088031003a0064388832307e20eb427c827f23c10076008803b002e0034369838f002a007418e86c30862012422f881702e9007600e80310022000401d8017004e003436983cf006a03ec01e802d1b3a3fbc89880690222010c3158dc7034a0f243099470808713ac91a83170cc20a242d69009096500f61b0800c806b00c4008800d15f200d2013c0010022009c006403b80020044018800d0076009e01381488077189400685bd00020044018803b0c563e2c1d684f90af209fc54481a4807700742758625001a0044369838f0cc20bec86d918902e900c6005800100b203fc09f801d001a1b4c6e7832d1ebd0096005802501260034005800f0cbe04fc00080ff0022007404e80150e2203140ad83cf004242246e7932b228e06c40d7854d042612143978101022a0cec14083b9072d009600880250062005401d8287244e008201dc0250022000407180f8806300440008025066e00c46d580f8806300440008187024a4f8c1268012804b0044000800d004a01a4013caf9012100960088001001a009c01280f8804f00340088001004a061a006c001007a002c008838f001e003419b802702560334016803100761574021801700a647c4024807308be1c5c40b85e10a0603b407082c6808700441c78147201601dc312940080771064018801500220034013833706a6020c01e803b002e4b94021403b804e05240068011066e002c1a98031002a442c08c81270256047c00785a90492107405b8729028e31346ae83af031e06d2018c027001a004419b800b0256462400b80530c360192013c031004e00441c7801d004200f4275800f030e03e401d801526b6122c20c8e3b00fa143400b90af031205ec1d785110af900ee018818701f2009c008861b009500c60138011003a003419b8353004200f42758031002a462400b8eed01321aec361861b04be05c40b94027803a008401e84eb00f2009c00a8031a6b6122c20c841f1cda01ac00b402780f2004400e800d221600f48c480170132093430d80e4801b0084006800b228e03fa006c00b004e003400b813f0042122c00d4027802200740058027021e) (ReplayFast.packedGroup 1 0x30d9e0002001c6b1000300040018007000a194c005800d00ae00cc0824003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41716 : (runProg 6 (evenMask 217) (s41716,get4 s41716 0) p41716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h82 h84 h91 h94 h100 h107 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2444 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2446 107) 111) 127)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s41716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4247,Z7839,(R u1 Z4 1)⟩,⟨Z758,(R Z5201 u112 112),Z758,Z758⟩,⟨(R u1 Z1677 1),(R Z5833 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2749,Z6916,Z2749,Z2749⟩⟩,⟨⟨Z266,Z4546,Z266,Z266⟩,⟨Z1025,Z5337,Z1025,Z1025⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z6162 u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u57 Z2945 57),Z7067,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4777 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1196,(R Z5460 u91 91),Z1196,Z1196⟩,⟨(R u100 Z2075 100),(R Z6594 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3378,(R Z7251 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z564,Z4892,Z564,Z564⟩,⟨(R u84 Z1434 84),(R Z5629 u109 109),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),Z6774,(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3663,(R (R Z7502 u28 28) u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z805 u79 79),Z5229,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1732,Z5858,Z1732,Z1732⟩,⟨(R u126 Z2813 126),(R Z6955 u82 82),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z295 u69 69),Z4581,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1064,(R Z5374 u109 109),Z1064,Z1064⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z6298,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R u57 Z3022 57),Z7117,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z456,Z4796,Z456,Z456⟩,⟨(R u84 Z1221 84),(R (R Z5488 u91 91) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2151,(R Z6694 u116 116),Z2151,Z2151⟩,⟨Z3428,Z7321,Z3428,Z3428⟩⟩,⟨⟨Z592,Z4950,Z592,Z592⟩,⟨Z1487,Z5712,Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6813,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3821,(R Z7556 u82 82),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4350 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z5274,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1754 100),Z6002,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2852,(R Z6993 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z328 71),(R Z4662 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5400 u112 112),Z1105,Z1105⟩,⟨Z1965,(R Z6382 u82 82),Z1965,Z1965⟩,⟨(R u126 Z3205 126),Z7176,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z481,Z4822,Z481,Z481⟩,⟨(R u121 Z1268 121),Z5519,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 (R u107 Z2226 107) 111),Z6731,(R u111 (R u107 Z2226 107) 111),(R u111 (R u107 Z2226 107) 111)⟩,⟨Z3500,Z7352,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z4986,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1578 u63 63),(R (R Z5761 u109 109) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2613,Z6863,Z2613,Z2613⟩,⟨(R Z4022 u112 112),Z7654,(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩⟩,⟨⟨⟨Z141,(R Z4438 u109 109),Z141,Z141⟩,⟨Z943,Z5310,Z943,Z943⟩,⟨(R u107 Z1805 107),Z6086,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7042,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z364 71),Z4722,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5428 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1998 u47 47) u167 167),Z6490,(R (R Z1998 u47 47) u167 167),(R (R Z1998 u47 47) u167 167)⟩,⟨Z3321,Z7216,Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),Z4863,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5575,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u100 Z2282 100),Z6752,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3606,(R Z7432 u116 116),Z3606,Z3606⟩⟩,⟨⟨Z685,(R Z5036 u112 112),Z685,Z685⟩,⟨Z1641,Z5780,Z1641,Z1641⟩,⟨(R (R Z2664 u116 116) u123 123),Z6892,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z4114,Z7723,Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4263,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z771,Z5206,Z771,Z771⟩,⟨(R u65 Z1694 65),(R Z5840 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2764,(R Z6922 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z270,(R Z4561 u112 112),Z270,Z270⟩,⟨Z1038,(R Z5345 u112 112),Z1038,Z1038⟩,⟨Z1877,Z6198,Z1877,Z1877⟩,⟨(R u121 Z2951 121),Z7076,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4781,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),(R (R Z5466 u91 91) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2091 57),(R Z6622 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,Z7267,Z3385,Z3385⟩⟩,⟨⟨Z575,Z4901,Z575,Z575⟩,⟨Z1439,(R Z5635 u112 112),Z1439,Z1439⟩,⟨(R u57 Z2512 57),(R Z6783 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3694,(R (R Z7512 u28 28) u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4315 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z809 u79 79) u112 112),Z5244,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R Z1738 u36 36),Z5866,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2821,(R Z6972 u28 28),Z2821,Z2821⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4623 u109 109) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1073 u69 69),Z5378,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1931,Z6326,Z1931,Z1931⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7131 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z461,(R Z4802 u91 91),Z461,Z461⟩,⟨(R u84 Z1225 84),(R (R Z5492 u91 91) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6714,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3445,Z7328,Z3445,Z3445⟩⟩,⟨⟨Z598,(R Z4956 u91 91),Z598,Z598⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5726 u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2560,(R Z6827 u116 116),Z2560,Z2560⟩,⟨Z3854,Z7599,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4363 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z873,(R Z5290 u109 109),Z873,Z873⟩,⟨Z1758,(R Z6022 u116 116),Z1758,Z1758⟩,⟨(R u127 Z2860 127),Z7003,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4679,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5405,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1971,Z6406,Z1971,Z1971⟩,⟨(R u127 (R u111 Z3247 111) 127),Z7187,(R u127 (R u111 Z3247 111) 127),(R u127 (R u111 Z3247 111) 127)⟩⟩,⟨⟨Z485,(R Z4831 u112 112),Z485,Z485⟩,⟨(R u121 Z1280 121),Z5545,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6737,Z2242,Z2242⟩,⟨Z3506,Z7376,Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z5005 u112 112),Z653,Z653⟩,⟨(R u127 Z1588 127),(R Z5765 u109 109),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2622,Z6873,Z2622,Z2622⟩,⟨Z4030,Z7674,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4447,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z969 u91 91),(R Z5317 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z1849 100),Z6110,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2913,Z7049,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z368 71),Z4737,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5435 u91 91) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,Z6510,Z2038,Z2038⟩,⟨Z3326,Z7227,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4876 u109 109) u112 112),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,Z5584,Z1358,Z1358⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z6758,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3613,(R Z7447 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z696,(R Z5040 u112 112),Z696,Z696⟩,⟨Z1651,Z5786,Z1651,Z1651⟩,⟨Z2671,Z6896,Z2671,Z2671⟩,⟨Z4203,(R Z7748 u28 28),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4275,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z778,(R (R Z5214 u91 91) u109 109),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5845 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2770 u125 125),Z6927,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z287,Z4566,Z287,Z287⟩,⟨Z1047,Z5349,Z1047,Z1047⟩,⟨Z1893,Z6218,Z1893,Z1893⟩,⟨(R u121 Z2962 121),(R Z7083 u82 82),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,Z4786,Z440,Z440⟩,⟨(R u84 Z1209 84),(R Z5470 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2105 u43 43),(R Z6646 u116 116),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3412,(R Z7281 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z580,Z4935,Z580,Z580⟩,⟨Z1459,Z5641,Z1459,Z1459⟩,⟨(R u57 Z2524 57),(R Z6791 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3729,(R (R Z7525 u28 28) u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4330 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z819 1),(R Z5261 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1743,Z5962,Z1743,Z1743⟩,⟨Z2829,(R Z6980 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z309 7),(R Z4635 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R Z5391 u109 109),Z1077,Z1077⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6346,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3118 u116 116) u123 123),Z7147,(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩⟩,⟨⟨Z470,(R Z4808 u91 91),Z470,Z470⟩,⟨Z1232,(R Z5497 u91 91),Z1232,Z1232⟩,⟨Z2185,Z6718,Z2185,Z2185⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩,⟨⟨Z615,(R Z4962 u91 91),Z615,Z615⟩,⟨Z1555,(R Z5736 u112 112),Z1555,Z1555⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6837 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3982,(R Z7621 u116 116),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4391 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,(R Z5295 u112 112),Z884,Z884⟩,⟨(R (R Z1787 u36 36) u43 43),Z6042,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2874 u103 103),Z7023,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u7 Z340 7),Z4686,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5410,Z1129,Z1129⟩,⟨Z1975,Z6446,Z1975,Z1975⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7196,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z489,Z4849,Z489,Z489⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5560 u109 109),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2261,Z6743,Z2261,Z2261⟩,⟨Z3522,(R Z7386 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5015,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R Z5770 u112 112),Z1614,Z1614⟩,⟨(R Z2635 u179 179),Z6884,(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4041,(R (R Z7695 u28 28) u116 116),Z4041,Z4041⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4513,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1013 84),(R Z5322 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1857 100),Z6126,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2926 u116 116),Z7055,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z387,Z4746,Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5439 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2050,Z6530,Z2050,Z2050⟩,⟨Z3352,Z7234,Z3352,Z3352⟩⟩,⟨⟨Z548,(R Z4883 u112 112),Z548,Z548⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5610 u112 112),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2321 u47 47) u61 61) u173 173),Z6763,(R (R (R Z2321 u47 47) u61 61) u173 173),(R (R (R Z2321 u47 47) u61 61) u173 173)⟩,⟨Z3641,Z7462,Z3641,Z3641⟩⟩,⟨⟨(R Z703 u94 94),Z5047,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1656 u94 94),(R (R Z5820 u109 109) u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6902,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z4215,Z7776,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4287 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,(R Z5218 u91 91),Z795,Z795⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u126 Z2806 126),Z6939,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z291,Z4575,Z291,Z291⟩,⟨Z1054,Z5367,Z1054,Z1054⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6254 u28 28),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7101,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R Z4792 u112 112),Z450,Z450⟩,⟨(R u84 Z1215 84),(R (R Z5483 u91 91) u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6666 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3422,Z7301,Z3422,Z3422⟩⟩,⟨⟨Z586,Z4946,Z586,Z586⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5650,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R (R Z6804 u82 82) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3799,(R Z7546 u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4342 u91 91) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5270 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1750 100),Z5986,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2848,Z6986,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z316 7),(R Z4650 u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5395 u109 109),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1955,(R (R Z6362 u28 28) u82 82),Z1955,Z1955⟩,⟨(R u126 Z3200 126),(R Z7161 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z477,Z4816,Z477,Z477⟩,⟨(R u57 Z1245 57),(R Z5503 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u111 (R u107 Z2216 107) 111),Z6723,(R u111 (R u107 Z2216 107) 111),(R u111 (R u107 Z2216 107) 111)⟩,⟨Z3489,Z7345,Z3489,Z3489⟩⟩,⟨⟨Z624,Z4973,Z624,Z624⟩,⟨Z1564,Z5744,Z1564,Z1564⟩,⟨(R (R Z2608 u82 82) u116 116),Z6850,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,⟨Z4007,Z7639,Z4007,Z4007⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,Z5301,Z917,Z917⟩,⟨(R Z1791 u43 43),(R Z6062 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2888,Z7038,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z344 7),Z4711,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5421 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),Z6470,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3305 126),(R Z7203 u82 82),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z493,Z4857,Z493,Z493⟩,⟨Z1317,(R Z5569 u112 112),Z1317,Z1317⟩,⟨(R u107 Z2272 107),Z6748,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3547,(R Z7405 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5775,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6888,Z2658,Z2658⟩,⟨Z4082,Z7718,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4531,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5330,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u100 Z1866 100),Z6142,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2930 u116 116),Z7060,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4768,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5456 u91 91) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u36 36),(R Z6550 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3359,Z7243,Z3359,Z3359⟩⟩,⟨⟨Z555,(R Z4887 u112 112),Z555,Z555⟩,⟨(R (R Z1366 u28 28) u155 155),Z5614,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6767,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3647,(R Z7477 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),Z5054,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5825 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6906,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4231,Z7819,Z4231,Z4231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4254 u91 91),(R Z7842 u116 116),(R u1 Z5 1)⟩,⟨Z765,Z5202,Z765,Z765⟩,⟨(R Z1680 u161 161),(R Z5835 u109 109),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2757,Z6919,Z2757,Z2757⟩⟩,⟨⟨Z267,(R Z4557 u109 109),Z267,Z267⟩,⟨Z1027,Z5338,Z1027,Z1027⟩,⟨Z1871,Z6166,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7071,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4778,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,(R Z5461 u91 91),Z1197,Z1197⟩,⟨(R (R Z2080 u103 103) u112 112),Z6602,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z3380,(R Z7253 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4895,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u84 Z1435 84),(R Z5630 u109 109),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6775,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3665,(R Z7506 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z806 u79 79) u112 112),Z5233,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R Z1734 u36 36),Z5860,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2815 126),(R (R Z6957 u82 82) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4582,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1067,(R Z5375 u112 112),Z1067,Z1067⟩,⟨Z1924,Z6314,Z1924,Z1924⟩,⟨(R u57 Z3033 57),Z7122,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z457,Z4797,Z457,Z457⟩,⟨Z1222,(R (R Z5489 u91 91) u112 112),Z1222,Z1222⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6698,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3430,Z7324,Z3430,Z3430⟩⟩,⟨⟨Z594,(R Z4952 u91 91),Z594,Z594⟩,⟨Z1490,Z5713,Z1490,Z1490⟩,⟨(R u121 Z2550 121),Z6818,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3823,Z7572,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4358 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z859 u82 82),Z5275,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1755,Z6006,Z1755,Z1755⟩,⟨(R u127 Z2853 127),(R Z6995 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),(R Z4665 u112 112),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u103 103)⟩,⟨Z1112,(R Z5401 u112 112),Z1112,Z1112⟩,⟨Z1966,(R Z6386 u82 82),Z1966,Z1966⟩,⟨(R u126 Z3207 126),Z7177,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z482,Z4823,Z482,Z482⟩,⟨(R u121 Z1270 121),(R Z5535 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 (R u107 Z2228 107) 111),Z6732,(R u111 (R u107 Z2228 107) 111),(R u111 (R u107 Z2228 107) 111)⟩,⟨Z3501,(R Z7356 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4988,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R Z1579 u63 63),(R Z5762 u109 109),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2617,Z6869,Z2617,Z2617⟩,⟨(R Z4023 u112 112),Z7661,(R Z4023 u112 112),(R Z4023 u112 112)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4439 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z944 84),(R Z5313 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1845 100),(R Z6094 u116 116),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7043 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),Z4723,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5429 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z6494 u28 28),Z2030,Z2030⟩,⟨Z3322,Z7221,Z3322,Z3322⟩⟩,⟨⟨(R Z517 u43 43),Z4864,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1352,Z5578,Z1352,Z1352⟩,⟨(R u100 Z2283 100),Z6753,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3608,Z7438,Z3608,Z3608⟩⟩,⟨⟨Z687,(R Z5037 u112 112),Z687,Z687⟩,⟨Z1642,Z5781,Z1642,Z1642⟩,⟨(R Z2665 u123 123),Z6893,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z4190,(R Z7735 u28 28),Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4271,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R Z5209 u91 91),Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z5841 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2766 u125 125),Z6924,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z271,(R Z4562 u112 112),Z271,Z271⟩,⟨Z1041,Z5346,Z1041,Z1041⟩,⟨Z1879,Z6202,Z1879,Z1879⟩,⟨(R u121 Z2952 121),Z7077,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4782,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),(R Z5467 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2093 57),Z6626,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,Z7272,Z3386,Z3386⟩⟩,⟨⟨Z577,(R Z4922 u91 91),Z577,Z577⟩,⟨(R u84 Z1440 84),(R Z5636 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2518 57),Z6787,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R Z7516 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4325 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z5245,Z811,Z811⟩,⟨(R u100 Z1739 100),Z5869,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R Z4625 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u69 69),Z5379,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1937,Z6330,Z1937,Z1937⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7133 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z462,(R Z4803 u91 91),Z462,Z462⟩,⟨(R u84 Z1226 84),(R Z5494 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2177,Z6715,Z2177,Z2177⟩,⟨Z3446,Z7331,Z3446,Z3446⟩⟩,⟨⟨Z599,(R (R Z4959 u91 91) u112 112),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5730 u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2564,Z6828,Z2564,Z2564⟩,⟨Z3866,Z7606,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4379,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z881,(R Z5292 u112 112),Z881,Z881⟩,⟨Z1763,Z6026,Z1763,Z1763⟩,⟨(R u127 Z2862 127),Z7010,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4681,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z5406,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1972,Z6422,Z1972,Z1972⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7188 u82 82),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨Z486,Z4832,Z486,Z486⟩,⟨(R Z1282 u91 91),Z5546,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2254,(R Z6738 u28 28),Z2254,Z2254⟩,⟨Z3517,Z7377,Z3517,Z3517⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨(R u127 Z1594 127),(R Z5766 u109 109),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2623,Z6874,Z2623,Z2623⟩,⟨Z4034,(R Z7676 u116 116),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4450,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),(R (R Z5319 u91 91) u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1851 100),(R Z6114 u82 82),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2914,(R Z7051 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z369 71),Z4741,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R Z5436 u91 91) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2044,Z6514,Z2044,Z2044⟩,⟨Z3327,Z7230,Z3327,Z3327⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4877 u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1359,Z5598,Z1359,Z1359⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z6759,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3632,(R Z7449 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z699 u94 94),Z5042,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1652,(R (R Z5817 u109 109) u112 112),Z1652,Z1652⟩,⟨Z2677,Z6897,Z2677,Z2677⟩,⟨Z4211,(R Z7754 u28 28),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4282 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z779,(R (R Z5215 u91 91) u112 112),Z779,Z779⟩,⟨(R u65 Z1703 65),(R Z5847 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2771 u125 125),Z6931,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z288,Z4567,Z288,Z288⟩,⟨Z1049,Z5350,Z1049,Z1049⟩,⟨Z1894,(R Z6226 u116 116),Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R Z7084 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z443,Z4788,Z443,Z443⟩,⟨Z1210,(R Z5471 u91 91),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6650,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3413,Z7282,Z3413,Z3413⟩⟩,⟨⟨Z581,(R Z4937 u91 91),Z581,Z581⟩,⟨Z1461,Z5644,Z1461,Z1461⟩,⟨(R u57 Z2525 57),(R Z6794 u82 82),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3756,(R (R (R Z7529 u28 28) u82 82) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4331 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z5263,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z5970,Z1744,Z1744⟩,⟨Z2831,Z6981,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z310 7),(R Z4641 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1079,(R Z5392 u109 109),Z1079,Z1079⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6350 u82 82),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z3119 u116 116) u123 123),Z7152,(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z472,(R Z4809 u91 91),Z472,Z472⟩,⟨Z1235,(R Z5499 u91 91),Z1235,Z1235⟩,⟨Z2186,Z6719,Z2186,Z2186⟩,⟨Z3471,Z7338,Z3471,Z3471⟩⟩,⟨⟨Z620,(R Z4963 u91 91),Z620,Z620⟩,⟨Z1556,Z5738,Z1556,Z1556⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6838,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3986,Z7622,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4399,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z885 u20 20),(R Z5296 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1788 u36 36),(R Z6046 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2878,(R Z7025 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4687,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5412,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,Z6450,Z1976,Z1976⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7198,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z490,(R Z4852 u112 112),Z490,Z490⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5564 u109 109),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6744,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3524,Z7387,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5016,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5771 u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2651,Z6885,Z2651,Z2651⟩,⟨Z4042,Z7699,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4514,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R Z5323 u91 91),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R u100 Z1859 100),(R Z6130 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2927 u116 116),Z7056,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4747,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5440 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2052 u36 36),(R Z6538 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3353,(R Z7236 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z550,(R Z4884 u112 112),Z550,Z550⟩,⟨(R (R Z1363 u28 28) u155 155),Z5611,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2391 126),Z6764,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3642,Z7468,Z3642,Z3642⟩⟩,⟨⟨(R Z704 u94 94),Z5048,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1658 u94 94),(R (R Z5821 u109 109) u112 112),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2719,(R Z6903 u82 82),Z2719,Z2719⟩,⟨(R Z4223 u109 109),Z7782,(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z796,(R Z5219 u91 91),Z796,Z796⟩,⟨Z1717,Z5854,Z1717,Z1717⟩,⟨(R u126 Z2807 126),Z6940,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z292,Z4577,Z292,Z292⟩,⟨Z1056,Z5369,Z1056,Z1056⟩,⟨(R (R Z1920 u69 69) u103 103),Z6270,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7107,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z452,Z4793,Z452,Z452⟩,⟨Z1217,(R (R Z5484 u91 91) u109 109),Z1217,Z1217⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6674,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3424,(R Z7309 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z588,Z4947,Z588,Z588⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5709 u109 109),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z6805 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3800,(R Z7552 u82 82),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4345 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),Z5271,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1751 100),(R Z5990 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2849 u63 63),Z6987,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4651 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5397 u112 112),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z6370 u82 82),Z1957,Z1957⟩,⟨(R u126 Z3201 126),Z7162,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z478,(R Z4819 u112 112),Z478,Z478⟩,⟨(R u57 Z1248 57),(R Z5504 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 (R u107 Z2220 107) 111),Z6725,(R u111 (R u107 Z2220 107) 111),(R u111 (R u107 Z2220 107) 111)⟩,⟨Z3491,Z7347,Z3491,Z3491⟩⟩,⟨⟨Z625,Z4976,Z625,Z625⟩,⟨Z1565,Z5745,Z1565,Z1565⟩,⟨(R (R Z2610 u82 82) u116 116),Z6857,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,⟨Z4010,(R Z7641 u116 116),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z5304,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6074,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2897,(R Z7039 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z361 71),Z4713,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R Z5424 u91 91) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z6474,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,(R Z7204 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z499,(R Z4860 u109 109),Z499,Z499⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5570 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6749,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3548,(R (R Z7409 u82 82) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z680,(R (R Z5029 u109 109) u112 112),Z680,Z680⟩,⟨Z1637,Z5776,Z1637,Z1637⟩,⟨(R (R Z2660 u116 116) u123 123),Z6889,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z4083,Z7719,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4539,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5333 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6146,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4769 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R (R Z5457 u91 91) u112 112),Z1182,Z1182⟩,⟨(R u100 Z2068 100),(R Z6554 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3372,Z7244,Z3372,Z3372⟩⟩,⟨⟨Z557,Z4889,Z557,Z557⟩,⟨(R u84 Z1431 84),Z5615,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2472,Z6768,Z2472,Z2472⟩,⟨Z3649,Z7478,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),(R Z5193 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5826 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6909,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4239,(R Z7835 u116 116),Z4239,Z4239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4255 u91 91),Z7845,(R u1 Z6 1)⟩,⟨Z768,Z5203,Z768,Z768⟩,⟨(R u65 Z1689 65),(R Z5838 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2758,Z6920,Z2758,Z2758⟩⟩,⟨⟨Z268,(R Z4558 u109 109),Z268,Z268⟩,⟨Z1030,Z5341,Z1030,Z1030⟩,⟨Z1873,Z6174,Z1873,Z1873⟩,⟨(R u57 Z2947 57),(R Z7072 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4779,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,(R Z5462 u91 91),Z1198,Z1198⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩,⟨⟨Z573,Z4896,Z573,Z573⟩,⟨(R u84 Z1437 84),(R Z5632 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2507,Z6778,Z2507,Z2507⟩,⟨Z3689,(R Z7508 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z807 u79 79) u112 112),Z5237,(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨(R Z1735 u36 36),Z5863,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2816 126),Z6965,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4583,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1070 u69 69),Z5376,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1925,Z6318,Z1925,Z1925⟩,⟨Z3071,Z7123,Z3071,Z3071⟩⟩,⟨⟨Z459,(R Z4799 u91 91),Z459,Z459⟩,⟨Z1223,(R (R Z5490 u91 91) u112 112),Z1223,Z1223⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6710 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7326,Z3441,Z3441⟩⟩,⟨⟨Z596,(R Z4953 u91 91),Z596,Z596⟩,⟨(R (R Z1495 u94 94) u125 125),Z5714,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2551 121),Z6823,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3824,Z7582,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4359 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z869,(R (R Z5285 u109 109) u112 112),Z869,Z869⟩,⟨Z1756,Z6010,Z1756,Z1756⟩,⟨Z2855,(R Z6996 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z334,(R Z4666 u112 112),Z334,Z334⟩,⟨Z1118,Z5403,Z1118,Z1118⟩,⟨Z1968,(R (R Z6394 u82 82) u116 116),Z1968,Z1968⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7182,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z483,Z4824,Z483,Z483⟩,⟨(R u121 Z1271 121),Z5540,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 (R u107 Z2233 107) 111),Z6733,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,⟨Z3503,Z7364,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z4989,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1581,(R Z5763 u109 109),Z1581,Z1581⟩,⟨Z2619,Z6870,Z2619,Z2619⟩,⟨Z4026,Z7667,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4442 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z947 84),(R Z5314 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1846 100),Z6098,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2908,Z7047,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z366 71),Z4735,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5432 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2032,Z6502,Z2032,Z2032⟩,⟨Z3323,Z7222,Z3323,Z3323⟩⟩,⟨⟨(R Z518 u43 43),Z4865,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1353,Z5579,Z1353,Z1353⟩,⟨(R u100 Z2288 100),(R Z6754 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3609,(R Z7442 u116 116),Z3609,Z3609⟩⟩,⟨⟨Z689,(R Z5038 u112 112),Z689,Z689⟩,⟨Z1649,Z5783,Z1649,Z1649⟩,⟨Z2667,Z6894,Z2667,Z2667⟩,⟨(R Z4195 u91 91),(R Z7742 u28 28),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4273,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z775,(R Z5211 u91 91),Z775,Z775⟩,⟨(R u65 Z1698 65),(R Z5843 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2767 u125 125),Z6925,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z272,(R Z4563 u112 112),Z272,Z272⟩,⟨Z1044,Z5347,Z1044,Z1044⟩,⟨Z1885,Z6206,Z1885,Z1885⟩,⟨(R u121 Z2953 121),Z7078,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4784 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),(R Z5468 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2100 57),Z6634,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3388,Z7278,Z3388,Z3388⟩⟩,⟨⟨Z578,Z4931,Z578,Z578⟩,⟨(R Z1443 u91 91),Z5638,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u57 Z2521 57),Z6788,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3703,(R Z7518 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4327 u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),Z5258,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),Z5954,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2826,Z6977,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z305 7),(R Z4627 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u69 69),Z5380,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6334,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7139,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z467,(R (R Z4806 u91 91) u112 112),Z467,Z467⟩,⟨(R u84 Z1227 84),(R Z5495 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2180,Z6716,Z2180,Z2180⟩,⟨Z3447,Z7332,Z3447,Z3447⟩⟩,⟨⟨Z603,(R Z4960 u91 91),Z603,Z603⟩,⟨Z1553,(R Z5732 u112 112),Z1553,Z1553⟩,⟨Z2576,Z6833,Z2576,Z2576⟩,⟨Z3868,Z7612,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4382,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z5293 u112 112),Z882,Z882⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u127 Z2866 127),Z7016,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5408,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1973,Z6434,Z1973,Z1973⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7191,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z487,Z4835,Z487,Z487⟩,⟨Z1288,Z5548,Z1288,Z1288⟩,⟨Z2255,Z6740,Z2255,Z2255⟩,⟨Z3519,Z7383,Z3519,Z3519⟩⟩,⟨⟨Z657,(R Z5013 u109 109),Z657,Z657⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5768 u112 112),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2626,(R Z6876 u116 116),Z2626,Z2626⟩,⟨Z4035,Z7677,Z4035,Z4035⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4458,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1002 84),(R (R Z5320 u91 91) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1853 100),Z6118,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2924,Z7052,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z370 71),(R Z4744 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z5437 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2045,Z6518,Z2045,Z2045⟩,⟨Z3328,Z7232,Z3328,Z3328⟩⟩,⟨⟨Z546,(R Z4880 u109 109),Z546,Z546⟩,⟨Z1360,Z5606,Z1360,Z1360⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z6760,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,⟨Z3633,(R (R Z7451 u28 28) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z701 u94 94),Z5044,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1654 u94 94),(R (R Z5818 u109 109) u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6899 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z4213,(R (R Z7757 u28 28) u116 116),Z4213,Z4213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4283 u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,(R Z5216 u91 91),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z5848 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2800 126),(R Z6932 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z289,Z4570,Z289,Z289⟩,⟨Z1051,Z5363,Z1051,Z1051⟩,⟨Z1895,Z6230,Z1895,Z1895⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7089 u82 82),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z444,Z4789,Z444,Z444⟩,⟨Z1212,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z6654,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R Z7297 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z583,Z4942,Z583,Z583⟩,⟨Z1464,Z5645,Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R Z6795 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3793,(R Z7533 u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4338 u91 91) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),Z5266,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,(R Z5974 u82 82),Z1746,Z1746⟩,⟨Z2832,(R Z6982 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z314 7),(R Z4642 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,(R Z5393 u109 109),Z1082,Z1082⟩,⟨Z1951,(R Z6354 u82 82),Z1951,Z1951⟩,⟨(R Z3120 u123 123),Z7158,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z473,(R Z4810 u91 91),Z473,Z473⟩,⟨(R u57 Z1239 57),(R Z5500 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6720,Z2187,Z2187⟩,⟨Z3472,Z7339,Z3472,Z3472⟩⟩,⟨⟨Z621,(R Z4964 u91 91),Z621,Z621⟩,⟨Z1558,Z5740,Z1558,Z1558⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6842 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z3990 u91 91),(R Z7633 u28 28),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4411,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),Z5298,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6054,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2884,Z7026,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z342 7),Z4698,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z5413,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6462,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3301 126),(R Z7200 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z491,Z4853,Z491,Z491⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5566 u112 112),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6746 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3545,Z7391,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5017,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5772 u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z6886,Z2652,Z2652⟩,⟨Z4054,Z7706,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4515,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R Z5324 u91 91),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u100 Z1862 100),Z6134,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2928,Z7057,Z2928,Z2928⟩⟩,⟨⟨(R u1 Z392 1),Z4748,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z5441 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u36 36),(R Z6542 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3355,Z7240,Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z4885 u112 112),Z551,Z551⟩,⟨(R (R Z1364 u28 28) u155 155),Z5612,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2393 126),(R Z6765 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3644,Z7474,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),Z5049,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z5823 u109 109),Z1659,Z1659⟩,⟨Z2732,Z6904,Z2732,Z2732⟩,⟨(R Z4226 u112 112),Z7783,(R Z4226 u112 112),(R Z4226 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,(R Z5220 u91 91),Z798,Z798⟩,⟨Z1720,Z5855,Z1720,Z1720⟩,⟨(R u126 Z2809 126),(R (R Z6949 u28 28) u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z293,Z4578,Z293,Z293⟩,⟨Z1058,Z5370,Z1058,Z1058⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z6286 u116 116),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7112,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨(R u84 Z1219 84),(R (R Z5485 u91 91) u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2140,(R Z6682 u116 116),Z2140,Z2140⟩,⟨Z3425,(R Z7314 u82 82),Z3425,Z3425⟩⟩,⟨⟨Z589,Z4948,Z589,Z589⟩,⟨Z1484,(R Z5710 u112 112),Z1484,Z1484⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3818,(R Z7553 u82 82),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4346 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z5272,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1752 100),Z5994,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2850 u63 63),Z6988,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4654 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5398 u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1960,(R Z6374 u82 82),Z1960,Z1960⟩,⟨(R u126 Z3202 126),Z7166,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z479,Z4820,Z479,Z479⟩,⟨(R u57 Z1250 57),(R Z5506 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 (R u107 Z2222 107) 111),Z6726,(R u111 (R u107 Z2222 107) 111),(R u111 (R u107 Z2222 107) 111)⟩,⟨Z3495,Z7348,Z3495,Z3495⟩⟩,⟨⟨Z631,Z4977,Z631,Z631⟩,⟨Z1574,Z5748,Z1574,Z1574⟩,⟨(R Z2611 u82 82),Z6858,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z4011,(R Z7646 u28 28),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4430,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),Z5305,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1794 100),Z6078,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7040,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z362 71),Z4714,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5425 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6478,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,(R Z7209 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z505,(R Z4861 u112 112),Z505,Z505⟩,⟨(R Z1337 u94 94),Z5572,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z6750 u82 82),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3550,Z7417,Z3550,Z3550⟩⟩,⟨⟨Z682,(R Z5033 u109 109),Z682,Z682⟩,⟨Z1638,Z5777,Z1638,Z1638⟩,⟨(R (R Z2661 u116 116) u123 123),Z6890,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨(R Z4091 u109 109),(R Z7721 u116 116),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨Z247,Z4543,Z247,Z247⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5334,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6150,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4774,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1184,(R Z5458 u91 91),Z1184,Z1184⟩,⟨(R u100 Z2069 100),(R (R Z6562 u28 28) u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3373,(R Z7246 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z559,Z4890,Z559,Z559⟩,⟨Z1432,(R (R Z5625 u109 109) u112 112),Z1432,Z1432⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z6771,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3651,(R Z7484 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),Z5198,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),(R Z5829 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6911,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4243,Z7836,Z4243,Z4243⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4262,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z770,Z5205,Z770,Z770⟩,⟨(R u65 Z1692 65),(R Z5839 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2761,Z6921,Z2761,Z2761⟩⟩,⟨⟨Z269,(R Z4559 u109 109),Z269,Z269⟩,⟨Z1032,Z5342,Z1032,Z1032⟩,⟨Z1876,Z6182,Z1876,Z1876⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7075,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z427 65),Z4780,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1202,(R (R Z5465 u91 91) u109 109),Z1202,Z1202⟩,⟨(R u57 Z2089 57),Z6614,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z7266,Z3384,Z3384⟩⟩,⟨⟨Z574,Z4899,Z574,Z574⟩,⟨(R u84 Z1438 84),(R Z5633 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2509 57),Z6782,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R (R Z7510 u82 82) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z808 u79 79) u112 112),Z5241,(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R Z1736 u36 36),Z5864,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2818 126),Z6971,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4622 u109 109) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1072 u69 69),Z5377,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1928,Z6322,Z1928,Z1928⟩,⟨Z3079,Z7127,Z3079,Z3079⟩⟩,⟨⟨Z460,(R Z4800 u91 91),Z460,Z460⟩,⟨Z1224,(R (R Z5491 u91 91) u112 112),Z1224,Z1224⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6713,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3443,Z7327,Z3443,Z3443⟩⟩,⟨⟨Z597,(R Z4955 u91 91),Z597,Z597⟩,⟨(R (R Z1496 u94 94) u125 125),Z5715,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2556,Z6824,Z2556,Z2556⟩,⟨Z3825,(R Z7591 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4362 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z871,(R Z5286 u109 109),Z871,Z871⟩,⟨Z1757,Z6014,Z1757,Z1757⟩,⟨(R u127 Z2856 127),(R (R Z6999 u28 28) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4674,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5404,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1969,(R Z6398 u82 82),Z1969,Z1969⟩,⟨(R u127 Z3246 127),Z7183,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z484,Z4828,Z484,Z484⟩,⟨(R u121 Z1279 121),(R Z5544 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u107 Z2239 107) u123 123),Z6736,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3505,Z7371,Z3505,Z3505⟩⟩,⟨⟨Z652,Z5002,Z652,Z652⟩,⟨(R u127 Z1583 127),(R Z5764 u109 109),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2620,(R Z6872 u116 116),Z2620,Z2620⟩,⟨Z4027,Z7673,Z4027,Z4027⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4446,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z950 84),(R Z5316 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1848 100),Z6102,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2912,Z7048,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z367 71),(R Z4736 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5433 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2033,Z6506,Z2033,Z2033⟩,⟨Z3325,Z7226,Z3325,Z3325⟩⟩,⟨⟨(R Z519 u43 43),Z4866,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1355,Z5582,Z1355,Z1355⟩,⟨Z2313,Z6756,Z2313,Z2313⟩,⟨Z3610,(R Z7445 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z693,(R Z5039 u112 112),Z693,Z693⟩,⟨Z1650,Z5784,Z1650,Z1650⟩,⟨Z2668,Z6895,Z2668,Z2668⟩,⟨Z4199,(R Z7743 u28 28),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,(R Z5212 u91 91),Z777,Z777⟩,⟨(R u65 Z1700 65),(R Z5844 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2769 u125 125),Z6926,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z284,Z4565,Z284,Z284⟩,⟨Z1046,Z5348,Z1046,Z1046⟩,⟨Z1888,Z6210,Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z7080 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,Z4785,Z436,Z436⟩,⟨(R Z1208 u20 20),(R Z5469 u91 91),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2102 57),Z6638,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,Z7279,Z3390,Z3390⟩⟩,⟨⟨Z579,Z4934,Z579,Z579⟩,⟨Z1447,Z5640,Z1447,Z1447⟩,⟨(R u57 Z2522 57),Z6789,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3706,(R (R Z7520 u82 82) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z35,(R Z4329 u91 91),Z35,Z35⟩,⟨(R u1 Z817 1),(R Z5260 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),Z5958,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2828,Z6978,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z306 7),(R Z4631 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z5390 u109 109) u112 112),Z1076,Z1076⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6342 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7146,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z469,(R Z4807 u91 91),Z469,Z469⟩,⟨Z1228,(R Z5496 u91 91),Z1228,Z1228⟩,⟨Z2183,(R Z6717 u82 82),Z2183,Z2183⟩,⟨Z3469,Z7335,Z3469,Z3469⟩⟩,⟨⟨Z609,(R Z4961 u91 91),Z609,Z609⟩,⟨Z1554,(R Z5733 u112 112),Z1554,Z1554⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6834,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3974,Z7618,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z88,Z4383,Z88,Z88⟩,⟨Z883,(R Z5294 u112 112),Z883,Z883⟩,⟨Z1777,Z6038,Z1777,Z1777⟩,⟨(R u127 Z2869 127),Z7022,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4685,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5409,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1974,(R Z6442 u116 116),Z1974,Z1974⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7192 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z488,Z4836,Z488,Z488⟩,⟨Z1296,Z5549,Z1296,Z1296⟩,⟨Z2258,Z6742,Z2258,Z2258⟩,⟨Z3521,Z7384,Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z5014 u112 112),Z663,Z663⟩,⟨Z1606,(R Z5769 u112 112),Z1606,Z1606⟩,⟨Z2632,Z6877,Z2632,Z2632⟩,⟨Z4038,(R Z7691 u28 28),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4462,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1004 84),(R Z5321 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1855 100),Z6122,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2925 u116 116),(R Z7054 u82 82),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z386,Z4745,Z386,Z386⟩,⟨(R u71 Z1167 71),(R Z5438 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2046,(R Z6526 u116 116),Z2046,Z2046⟩,⟨Z3351,Z7233,Z3351,Z3351⟩⟩,⟨⟨Z547,(R Z4881 u109 109),Z547,Z547⟩,⟨Z1361,(R Z5609 u109 109),Z1361,Z1361⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6762 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3635,Z7455,Z3635,Z3635⟩⟩,⟨⟨(R Z702 u94 94),Z5045,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1655 u94 94),(R (R Z5819 u109 109) u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6900,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z4214,Z7770,Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4286 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z783,(R Z5217 u91 91),Z783,Z783⟩,⟨Z1706,(R Z5850 u112 112),Z1706,Z1706⟩,⟨(R u126 Z2803 126),(R Z6936 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z290,Z4574,Z290,Z290⟩,⟨Z1053,(R Z5366 u112 112),Z1053,Z1053⟩,⟨Z1903,Z6234,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7094 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z446,(R Z4791 u109 109),Z446,Z446⟩,⟨(R u84 Z1213 84),(R (R Z5482 u91 91) u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2119 121),Z6658,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,Z7300,Z3417,Z3417⟩⟩,⟨⟨Z584,(R Z4945 u112 112),Z584,Z584⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5648,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2538 121),(R Z6800 u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3795,(R Z7540 u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4339 u91 91) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z827 1),(R Z5269 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1749 100),Z5978,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2847 u63 63),Z6984,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4643 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5394 u109 109),Z1088,Z1088⟩,⟨Z1954,(R Z6358 u82 82),Z1954,Z1954⟩,⟨(R Z3123 u116 116),Z7159,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z476,(R Z4811 u91 91),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5501 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,(R Z6721 u28 28),Z2188,Z2188⟩,⟨Z3473,Z7342,Z3473,Z3473⟩⟩,⟨⟨Z623,Z4969,Z623,Z623⟩,⟨Z1559,Z5741,Z1559,Z1559⟩,⟨(R Z2607 u116 116),(R Z6844 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3998,Z7637,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4413,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z888 u20 20),Z5300,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6058,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2885,Z7027,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z343 7),Z4702,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5415,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3303 126),(R Z7202 u82 82),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z492,Z4856,Z492,Z492⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5567 u112 112),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2271 107),Z6747,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3546,(R (R Z7401 u28 28) u82 82),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5018,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5774,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2655,(R Z6887 u82 82),Z2655,Z2655⟩,⟨Z4058,Z7712,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4526 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R Z5325 u91 91),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R (R u100 Z1865 100) u116 116),Z6138,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R Z2929 u116 116),(R Z7058 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4749,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R Z5454 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u36 36),(R Z6546 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩,⟨⟨Z553,(R Z4886 u112 112),Z553,Z553⟩,⟨(R (R Z1365 u28 28) u155 155),Z5613,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2394 126),Z6766,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3645,Z7475,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),Z5052,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5824 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6905,Z2735,Z2735⟩,⟨(R Z4227 u112 112),(R Z7785 u116 116),(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z801,(R Z5227 u109 109),Z801,Z801⟩,⟨Z1729,Z5857,Z1729,Z1729⟩,⟨(R u126 Z2812 126),(R Z6953 u82 82),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4579,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1060,Z5371,Z1060,Z1060⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z6294 u82 82),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R u57 Z3020 57),Z7113,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z455,Z4795,Z455,Z455⟩,⟨(R u84 Z1220 84),(R (R Z5486 u91 91) u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2145,Z6686,Z2145,Z2145⟩,⟨Z3427,(R Z7319 u82 82),Z3427,Z3427⟩⟩,⟨⟨Z591,Z4949,Z591,Z591⟩,⟨Z1485,Z5711,Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3820,(R (R Z7555 u82 82) u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4347 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z5273,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1753 100),Z5998,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2851 u63 63),(R Z6990 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4659 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5399 u112 112),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1963,(R Z6378 u82 82),Z1963,Z1963⟩,⟨(R u126 Z3204 126),Z7175,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z480,Z4821,Z480,Z480⟩,⟨(R u57 Z1251 57),Z5515,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2224 107),Z6730,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3498,Z7349,Z3498,Z3498⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4985,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1577 u63 63),Z5750,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2612 u82 82) u116 116),Z6859,(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,⟨(R Z4019 u109 109),(R (R Z7650 u28 28) u116 116),(R Z4019 u109 109),(R Z4019 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4431,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),Z5308,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6082,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7041,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z363 71),Z4715,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5426 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),(R Z6486 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,(R (R Z7213 u82 82) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z514,Z4862,Z514,Z514⟩,⟨(R (R Z1339 u82 82) u94 94),Z5574,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u107 Z2278 107),Z6751,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3551,Z7428,Z3551,Z3551⟩⟩,⟨⟨Z683,(R Z5034 u109 109),Z683,Z683⟩,⟨Z1640,Z5779,Z1640,Z1640⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6891 u28 28),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z4113,Z7722,Z4113,Z4113⟩⟩⟩,⟨⟨⟨Z263,Z4545,Z263,Z263⟩,⟨Z1023,Z5336,Z1023,Z1023⟩,⟨(R (R u100 Z1869 100) u116 116),Z6154,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u57 Z2941 57),Z7063,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4776 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1191,(R Z5459 u91 91),Z1191,Z1191⟩,⟨Z2072,(R Z6566 u28 28),Z2072,Z2072⟩,⟨Z3375,Z7247,Z3375,Z3375⟩⟩,⟨⟨Z561,Z4891,Z561,Z561⟩,⟨Z1433,(R Z5626 u109 109),Z1433,Z1433⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z6773,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3661,(R Z7495 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R Z5200 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5830 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6912,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4246,(R Z7838 u116 116),Z4246,Z4246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41716 ok41716)
