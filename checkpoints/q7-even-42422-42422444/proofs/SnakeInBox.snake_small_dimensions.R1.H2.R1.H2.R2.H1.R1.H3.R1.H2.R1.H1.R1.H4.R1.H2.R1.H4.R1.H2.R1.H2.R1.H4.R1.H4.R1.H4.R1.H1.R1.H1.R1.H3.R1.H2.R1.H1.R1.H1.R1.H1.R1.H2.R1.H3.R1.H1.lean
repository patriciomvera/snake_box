import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s38423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 1044923083607834632) (lf 57349)) (node (lf 15503515811) (lf 1035944469373550620) (lf 999913472794427462) (lf 15503515811)) (node (lf 114912455598217) (lf 112158642372666) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266394278) (lf 1103472078054785036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 98965375107124) (lf 7453250294686092181516) (lf 614411)) (node (lf 7449468967) (lf 7896161321232462676012) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 963875880487796800) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 1130493676758532122) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 1035937874518523976) (lf 855766397270605846) (lf 14161191059)) (node (lf 1499317) (lf 900818889976905780) (lf 1499317) (lf 1499317)) (node (lf 135254360342678) (lf 8412724216084984234060) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326211) (lf 1130511269750145062) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 981879282806915100) (lf 1071984265401319528) (lf 1302559)) (node (lf 46734143692867) (lf 8412634131997808754742) (lf 46734143692867) (lf 46734143692867)) (node (lf 122610245099679) (lf 14630600794) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424565) (lf 138002668585030) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138823) (lf 3408249) (lf 7674701293364533772296) (lf 1138823)) (node (lf 1908901) (lf 1026943867054456860) (lf 1071984262045827160) (lf 1908901)) (node (lf 99740291179273090748661770) (lf 1026940568519524410) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 1130525561656688652) (lf 15638257865) (lf 15638257865))) (node (node (lf 253969) (lf 100064886734902) (lf 7453160227091591118868) (lf 253969)) (node (lf 1369129474381430828) (lf 119858310889516) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8265082710607389065360) (lf 1035933475868033088) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800663) (lf 137999850668070) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558232961156) (lf 1117009264881107028) (lf 738678310154043418) (lf 116558232961156)) (node (lf 12953559213) (lf 9150548929844295155764) (lf 12953559213) (lf 12953559213)) (node (lf 66526426865737) (lf 8412679184486756958292) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 1130507971483648042) (lf 3326221) (lf 3326221))) (node (node (lf 14966841503) (lf 100059450884124) (lf 999890383050162214) (lf 14966841503)) (node (lf 125908377215173) (lf 981884781439172662) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 125352782151780) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 134704133767248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 117656804573195) (lf 999873890375893000) (lf 1409392645)) (node (lf 94569476931722) (lf 7527082324569524437036) (lf 94569476931722) (lf 94569476931722)) (node (lf 5167996997) (lf 868410) (lf 5167996997) (lf 5167996997)) (node (lf 827469) (lf 1130507970007253012) (lf 827469) (lf 827469))) (node (node (lf 1302663) (lf 117657073008698) (lf 6494019607249497178132) (lf 1302663)) (node (lf 3959840803) (lf 11543756844) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 8043744296414825070664) (lf 14430134419) (lf 14430134419)) (node (lf 206716307046488) (lf 138004279853160) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 963857191810515078) (lf 119855828156506) (lf 1044919782925336602) (lf 963857191810515078)) (node (lf 96114251522628260181950494) (lf 98964503085108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956933029675162) (lf 14227947604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 138000521019440) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 123151745237020) (lf 96762929397808) (lf 11476967587)) (node (lf 56630151028807) (lf 136351656640566) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 1130488177992351752) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 1103512766159634536) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 136348502523932) (lf 7674512144379207122956) (lf 188423)) (node (lf 97318390243469) (lf 94566456180780) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 7896125303430559924288) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1130494776001740822) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 8456192007) (lf 1044916484390453268) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 1116991671687921716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 125357748158536) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438225983) (lf 1103496268921569316) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738724379) (lf 126452897923174) (lf 1044939577892864062) (lf 50031738724379)) (node (lf 106115691323553) (lf 7379562420672666271798) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825498701911) (lf 1035945569153761366) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 138001460691006) (lf 3260711) (lf 3260711))) (node (node (lf 11611185285) (lf 105561572507676) (lf 1071961172301512766) (lf 11611185285)) (node (lf 44535120453641) (lf 963880277192015930) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099004218327990436) (lf 1130514566271811592) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 7010438362724686807048) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286727) (lf 3342697) (lf 6272640657369000624136) (lf 286727)) (node (lf 8486322024707295297670) (lf 116556688949276) (lf 130849266401350) (lf 8486322024707295297670)) (node (lf 114362699776136) (lf 1026937269984591930) (lf 114362699776136) (lf 114362699776136)) (node (lf 1108016365720846502) (lf 1130496974353940492) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 954862086377865268) (lf 855760900920426508) (lf 1663115)) (node (lf 12819243183) (lf 954857686116761644) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 119859653066816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1130507970409906202) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 963882479503720524) (lf 882787996242837526) (lf 14161240211)) (node (lf 1581237) (lf 112162266251316) (lf 1581237) (lf 1581237)) (node (lf 48934106603593) (lf 1026932872340865100) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 1130514568285077542) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 98959939239964) (lf 936838887815823396) (lf 4228112407)) (node (lf 55531042086981) (lf 954863183674900534) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 1117012562812010586) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408183) (lf 138003608223814) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3506553) (lf 882780298453483528) (lf 1204363)) (node (lf 15637815433) (lf 1117015860944044060) (lf 15637815433) (lf 15637815433)) (node (lf 120410416455883) (lf 1117012562409111610) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016073) (lf 1103464382010146836) (lf 16712016073) (lf 16712016073))) (node (node (lf 385055) (lf 981884783653765174) (lf 6272586620770541846548) (lf 385055)) (node (lf 11879702701) (lf 123156845821996) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229187940496) (lf 136352327729216) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986667575) (lf 138001461280830) (lf 7986667575) (lf 7986667575))) (node (node (lf 116560313360516) (lf 1008923973335646294) (lf 87971265708058) (lf 116560313360516)) (node (lf 35738356244535) (lf 9150566944242804670516) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288969) (lf 8265123246295321624660) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 1130517867088445482) (lf 3260687) (lf 3260687))) (node (node (lf 123156108132496) (lf 981884780365135900) (lf 1044926379995103270) (lf 123156108132496)) (node (lf 117111747289221) (lf 123157516910646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564941984) (lf 136354877866086) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506497) (lf 1130531063778312272) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 9328607260) (lf 8781695088973470040072) (lf 9463472261)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 1032250) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 1130514567077117972) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 7114014727) (lf 855765297758978068) (lf 1695903)) (node (lf 12282388643) (lf 7822239241346715402292) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 963880279876485192) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284712) (lf 1103475378200330276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1543675913) (lf 1117015862219309152) (lf 90170691616804) (lf 1543675913)) (node (lf 105565935550622) (lf 864791188308705334) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305051) (lf 1117009264277127252) (lf 15101305051) (lf 15101305051)) (node (lf 3375389) (lf 1130517867491098672) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 136347495383068) (lf 1071953475720118320) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 918839882200645690) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806309) (lf 1130493675550572552) (lf 6778806309) (lf 6778806309)) (node (lf 3260747) (lf 630578720528236552) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 94561892663303) (lf 8781316788803793485836) (lf 1237127)) (node (lf 846773498580123788) (lf 7527172396562072010796) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449747535) (lf 918839884214009920) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 1130507970141470742) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 963875882433953856) (lf 765699907649880086) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 8043645206227906461748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 109959619362888) (lf 1761367) (lf 1761367)) (node (lf 1720444884026638398) (lf 1130525563267301412) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85231410240267290920763402) (lf 136348770959466) (lf 111061412429894) (lf 85231410240267290920763402)) (node (lf 9445602264933595480224) (lf 8412580088802280210486) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69825364451407) (lf 1117010363385987158) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 1130534361105285182) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499013) (lf 1026930672914726940) (lf 999906875724578884) (lf 99517413499013)) (node (lf 48933703852101) (lf 13422362682) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029942616135) (lf 137997836812296) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440987) (lf 7674521149379438624776) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 747672310840082440) (lf 548883)) (node (lf 1450151) (lf 14362001436) (lf 999910174259609674) (lf 1450151)) (node (lf 1044949476249731208) (lf 981902372551442490) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66527500755017) (lf 1130511268005314572) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 12080701492) (lf 999876089399148556) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 8265105209906579554348) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 1008911876761583680) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 1130517866014703642) (lf 2007253) (lf 2007253))) (node (node (lf 3557007381) (lf 13691347020) (lf 1044917583901933590) (lf 3557007381)) (node (lf 34638576115755) (lf 8265096207105371308084) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769431) (lf 126457528238156) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 137999850078246) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 954862082686615580) (lf 1071946878650351652) (lf 10805829783)) (node (lf 117111478853827) (lf 8412679167994082541622) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457315920) (lf 1026943868799320160) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 138004682096710) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3416479) (lf 936823494653034504) (lf 1597587)) (node (lf 32438747504683) (lf 1117018059967332380) (lf 32438747504683) (lf 32438747504683)) (node (lf 927853687049044106) (lf 123153758814266) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181459499) (lf 137999447916564) (lf 7181459499) (lf 7181459499))) (node (node (lf 1187979) (lf 100062672109579) (lf 765699907515662356) (lf 1187979)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933443) (lf 112163608428616) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 138002266587210) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691241495) (lf 1117010364392734806) (lf 747682206444732442) (lf 3691241495)) (node (lf 69823350956079) (lf 9150593965840568942644) (lf 69823350956079) (lf 69823350956079)) (node (lf 52232909905947) (lf 8412724220483030745172) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 1103509463463952426) (lf 3211543) (lf 3211543))) (node (node (lf 123158188531856) (lf 12214255644) (lf 8560081977201117233194) (lf 123158188531856)) (node (lf 7822338331541218279556) (lf 125356540198966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 1032298) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 134705744511064) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 116557292929052) (lf 6051198665889813790732) (lf 10000375941)) (node (lf 26941055082509) (lf 819749697295401004) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 7896107289032050409536) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503516619794991923246) (lf 1130525562193559572) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 475143) (lf 882786896731209748) (lf 1140957193)) (node (lf 169328347856932) (lf 100067638165556) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531272257522515988) (lf 981894678385999944) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056381) (lf 1103486373316771876) (lf 2056381) (lf 2056381))) (node (node (lf 153937533648916) (lf 15301959780) (lf 1044926383753330726) (lf 153937533648916)) (node (lf 1581121) (lf 981884780365168694) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 9150566962934502342742) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 1103509463866605616) (lf 3522845) (lf 3522845))) (node (node (lf 55528894341157) (lf 954868679756480540) (lf 104459510792254) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1008911876090232890) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134550210374361710628) (lf 1103478674856214536) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211601) (lf 7231790284410349322248) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899086345) (lf 981879286095626284) (lf 765699906978791436) (lf 4899086345)) (node (lf 3288719403) (lf 109962706092076) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 8043735284817523802176) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 1130514567211335702) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252833928) (lf 105562445267008) (lf 999887088273571862) (lf 7674638256168252833928)) (node (lf 12282388631) (lf 9150449850652492824628) (lf 12282388631) (lf 12282388631)) (node (lf 52232641372183) (lf 116561923440716) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 1130534359360454692) (lf 3162371) (lf 3162371))) (node (node (lf 119857371897994) (lf 16643981319) (lf 127554087092294) (lf 119857371897994)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424664121374) (lf 1117010363788755030) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326251) (lf 134703328460868) (lf 3326251) (lf 3326251))) (node (node (lf 1368103) (lf 981896874993221660) (lf 999906875724726340) (lf 1368103)) (node (lf 48933166948361) (lf 963882476215304250) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 1130531058946473992) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 8559982879317617229832) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 765686709349597192) (lf 1138821)) (node (lf 1908903) (lf 1026940568519524380) (lf 1044949469739286608) (lf 1908903)) (node (lf 50033081278531) (lf 14362001466) (lf 50033081278531) (lf 50033081278531)) (node (lf 128108608659657) (lf 1130514566540247052) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 774698310208405636) (lf 1116991672963498036) (lf 6051207677487115059220) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 117659287601196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724066449) (lf 1026926275271098432) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147495) (lf 1130534358689366042) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 1008922873824018516) (lf 999881586957287446) (lf 46732801187861)) (node (lf 1414164371814629402) (lf 954862085505450036) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120901719) (lf 136353133035596) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 1130531060959739942) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 1035926877187244060) (lf 8781505954281794551846) (lf 12819095707)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 136354475212896) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211583) (lf 1130525565817438282) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3441023) (lf 1071931485487415304) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 868380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 125352782102586) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 1130496974890811412) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695889) (lf 1116992772475125814) (lf 738671708655091732) (lf 1695889)) (node (lf 3959857203) (lf 11543593004) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 954873079279550536) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 16845635672) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 14630838362) (lf 855768597501820954) (lf 100615985488019)) (node (lf 69823216705567) (lf 9150611980239078457396) (lf 69823216705567) (lf 69823216705567)) (node (lf 1558297154224209946) (lf 1026937270387376212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424537) (lf 1130507971886301232) (lf 3424537) (lf 3424537))) (node (node (lf 2886000675) (lf 109955995090972) (lf 909820589123387434) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1035927978309894198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 1130480481410842632) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 1103509466953613406) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 9329000476) (lf 7010429357724455305228) (lf 13221666949)) (node (lf 97318390292621) (lf 918828887084318764) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 109964048269376) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040902830) (lf 1130534358286712852) (lf 16040902830) (lf 16040902830))) (node (node (lf 5435957257) (lf 136347495383047) (lf 1044916484390305812) (lf 5435957257)) (node (lf 12148170901) (lf 918833285130829876) (lf 12148170901) (lf 12148170901)) (node (lf 121510330785989) (lf 9150593976835685220424) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007261) (lf 134701180829732) (lf 2007261) (lf 2007261))) (node (node (lf 32437673631771) (lf 15436144742) (lf 104464342630462) (lf 32437673631771)) (node (lf 12953575613) (lf 100062672142390) (lf 12953575613) (lf 12953575613)) (node (lf 53332690034767) (lf 9150593984532266614870) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309861) (lf 1130511271360757822) (lf 3309861) (lf 3309861))) (node (node (lf 11611185315) (lf 1035933474257109020) (lf 909831584239665214) (lf 11611185315)) (node (lf 57729259987013) (lf 12885426234) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474179749) (lf 1103489669972656136) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 8191020976244990836744) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900799099506311300) (lf 11543863340) (lf 738667310608580620) (lf 900799099506311300)) (node (lf 3154468903) (lf 918828889097732140) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 116561118134336) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 1103509462121775126) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 105562445430848) (lf 747680007421476886) (lf 1812127763)) (node (lf 16577388695) (lf 8265042163909842763828) (lf 16577388695) (lf 16577388695)) (node (lf 122609976631447) (lf 117661435084876) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227907) (lf 1130500274633703462) (lf 3227907) (lf 3227907))) (node (node (lf 1279038238836817932) (lf 1106046) (lf 1044949473497514064) (lf 1279038238836817932)) (node (lf 14161633475) (lf 900819988146356278) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195679) (lf 125358956118106) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309873) (lf 1103512763743715396) (lf 3309873) (lf 3309873))) (node (node (lf 10847144912192639614982) (lf 112158642372636) (lf 999910174259494982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 1035940071326974010) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 1130484879725854732) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440993) (lf 909815094786473992) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 738665110377365512) (lf 155653)) (node (lf 12282355879) (lf 116555346771996) (lf 1044949469739221062) (lf 12282355879)) (node (lf 128106595131529) (lf 963886874261880890) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071984270166999206) (lf 1130493675819008012) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155211) (lf 900818890580885556) (lf 8560054939110678544396) (lf 1155211)) (node (lf 7449600047) (lf 8265096202707324796972) (lf 7449600047) (lf 7449600047)) (node (lf 1071978771065200842) (lf 117660629778496) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056371) (lf 1130494776270176282) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 13422878792) (lf 855766398478565398) (lf 10403111059)) (node (lf 1581239) (lf 8265060178308352278580) (lf 1581239) (lf 1581239)) (node (lf 135254830145686) (lf 1008918473831350348) (lf 135254830145686) (lf 135254830145686)) (node (lf 3350935) (lf 134701315047462) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 11543085084) (lf 8560054952304818077732) (lf 2080595991)) (node (lf 55530236715075) (lf 918834386655871030) (lf 55530236715075) (lf 55530236715075)) (node (lf 1008928926708973774) (lf 119855224012890) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3506485) (lf 16442392646) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3424633) (lf 855758701897170952) (lf 1204359)) (node (lf 15637717129) (lf 1035951066443415580) (lf 8781695136252470034526) (lf 15637717129)) (node (lf 99740291233317385855918090) (lf 1035947767908483130) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835899593) (lf 1103509461450686476) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385041) (lf 900819990092513334) (lf 675621313871790100) (lf 385041)) (node (lf 1369121227842879504) (lf 981879285223211052) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 941365585509941392) (lf 12885770304) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 138000119103530) (lf 8523800631) (lf 8523800631))) (node (node (lf 116560313360530) (lf 1117009265149542484) (lf 765699907918315546) (lf 116560313360530)) (node (lf 12685058221) (lf 8265123228703135580212) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 117661971955796) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 1130511270018580522) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140627843104918) (lf 864791188308672540) (lf 909818390100131878) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 119858981978166) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345375905) (lf 136354743648356) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375425) (lf 138002668650576) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 94567328481308) (lf 1044909887320686600) (lf 2483134469)) (node (lf 95668988559498) (lf 8412526040109193527340) (lf 95668988559498) (lf 95668988559498)) (node (lf 5167996941) (lf 136347495776314) (lf 5167996941) (lf 5167996941)) (node (lf 827437) (lf 1103489670777962516) (lf 827437) (lf 827437))) (node (node (lf 1433735) (lf 119855827861562) (lf 7010528441314304147476) (lf 1433735)) (node (lf 12282405043) (lf 1116987274044571692) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 8265105225299742343240) (lf 14698569923) (lf 14698569923)) (node (lf 17249018103) (lf 138004682506350) (lf 17249018103) (lf 17249018103))) (node (node (lf 963870385950048390) (lf 119856096591962) (lf 1071941381092212762) (lf 963870385950048390)) (node (lf 106115691372719) (lf 136351522422836) (lf 106115691372719) (lf 106115691372719)) (node (lf 9224371956933029609626) (lf 116556689129556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 1103492971191943216) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 125351036928028) (lf 909823887658270768) (lf 12013838499)) (node (lf 56630687899719) (lf 12214845494) (lf 56630687899719) (lf 56630687899719)) (node (lf 1035953273856082082) (lf 134700912934920) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 1130534363923857512) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 136348770959388) (lf 666609716570521612) (lf 319495)) (node (lf 103915460010125) (lf 7822284272944942678060) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 8265060184905422045248) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1130496975025029142) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 9060728890) (lf 1071938082557329428) (lf 14026940557)) (node (lf 1499191) (lf 98964502691892) (lf 1499191) (lf 1499191)) (node (lf 1098995421161226388) (lf 9150611991234194735176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563640414) (lf 1130517866685792292) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50029859659795) (lf 126452293746699) (lf 107762877513796) (lf 50029859659795)) (node (lf 12953559201) (lf 7896071254737473241142) (lf 12953559201) (lf 12953559201)) (node (lf 69825498701903) (lf 126458199326806) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 1130525565012131902) (lf 3309863) (lf 3309863))) (node (node (lf 15369347237) (lf 954873077803057180) (lf 8781695118660283990078) (lf 15369347237)) (node (lf 57730333745223) (lf 981894675969933370) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099005867796758692) (lf 1103496267042521096) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490135) (lf 7231799291609604079624) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 747672309632122888) (lf 286731)) (node (lf 11879637157) (lf 981902372551442460) (lf 1044957166320730182) (lf 11879637157)) (node (lf 1044949476249731208) (lf 14227767354) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 1103478675124649996) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 963869285364187188) (lf 76971720097804) (lf 1155085)) (node (lf 16040468655) (lf 116559775957036) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 9150566950839874437184) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 1130511268944838682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 1026932874287022156) (lf 936831191234428950) (lf 1220629)) (node (lf 2039989) (lf 9150503893848021368884) (lf 2039989) (lf 2039989)) (node (lf 66526426882133) (lf 125358016593996) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 1103496269055787046) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 864790088797028380) (lf 90165859631140) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 116560447045686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1004422578034032798) (lf 1026943867457142880) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3424567) (lf 134705744511046) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3539321) (lf 7674728314962298044424) (lf 1335435)) (node (lf 1908873) (lf 123153758814236) (lf 1908873) (lf 1908873)) (node (lf 120410282221763) (lf 119855223881786) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 1130485979774369812) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 1026920779659116598) (lf 6493947549655459119124) (lf 647199)) (node (lf 106114751783085) (lf 9150593961442522431532) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 12885934144) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 134703329050692) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1026938371845161046) (lf 6272631660065350516762) (lf 1237015)) (node (lf 35738356244511) (lf 981883683269722164) (lf 35738356244511) (lf 35738356244511)) (node (lf 8120967257) (lf 119860995244116) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 134701583630378) (lf 3293455) (lf 3293455))) (node (node (lf 123158188531870) (lf 1026920777309929500) (lf 1071947978161979430) (lf 123158188531870)) (node (lf 125907840311429) (lf 9150593966940080570422) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 15436071014) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 1130534362313244752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 105562444922908) (lf 5534689831825006821388) (lf 10000343173)) (node (lf 3288703019) (lf 810742499382820908) (lf 3288703019) (lf 3288703019)) (node (lf 121510062301387) (lf 136347898544186) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076833871) (lf 1103496267847827476) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695919) (lf 9060565050) (lf 855765298966937620) (lf 1695919)) (node (lf 12282388627) (lf 7896026217641687826484) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 8265123239698251857992) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056411) (lf 1130496975964553252) (lf 2056411) (lf 2056411))) (node (node (lf 5972877333) (lf 123154363039840) (lf 855775199403425830) (lf 5972877333)) (node (lf 105565935485086) (lf 900819985864540214) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853205) (lf 8412697199984778100822) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 134701986283568) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 8456192028) (lf 882809985267433534) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 954868679756480570) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 1103473177297993736) (lf 7047258149) (lf 7047258149)) (node (lf 3293515) (lf 5534689829625983565832) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 954857688062918700) (lf 720660612170072076) (lf 1368199)) (node (lf 846771849111306380) (lf 7822320301741961707564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214727) (lf 112163071557696) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 1130511268676403222) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 981890281211904064) (lf 855771900197453846) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 8265006135112823734324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 136352864600136) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018081) (lf 1103509463061299236) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 9060728938) (lf 114359947362374) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 8486367065097252634678) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 117656200757334) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 134703328313412) (lf 3244331) (lf 3244331))) (node (node (lf 125906229502117) (lf 13422362652) (lf 1044942872669372484) (lf 125906229502117)) (node (lf 57729796874309) (lf 1117002666804314170) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 1103503963624030216) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490139) (lf 675614716802023432) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 8191102041038283653128) (lf 548899)) (node (lf 11879637129) (lf 1117010363385823260) (lf 1044946171204403274) (lf 11879637129)) (node (lf 1663051) (lf 1008923970718318650) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 134699570216972) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017446539126980612) (lf 12080021515) (lf 1044912086343942156) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 8412679162496524402732) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 123158187999296) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007221) (lf 137999044771866) (lf 2007221) (lf 2007221))) (node (node (lf 5704491029) (lf 1117004866834595916) (lf 1071939182068809750) (lf 5704491029)) (node (lf 34638576050203) (lf 8412670159695316156468) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 1035940072937799756) (lf 6510288983) (lf 6510288983)) (node (lf 3227913) (lf 1103503965637296166) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 981883680853491740) (lf 855775193363628070) (lf 12819112095)) (node (lf 125907571876035) (lf 8486466144289054965814) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520556818520) (lf 126458870415456) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440955) (lf 1130517869235929162) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3359103) (lf 74772696842248) (lf 1597603)) (node (lf 58827831877675) (lf 125352782102556) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 125351439925306) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7181262891) (lf 1103472078591655956) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187975) (lf 12214919222) (lf 855771900063236116) (lf 1187975)) (node (lf 864788446912544912) (lf 1026915281496997932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 7896161336625625464904) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 134704134357072) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 1117010364661170262) (lf 6494019610548032061466) (lf 5838921751)) (node (lf 69823350956063) (lf 1008905281033994292) (lf 69823350956063) (lf 69823350956063)) (node (lf 52232909840411) (lf 123159530176596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 1130531061228175402) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 1116992771199516700) (lf 855777393594843178) (lf 1335331)) (node (lf 8412634141899923931268) (lf 1026920779055136822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 136347898544234) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 138004279394392) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 116557561364508) (lf 6124985642184786214924) (lf 11074117765)) (node (lf 3288703013) (lf 100067101294636) (lf 3288703013) (lf 3288703013)) (node (lf 114912724033677) (lf 8043681241621995257920) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538449985582) (lf 1103509461987557396) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3288473613) (lf 1105978) (lf 936830091722801172) (lf 3288473613)) (node (lf 169328347856916) (lf 9150404814656219037748) (lf 169328347856916) (lf 169328347856916)) (node (lf 12544182333624451366932) (lf 8412724213885960978504) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105589) (lf 1130507971080994852) (lf 2105589) (lf 2105589))) (node (node (lf 153937533648904) (lf 1117018060974129252) (lf 93469226500138) (lf 153937533648904)) (node (lf 175926223028272) (lf 1008906378532044854) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 981902374967394390) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 1130531061630828592) (lf 3178789) (lf 3178789))) (node (node (lf 55528894275589) (lf 981890277923356700) (lf 999903577189695550) (lf 55528894275589)) (node (lf 1646665) (lf 1026926274868150330) (lf 1646665) (lf 1646665)) (node (lf 128108474425541) (lf 1130500272620437512) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 666607516339306504) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205138888510980100) (lf 1008900883859898412) (lf 855771899526365196) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 8043699245025388494892) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8265096213702441074752) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 1130517865746268182) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 12886007872) (lf 1044923084547358742) (lf 1204243)) (node (lf 12819292327) (lf 864790092957876276) (lf 12819292327) (lf 12819292327)) (node (lf 103367511432038939215151174) (lf 9150539935839179931724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1103475378334548006) (lf 3187075) (lf 3187075))) (node (node (lf 119857170497674) (lf 16644104312) (lf 111061412544586) (lf 119857170497674)) (node (lf 13624713411) (lf 7527172402059630149686) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 8412724223781565628506) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 138001863344196) (lf 3178801) (lf 3178801))) (node (node (lf 56628540203047) (lf 1008918473160097820) (lf 1044942872669519940) (lf 56628540203047)) (node (lf 57729259970569) (lf 981896874993221690) (lf 57729259970569) (lf 57729259970569)) (node (lf 108203214782563847118798918) (lf 1103512759717183496) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3318163) (lf 855771899257929736) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 792708307113869320) (lf 1204357)) (node (lf 15637733513) (lf 14630469660) (lf 1071971067906162768) (lf 15637733513)) (node (lf 58829979639883) (lf 1117010363385823290) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257893) (lf 1130517865075179532) (lf 15638257893) (lf 15638257893))) (node (node (lf 918813498284261508) (lf 98965107228724) (lf 6272568606372032331796) (lf 918813498284261508)) (node (lf 1450033) (lf 9150548925446248644652) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 125357211287616) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 134701181567012) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136283283) (lf 14227767303) (lf 1044917583902081046) (lf 117110136283283)) (node (lf 1414164371814563866) (lf 8265105214304626065460) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287332425) (lf 13691240524) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 1103512761730449446) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 12080021532) (lf 882796792335859750) (lf 14966579355)) (node (lf 117111747322053) (lf 963870384271835190) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 15033417824) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244351) (lf 1103509465611436106) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 8560199052099731406856) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 16643981340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 126450951569466) (lf 44535388921925) (lf 44535388921925)) (node (lf 876645) (lf 1103478675661520916) (lf 876645) (lf 876645))) (node (node (lf 1302667) (lf 100064618856502) (lf 6272640663966070390804) (lf 1302667)) (node (lf 3557187619) (lf 1116987273641803820) (lf 3557187619) (lf 3557187619)) (node (lf 14295916691) (lf 116561655005256) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264484952) (lf 134705073881182) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 118209782145171) (lf 14630871130) (lf 84668301492250) (lf 118209782145171)) (node (lf 96111964126363120197550110) (lf 1026919679543509044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558295504352788506) (lf 125358553464916) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490073) (lf 1103489672657010736) (lf 3490073) (lf 3490073))) (node (node (lf 3422871587) (lf 112155286781980) (lf 1044928579018358826) (lf 3422871587)) (node (lf 47833655337027) (lf 12214681654) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789635) (lf 1103463281693196296) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 1130531064717836382) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 229383) (lf 7231790286609372577804) (lf 13221798021)) (node (lf 103915460059301) (lf 981879282807029804) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769868) (lf 9150485886046581620800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407076245678) (lf 1130488178931875862) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 136348502523962) (lf 909808494495481876) (lf 5436219409)) (node (lf 99517816152213) (lf 954862082686664756) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1008916276150272072) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 137999715713060) (lf 2007229) (lf 2007229))) (node (node (lf 50029859676187) (lf 15435874315) (lf 936853186835775550) (lf 50029859676187)) (node (lf 12953575601) (lf 12214288438) (lf 12953575601) (lf 12953575601)) (node (lf 69825498701915) (lf 1026938369899003990) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 138001460543550) (lf 3162407) (lf 3162407))) (node (node (lf 15369281699) (lf 105560230330396) (lf 936853182003937342) (lf 15369281699)) (node (lf 40136939708425) (lf 1116998268757737530) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099005867797004484) (lf 134699301781512) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424597) (lf 8559955857719852957704) (lf 3424597) (lf 3424597)))) (node (node (node (lf 106507) (lf 1116987274648551468) (lf 8560027917512914272268) (lf 106507)) (node (lf 4228243499) (lf 112161729380396) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 9150539929242110165056) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 1130531059885998102) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 954873081225707592) (lf 8191102048734865047574) (lf 10134659219)) (node (lf 105015642742935) (lf 8412616116499787612212) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830145746) (lf 9150548943038434689100) (lf 135254830145746) (lf 135254830145746)) (node (lf 3252619) (lf 1103486373450989606) (lf 3252619) (lf 3252619))) (node (node (lf 156132597514260) (lf 1032203) (lf 122056528871512) (lf 156132597514260)) (node (lf 15235375299) (lf 109963377180726) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162959) (lf 1026940570264436826) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326257) (lf 1130534361507938372) (lf 3326257) (lf 3326257))) (node (node (lf 10847144912193109417990) (lf 981901273039798300) (lf 1044946171204288582) (lf 10847144912193109417990)) (node (lf 57730333745161) (lf 112157300195386) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526567) (lf 1130485979237498892) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490145) (lf 936836692550746120) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 7674584199774221926408) (lf 286725)) (node (lf 15503581351) (lf 14227767324) (lf 122052099637318) (lf 15503581351)) (node (lf 128107132035209) (lf 981901273039798330) (lf 128107132035209) (lf 128107132035209)) (node (lf 1108013067185963174) (lf 1103473177566429196) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1269899) (lf 918833289090400308) (lf 792710506137124876) (lf 1269899)) (node (lf 11879702699) (lf 8412670155297269645356) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 963875881829974080) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 1130496975293464602) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 13422911560) (lf 8191210135125922136086) (lf 12013723795)) (node (lf 16711688375) (lf 8412634130898297126964) (lf 16711688375) (lf 16711688375)) (node (lf 1108007568553951382) (lf 123158993305676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3416479) (lf 137999849930790) (lf 3416479) (lf 3416479))) (node (node (lf 4228112411) (lf 1116987273641295900) (lf 8560081973902582349860) (lf 4228112411)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708973726) (lf 136354072559706) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522869) (lf 16845045830) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3449251) (lf 8191210127429340741640) (lf 1335431)) (node (lf 1450121) (lf 123152416636956) (lf 1450121) (lf 1450121)) (node (lf 99740291233317385788735498) (lf 119853881704506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016101) (lf 1103512759985618956) (lf 16712016101) (lf 16712016101))) (node (node (lf 647185) (lf 918834388602028086) (lf 8191029990041315360788) (lf 647185)) (node (lf 1369129474381430800) (lf 8412724198492798189612) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1008921229322190992) (lf 1116998268758081600) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 134701986873392) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 116557293273172) (lf 792721505682587674) (lf 954862087049461892)) (node (lf 105565801316524) (lf 8412697181293080428596) (lf 105565801316524) (lf 105565801316524)) (node (lf 8120901717) (lf 9150548947436481200212) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 138000118366250) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454623) (lf 918834384642424860) (lf 936839987864404006) (lf 123708011454623)) (node (lf 125907571875973) (lf 981884782781349942) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942032) (lf 15301853284) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 1130525566220091472) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 98965106622492) (lf 1071931485487562760) (lf 2483200005)) (node (lf 1417261) (lf 810742498040643628) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 8456585274) (lf 44535388872717) (lf 44535388872717)) (node (lf 630829) (lf 134700107087892) (lf 630829) (lf 630829))) (node (node (lf 1695879) (lf 119856096297018) (lf 7010555462912068419604) (lf 1695879)) (node (lf 12148170915) (lf 819754092120686644) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 117661166649416) (lf 14698569875) (lf 14698569875)) (node (lf 16712130793) (lf 1103473179177041956) (lf 16712130793) (lf 16712130793))) (node (node (lf 963870386419851398) (lf 15033491552) (lf 8781695098869074690074) (lf 963870386419851398)) (node (lf 864796144030826654) (lf 12080627764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224362949183415074970) (lf 136353669906516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 1130514568956166192) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 7114014748) (lf 936845485422542896) (lf 15235063971)) (node (lf 56630687883331) (lf 1116992771602710582) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876069) (lf 137999447818248) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 5460866824533992112136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 810742500255236140) (lf 8191020978444014092300) (lf 581639)) (node (lf 846773498580123812) (lf 864785693569187884) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465223) (lf 8412634137495366893632) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 1103478675795738646) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 8456192011) (lf 6272586621870053474326) (lf 10805715081)) (node (lf 34638307581975) (lf 7527136372163099492404) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 126457259802696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640382) (lf 134701180977188) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738740763) (lf 1106026) (lf 107762877661252) (lf 50031738740763)) (node (lf 12953460897) (lf 8043645207327418089526) (lf 12953460897) (lf 12953460897)) (node (lf 52232909938767) (lf 1035945570495938646) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 1103509464806129726) (lf 3326247) (lf 3326247))) (node (node (lf 15369412773) (lf 963880277192015900) (lf 936856480001867844) (lf 15369412773)) (node (lf 48933166964745) (lf 1008916274136809530) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130517864806744072) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 675614715594063880) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 7453232278088559411208) (lf 548875)) (node (lf 1368229) (lf 1008923970718318620) (lf 1071978764487606342) (lf 1368229)) (node (lf 127556839309448) (lf 1117009263874179130) (lf 127556839309448) (lf 127556839309448)) (node (lf 66527500755045) (lf 1130500272888872972) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 981883684142137396) (lf 909804096448970764) (lf 42334217805837)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 981890280339488832) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2040053) (lf 137999044624410) (lf 2040053) (lf 2040053))) (node (node (lf 29139004465171) (lf 1035940073541779532) (lf 82469278236694) (lf 29139004465171)) (node (lf 2040001) (lf 918833288486420532) (lf 2040001) (lf 2040001)) (node (lf 5973401685) (lf 9150611993433217990732) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 1130517866820010022) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 900818886352863260) (lf 936838888352776228) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 954863185017077814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 125359358771296) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 138004279394374) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3187075) (lf 882780299661443080) (lf 1597579)) (node (lf 1044931881714614408) (lf 125351439925276) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 981897982156300482) (lf 15033172026) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7449960523) (lf 1130488178797658132) (lf 7449960523) (lf 7449960523))) (node (node (lf 647215) (lf 1035927978913873974) (lf 7010456383720266088468) (lf 647215)) (node (lf 12953460909) (lf 1026915280154820652) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 1116998269160849472) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 138001863934020) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 1035945571099918422) (lf 738675007189975066) (lf 3691175955)) (node (lf 69823350956091) (lf 8412724202890844700724) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901705) (lf 9150566961834990714964) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 138000118513706) (lf 3326223) (lf 3326223))) (node (node (lf 1008911880453079184) (lf 1035927976698888220) (lf 8560289140584953397286) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 1008906380545622070) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564843680) (lf 1117019159881777254) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 134705073340504) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 109960223064092) (lf 5682263784414951669772) (lf 11074084997)) (node (lf 24741897609229) (lf 819749694074175532) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7527172407557188288576) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833839) (lf 1130517865612050452) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581133446) (lf 7114014731) (lf 8191210134026410508308) (lf 7600842271574581133446)) (node (lf 1482805) (lf 8043600170231632674868) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 8486484168583169130568) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105595) (lf 1103478676735262756) (lf 2105595) (lf 2105595))) (node (node (lf 5972877321) (lf 1035953267681312868) (lf 936839992696242214) (lf 5972877321)) (node (lf 864796144030826654) (lf 954863182198292534) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 981902373625217110) (lf 14832853197) (lf 14832853197)) (node (lf 3440925) (lf 138000521166896) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 900825483422728220) (lf 882809986475393086) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 963875879145439290) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1130494775062216712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342667) (lf 720657313366704136) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 954857688331354156) (lf 6272586616372495335436) (lf 1122313)) (node (lf 846773498580074636) (lf 8412616112101741101100) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 9150503900445091135552) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 134700241305622) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 1035933476740448320) (lf 87970997125142) (lf 14027071633)) (node (lf 11437512780695877238806) (lf 864790091615698996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 13422805064) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248821441) (lf 1130531060825522212) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957989897410068490) (lf 8456585227) (lf 10738139206) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 864791191127326774) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 136353804124246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 138001863196740) (lf 3260715) (lf 3260715))) (node (node (lf 125905692565637) (lf 1117002666804314140) (lf 936856480538820676) (lf 125905692565637)) (node (lf 44535120437257) (lf 109959619084346) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273252903) (lf 1130525561388253192) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539291) (lf 8191029983444245594120) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 8560036922513145774088) (lf 77978150488493595035746308)) (node (lf 15637815463) (lf 117656200593436) (lf 1071967769371279434) (lf 15637815463)) (node (lf 50032947060803) (lf 1026938369496236090) (lf 50032947060803) (lf 50032947060803)) (node (lf 1621353597059760200) (lf 137998105100300) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552868493) (lf 12080734260) (lf 5682272796012252938260) (lf 112711552868493)) (node (lf 16040452263) (lf 8486466138791496826924) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 9150593972437638709312) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 1130525562596212762) (lf 2023543) (lf 2023543))) (node (node (lf 3556941829) (lf 1117004867103031372) (lf 909809594007109654) (lf 3556941829)) (node (lf 32439015923739) (lf 8486457135990288580660) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 13691076684) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 1130525563401519142) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 1008905279020367900) (lf 855775194571587622) (lf 14966595743)) (node (lf 117111747289283) (lf 963870382929657910) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520556818512) (lf 15033253984) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506491) (lf 134703731114058) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 999873890375745544) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 15435874332) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981896882577490058) (lf 15301640250) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076801067) (lf 1103473178103300116) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302673) (lf 12214255627) (lf 87970863054868) (lf 1302673)) (node (lf 1466419) (lf 1035922479409578028) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 8265096218100487585864) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 138002669240400) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 117656804900950) (lf 7010528444612839030810) (lf 47832447049751)) (node (lf 34638576148511) (lf 1026919678201331764) (lf 34638576148511) (lf 34638576148511)) (node (lf 1558297154224275530) (lf 9150593983432754987092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 1103512761998884906) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 100064014286876) (lf 882798991359115306) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 1035927976967716918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 16644030584) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 134706147213400) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 117656804573212) (lf 6272559594774731063308) (lf 13221601413)) (node (lf 97318390292645) (lf 9150404810258172526636) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 8265042170506912530496) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503584176538181550126) (lf 1130531059751780372) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 475147) (lf 81369766608916) (lf 5435957261)) (node (lf 1387137825643986964) (lf 819754096684089396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531270608053633044) (lf 1008916274808094792) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105565) (lf 1103489671851704356) (lf 2105565) (lf 2105565))) (node (node (lf 153937533632520) (lf 125352782102539) (lf 96767761383472) (lf 153937533632520)) (node (lf 21475369022) (lf 1026920777309962294) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 8412724221582542372950) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1103512762401538096) (lf 3195173) (lf 3195173))) (node (node (lf 10773132750418740527108) (lf 1008911876090232860) (lf 1044939574134489150) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 1035933474257109050) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 1103486371437723656) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 7674512142180183867400) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13490004101) (lf 94567328989228) (lf 936836692819181580) (lf 13490004101)) (node (lf 4228259887) (lf 8265060173910305767468) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8412670166292385923136) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 134700241453078) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 738672808166719510) (lf 1543675923)) (node (lf 12819292311) (lf 7527172400960118521908) (lf 12819292311) (lf 12819292311)) (node (lf 103367511432038939215151126) (lf 954875279644983372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 1130496976098770982) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 16643981323) (lf 1044946174962630730) (lf 981871590588432522)) (node (lf 14161584323) (lf 8043681236124437119030) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 123159932829786) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 1130525565414785092) (lf 3211569) (lf 3211569))) (node (node (lf 10846928735012479320070) (lf 13690830876) (lf 1071964470836396100) (lf 10846928735012479320070)) (node (lf 57730333810761) (lf 1008918473160097850) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798886) (lf 1130534357481406472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375457) (lf 882793497022201864) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 7231979435594699227144) (lf 1335429)) (node (lf 1450149) (lf 1117012562409111580) (lf 1044957166320730200) (lf 1450149)) (node (lf 58829979607107) (lf 117656200593466) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835915977) (lf 134699570364428) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046280383705464964) (lf 98964502642699) (lf 7010438369321756573716) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 963864886713696300) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 1026926276613275712) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 137999716450340) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 14228185172) (lf 1071939182068957206) (lf 117110136283269)) (node (lf 1414162721943142426) (lf 8412679166894570913844) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769429) (lf 1117004866230616140) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 1130534359494672422) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1116991671687872540) (lf 936839987327451174) (lf 12819095703)) (node (lf 125907840344261) (lf 8265123229802647207990) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025113761) (lf 126459138850916) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277119) (lf 1130531063375659082) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 936823495189987336) (lf 2483101701)) (node (lf 783720904639398026) (lf 1032220) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448843) (lf 15435874362) (lf 5436448843) (lf 5436448843)) (node (lf 876621) (lf 1130500273425743892) (lf 876621) (lf 876621))) (node (node (lf 1433739) (lf 105562444922938) (lf 7010510426915794632724) (lf 1433739)) (node (lf 3557187603) (lf 94566456573996) (lf 3557187603) (lf 3557187603)) (node (lf 14698602707) (lf 9150539933640156676168) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161192) (lf 138003608764510) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118209782210711) (lf 1117012563684425818) (lf 1044919782925189146) (lf 118209782210711)) (node (lf 96114251527134608856825886) (lf 126455917625396) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 122610245066955) (lf 1026937271729553492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522841) (lf 1130511270421233712) (lf 3522841) (lf 3522841))) (node (node (lf 6644097059) (lf 116553870163996) (lf 855780692129726512) (lf 6644097059)) (node (lf 56629748359235) (lf 1116992771199942710) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 1103464381204840456) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 1103512765488545886) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 1105948) (lf 666609715362562060) (lf 1105927)) (node (lf 95119232770189) (lf 94565114003500) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 900825487046672448) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040706222) (lf 137999447932950) (lf 16040706222) (lf 16040706222))) (node (node (lf 9731940489) (lf 136347495383051) (lf 936830092259754004) (lf 9731940489)) (node (lf 12685058197) (lf 981883680853540916) (lf 12685058197) (lf 12685058197)) (node (lf 121510330671253) (lf 8486529204579442917448) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 1103492970386636836) (lf 1810621) (lf 1810621))) (node (node (lf 32437539397651) (lf 15436177510) (lf 104464342777918) (lf 32437539397651)) (node (lf 12953575585) (lf 1116992771199549494) (lf 12953575585) (lf 12953575585)) (node (lf 53332690034719) (lf 125358687682646) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211559) (lf 1130514569895690302) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565667) (lf 12885426204) (lf 999903577189843006) (lf 125905692565667)) (node (lf 48933703852103) (lf 105561572507706) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099005867797004452) (lf 137997836664840) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490133) (lf 5682272789415183171592) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 1116987274916986924) (lf 747674509863337996) (lf 221195)) (node (lf 7449468971) (lf 9150503889449974857772) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 954868682575216704) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 1130534358420930582) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 963880280480464968) (lf 8560036930209727168534) (lf 10403094675)) (node (lf 135801968320663) (lf 109963242962996) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060220809366) (lf 119860458373196) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293443) (lf 1130507971215212582) (lf 3293443) (lf 3293443))) (node (node (lf 156132597514252) (lf 136348502573176) (lf 127554087092312) (lf 156132597514252)) (node (lf 1017928978064244931) (lf 900819989488533558) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123710025162911) (lf 126458467762266) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375413) (lf 138002265882694) (lf 3375413) (lf 3375413))) (node (node (lf 88859811120685952352403462) (lf 1008922871206674460) (lf 1071967769371164742) (lf 88859811120685952352403462)) (node (lf 99135754527527676485861384) (lf 13690830906) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135805726941351) (lf 1130488178260787212) (lf 135805726941351) (lf 135805726941351)) (node (lf 3514795) (lf 87970057748488) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3228009) (lf 738665111585325064) (lf 548869)) (node (lf 15503646887) (lf 1117009263874179100) (lf 127550328864838) (lf 15503646887)) (node (lf 127557309112516) (lf 1008922871206674490) (lf 127557309112516) (lf 127557309112516)) (node (lf 1108016365787996326) (lf 1130494775330652172) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1400971) (lf 954862086109429812) (lf 8560081960708442816524) (lf 1400971)) (node (lf 11879702695) (lf 8486457131592242069548) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 8412697187890150195264) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 1130500273828397082) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1117002667811340360) (lf 8560145016600784257046) (lf 14161207443)) (node (lf 2039991) (lf 918833287144243252) (lf 2039991) (lf 2039991)) (node (lf 53332287348821) (lf 1008918475173527628) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 1103492970520854566) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 819754091852234780) (lf 855774095059959844) (lf 6375596059)) (node (lf 55531042054213) (lf 8043735279319965663286) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 14630764634) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359031) (lf 134705073340486) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3473785) (lf 8560145008904202862600) (lf 1597575)) (node (lf 1908913) (lf 15033171996) (lf 1908913) (lf 1908913)) (node (lf 113813212455107) (lf 14630469690) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638241481) (lf 1130534357749841932) (lf 15638241481) (lf 15638241481))) (node (node (lf 253959) (lf 963870384875814966) (lf 6051225691885624573972) (lf 253959)) (node (lf 1369129474381414416) (lf 1008900881645305900) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1008921229322158224) (lf 105561572851776) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 138000521756720) (lf 7986798647) (lf 7986798647))) (node (node (lf 954862087049461892) (lf 981902375571374166) (lf 87971265560602) (lf 954862087049461892)) (node (lf 1564735) (lf 119858847760436) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 963886876946251860) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 1130514568553513002) (lf 3244303) (lf 3244303))) (node (node (lf 105563922088080) (lf 954863182198259740) (lf 999890383050309670) (lf 105563922088080)) (node (lf 125908377247941) (lf 1008906379203444790) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714698912) (lf 15435907174) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440961) (lf 1103509466014089296) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 98965375057948) (lf 8560289124092278980616) (lf 4630814725)) (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448781) (lf 16643981370) (lf 5436448781) (lf 5436448781)) (node (lf 1957999) (lf 137998641971220) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 123154631229498) (lf 792714904183635988) (lf 1433759)) (node (lf 12148170899) (lf 7084369478396991160372) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 9150548940839411433544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018089) (lf 1130494776941264932) (lf 17249018089) (lf 17249018089))) (node (node (lf 7896026205551422750854) (lf 1117015861950873696) (lf 936838893184614436) (lf 7896026205551422750854)) (node (lf 105565935550638) (lf 1116991672091082804) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224371956382669815962) (lf 14228111444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293467) (lf 1103496269726875696) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 475164) (lf 999895880608448560) (lf 11476983971)) (node (lf 56630687948871) (lf 900825483422728250) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139264549) (lf 1103472077786349576) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244363) (lf 720652915320127496) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 819749699509993516) (lf 8559955859918876213260) (lf 1122439)) (node (lf 792728653582860428) (lf 105564659515436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 8486421113790339317824) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 1130500273559961622) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 9329164346) (lf 693636811892932630) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 7822284277342989189172) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1098999269653250196) (lf 13422641224) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884563509310) (lf 1103503965503078436) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 50031738707987) (lf 1138794) (lf 1044942876427747396) (lf 50031738707987)) (node (lf 17248559265) (lf 8265006136212335362102) (lf 17248559265) (lf 17248559265)) (node (lf 69825364451415) (lf 14362165334) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 1130531062570352702) (lf 3162411) (lf 3162411))) (node (node (lf 15369281669) (lf 1008916274136809500) (lf 107758045675588) (lf 15369281669)) (node (lf 57729259986953) (lf 1035937872303685690) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616163) (lf 134699301928968) (lf 61029942616163) (lf 61029942616163)) (node (lf 3391835) (lf 7453160220494521352200) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 7674593206973476683784) (lf 286739)) (node (lf 15637733541) (lf 1026938369496236060) (lf 1071984262045827142) (lf 15637733541)) (node (lf 127557309112456) (lf 116556688949306) (lf 127557309112456) (lf 127557309112456)) (node (lf 57731273498697) (lf 1130507969470382092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 80999653353768227677749252) (lf 1026919680147488820) (lf 936825694213242892) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 954857687458938924) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 8412724209487914467392) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007269) (lf 1130514567479771162) (lf 2007269) (lf 2007269))) (node (node (lf 46732801122323) (lf 13691314252) (lf 999881586957139990) (lf 46732801122323)) (node (lf 136352328237236) (lf 8043735278220454035508) (lf 136352328237236) (lf 136352328237236)) (node (lf 53332287348809) (lf 1026932873683042380) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 134701315194918) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 918833285130780700) (lf 999889283538681892) (lf 10805829787)) (node (lf 112713432342723) (lf 8043744286519220420662) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690018385) (lf 9150612004428334268512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 134706147213382) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8560172030501967134728) (lf 1335443)) (node (lf 1400875) (lf 15301640220) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1117015860944044090) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960491) (lf 134700913033236) (lf 7449960491) (lf 7449960491))) (node (node (lf 81605370723245044590002182) (lf 100064618692662) (lf 693635712381304852) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 125355869110316) (lf 11879686289) (lf 11879686289)) (node (lf 6107603027) (lf 918844282260521032) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 16845635654) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659603) (lf 14362402902) (lf 6272640667264605274138) (lf 5838659603)) (node (lf 69823350956087) (lf 123157382692916) (lf 69823350956087) (lf 69823350956087)) (node (lf 1794139) (lf 981901275455766612) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 1130525563669954602) (lf 3162391) (lf 3162391))) (node (node (lf 1008911880453079184) (lf 100062672109596) (lf 8781650069469870669862) (lf 1008911880453079184)) (node (lf 8412670172896167502018) (lf 1026920777712959542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214430625952) (lf 16643981418) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3178821) (lf 138003608223832) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 112159246352412) (lf 720657313635139596) (lf 13221568645)) (node (lf 3020251173) (lf 8412535047308448284716) (lf 3020251173) (lf 3020251173)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 134700107235348) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187857) (lf 9329000506) (lf 882786895523250196) (lf 1187857)) (node (lf 29140480991253) (lf 819754095341912116) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522516036) (lf 119860189937736) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 1130500274499485732) (lf 2056413) (lf 2056413))) (node (node (lf 5972860937) (lf 15301927012) (lf 91270203244582) (lf 5972860937)) (node (lf 105015575691422) (lf 963870381587251254) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101305045) (lf 119861129461846) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 1130525564072607792) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 918839882200645660) (lf 936853181466984510) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 981890277923356730) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6778560549) (lf 1130496974085505032) (lf 6778560549) (lf 6778560549)) (node (lf 3178833) (lf 7010429355525432049672) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899020805) (lf 963864887586111532) (lf 693631314334793740) (lf 4899020805)) (node (lf 1433647) (lf 900814490588217388) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 7896161332227578953792) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 137998776188950) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 105560230330379) (lf 87970997272598) (lf 14027202705)) (node (lf 11437512784544503480342) (lf 105565196386356) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 48934106488855) (lf 8265096220299510841420) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303889002688) (lf 1103512761596231716) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 86871821664394) (lf 9329164394) (lf 122056528871494) (lf 86871821664394)) (node (lf 5033730115) (lf 105565330604086) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 14362329174) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 1130517868833275972) (lf 3309867) (lf 3309867))) (node (node (lf 8412526040113556504708) (lf 109959619084316) (lf 8560226106682844512324) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 954875276826345530) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029808365607) (lf 1103509461182251016) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211615) (lf 720660611901636616) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 8781397851398063046664) (lf 1106053)) (node (lf 1368201) (lf 1008926169741606940) (lf 999913472794493008) (lf 1368201)) (node (lf 58829979623499) (lf 117654858416186) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598311496) (lf 1103492968776024076) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 112711552835717) (lf 1116991672695062580) (lf 720658413683654676) (lf 112711552835717)) (node (lf 16040583343) (lf 963864885371519020) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 1008911878103760960) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523817079) (lf 1130531060154433562) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704687637) (lf 963886877550231636) (lf 936831191771381782) (lf 5704687637)) (node (lf 1414164371814629418) (lf 116560312827956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5973401673) (lf 112158642618444) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 1103509463195516966) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 1026919677798285340) (lf 8560145025396877279270) (lf 10671579287)) (node (lf 125907840311491) (lf 117659958689846) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520556769360) (lf 1117015860944126048) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522875) (lf 138002265997386) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1044909887320539144) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 126452293746716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 1117018059967332410) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030076604459) (lf 1103475377126588436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 1116992772206690358) (lf 6272631656766815633428) (lf 1433745)) (node (lf 3691421747) (lf 126455380754476) (lf 3691421747) (lf 3691421747)) (node (lf 14698586323) (lf 8412670170690432434248) (lf 14698586323) (lf 14698586323)) (node (lf 1117028512710705334) (lf 16442982488) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546408279781031942) (lf 1035947767908483083) (lf 792718202718519322) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 125356405981236) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275482) (lf 1008922873220038740) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 1130534359763107882) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 105557411708956) (lf 93464394514474) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 126456051843126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 1103458883646619656) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 138004682096728) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 125353386082332) (lf 6493920523659648335884) (lf 11074183301)) (node (lf 103915728511147) (lf 819749698637578284) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 900825485704495168) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902862) (lf 1103512760522489876) (lf 16040902862) (lf 16040902862))) (node (node (lf 3288473609) (lf 1138746) (lf 999880487445512212) (lf 3288473609)) (node (lf 169328347742228) (lf 864790088797077556) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531272257522401300) (lf 123158724870216) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2105533) (lf 1130511269615927332) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 126453166194790) (lf 1044931881311469616) (lf 1269787)) (node (lf 21475369008) (lf 1035927976698921014) (lf 21475369008) (lf 21475369008)) (node (lf 53332690034775) (lf 123159664394326) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 1130534360165761072) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 1026926274868150300) (lf 1071961172301365310) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 105560230330426) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 1130507969201946632) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 666607517547266056) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13490069641) (lf 11543830572) (lf 87970326183948) (lf 13490069641)) (node (lf 7449485359) (lf 8412634126500250615852) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 954868681233039424) (lf 14027448523) (lf 14027448523)) (node (lf 2056439) (lf 1130525562327777302) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 105562176995392) (lf 747680006213517334) (lf 1812111379)) (node (lf 12282290327) (lf 7896107282434980642868) (lf 12282290327) (lf 12282290327)) (node (lf 103367511405016791359471638) (lf 8265105227498765598796) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 1103478676869480486) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 16644137080) (lf 114359947427920) (lf 15944730714125)) (node (lf 15235326147) (lf 8412616117599299239990) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 9150593986731289870426) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 1103509465208782916) (lf 3244337) (lf 3244337))) (node (node (lf 10847144907794593103878) (lf 1117004865827602460) (lf 111056580591686) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 1026932871938015290) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608643239) (lf 1103463281961631756) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 87970057601032) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 855758700689211400) (lf 1597573)) (node (lf 1351817) (lf 119855223881756) (lf 1071978764487606360) (lf 1351817)) (node (lf 99739700883462732043010058) (lf 1008926169741606970) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016103) (lf 137998105247756) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828891648401546) (lf 98965375664180) (lf 675621312663830548) (lf 918828891648401546)) (node (lf 11215908654132681342992) (lf 8412697176895033917484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322191048) (lf 126456722931776) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800679) (lf 134701315784742) (lf 8523800679) (lf 8523800679))) (node (node (lf 98966046916740) (lf 14227767307) (lf 8781695096670051434518) (lf 98966046916740)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 6510288981) (lf 8265105231896812109908) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 1130500274902138922) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 98964502642716) (lf 91265371258918) (lf 14966579351)) (node (lf 112713432342661) (lf 8486484158687564480566) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490593) (lf 15301689444) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309887) (lf 1130534361910591562) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 9059926027) (lf 8560226073697495678984) (lf 4630585349)) (node (lf 95669055742090) (lf 136347898544156) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921869) (lf 126452293746746) (lf 44535388921869) (lf 44535388921869)) (node (lf 876589) (lf 1103486372243030036) (lf 876589) (lf 876589))) (node (node (lf 1695883) (lf 116557561364538) (lf 747678907909849108) (lf 1695883)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 954873080621727816) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 134705744969832) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 819742003734659206) (lf 119855223881735) (lf 936833390794637338) (lf 819742003734659206)) (node (lf 96114251527134608588390430) (lf 12080463924) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224371956933029675210) (lf 126458065109076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 134701986136112) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 119852807700508) (lf 936845484885590064) (lf 11208532131)) (node (lf 47834058006599) (lf 100064014712886) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 1130485978969063432) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 1130534363252768862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 229387) (lf 7453151215494289850380) (lf 73735)) (node (lf 103915460059277) (lf 11543199788) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989720716) (lf 7822338327135587500096) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407076245678) (lf 1130493676490096662) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 136348770959418) (lf 999880487445659668) (lf 10805715085)) (node (lf 12148056213) (lf 12080070708) (lf 12148056213) (lf 12148056213)) (node (lf 1098999269653364932) (lf 1026930673317609544) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058959936684220) (lf 1130514568150859812) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 50029725442067) (lf 1117019160485757030) (lf 999903581619077182) (lf 50029725442067)) (node (lf 17248559295) (lf 100064014319670) (lf 17248559295) (lf 17248559295)) (node (lf 53332690001999) (lf 1026938371241181270) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 1130517868430622782) (lf 3227943) (lf 3227943))) (node (node (lf 12148121765) (lf 1116998268757737500) (lf 1044939574134636606) (lf 12148121765)) (node (lf 57729796874311) (lf 954873077803057210) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003056068993060733092) (lf 1103492968507588616) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539285) (lf 720658412878348296) (lf 3539285) (lf 3539285)))) (node (node (node (lf 352267) (lf 819754097556504628) (lf 6494019602851450667020) (lf 352267)) (node (lf 4228243495) (lf 918828890439909420) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 8412679173491640680512) (lf 16040714443) (lf 16040714443)) (node (lf 2056419) (lf 137999447965722) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 792716003695263766) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 9150485879449511854132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 981896877409255500) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3318163) (lf 1103489671985922086) (lf 3318163) (lf 3318163))) (node (node (lf 156132597465100) (lf 136348771008632) (lf 130852622024792) (lf 156132597465100)) (node (lf 1613893) (lf 8265060179407863906358) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 1035947769519194202) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391797) (lf 134704133701702) (lf 3391797) (lf 3391797))) (node (node (lf 12282290339) (lf 1026937269984591900) (lf 114355115524166) (lf 12282290339)) (node (lf 128107132035269) (lf 1117004865827602490) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108016365787996386) (lf 137999447851020) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3539297) (lf 999887087334047752) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p38423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cce6558ca30c92327a998c733265f2074393532d8dfe1de2995d3291d2a062c72d53298306061c73b5327800e0f2a992c27725aa01840328e6ea64701f403f8e84a643036c06b8de4a6374c6c98e8247263f3a1c0c18e66a63b3a140c18e62a637397c0c18e80a59b020c966472f905a1cba964c293259201ac33f867705e6082410c85fea63313c409b531783263a8a98ac34726270d44152531190221d12964c01d0da20a4c041930f04ca07fc96480989daf3b5c6e483db1db54c3e0e38242a61b17941e8530786b64c1a985c2e306a24c12936d26d053d4b3e1398063015e4b5439383510df60d1c3af82e303e90ac696782b0a61348dc1a882e3068d4c1e1798346a5bf0a4c969c2f3069d2a5e54b875a93031b2c96992d51f564b2c96f42b19d860ac44c081a6a60b0a7c93681f4a60720b43ad5301869e0c0c1a552ff85124bf61ad834aa5ef20bc3a045b58da209a41368087051e4be2158c5b50da202c405a80b706960ac497b826925f709b497cc1c104854bde06f8ec2a49f10e4365844f089a3e447bd8fab00ca11941b683d525e23efc23e85870b161634274924ea5eb20b43da52f188ca01940c380af0e461c9c37986fb0f9e1ee4244855707914bae4178724a5d3064c144836106951f263a288110f914b8e974872a8b6b16d476192d983260d741a552c383324b022dac5b525c23cdc05b80bd05123d5c12382491de2389c561c05301312a7607d813e8e6b1cd44088760952f20b43874a4b89f605122dac5b50d962a822dac5b513030d7476145b5868e0bd49708f37152e2a741a38abd14c24b644c08aaf1cfa4b0c183830109662b0c525869b245e0ae42da881f106a206254ec6810cee06840ce8fbf1cfa3e4428284f115394b8604392e0952f4b8c1a88a97259e4b64365807f25d63efc979826f05260a2478e8f5700c64bc2975c07f25c60d4454b92cf25b24bac979c2f5069d4bae96586cb017a032c137829305124b5c78e8f571d32018c96a853325a6034c9758f9ea5db113421952e3a5c62a5a975c4331f5611347134a97a59e4b643658e7d152e3efc976834b01960a3c2c58f3709d24b0e97580f301f24b0a976ca971f7e39f403092d90d960d44976826f05120a3c7ab8f3700fe4bc696992ef9d8649147d552eda59e4bb2930c08924c14bb6181834ea5d701841a3834b05c609bc14981371e3a1cdc0dc92e983ea4b9e37f8762952f159c2aa8981155e1a0433b85050c762a5a405c83110154b963b180af0dfe1caa971c2f5068d4b5e36592d6a5c30a3c11f52dfa48a3efa96ccec325b23a640c18e7d25bb0bd496dc35d068d4b660c092d18d964b1e0428170814f02a40539237837207d24c0c6cb246e0d1c1a892c925a202f4063826f05260a241478f1d1eae3cdc03181b900fe4b1c050829f0ee61bcc3b3823525b23a640b2815913014b663658170a5af040c0ba52c786a21b2c76192d31f5649147df92cb25aa034c06b8e271bea4b1c04c52d5853e02bc3b9882d0e454b4e06d829f0ee61bcc39180af08ca3e42968d237069e4b3e0c98ec2a59b014404c52cb88e23e42964c0b5016e0d3a963c67f0cde013402785e0a58b48cc35d52c3a5823a6291bc2f5246d4b0636592bf810a05d291bcfb70d0219dc73e8501153213bc7c843498d2e48da1a3c349018e0d1a3c6c6910736154c26f470b8e161e32949d2930f1d1876346861d0d9116c62d88608a57b1344954c7dd0d7e1c2638488288fcb4aa4419470da5321c343c787e525770c6433485368b2b111c2ca52b986fe117a95bc6990c221aea95ac16102f54ace3ee82b90e121e0c16952b18d2e1b9a957c2d3255b2084955c8310efd4aa6386881f0d7d4a9e33482d2a54b1a5c35f52a3838600d2950c70d0f454a7e3ed84d0a53b12bc29b529b8d461b9a94cc7a306a94a5e1aa82eb0f0f1e8c3c0c8350f0d1c1e3c083550e0e1e9a94ac833252720d43be5291856e0b4a947c13305d54a363a687db904a1f6a39dc7090e754a2e41a87e4a5131c1c3c582eaa50f1f5c3f0c8350fc14a163a69283904a1e02940c02f0062170a93fc13309e908f6146823ca4fb1644254c823104a1fe224fc49f017212a293dc68f0bb549e6351832f05d149de25684ce85b70b6c07f811ea4eb03ec08f52739a3218346885271a4e240f41ef9032a4e3499c81f83e320610006002800104e607dc937c2a324db1d6c935c82d0ee549a619086dea4cf0fd41ee9036a4cb019c0728078a4c71eec4088734838b02fc06280348387070c0e2868aa4c311f421b525f81ca06440d3525d89020332263c101098d496e2a8845aa1af19e434284fea14b437c85284ef21ad4966231848ca4af156c2ca52558aa2117a0d8c0b3018206b20d5c1b1016a06aa929c59d24a311e4253524f879212243da924d905a1f3a281c5030cf613f2925c5a30b421b7a924c59b0b321b7a923cde10a6637b2920c69303ca178a2c2c08906e649022c1c5850192160a922c1950b3a11e42c3524380ce03a42008078a483112423b842ea47f1a7429586be900320c4400523d8d0219cc91dc5510dbd16d62da866aa473125424e80cca46f1af491ac6e52467207c918c835106548be34d85190d7d48b634e86bea45712e425d8034a45348a431f81e5167d48a60f181e5148d489e15f8329062d48960e3828d0411) (ReplayFast.packedGroup 6 0x16d62da8083048a4e6438282b108de02041a192c90cfe19dc147824325b200bc0d992c3274e4b3c06b8e7f1b8a08ac3008ec10bd64dda9d3c1831cfd4e6638282b105420d0c96493991cc60a3c9d2d2d91cb94e6604082770c6e06e473d822b044236fc72f80d7048e08dc9c9c76926720a8a73dc67f0cee180473d937d8bd6369a9b7c4ed1a9949961238e029577012c932470585624b241a182a126de3bd431b8e610da20c9c750835d068e0c1c18087050c1608ac1108dcd04ca3b1c1238abd15762974522869702920ae43bfd2af0d791c1633f86770cde180478c8da7188236bc59f93330c1a0ae41aa8d9f0f4a177438281cf0efe0b429b7c28f25b23a82150c19d26de0a829aecf090be23df2150d37d033a4b5c158834304ee4b24991939326ba4e741508f0926c63c1423993970c9619249cc53a3a676024a9d0c82f0e354e663658d87189208cc0b293488c974b241a1939705623c142f4864b1e314e5e06d80d315473c349768e068c970ac496486cb1e0a11cc9b1834304ee192c15187730de64e646c0464b848e088476342a185624b240ce92d726fa4d749ce939326460ac42f881b900c60d0c13b8f7d272e0a8415885f106861b2c325864927464bb42da8e151546298406993a0a7470d0c3658f811b0e312406d93a182ca4b3a9cbc2b10be217ac7c6834304ee091c1248edb1c2a088c9768f81264211a49cb8649046631229cbc1b900c61b2c6c08c41272e059437980af0ee61c9c15286fb06a21d7c1a3939f85c648da9aec19d25ae4df496482b126ba4e7674193958be23a329aec2b1272618dc237819d25ae4c8c9be834304ee4b249ca935d1e2a4d8c78285e906e23c64125939b05461dcc37987c3273210929cdc6cb01b63a849228f0ca6bb1b2c9ae53998e461d9c11b8239036e059476380af0446035c6e6539585624e4c0ce92d726460d0c1259394a72f1c8c3b380af02ca08ea9cac1b900c618dc13b82a1846e1d9c3b486f30dee1dcc3ae923705c60d1c1a882a0a7274df415892c91dea4e462f88f24a62b0b8c98a538f80fe018c0dc9359271b08dc3ae938b905e1da2997d32f0ebd4e26763805327054e1e0319358a707038c04c537d86864df41259382a69b4d346d35383a7064df403f92c926c619dc33f8609033a4b5c158834304ee4e1c74181b926b21d6c3ae86f30dee1dcc3b482370c6e3a3c9768e9101b64d929c3d2c90cee19fc3049376a70b3c246f0935901ae49ba9c1c5b526fa4b2433b867f0c12067496b834305624c5c12493771bf94e06391882d0e314dfe1f28f2ca6fb06749b792c90cee19fc304819d25ae4ddc742537b81a6094415153798106012404c53778d9635f461e816114694dd601c86ff00e607dc38780130de61ed41e552ed88ee4bb2993c46f08e63df2381c7bf015e1c0c39646ff8eb61d8c37986ff0e1e1ef499353738df64dc639380aea6df0a3c979536da64209dc36593231d0a3c946e784731afa30f40b2936b815e1c8c39386f30df61c3c3dc9327a64e01ca9b4c81d0f71097612e823ea6cf1d8c3f987bca6cb369c61e823305454d8e03180651e094d8603f82770d964d842348da71afa30f411982a30ee61bcc391875b015e4d640b28e82a6c31b2c7868f8126b211cc3b186ff0f7a0f2c1e7837109d23e4c23e858aa6bf07dc9adc1b304854b7696e8ebca6b306e40fb535389d63d329a7c5f106e20f42976c0830d964bb21a1c343019e2a54753835d034d4d361198c3ca63f0dc427883d086872a541a1808325923be4158935926b63c7c98080cb269a4c7c9a9534d83720a04031934d269d4d762998d80a69b4b5c74393510502018c365875f0ec61bec37f87270f7a02bc0c38ea71e9e49149a68f48a6b70a3c980535980fa01fc7438f1f25820a3c9abc02f04854d4e9a8828100c602bc39386fb0ebe4d549a98ea6a6ab018c0fa923703663c7c1478242a6a70b8c96d534f83ee4d2e2f88f4086870d0c1a3835d1d4d0d0e96482b10cfe19dc54a860906852a560c98ea686874d3c7a48ef90b6a4b8478f81b90502018c17181f50ebe1bec393875d0dee1f14706807b26a21b2c3408677269602bc0688ea71ba649141a18f4f1cce087c1158ecf1ea609342f58f4d09fe13b454a535188e63d021a1d2d71d0e01a42da92e11e3e383403d86cb0d0219dc92280ed1e9e11d405780d11ba64d4492f8343019a00a427d8140a6a311d423b8f451e8218dc1b8853308494d2e365934b25ae3a1c0c38f4f248a3a9a9a7cef90b6a4b8478f81b90502018c17181f50ebe1bec3938e0d00f6035423480af03024d2c96b8e87030e4d3c7a752d7810a4b5a9a7c06300f611a4140875f0df61c9c06a80af03021d8c37f87bd0eba1bdc3e2934d08fa3d147a08637087e0dc4210534d88d2018c365858b09d23d347a083dd0be20f3a9a5c181263f4b4498f52c985264b240c09300a68f4b447485317956e4d2c55c52c985624c5c964829325b24d1a9a5c64915814d2605787230de61dcc151534785260bcc1a3834f06a206840ce93471d4e37fc03f824901a64c929a3c475268b11cc7c45317a59216d4970829305e64c5c1a753438d9611a423a8f29248a3cba9a0c0f301f24b0c742533f81b611a496a533d811e0a7c99dc71b267320bc3ba5337811211dc06652c9841a4b2299ac81d0e65)) (q (ReplayFast.packedGroup 6 0x3a04184824716823a1c0e88da1044e1772188c311159f0cdc6d84311a5ae021418883270da21b2c34186770d9a4f441968acf041a087417f8b6d27a70da40b8c18f02e12b3e567830106122db2567d2d70da219bc33f86cd27a62b3c5b6830d177a4f540e88baf0bba089c9e38368a7ab19dc34082d10f0a1eb4415922f0a022e529e9c66f0d0619fc33b82ff060608642ee864319314f4633786830cfe19dc5df82ff041a08642ee86431b414f3e18c82bf05724f029e6c225043e3a1c1238e80a7834f049e5ce8927933aa49e3c18f25a14b5e0cb92d6a78b021436593c381fa05ca9e0d3bb263a4ef41a593bf832639fa9dec30306122b3a9ddc29727730a2415053b5857e0cdc18c52cd81be4b329d7c297275711ec32e4833906a20cc95853a79d0a18dc7475247a48e37022b5c46108fe11ec240856b25aa036c7d28f930a663a422b5c1650ad63a529ccc4810cb94e5e23d80cca72309c41398ef4a683179432c531980c23cbc792934103164c629c2c37100294df62388f04a5e70674979536581ba4de2998d331052e4c049a6c0c90cb94cc614d82a0a63703940d35317a74e397298ac0af25d61da2932c82d0ecd1bee37d92651c114b3e043828f047e090c12281b3259d4c263658433276210e401c8090a58706e42f881fc9f1b018c91b939103f539ee0578e5fa65e48da708c81d0ebd1c4e06b80d31b711bee12882491d95192e40e87128b6b18dc784434380c202bc998813685434b2415886cb068609dc15085b50c963c2473093970112018478284731cf63bd403f8e11068e0b8c750819325b2032c21b803125863a0c0c180f9015e1c9c37d8733026e13a4278858b1e29384632592c906ba3a824adc0af0e461bce379877305491bde06d80ae8c97018c32585b505620d0c13b92c90cfe19dc37b8221043e18044ad8f9d0bd63ac496c828f1e4e4d349c2495b843e08840e7806304ee1b2c1938e111dae397c98b81df1b56256c6be8c3d167a193c9a482b902ca0b4494983189ddb20d43c74e5f9dae39ec72f4ed78bd617c47c64e5fa69a4eaa37bc5b506864b2415886d10cfe19dc37b86011cbe3b7c7768e7b0bd60994765934d262d397e33f866f0bba08b43688e5f1cf609940449317048e09447928e091e6617c406e80491b3a02742e6844f1e4539ee04486cb051e090c019843701924c0272fc6d11cbe4c5c9dc82649cbf091412392e11e4d1bde115864b0b6a0ac41a18277259219fc33b86090dee3b7c76d8dc91c2211cc2f88e5f1dc60f8467286270c76367272fcdc91db6018c36592ed0b0a380c76b93748def0ac41a185b500c609dc96481b50dee37849ae93271efa035c0fb86ff156b0f947cb46f785620d0c15085b50dee4b2433b867f0c122ad42f886d11d5e4b6414782651e4a091c98b4ab5868638440da92c90cee19fc3048063056209dc0fb8ab51bba05347c24e1181ae034c99092ed1b712ad615884730eb61bcc3b98343156a0ac41a1827705464d9412292e11b9d2ad63ad86f30e320224365803d0dfe0f841ed8ab51d6a3dbc96c8373019610da55ac0890d964bb423b85851c2210cc03d82510872024a37bc06304ee1b2c7388e5f1b7e39bc0da80d708e617c40fb86ff07c20f6c73985851cd5192e2da82a105620d0c13b92c9275e4eec3258e611cf608847378e5f0be2091c9c7464ba5920d0c15085b5275e4eec117807f0cee0d1c17182b10da21b2c33f8061277a022430486f727324c2411092d904ca3b1c0658247086e2ad4018864b25863a0a37bd2c90cee19fc15883430b6a4ebc1a382e305424eec0308609045e01fc13b81b9246e1d7437b8769046e091c9be9309045608840c98edb1b924b4423980d726364c529bed37d276a3e329dec07f04ee19fc33b8f09037248dc3ae86f70ed208dc1238edf044218049be8f9ca7774efc9dd8061068e0b8c15882770cfe19dc30493bd051e3bd479284730be207ec3af86fb101e19429dec6cb01121a0433b834b0192068421b85050066090c9de8ef4a77f1b2c7388e6301120a3c121834b0066032421b53af8b6a0a8436593af277e39c4731808927814efe9d785b505424b2415886cb0cfe19dc9dd80890c124efc77a93c1851e090c0198437060603241a753bf86060d749df828f1d454efe36580890d0219dc1a780c9034210dc282803304864ef67928f2f0be213c46b053bb9e4e4ee614793b7a5b23ac29dac5f11b4d4ebe96482b10cfe19dc1ae93090c024ebc9cc53b18d9602242198e15089a3e029cccf191e0a17a46d35309a5923a841a1822b0e0a01fc158827725924c2412393b08e0b035c6e245b586864b2415887050b6a18dc9cc80d7276a0d749d7822b1b894ed638285b503720ac431b806301020d0c13b834705c648dc3ae86f70ed24ece1258236a7330ac42da863727321c142378081068609dc96493150302060c9848247276608849688e80a76719fc33b86011b4e17ac9688e96a7634ebc1108e9ca61306e403182370ece1da437986f70ee61d74984829ea75f19fc33b860126fa3b0298ac06304ee02bc39187270de61bec3b9875f262a48da9d6d2ad0d7916d62da92e127573a8c0c992d906ba02dc0d353a9892e06ba98ec19925a116d63828063056211bc04082a1068609dc36882450b6a099410f8dcf01ae4d240c092d12639) (q (ReplayFast.packedGroup 6 0xcb45a853dd815e0cfc9edc72910221e729ecc65d1cf94f5e12c8dfaa7ab11c473753d39e720b9473353cfa66a1d0a975c015015e4bac37a476f8e5608d43f9876ea5f33b3c78f808725f14f269e48e9884ab070412a53cd8f720f229e4c3131e6d4f0621b8f448f6720743d953bf850a3bd29c7c7a10f7d09660418259047d4e36145865ca7034e04057533f815e123c9268722a63b3c7c1898f38a61f021c53252bd957a0d5a12ac08704aa0902950c1491cb923be4778eb8a4d72edc19b8daa9c5b19fc33b86049b67192c38e4ca78aae36425dfc07f04692e86196835296db0a14121479190621e42561c8110ed91c863d087208e3f1fcc38f4261810603841308ac296834ba47434abd90461e9a532c1c7051a090a501c111022e280a528c76f002a25b63f986fc92d739dc3708e7c91df39740a68dc4919b12bc29292bc8e131c243ee44a98952164a465c6970d7922c641b87e790621f9a411c82510451f8e39580ae8fb33a2496b8e688ad71f8c3fe883a846320c43ec420385720b4a0b8c23125424c742b5820302e23aa243ac22b1ecd05c643a86cb02e11e3e1218f2084074b5c43a86d10d961b343c7820327a625aa101c8750da21a0c33b82ff04064c3c106830304ca23323c7c8750da21a0c33b8351119a22bc17f8203279115ae98e8e890f1e15ac457c35116da4efc622456b84624c74744878f11964a8474382750da215ac742932312da0994741821f0372370411b80d70ece49ac14f456b8d9a1b44950931d1d121e3c4b58369061215ac06380c31d0e08c4367866f0d020a341488e831d32018c62088af16822efc1728e5b027e03ec5288e2c915f09d4365833706721b844588e95267e4914748478f8ad64a84743931d1d1209d411882e304063a0c0318303060222bc11782911cfe3a6474382750d9631043c78ca706721b8474a92451d2223bc99f478f8d9e19bc340832d16820ae418e878f106a1df4169810b14a3045c2708d42919b297455e832d14c922be0318e85264606e49c692368ad74c7474492a104621b443668a511d0623342b58369060622ba528ce8910ea4c3c4b68a5114ba2af4196830314c9294636893c092db3a2436893c1119525ae5b68bd69197294452e456b84624a8443a931d0da21b340f888cd06a20da4181830d0ad521d63688087010609a443a48af8d9606440ca81a51cb63a541728bbf1742156c5d3456b80c64a84743931d1d1209d411886cb119625ac4578bbf11622e849e8875b105a1dcc14f80cf01b60334748856b248a3a643708e9492d7232c9508e87263a3a2413a82310da20cdc1728abd12d636cc72d813f005e090c7428265271e08840f18e970c1a3682465d2a11d0e4c74744827504621b4452e88cb16b2310c1728e5b027e00bc1218e8504ca4e3c11081e31d2e183461948cd9d064a84743931d1d1209d411886d1279e39fc4b68c4514ba233c4668bd7065e4f443af881d0ed608e47428243038209b44b7c0df034d25b673f93cf263a4f340348e8325423a1c744823112da033c0d3496d96da0b8c031827527aa0cb4195896f27a21d8c3f9872b27ae25b405753d788c2033432e80ed1d3211a474853d180c64f429eac06311e20a7c3bb881d0ebe4f4691b81f526b63a129e7d31d279a064473f53cd9d063a2434186771cb60bfc172933196da2d6298ed2a1263a4cc474353c9a61e4f061068264a54308c495093bb279206649e0834aa79308c495092e91cfd4a8662092a11d124f241968db0a5433104341867725ae084417f92a116da0ab4528cabd066e29425b6cb6d06520cdc6534b6d977e0cb45b652a18cfe19bc10e82270bba4b5c341867704220bfc7698f6727924a842e58baea543310414d82bf25420c629e4d3c119454a861a992a10f1d4f061568ab8a77f0cbc5ac4231846231029ded2ad05a1329611d876b103a1d7c5ded3590623179432b42c18d421584373423184624eec98092d9033239fa118c31104624f343c788350f460b0479c821d1da60d4c9ec42c1862208c4744824505823c849e6878f106a1df412393c10de70ae4168431184620c4417186f327912b3e7ae846f1ed10b0604282c08de74eec0cc834e86230b8c1188e8927764efc1a74231959e08c2160c241047e00bc06392c084634f343c78835103e1df41608231065a1bca118c231064e09144b793d125ae3a141888aed83660902379c66f0cfe1bcc18183070602329c6528aed0d2e1af4168860b039e17749eb46f38cde19fc5df8b6d277a0c341688bbd039e074434b86bd175e182c2ee42c184620c9c16086f2a79b4f3c1938231063a0b0415f86f385720c4496b93d1065a4ef4576830116d90c4612286cb1d0a021c120823f003a00cc0e081c7016e032c1378285052210dc7408e831d0e3a64747825100c607d4040846f1bfa1d8c04e87f308721cac3e5842106de3a2c2298e9101b602bc19c8db0846308c418893d51b620cb49ed93cd041a08746e08e831d0e017c06b92370de61d6a9edce81048e3a1c9ecc66f0cfe089c2ee93d716da2ebc0e893bca7af0c0c1808aed03a232629eac311064e0914368866f0cfe1b341718337065225bc4b58ca727aa0834110821d06123a0c743836916820b941248e5b1bfa064409f80df00a64b34017809d1c5a07bc08b85db074e350a9eac66f0cfe) (ReplayFast.packedGroup 6 0x4f662788342a64f4c9c7c8846b1f3d4f5e39180aea7a34bb47ae53c3800a01ca9d2d3c504ea3c820d1c0c9018e19740d15395a6463a149a2c1b911dd38ae2388e8c8f1f031c05d81b303725042130c4711eb5068e0d1819d04c20cfe19f828105063bf219fcf1d04fe3da2130c1a303223b0c13081a3033a0cfc950878f1e2a3d8c74a8e2b1e5e0c4c9a28e2b1e5e06e49508e9500fa060406480bb00be1b2c05787250e4e20bc40e87690f7208ec31b8f99086e3e241b583730be24b969e18f749c574a8474a807d0302032406380bb00be1b2c1218033036610dc7cc846f11de17c47c4478f84c2068c0c8818100be11d4972878f272a01f40578727103a1ee47158ea1274a064406380bb27c94e9623a818100be01f40578727103a1d7c391882d0ee61b34368819d03220da40fa82e327a21b849d28eb10a664fea9e8c0c701763c8479c823f048a0a8a9d2c07d08ea1b2c64694150a663d129cac1a303224a8473f478f83460644950878f1cfd4b9623a82612542060406480bb00be1b2c97281711d064e5499193a7015e10dc393939d1d1a0dac1b9881d1d161ee49e15395a542060406380bb00be090c12c81b31bfa01ec9ca88eea5cb11d413081a3032206740c080c7018202ec02f807d015e1c9c394881d10221ee43af87f10f1e38ac7508ea91d623a8c3708533048615cc01793e709d20b8c0a14ecb8d963c8479386e10a6635fa715c0c9018e02ec02f86cb086e00cc1b5837304863c8c77a87af1e491e3e23a82610302017c03e80af0e4e20743dc8725105e1f143b481a30322067406480bb0d961e3c21b836b06e638aa735c5f126b138ae02f8ea11d5e3ab43d7c5f127851e3e03e8475173a3bf43c78f5d0a6618dc3d74b9d8dc20c4c3178c44834b1b2c0d28ea88e3f18dc6124261834606440ce833f2542031c36580d701a2036473f8ea91d7a3b0c7538dff1d6a09649768ea3034b3ac418986370a6630920d1c33f03464a840c080c700be396c7308e7700fa06949ea871f1cc6504c73e828104c223bc06b80d127ae399a477d2e503ed1c7e0d180c9018e4f640d18e61067e39dc9ea92a11cb6031c365871f1ce214cc31b8d830dc24e9473447af846e1914211471f834a4a8472d807d019202ec02f86cb086610dc73784390062007c1b583730be239ac01f83db07961ed43db882d105e1ebc37a838b002a132407b81211c550cfe0d1819f032a3972130c5f11cdd069606380bb036606e41218e6283471a0c33b812b27f24f7ca05832705ca0bfc9e888ef27ba0344a0182e5064e04ac95081a30e3e03e4172827f018e02ec02f93ff062606940fa81b3036a090c97c8ecb04c238220d2c1810d961d8c3af87f3103a1cdc3cd8137067e15842b38b65034a2e729eec2e527a203e403e827f064e04ac950818100be4f740d1871f282e06d40fa87630ebe1fcc40e872b0e6e1e6c05781370ada0cfa9eec18105ca09fc9e8807d0192031c02f819527ce1d8c3f9872b015e4f844c0c4731d5d1c7e19392a103463d3c1b28b650e3e2d22477d3f927be502c172812b0d0619dc19382ff27a2017c06b941311de500c7df807d04fe2604797831316be501c5ac49818302032406380bb0d96090c11f8033048a10dc96a846f1f3123be02f827f05ca035ca0993d100fa4a840c080c7017623bc9ff89810dc211d49ee53dba7b602ba4c0c9812792091411f53d184fe4a840c080c9018e02ec9fe93d10ebe20743cd833f0dc2197474c5417818e4ffc18992f906ca2d940b089a2a7ff1b2c9ff8b50a82b0a0402f80d712b5504e06480c70cb950461218ea2a81f191c150540d832a068475453dfa7be502ea05940c903720c440d866aa81b05347b0540b818e4b64477c12b00da23baa04d2d91d794f7e9fc812b0d0619dc19382ff27be500ca02540783020324063940703f61d8c3f9872b015e193c32e8fbea80f032406385e50c9219847df5405829a3eba38fc07d04fe031c05d805f062605847978243047e09640d982451c4207d40688039011e1c7c3b15403825601b40ca88eea80306e4189824504694ff674a81951cfd4f7e17293df025619dc34085552806500419693fca8034a84a0084ed1d2550062aa812b0cee1a04a005403a7be4ffc19681611369500627f8b9aa7ff155409586770d022d7c9fec56709fe2d3a9fcc12b2542032406380bb0d961a0c33b86811d063a8496c819505fe3bf478a93f927f614cc78484371e0a141401984f104863bd41898b4f065e30729fdc6cb27be0ca41978c2aa7f3031c06493fb27f12d963658b65191a0cdc5e753fb9d42065478a80c702564b6477e86830cee0bfc9508e830d021b849fd8ef506262d7c099850518394fee75081951e2a031c96c8efd0dc20a0c9be92a11d0601f40c080c90176017c3658243047e00cc12284371e1214cc64683651df2035c96a53f98cba3c7219dc31306754fde32587768f1f031c05d81b303721e3a9fac4e90b1a160a9f9c5e50cc14fc679b82551de14fbe3308f56a78b09ec1388f389c634f1471853ed88d63e229f5c2831e6d4c3606480c7018202ec3658f5d086e3d6c019836b09e24c3410453e9841a3bc29e1c3db07954a860c792d701761b2c95093c31c614f9e06380bb246e07d49f2d35b1d454f8e23a92caa65f4cbc0fd53e18cba3b0a9efc6cb174a)))) (q (q (ReplayFast.packedGroup 6 0x4e149d58fa4a70b017c06c8463015e1c9441786f5270a3e229efc47f0cb94dbe9b78f5ca5c74b8c05753dd852e19729b7c29725e54a86299831325423c949658f7ca5e3038c13652cb810e0a4412180330d9611fc21b52a1862614cc0b0816500fa028c02f86cb08e23534125848501da11ec6fd8f27282a022421980d10072033421c809104de4e02125c4710a6601f405186cf0d960694044847f086610dc21c803306d60dcc22f824b01be294406682911e51069602f8f271f26021c532829101b206926a6cd4d1bf63a8a7cbc26f0cb937ee23d8d53852219726a6c53301461b3c3658eb1011211fc2198437087200cc1b5837308be022c1258a51282a0a441214a5180fa1c7e06c83e125e1092e1378275019a090c0708f1e834b090c1f08f09038209fc76f81a3815e00f49f740a3818e0324950824b01a203640518dfd1d224bb432e93dc8147092c06c80d10192031c36581a50326065405193b114a219740d18d4d1ec63e647df83130e3d35360d18a510496034406c80c901464ec40d281930d96354c6128c2b1a9a1b84a014d4d94a21b2c6a980c7019219740d281911cfa353460884ed1f6d354e0d180c70192092c06c80a30cba294406893b1034a06540c981910d9619dc34083131cd23da47ae863709fe4dbc7b041a3818e03240d1865d14a206940ca819303224c3c3658f211cc63cbc79b86e11a9a4f7c6a94d4d834a06540c886770d0213fa528c24b01a2036406480a3276206940ca81930322068c98780c70cee1a047ad8f251bf60c4c32e8f9114a23e6437084ff1f2e13b460e4a51834a065412580d101b206446fd85332809028e0d281950326064412580d901a2068c98786cb0cee1a0428294130146506c6a68313184a3044615941d0c6e1b8452892cb1ced50767df84f11cf9353634086770a0a1b2c7b18e691ed23d7c70784f125da500c6a6541b8d0219dc28286cb1e42398c7978f3709e21b846a940a3a8261a040d281950cee064428281930496036406880d703464c3ca0a8dfb27a20c4c9658a510a66028c7a752cba82e4b2ca0cce2125da3e92a0bce2725da3eaa528cf9f1f321b849f040a383464c3c12580d101b206940ca941503264f4418981911bf603e4a0980a325424c8c1b885331f7e18dc528820b1dd14f467b18f5f1c1e14cc9e84dfba80e37ec9768e72a82b3cbc7048f290a664bb479341a58496035c0d18ea7260e092c0688dff01b23ad49768eb103464c3c75194131d8618dc3658ea9034a0c4c1b78c251d5a10542298bfa834b092c0688dff01b23ad49768eb103464c3c75194131d8618dc06b8ea701464a849918ea9034a0c4c75e819f1cba03e4528820b1d39294602f803d036e294411d54119cfa3da407c831302d9503639680aea8170c4c992c637261a4c92a03ce770a6639c29ffd36b27fd500e31b8f5ca7ff3c8413e8f6892d74c8c36593ff185605b407c896aa7ff4f241898e631e5e1b842788572a7f302bc9f7c723105a1c3c03953eb887210ca9f4c43909114f9602f803700e54f8634085550cee14143658c2b183a14cc2788e70a7bb068c98792a1278305c49d38e98a76718dc212536b84f64faa9a1c723105a1c3c02f92e5807e0f6c039424b834608441254a95886e3c9a125c24b25ca2a5479c52e58496032406392e526a219747ab52e584964b947a0532584721914210530d84f60c4c008801302da107411d52e5a542068c987932304963c7c13d818100be02bc393881d0f72032405d86cb25ca3d4c1f3930d07960dac1b893c0a61b032406385e50bd24fba972c21903454b2e27886e11839092e06480c70cba092a71cc3e7067b017c9b5424ba542068c98793230302017c96493a5261a092c0d1930f25924e9495093230302017c36886cd25964f74057833d0e4e39fc7518369103a0c4c5ee8bd70f7218dc972433d832a068c964930f274a092c96592a12646060402f80af0e4620b43b9833d0dc23cbc10693431dd10cf695081a3261e4c8c96493a50302017c057872910221e740c8824b067a38e473183131cb538e695081a3261e4c8c96493a50302017c057872910221e74125833d0e4620b43b9819125961b44992820d04ca0a7c37d8149259a38e2992d2a103464c3c9918181062605c41199324a5974a840d1930f2646060402f8ec31e6e06547df92cb015e1c8c416877327d24d0e123829e8497068c98792c9274a4a849918181019202ec02f86cb2766092c74c8ec3279206440ca8e7d1f7e03e496580af0e4a1c9c417881d0e821ee40b685331f3e10dc7c8836b06e613c41e483db1ef5092e02f92a103464b2498793a52766092c3179342a5cb4f7406480bb00be1b2c370864925ca065475884371d5e0dac1b983cb07b63ab2972c0c90176017c3658f99086e3e241b5837325c94f764c0847527b94d0e99181810cee1a047518e85268606440ca80af1cc63cbc39380f90dc220743998f2509e2141409b83291839092e991818102e222bc171824b1d464d0c0c881951cc63cbc07c834327bf13c4792424b83020c4c62286e104961da44178725015e26049eec473032a3e22125c24b04714ece987932303024c36a068ea91d123da47908f630322098473480af01f21c9441787690f8a4c3431b8533084a004c9d9530d830209840578727103a1ee498682e31eb6) (ReplayFast.packedGroup 6 0x1cca528c0211e6e3bd41408f250ca6022436580cb086610dc21c836b06e629449db47338e66028c1a782e326324bcc7314b9d8ca6022401093e3030e01f402f86cb173a032c137843706e64d0c98782871e4a3c8c78f803f07b6035c9fc53438ca62e74065826f26860a14a0a942b81ae0364a11d3ef25da3d22a0ac0210d96194c044843706e64f8c0c3807d00be02bc391882d0e1e50ac972c05f1f224b947bd53438ca602243658b9d019610dc1b58433087209bc0108f251e6e2944a1180d128292e76329802127c6061c03e805f0d9650b45ce930f1e4a4dac05794310b0a4d0c7915431a61e3ca41f093e300fa061c02f936b015e1c8c41687cf1e6e1b846d8942f8c7a122aa16c0890146033c06b80d101b250541218025019a11dc7a482591c352e760108327067e194c9f1818700fa017c0578723105a1c645ce942b8dc250a651e81611891509e01c8092a84b17c419e54238dc200849f1807d030e0c9c19f805f015e1cac3f988131e4a3bd4927c5f10ca92e76044807d01461b2c79b823f0486091401981c1086a3bc421c924f007a024c71346538a662e74a1185330ca63c9c010809e994b13a40a2465380424f8c03e8187173a09bc02f8533050a3d1406b8652973b00842998f9f194a3c9c13e93e3030e01f402f9425015e035c7588f4525d22e747ae5425804214cc7cf8ca51e4e09f40518727103a1d7c04f8f5d069e0b8c0b18f09283e4b22a10cf9f0cfe19dca104ca5804214cc7cf93e3030e01f465280d701a23d1412c8e18a8474eec7ae54218c124d7461f4653815e1cac3f988131f3e0a3c1428f5d1e8a1b84329863f2691507e9748eb0a8131b8462445ab8b5608d2652c05f010e29941218f0903660a049ae88ee82c7017c91b409f973a3e7a010c07d00be1b2c010809f02c6022423f92cb086e3e2479783731eea00fc1ed8ca51f4a4bb471080d127be09bc14582951e9e3c5412481b9046a01cca02c64b0ed5329603e805f01b2119432e826f052e3d8c0c293f882c7027c010807d00be3e640b1847b280a09bc1458295052e0a447a78f151ec63cbc06b81b9030a502420d8ca4a81311ec609c05f182550169d58162a807035c2358e3882c7027c7cc807d00be3e9406c846302c6032c1378295052e0a4478a8f631e5e06e40c28c1282c7058c32e52a188c6017c1b892a0a787017c950c3e10795058e04f8f991f4a02fc7c4837107c24f0c7b181631e5e4a849799328a7c348dc9a086fea5430f8404f8f9906e2118c02f92a11f32118c06c807d00be1ee440e8727015e09c473dcf4f25d23af20b1c0a3069e0b8c1a58fa501b201f402f8a6504863c540d981c11dd200f4039870f105a1bc400a81631cf54f0e04f8f8907c20dc405f846301b201f402f818502ce3cbc13d80af0e4e20743dc92a1a6820f2a0b3c05f14ca090c78a81c104fe068c774409f82ce121404f8291052a0a2c13780cb017a14cc0c3802100fa1b2c9e1843325da112421b836b276e4fbc02f86570bca4f849508f04a7c3017c238937327c14fbe06b80d11c194f8602f87b90ebe0f2c1ed93591e014ede0c3807d00be50547928f2301a200e423893b6a7870a4414a828b04de032c02f8f271e8a3c2406b92a0a5e3035c23885ed1c714a860dc86570bca23bc2b48c4882cf027c14b826f019602f429986cb02ce3d6c7ae8f5f086610dc21c836b14a1059e04f8295051609bc06580bd0a66061c03e86cb02ce4a84219843708720dac1b9831125e14ede1ed93f8a6df1f3c24552f1830e01f49788f491f023dbc06b8471268b0f6c19e52f1830e01f402f80d908ce29449a28f04a543017c7c98f0901b2119c0dc8c13862223ba2d5c63f0475027e9d5865d0042027c9508533030e01f405186cf0cee1b34340846108fe3df47ae936f1f260d3c282940727c2036417180f909e2156c1a18c1304e216ac9748f44a54314cc0c3865d00fa028c05f846108fe3d747c98f2706960364532823f1e124b3c1568f44813f4eac04f424b810e090c01292f0813f4f7c0b3827b254214cc0c3802100fa017ca038f9301f2036423380af0e461c94416882f0e1e1f3c3a0876902d219747c980d9017e02e47be83e104c2027c11a41678a66061c03e86cb02ce092c044847f004e10da950d3ab25414e160768eb0a5e31b44043823f048603340e092f0a54301a4010824b04f64f7c32e807d0a663e4c06c818700be119c0578727103a1ee4392882f0ed21d04391882d0f9e1c3c03480a3017e02e47be83e104c208d404f816901e600446a6c3c90e3f13a40a0426180be4f0a04fc6cf048a098404c809f00aa1162130cf9308ce1b3c22d8e19011a30042ad8488849714cc0c3807d02ce4b2c792824b1a99059e7c98467034a3df2010c16502ce00841308297270a3d8a130d38528123d8a010c16102ca01f402f80210e3e1214950826f05160a5c14893d11e42098479c80d1007209249c0808e952b009c066471f804201f436786cb152a022423f8433086e10e41b5837308be022c950826f052e4f4438f8f5aa5434f7c54ac0210a663d7414b93b6804314cc3658313254200940108027018603141218a949cf73e9403e846327de3cbc13c8e7aa7df3e94231807d010e08fc96782ad1e9d4e1603e83131e5e021c53282912596090c78a8f990366070413f8ee9007a)) (q (ReplayFast.packedGroup 6 0x20b438c807d00be3b7c70183710072023e399808ea87f0a0c03e818500be02bc393881d0f723c9c77a8f250146017c36583710be20f4495084e91e5211e42c5543d8042493c7cf93271e6e021c5328327067e061403e805f015e1c8c393882d103a1c3c3dc825d1f2150ee274834284bb0dc412e943987ca3eda12ec0870146017c36583c900e613a401c803d0b16389c77880cb04b94fc6393881d0ebe3cdc0438a651e3a0c9c19f80a300be4fc414281b5048607d4012802f05c60b9409f8e7ca49f12049279437852a1972927c79d26be493ca0cd4191efa3c942318dfb1f01506623584651e4e37ec7c9535f84ea09fc77c524f8902061403e805f015e1c9c40e87b90ebe493c79292dd05224fca96ec05f1e0a3c94043829126bd493e36580a30902162c274805f0f5e0dc41e883c90bca0f9433082911e591ebe7938dfb03491e76240938c8ca703e4172834280430084329879d1f121ebca0c8f751ec6493c96e9328a49f3efc927827d08e601f402f81b9286717c44774f75a83201f40c283131ee9506606880d928313dd67df827d1eea3e24239833d285b3124a15c6491881508e21a940b8872122a3d7c0210ca63efc3ce8f8908e6022403e8f2f14ca3c5414085f128461ebc7b181852815508e3298f2f0f3a035ca1682851e9d502e7ba833d1f113dd63658f8907b60f847ba85851f491e7601086531f7e3e643ce80d701a23af47a78e2125d23d8c12c8f2f27a318dc1898c40a7733c547df867f0cee3e249b9c6091dd317c461d4259850a09623cec6531f321e747748f62a49f3c5498392c89dd300841508e7b81464bfa3d7c0a300be021c532828f25c23c54121834f0696091414081b305c60d440fa875b105a1dcc14f8e7a8f3b00843298fbf08de01f402f8185050602bc392882f0e821da43e2879d261e502c797479d8042194c7df846f00fa061402f8283015e1c9441787691e2a1e747978637062606e411d479d8ca600847df846f00fa061402f8283015e1e747a7808705064d2412282410382094c774479d810e1c9441786f50e4620b438c865300fa017c1428259047e090c7108245036600e420ad427011e1054399c15f0029194e01080a30ca61ccc3d7879d249e034406c93d105264ddc964524f8e66008432987af0f3a294413e808927c6061c03e805f0d9602bc3918727105a207438c87cf0f724dcc9648f391eb62e747af924f27a12a8e1248aa2a6e700849f1807d030e1ccc32987af0f3a294413e805f015e1c9c40e87b90e4620b43e780a3050e2a549dc9373173b022402f8b9ca6870f84044805f0d964d0a9dcd3071ebd2e7636583e1091e122c2ab843907920dac21a479d830e01f4189879d050e50ac3ce828717391e76035808901461e7406780d701a20364066941708ee1b847a493b901b2028c044806b019e033423b8f8101ae3d24a04c5e927d308547d453b98cfe19dc61f82150bfd1e7613d879d173b50245ce5343a7860f3c1b5855726334fa421a4b9da7c609ec02f80af0e4e20743dc8723105a1f3c38c8f911eae4c645ce8c48a633022436594171f56493e124847715474faca13479da812028c54a93e300be02bc39488110f3a1c9c40e87b90e4620b43e7870f00d63e447d58b9d07c20d041718aa30bca08240df8ef1007a01ca551c3e106791ebe39986530042493c55187af01ae034406c93d10512508a3d7c0210ca61ccc9278aa301121b2c065843706e60dac13793e3030e01f402f80af0e4e20743dc93b90042294402f8f5b1dfa1ebc7ac4aa381121b2c065843706e60dac13786770cfe182411793e3030e01f402f832706260a6498c80af01a203649d894170dc230fc2f88aa2a6335024393881d0f7219dc33f860927c6017c78e8f911ef64c641ed85670791493e32980a32686493c06b80d101b24f44a119377952a4ba475a524f8e6600849a1924f26ee4f8c03e818714a209f402f80af0e4e20743af8e6b05423bf29bbc2a11eb5493e01093e300fa061c399934314a209f402f80af0e4e20743af87b90e4620b43e7865301462a549bb9433249d50d62f88efd25d23a82927c07d030e09f402f80af249e50a2a19c0a3173a50c697e8f5aa6ef4ddc7c0524fa49e4dcaa14c0a3282b4bf477e524f8e561fcc409827d249d4ede171834e952b02243658a94a6ef09f4051805f1e1a3d7c0dc85f1069e0b8c0fe53739eb64ba475753438042194c399818700fa0c4ca049342a68b0dcc070845ea6874d0c06880d9282d4d0e78e81b904f619dc365867f0c1202249f1805f015e1c8c3928727105a20bc40e870f0f9e1da43dc823526863d5c972824906e6389c2278434a6871b2c7c8808927c6028c98c8b9d1f562a5623b80ef152a10da5cec05f07c22e7298ccc3f25e717b41138fc2973b022436585670ab60f24244836b087210d2399c021173a1ccc9878f2125923da69748ea28e6700845ce8a510ca602249f1818700fa1b2c3998f69019609bc1478285086e3d6c77e8f3906e617c406b93451eb13da63998021173a294432980a3285a3da419f827705020d2c1ad8ef89ed31b2c0448243006610d421c843708ee19dc33f860927c6061c03e805f015e1c8c41687cf2852156c9bb848d1e1a17c47c04a5185623da2399cb9d0ca600849f1818700fa017c79b8ef51e420a04528942d26e6) (q (ReplayFast.packedGroup 6 0x4bf4790408f814a00842408a5108fa1184704808f1c0d1c6e05280210902294423e84611e4e3c24047c281011d057e01c8371087e024438e871b103a20bc3dc87d11e01029601086cb02be036405293f497cf11e47c040a58042057c06880d927d2020c06b92ef1dbe0c4c06780a300da1b2c33f8677014a50249c69373282e182497684331e1a113c2f88f7308122f9aa04c06b050e0332052c02108fa02929f4c6cb1c3649146ff53738d9619fc33b938d0c1208e49228eb11d863a8431b8ee884733e4c7d5863704714bbe3658ea7248a3d2276fc6cb0ece491475182591bfd1d9e70d82591e511cce79b82591c4d02960af80d901a2035c052802100be11e42408f7b1f263d2470d837104b23ca41898637047216ac41787b70e6650241e5473381ae03647a483e727d116ae3a087690f8a3b7a11cc67f0cee4dcc786415f80421ccc13d8313047211f40af92ef0b5650bc23494371f2116ae04486cb004211f421b83731eda01f478293f5037200fc02f83ed00e61c3c41687670b5550fe31f8234a5df057c010823908fa1ccc239846525de50dc7b7c0890d9611f421b837306d600c401380a30b0e10cc1898f6f092e3dcc5f44f6f84f601f4051805f1e1a3dbc0dc803f07b601cc387882d0de21d6c00a923701f20b8c09f8e72a5df1b2c9778020a87b4914761415f8d960084051823908fa161c2c6858b09d2022421b837306d610cc21c873304f6061403e805f015e1c8c393882d103a1c643e787b9287a3db401f815f1e0a4c247a0943f27620924049543f87da1222984c0890d9610dc1b9802708660a1c54a80cd01c249520afc23901121b2c010847d086e0dcc0518587086610e41b5858b09d21ccc13d807d030a017c0578723105a1f3c393881d0f7250f47b6803f0e4a20bc37a87190b1a06e400a815f26123e141fb8488a87b017c1e48f7387ca0f6c7b94239804208e49d18f7d0e6608e4189841b188150be36593f59f024f969228eaea7471b2c23584651f26491475842398e6609ec0c2807d00be02bc392882f0e821da43e2823927463b7c7be53a3847200841308f91286e0084130873304f601f40c28f050372304c7c84653830a01f4329426189023e4211cc73304f601f40c2805f015e1c9c40e87b90e4a20bc3e287690e820c4c01080a30d9608e476f82610b1613a455a83c90ed201f4009862f04750986399827b00fa061402f80af0e4a20bc3a087690f8a08e476f8723105a1f3c3878313004211e47c983e104c250bc11d537f80be4c9600380729dbf0c4c13d818500fa4c9211cc0211dbe08e47cf936b890250da11cc73304f601f40c2805f015e1c9c40e87b90e4a20bc3b487410042028c365930d0472032c14a93a30b153b7e9f2873304f601f40c2805f015e1c9c40e875f0e4a20bc3b4831326d63c247a281b9046a4d6412385ed1dbe08847ce536b8e6609ec03e818500be02bc393881d0f721c9441787690e821c8c41687cf062608bc193802101461b2c986937f1ef64dac2c5829909d20c441e853e580424fd4143823927323e7a11cc73304f601f40c2805f015e1c9c40e87b90e4a20bc3b487410e4620b43e7870f0626008405186cb261a4dac1f08f01079210e420b843f09d24f9446782390b16091405c8481013a389a9fac02127ea1e747cf53f58e6609ec03e818500be02bc393881d0f721c9441787690e821c8c41687cf0626008405186cb261a4dfc7bd936b0b160a2c9d1c4e928720f229bfc0a300be1b2c1f08f010792105c274823b0b1606e42408f1ca6d7028c02f86cb1ef6162c27483c907a20f942f286611f6d3dee23c84811f553c0602f86cb07c20f249fa84888e670614010807d0d961ccc044847d086610dc21c803306e63c0492792cb0486090414282451ef63e447a08f6d08d200fc9d893a328813dee23984651ef6505c972803f1b66024a927c6cb1e4a119479492451d453c0636580a308fa162c2748089086e0dcc1b5802700660c9c02f924f14ca4b2c121833f050a02bc3918727105a207438787b925ca3c04a218f049e03017c1e483d107b617c4780524f8d9611f4044843706d6017c792937f0f72207439380af04de4f7c9b547338042493c993943d05060614010807d00be02bc3918727105a20743e787b90e664c3c7938f25261e017c365837126fe11e479483e12867123c9fa83c8a6ff028c02f86cb0b1613a49bf83c88e6750f41418185004250fc0478733030a01f4782828300be02bca1980c32887021c393881d0ebe1c8c41687730506028c02f8f4128820914120802f036607d417182e5027e39baa20c283054550ce043823f048a1c8c416877305060a8c7a04733810e0a0c03e818500be02bc393881d0ebe1ee405184151e124d740fb81fb0366004c17182e504860f4473880c31949105603e805f015e1c9c40e87b901461b2c1b884151db6032c2c584e90e660f2276dc0870e4620b4387805f04860704763803d00e61cce1f28f10882b0dc4043805f015e1c9c40e87b901461b2c2f883d109d2162c0658243036623ba047c08700fa017c057828504aa096411f8243048a06cc0478f7d0e4a20bc37a8723105a1c6403e805f1db6385401e8414811f01f402f80af0e4a20bc37a8723105a1c64399803d1c063c247038371011d380e02f94328e671c9441786f50e46) (ReplayFast.packedGroup 6 0x1cc00288ee9edb02447b68f5aa6db4ecc20f8f21087e09647074f6d8122008402f8f6d261915ce3708572a61b008497fc6cb1f123e447dbc6e11b0d3db60c28461019602fc03e847f1efa3c1413f80af0e461c94416882f0e321d043b487c50876107c003930d0e433c9412c823f1c2a0914049443b84fe02e405f807d087210ec21f8f6d1c2a096402a8f2528020272048c02100fa017c365867f0cee11941f08091271a0cfc30487211ec63bf452881870be202bc6bf87230e4e20b440e87cf0f72123c2b080a48e4302449c6833f07c21194010807d02ae028c02f86cb030a02bc39287270e5220bc40e88110e821ee43f880a509d21c840758fb7011210dc0138031019a0a140a0896a9f6f1c9c40e87b90e4a20bc3e286770cfe1824232802100fa4bfc9e18fb726ba17c420f9319a76610fc77a82591c0d3ede7df84eb1f6d4bfe3658371078a3e647cf87bf8dc235fa390c46507c24e34393881d0f721c8c41687cf0d963b0c3908089281610ca390c4650e424f0c2f88ea08e430dc475840a587920f3c1b58371282e4d747cf409187c21194010807d00be1b2c33f867701223d8c77e8187014a294419f86090be202bc6bf87230e4e20b440e87cf0f72123c2b083ce814b032c232802100fa017c23f8f5d06e202940b3d341254102963db87b9105e20743e28727083e02bc21f82791c1e0964790409187c21194242807d0146017c0c280a5067e120c05787230e4a20b441787cf0e821c8427481670122031405f86cb02821efc018858d263102460628021014602440a0416780fa061402f80af0e5220443f88725105e1d0406580bf0042055c4b5941d02ce090c27881b31c063982390c727103a1ee4392882f0e821c8c41687cf030a02e405f83e108ca008403e80a300be1b2c1e483cf06d6004421a816d08720c4c24493f10b1a17c40d48ea0814b0614232807d00be1c8405280af04fe3c54788c4eb1e211efe05c8365035d1c8623f8185019602fc1f0846500fa017c97f80af04f609fc3d78ef506e2096411f83c91c0e09143df843f0e42509a97fc05f0e4a1c9c417881d0e821ee404783c8814b11fc06584650e4a1c9c417881d0e821ee40479341278502460c280cb017e01f401780f3048605b41898ea2811f0614010807d00220dc40b683130f5d00860518021014a023c06b80d90e5a4bfc977408f811e0244a078e7b0121023e04780a514a24f74048442d94a20a5c0519300812302440528f5a812310b404880a500424db4150872d8d961cb29b6c42d011e4db2992c0af0e461c9c416881d0e1e1ee499283c8a6db029401086cb0cba0a5c396cf5f248a3aa2216c0910d960084051808f0b0e16342c584e9014a01f402f846507c210b4987943714a24b24790827d091e1f4c3ea881d0f421ee439683cf015e0594a16442d87c2119404886cb0042028c04785870b1a162c27480a500fa017c9b98a5117f24db40b280af260e10b29b6d42d26d94dce1f0846500be1974137829705223c8477e81b926c20f241b58371282e3d729b0c7bd0fe61d8c18881f68123084404849c585f60d3a209c5e526c10246052802101464edc04884131d623aa4144937688271b2c92292e91ebd0246052808f271a2944239807d01464edc9fa805f00422ad43dc881d0e4e02bc0ad81650f6a20b438c841326e63b7c01c8091082e271255ac4730d96028c2c584e900be4fa41b58371282e4d7455a83cea82f1b2ca0ac089086d4fd613792fd067d4fa623986cb0146162c274805f07920f441f285f11e214ede052808f271a2944a1a805f011e008436580a30b1613a42c3858d014a4e3452883e126db11cc9b0cf69079d10b623986cb0e461c9c416881d0f9e1ee424483c9079e10e41b5842d26b93da63da882d0f9e123a047c0a5004212040478f5b0542028c06580a52862023e0528021090211e40478f5f0542028c06580a5004211e404792fd1ebd023e05280210902294423e846100fa017c1f0808f04fa3da49b092c91eba18dc6208165015e1c8c41687cf087a122a9b0c021090211e47b480a514a2023c13e83e108fa118403e815700be19fc33b860926c218dc98380af02ca31029b0c0a300be3d149ae9360a60f1c9c40e87b90e4620b43e783e100be4db27b4c0a5004211f47b493b7260e3d729dbd3b7014a00842408a51011e18dc62053b7804211f405293b7283e3d729dbc46100fa0294010848114a2023c13e805f02ca02bc393881d0f721c8c41687cf07c24db6365837128653da60528021011e11f406580a31ed24db497e8f5ca6db008424086770cfe18240528a510196028c31b8c3b0be250527b4c0a500421204528808f04fa11f423080cb00fa028c02f8165015e1c9c40e87b90ebe50a40dc85f1254207f49db8f5c811f008424080a5011e3da498792c91e413da6010848108f2023c1f080a514a211f423080cb017e055c33f86770c121f4411f8245082a0594a168c3c882b2fe403e805f082a4d247a24bf984ee0a0477c47d180be01b478f8ef50be24db2047c0a5011e4c3c9838f20811f0294010848114a211f423c867f0cee1824047871b0fa22fe412c8f691e412fe60528e0f25d237fa3e8c6cf011610fc22d815e8e374d7461e415f97f630043248bf8811f02940108461019601f4051816502c21c6c0af808f04b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f441898efd26ee48dc03985e505c6001c33083c9018613a409981451cd1004603e805f01224f140578727103a1ee4392882f0e8208bc01080a30d964c74461816d01e6004407c83c90e3e399a0b3c09102ce0c449af82731df90c460b183e100fa017c05781a525960a449f98f68834b01f477a831126ed059e0488f391e3e4b2c0d24163812200843658163261e059c964871b030a3e145288f2108fa2fe67ae86371b011c6e010809102c64c3c0b392c927fe0f8403e805f0d9602bc39187250e4e20b4417881d0e1e1d043dc871b0fa20c4c528862f1b011f46010807d00be3e8a38dc6cb1e423cdc6c38d810dc2192479792a108fa3c9a0b3c1630196028c24081671f0a2714994416782c6032c05192d308fe032c048807d00be4fc423f8163261e032c048807d00be3c8478f82751ed9058e010867f0cee058c3048167082b061452881a38d96361c6c086491af9059e0488163054202440b181a302ce08bc03e805f015e19dc33f860907c21f4420a8f151dfa3c7423e8313260e1c6a3e8c22f0122068c01084151dfa4ecc78e441580fa017c0578725105e1d04391882d0e1e00840ab937700e617c40018a51279205b212ecf3927663d5a0d1c33f17f20ac20b3c091019602fc0ab848507c2058c0b3823f04860914019807d00be02bc3918727105a207438787cf0f72068c241841504ba3e7a0d1c3e10d96508a0b3c6770cfe18243e88f3682c7032c1f080910146017c24081630152061c7c28f151e9e0d2c1a7835105c6059c9f08f2e82cf032c05f8243047e06cc122930482c71204065809100fa028c02f81a3069e0b8c0b18f151e9e09cc0578e5f26a9058e0488ec7045e058c9c882791df1058e76380a30196068c1a782e308fe01f402f80af0e4e20743af816702c63c220b3c07d00be02bc393881d0f72059a763c0cb034611fc05f83e1012201f402f93bf048607049aa92f904e63c24763803d00e61c3c41687b502cd4be6065809100be3d1497c8371007a01cc387882d0f6a4d4c1e45355819602fc1f080a306960d449df823f048a017c0578727103a1d7c96a80a301960d3c17180bf26aa3be29dfcf1f1dea09cc9df41a388fe032c05f83e1012201f402f93f527d2090c0e081a51dfa3ce47698273034506962428091004201f402f935f034a02bc1b88725105e1f14212863d083d4fd623f80cb012201f402f93f1a78a3db67b680aea7d3032c048807d1e3e3c8477a8275277f4d049bb53b7a85e3e22984c6cb1f4a3e4c984858692871b2c79b8f211e521b84077894301992f9e5f38f2526fe3d6c7c493b38d960c4c3708c2aa6ff3e449b6c47b1f014d6e240847b1f493dd6010807d1f7e3cbc7ba8f99265f0dc49d94c118d9630ac60f856118214c660c28f5aa61b00843658f2525ff0c4c6134fa382da000c039443b9eb63c9421d8f7c9f0b06140c38f629edb4d047b44091842202427b4c727103a1ee4392882f0e824a849e1808f1eb9024673d809084c34cbc057409f84f248da048c09f004202449c68f5b14a23bf4365867f0cee0982048c091013e3d7c77e80210d9619fc33b847b1eb618247888a50813f0244010809f08c23da49c6942f0d96118405185870042055c23993271f5602242198a950b0a125c1428f7327922f8a7b4cf6927c63efc23992fe9ed311849c6409f813e02447b4818500fa017c9c6833f015e1c9c40e87b9014a2ad4a1740a58d96028c2c584e900be3e44a1c80a49ed30084365867f0cee11e42408f7b17ce3c34130c6091e21027e048802101461b2c04f938d04c23c547868f1d0dc203bc61589411286033418993be84c3061403e805f013e4e3419f80af067e0084365867f0cee182497f82611e2317c46be42618e4a20bc3b4802100fa1b2c9f88313037250fc612409f8122098419f930d030a01f402f80af0e5220443f880210cfe19dc304809f1e2a3c74780cf110ae5027e0c2807d00be02bc393881d0ebe032c05f80210d96027c2f88c231afe0c4c19b86e11e5e4d6c0fe409f830a01f402f80af00421b2c7df8fab27e211dc04f843b862618cc612426181960614048807d00be11fc23d8f931e1a3e041b8827f015e1c9c40e87b926820f2c1f28fa2812310ec1308efd0122028c3658f010b16161c9c684e90b1a3d6c1f08f6908453c06010807d090211f47ad8a511eba17c41b892a126da1ede3db882f0f890986130843b88c21194234938d1f2109860488261271a0cfc36580a30b1613a49c6807d030a017c0578727103a1ee42118725105e1f14391882d0f9e1c3c2c3858d1f223e141fb8489087210ec7be8721811210ca21dc02100fa4dfc21f93b31c2a0964792442380be0f840524261830a0244010807d00be120423e833f015e1c8c3928727105a20bc40e87cf0f8a1ee41308f051e123c741b893191e01098603e818500be02bc392882f0f8a1da4391882d0e3211f406580bf00423db41f082611efa10ec211841f0c6e001c3904f6d80fa061402f80af0e4a20bc3e287690e4620b43878677090219fc304847d018a00847b68f7d08764dfc20f4f6d80fa061402f80af0e4e20743dc8725105e1d0401080a30d963db4189816d184603cc00880f90be20f2438f8e7c9edb01f40c2805f015e50949f8409181223d6c7b6809100424e3497f537780be02bc391882d0e1e) (ReplayFast.packedGroup 6 0x8412082b1048202940b181a500fa017c0088091011e4c3c9d280af0e4a20bc3e28723105a1c6401086cb04c23d7c528932f1eba022497684771546383a130c24100420c4c3658c268483023c9878f250482023c98781631e523c840528f37034a01f402f801101224e94057872910221fc4392882f0f8a1d04035802102ae028c36886cb0d9a09849fd8b6506d249144b58f75194a15ca130d30f00fa1b2c17182f72836398c2c580f928750906047930f02c63ca479080a51e6e069403e805f002202449d280af0e4a20bc3e280210d9611e423b8f751e4e1b841b8841f0c7a360a052c163034a01f402f80110122023c98793a5015e1c9441787690e820a5405282411ebe11ec33085e50bf23d6c71c8f6684830a540b1802100fa1b2c18988c502da003c07b8235048a092412393ab1c9a386c771943700ae02e404c40a5852a4c3c794847b0cc217942fc8f251c723cca047c163034a004403e805f011e0cfc05787230e4a1c9c416882f103a1dcc3a087690ebe02941208f5b0042058c1178be7067e069403e86cb062630940b6800f046a09249d882610b6a3c72130c163034a01f4010831302da03cc36588c31856028c02f923726b20b8c130813f282109060528f5b014a3c140528163034a01f402f808f067e02bc391882d0ee6004401086cb0482059c7c88d8704c31b2c3248423184909060528f2482cf021c0578723105a1dcc13088ef05c606cc9fd8241048a0a7a052c163034a01f402f808f067e02bc393881d0ebe1c9441787690e821c8c416870f002200840b380a50e3e0c4c77e8e6b14a11c7e33b867f0c12008403e86cb184a30ac462816d1846003c07b8649046a39649728245049201649c18e26814b023c19f8163034a004403e805f014a3bf47908a51010e17c43e840a58042058c04781a500fa017c19f80af0e5220443f88727103a1ee40528f1d1dea1c7c55a8f011e291c7e0658eda814b00840488163011e059c33b867f0c12069403e805f067e02bc393881d0ebe028c38f87af049602dc33b867f0c1200840d1802102c6059c03e805f015e1c9c40e87b90e4a20bc3e28723105a1c3c00886cb014a4b947df858525e23e7c7e1837107fe36023d7c6cb1e6e3e342f88c23066e35fa38fc02102c6023c0b386770cfe18240d2807d00be0cfc0578725105e1f1400880bf019611e423b871f048624ec11f471f9e6e3dd42f88eca82cf19dc33f86090d963c347888faa811f058c0d2809100fa023c9b6871f278a35f43d781671df91ebe03e805f015e1c9441787690e82058c9b6801100421b2c18988c502da003c11a82450492091c60987ae9afb058c0d2807d01221c7c9e2808f26da059c786471f82c60694047936d1aa63c920d2c1850e5a3e12047c08f034a02449e28011004201f402f86cb015e1c9441787410ed21c7c77e8313118a05b40078235048a092412387afa712381a38fc727103a1d7c23d805f1779069604893c50022058c03e805f1e1a3d7c0dc81850e3e23bc12385ed1dc608847d4408f804201f402f86cb1afa11ec6fd8f971e42061405781a50e4a0f4c1ed882f1e461d043e28585011e19743d780b71b03107c21c84a29afb00440b18f0d1e523d7c13f80870522090c11f8185127706cc122871e8023024400882a10022058c04893af1e91004604880111e811c6e3008d7e8023024479c818500fa017c49d8f57050602bc393881d0f72058c010871b261e004238dcf571e921c6c23c8ab4927702447a080911e7206140b18f491bf6004678f801107ca3d320b1c16308c211942348f9127ba24ea576c31305ca2d4249dc46508d23e44230865d05223c9401082b18d964bfc7ad416381220ac415081628fa34d24477824515d9108e19682a482c7058c2118f5b261e058c98644238562058c01084228e3f01f402f80af0e4e20743af802125aa07d417193fa88771b2c7db44238cfe19dc2098f90882b3edc7a742b182c6028c1588297069e0bcc0488f4127ba028c14b834f05c601f402f84811e0a3e241398187259e02bc72f8f248563058c01086cb05624c3ca1b847f08750ac60b1931902c60ac420a807d08463bf46a9827302ce3c82211c163056209d401086cb25fe058c20a86570bca01f402f80af0e4e20743af92dc882b01f402f80cb09023e147828f5b04fe02bc393881d0ebe4d04782805f26b24b72158c0911e81059e0dc8c1282c70244010867f0cee059c0b192c90562104e30481a282c7059c0b183e10042028c02f86cb082a06147c28a510b16161c0d184e90b1a104a20ac167082a4c3c9ff802102c60f8403e805f0d9602bc3918725105a20bc3e787c508462944790932f1276122c9f58f5c8847059c20a930f27fe01f402f80af0e4a20bc3a08723105a1f3c387802102c60f84051842306261f42211c6cb1e6e361c24786e10b1a161c797441582ce058c010807d00be19fc33b833f0c12108c20a80ae884719dc33f8609067e0f8405186cb0e461c9c416881d0e1e1ee43af842309d2162c0d1941d00d213a4051805f1e3a5074039800503ea0b8c0a2471b8cee19fc30486cb1e723be47ab8f4f06231b842f88d7e82cf058c9ee8163286e028c3658167030a3e142c584e926e5059e0b183e1012201f4051805f02ce4f1405787230e4a1c9c416882f103a1c3c3a087b90ebe)) (q (ReplayFast.packedGroup 6 0x5d407e92d708f60a0c04782608507158c739408f88c200849af80110902024423d82b10196023a0b1c0110902024423d82b108c2032c7438e8f1d223a3413a808e8043004405186cb00423a243ec808502ea03f40a48e408043058c05186cf0d960a0c010930f050e4b4421187bf090a02242198437268a5022010c0210e67028c96887328043058c19f82830022028c02f86cb0042162c27487c5011210dc019803106d64b0474c8e83273a11cc1e887bd0fe61d8c5b6801100be4d6474247c585061b2c05180210b1613a40b1833f0cee1a043e292d70a011f16993801100be3a647418e8f0f7e17c41b8825507a23a043de81b50fe61d8c0fb40218cee058c33f8609067e0a0c00880a300be1b2c0488021011210dc018836b06e64b047458e991d2a4e741ed84730dc20f2c4b187b9103a1c9c05780d105624bb46fe402182c60a0c051802125a219dc33f86090022028c7488e991d063a543df80ef0dc217c4043828512c20332010c1630022024419f80a325a2036499380111d323a0c74785f100411efe00893c0850708441414423802205c40518e911d322a549d3428380220a0c3b380cb017e05c405186cb08464dfc7468175005e090c79286371efa2a547c04767819602fc008817101461b2c23c8f7b08fa3a447c981750c6e00bc1218f28884719dc0b1867f0c120a0c065801101461a042118a951f563a447868fa50be24b5c3708e730a0a13c46b24423802202440b1833f01464b4423080cb017e00440b88e991d063a3c9d3808104b2090c6fe81b301a2380a141c283017e108a209c4131cdd1cce0088e8c8e3f0364230802104c30984738428382c60a0c381c0a325a1193e79b85f11de90a0e00881711d320a0c987862f1d090a0e0088e9905060f8406c846102e21b2c33f86770c123a0c2f8864f274e11f474a84830f7d193e008805f04b24dd46fe448380223a6474185f10cee19fc304828301b21214230805f0122120c74a86e112c602bc3918727105a20743e787b92685058e00880a302c64b4474441638516069415881630cb90ac600880a301b24d1a0b1c0110902024423f8461017e058c13d81a50516028c365842305623a4496b81751ce603f42b1c1491c99108e00880a30d96105674692d702ea39bc07e84138292391a158c01101461b2c0478e8f25ae05d473880fd04c305247244163834a00440518163261e4b44742425d8792092e97a870e834b11ec9c64163a71a09841458011017e11fc240824b02c60694048827f04b9098606880d90ecd097604084610516004402f80af0e4e20743dc808f1d224d6c9a092d7263e39ca0b1c01101461b2c74681631e49092e00880a30d963a0c0b18ef4834b004405186cb1d1e3c9c0b1d35702e902460c4818d1cee4b5c74a408fa682008602f80810e064a82008c01101ae00840478ea705420a5c96c408f9cf6008600880d901ae0084047816301224bbc12e8f4e812308440b180a30042004406b80d101b2023c04886cb034a383c52892ed17f10696365802102c60c4c0478c2b184a19fc33b86091846192478e92f31f21058e010801101ae036404786cb02c64bbc79c84151ead058e05180210022035c06880d9011e024433f86770e663b7c0b1806b261e0a1c7978a9512862f9c10a8f330bfe17a476541638022034404787330042023c33f867708250246365867f0cee3d247af8fab0ece0c4c9d98c2518563e9431b86491f26308c23e93090c11023e00880d901ae033c01080a30d96024423d938d011e4fbc79c80830626230c06682951df2058c5a893d3027e03ec7a6814f1c79058e051809108f64e3400880d7019e3a9c18181a68123004406c80d101ae00847a48f5f0ece0c4c108828b0d9619fc33b93411846089c30240118122058c1508163002211849ee41638022008436581a508464f8c130816306263094615864f0561058e008842327c6058c528824b1ec5108e0088423052a118432e44238f8a3d6c3e2871f0d964f9421186cb0042069418988c30e3e028c78a856316a20b9473b813f01f63ebc0a78e508ac7028c1818ebd01da069a211c0210122058c0088461034a108c38f87c50626158c11786d10d964ec4976824904d2296a2b1c1a5062600843658c2b0022158c60f846d26fa155446180a3270a24ec5a885b505ca0c249ea89bf15ba04fc08880fb1c9124ee05186cf0d9a0c0c3e8c1a70b511f1638f8423034a00440b184710f8a1cb47b147c5802211c423581630122008418987c51ede4e8a3e2c22f0da21b2c7cc92ed04d238843d7c24914b51c7e0d281631ebe3e040088461286e058c23584711f263dbc7d2442380221184a1b80911e7206942118f408b6b4fec5b244238022058c048846b08e23d147b78f4e834b00440b181a527c609842118473276d108e36582b1a87a3efa130c01127c6058c7d58fa5049711cca174241a6a23d5a0d2c011014a3c94238924f1e5d02962308d52811f3d2478f829104950046048808f0542023c14b816301460d3c00880a504e206949d582e300fa3c3417d94371ce64db49ad80f903064f620d2c011014a09c4051808f052e0d3c171816300fa017c91b87630fe61cac057818726b61972052c01102c6023c14b93af01460d3c171834b06a2017c794808714ca4b841218f0d048a06cc1399304811f) (q (ReplayFast.packedGroup 6 0x3c7c7048f2f1e5214cc21f8a73082b087c37d408f804209549af808f08270374031818500fa3a8c18981b904b20d6e392882f0ed208d4188c24526f1096675a8463015e036c753408f8d9a008436786cb08b6023c36882690d963a8c1898ebd0a6626fc5f98a5b011a37fa12ad35f030a01f40088dcd1bca373c6e9806301b6118c18981b9015e1c944178769046a091412482471b72372404180530506037c04c408f890216bc2c340218d0619dc3408021011e3a2474182551d324ff473f85550dc2064417f8e5b1d2613fc17284ed17350956064938c8453073401a41758a664ecc20940a782c21c7a047c08f0cee0084064938d0cfe182434180a71e123e7c9ae817501924e347cf935d0cee19fc30486cb033e3e6437094211afe058451b40a7804203249c686770cfe1824341825505fe029c0ca831104523a841728e5c8453004412c835b1e0a37342f482291e310d6e12c828304523b5a12cc6cb04b10c4633b867f0c1200443658df51e3a39f47c8822905ca3f0c2f6825996ae2e7c0b089ac814f1a0c33b825505fe0084064938d018e02ec1ad81a5015208a4053823e84ab0084064938d033e0c420bac2ff1ce20b945db40a982ea3cba010c021002202a2010c08f00fa061401040a7814e10cc2b140a78cee19fc30486cb014e3c747828f151e3214cc2f48b9e814f1a0433b85050d96029c5cf8b8f1dae50747c840a78a663efc76b8414804300849939363014e021c1428243004a08fc122825904aa10dc381848c8e3f26d44d0832d13451c0e077864f88f2033221bc021062308940d2c6770cfe182400886cb1b9a37d46ee9247062237b2010c01101520044010807d086e06940538087050a08fc122825904aa08bc9b19419091b08942464563855a16d2246c0111bc200446e68de51b9236e413f8043087e0354241d381012510de21b8e890f3a024221bc79d1f0910ce299940705ca3c52130c6cb0cee1a04130442d93420cbc4db435b86b6097220ac62d17690976341867705fe00443658dcd1b7e375c9238aec814f029c12e93c08827104c7df435b86260d6c31b8c450dc24ee21adc6770cfe18247c88fbf0a6608a41ad425d814e0974112833e847308e47c04413a7663b0a1adc6cb06264ecc6118f1d0bda3f0a19fc0110cfe19dc6e68dd71bc237d418986370c123ba46ee42b18ed200446e68dd703720c4c319823a850700446e2425d802208946e741759e6e19fc33b8f250c12193c76540a9844a3702007c235001e06e40b68f090a663c52053c28b044e028e7168658811f0044010c2251bad0046051802102ea0044149834f05f6023c9748703262d023e0538703004200440518293069e0bec987817526564dac3df4011811e0044053c0210542008414b93de80231c0c0478175014202a401080110146017c7418e87014e021c970828f048609141a5834f03664c2a053c0111d1e05d401080a30f7e3a1414b834f05c6029c3b1865d0cb21fcc23d85e50f7a3a449508e8c82eb028c01092df0e0605d4047802100223a0c7438273067e0a820bac02102ea028c96f417582ea1c0c06b802100222d0473f4175814605d49688021014609bc1a580111d0609cc1ad8e8682eb1c0c0478021064e00447438e8f1d0605d4237842c82eb004474780810042028c02f80af259e1c9c3df8e85103a0a5c3af939f069d023e73d802180224f2c01080110146017c365808f01120974035930f0506104c0ba80a10156024423e858b0b0e505c21982b109d20dac1b9843925ae3a3473f8f730b3a0f2474887b5249a158a0bac6cb01120044051805f0cee1a0420a8f911e823a3479280d725ae05d403f8031086e10d4230847708fa10e40578f811f121414391843b0dc220b46b787cf0aae123220ac0a309064b4420a456387c2122a20ac0110146017c3658e871cb64c8c74c80d708e602bc3918727105a20743e787b9082a505c1b583731d160f6c1e484e909e2162c74a44838022028c02f92d71d0e4c8c74c80d708e602bc3918727105a20743e787b9082a505c018836b06e63a2c1ed8d4c882b004474c84731d0e035c23b847d1d223a545ce843a882711fca1b425d8d96023c00880a300be104c05080ab012211f42c59417056213a41b5837325ae3a2c7468f73007e097403944138d96023c044801101461054010808f0e064d7c19f801100be3a647438e83273a11cc06b93950826505c1b98e8b07b64ddc37f800b03ed104e0088e9908e64e7474186cb0cee19fc304847708fa104c7488483126d0cfe00880a300be11fc965941700620dcc9608e8b1d0e3a347418e85007e0f6c06b80730e1e20b43ad8bbc811f1ccc047833f261e1c0c3df44239e8a3c7c31b8f56867f023c010833f0e0619dc33f8609264e004474c8e8f1d0617c42118c3d067236aa211c5f10102004474380d700be23bc71c81b51d2e08847404413810e004402f80cb048606cc47781f701221bfc1f08766811f023c05192d100223a3c0088d531d0a18cc0b842b18022028c36586770d020244130c5010b15058e9b083c8811f008405186cb017e058c96b817501fa104c01080cb017e1b2c051816302ea00bc121828301fa4b5c0088481012211ec04786590bca17e41304283a78a4e9478f42618e3e3ea47948f931e9201fca01408f817e1b2c051802102c6) (ReplayFast.packedGroup 6 0x4434186771bea3efc29985b524be0bfa0d2c08f002219fc33b81a51bc23c247cf8f990dc208ac11cc6011f3a17ac6d541a58146023c008867f0cee08e40d28dcd1e2a08fe1158601047d069611c867f0cee069411583030c0208fc7dd85eb048349ac61e423f8a66068a11cc6cb1e3a3efc299830317460b9473e8191002237d403386770d02292a114cef101a609440fb40a99eae3d3c29986e10022374c7ab8ef90d9619fc33b822b26961c6a053c021011e028c0538229014608e404780210d9602a419f83130c6e10dc0078c248473008405180a7011e1054054422980221b443658df51e6e4f247df821f0a6609947788175848e296a053c0111ba63be478f8733086d028e75880a30d9a1b4401083690d0619dc0ba819f05fe3a8472e82e5014d07de78e806325a9029e5ad80a70b6907063658bcf17ae14cc31b8fbe81473ac4010808f26be061403e86cb01463a9c0ba81c11d423b0c0fb85870d9a1b3c0088dc5009216bc7618ea10cde19fc33b86091d5e17c4921822b043e176c7568ec11d3a17346ce41f780c6260404380cb08f208fc75a824501b64d220e0d35f030a01f436580a50196162c2748ea11d8626046ff806301a602bc393881d0f724d3c7574175811e1b2c7618ebd0a663eda0b3c06303ed029604386d125f608fa051c6cd0da200841b4808f26be061403e829901460294141806702ce020c06e80cd08c211e49b18ea3062608e437b8725105e1da40ba81b90b563c720bac23b0c6e3b0a0b3cea100424d7c12a40a58042023c751843f09120a0c9af841302ea3c52051d35f08463be478f931d04823d5c4648c4517ae0cbc2d5882f0eba4b0c7a0408f8146023c148934c81471b44010808f010e0a4411f8243038209b411480df004a4d7c0c2807d014a033423d848126c6028c12c822b052200446e6924726424d040b34259802208ac6e942299d6200840478291269a1b440438291047e090c0e0826d0366009414180dd019a11ec9b18ea100fa06149af82590e4e20743af934103ed023ea09802126be061403e80110da2023c6f08f091e4e018c0dc83131d62158c114409d88f60394033809c846b036c23380ae84533c9c7a286d10d9609a470c824901a6296c11a8a610ed220bc39280af0ad23e649228f9308ca3df204ec0790cfe19dc37d408f80421b2c33f8677011e11ec114924501da0d6c3998415013a019c38f400f80921ccc18980ed0d9649149af818500fa1b442998f1500c6003c41787250eba1e6412e80af0562106c14e848d246d106e033831301da2f5c20b8bc9275201e2158c0670d9649149af81850cee1a041a8833b05c6292c219425d8d9649149f6400f80fa1d043b48311001d027607686cb248a00849af807d0022373412e924700c606e4158882f0eba1e6404e939f0b69027603480830626061403e80110cde19fc1a8833b05c604fc017801b01e605b43a288110eda08d41228247013a372422982210612176c0f74415862600849af818500fa1b4436582690eb6105412480d314b621a452e853308363c5405781b90edd1d6e00886cb248e1ebc6dc4733862603b4365924500221b443408dd31e9e019c29988c5043e09947678a5b049a3834024809d259a01e4921878d1c7a3cf47a684cd18090d6e07686cb248a11ec9af8185002219fc33b8dcf1e3e3bd4797806700c611b4299835b0e3f012403c86fb880a1bea1adc6cb248a3cbc076807d1c12034c057872910221fc40d4858d0ade3cb42758f2484533a8436686d100420da4047847b26be01f43658063087e161c2c5825501c63a8c18981b90e3e0a0c1148eb90e660d6c3ad829d046a1dac40e875f03ea1236197848d14c11d6e5eb84171792114c24b8ead178e0f5c757473388d63aba38fc0211d4d0d6e0dc831300c6061403e835a8453012403380830d0619fc33b86810b6a0bfc09d924306fa087c114425580c6061403e86d104d23a8c18981b91d4e09546ff824901a6297411a841b26291c0e39480ae887f008414184891d460c4c21f80490cde1b2c33f9243043e08ac2f08ead1d3a3b042e68c2089131b441348ea306263a9c12a843f8a663af212ac6cb14b609246ff408f80421b4412a808f1dea0c4c244843f0ac71234381443f9df23bd478686d10d9e09a422d8e07087e092452c44899d42023e0108255011e10dc24485630e051bde23186f68e0703949bc46fb8c0a195a2b1c6d1091b087c132448989021b2c2c584e90b0e1634031935f0da21b3c134845b0ac60c4c2448f491c36092452e8a5b082e2962244c063030a01f423184891c1a387c06d80af0e4e20742468e148913118c18980e500c6019c0c2807d01aa10fc0578a590e460924126882d1d9e1f3c026848907a601e22b1c4810d96162c274935f030a01f478f8e091e523cb40698463015e1c9c792881d091b0dc41ee93cc886f018c9af8185086e123418981b90df63e9423185628df71b3c33b86cd0d0214cc27d85a51821158e072807d1e9e036c1adc35b015d1236024808301ca019c9af818500fa1b4478f8f2f1e52036c23680af0e46087c416807904ca1f3c1e9940b013910de36886cf0d9609a422d8437062610542468f491f4a09242998a5a882b1b4413486cb1c1a3884299841514b51236365843f14b22fcc12485331e9d10de36882690d96)))) (q (q (ReplayFast.packedGroup 6 0x10960408424846b1a3411a4733904a1e2a396c8250e711cae418874a8ae320742b84729903a201a393c81d0ead1c9641693d68acb20b42b24723905a203238fc82d0f851c6e3d687aa8e271eb43cb47018f5a1e1237ec7ad0ea11bee3d6873c8df31ff43fd46f78ffa1faa37ac7fd0fb91bc63fe874e8dc3205c40146c9902e1f022d5c8350b5519ae3d088148c3b1e8440445e38f421f522f0c7f31025177e3f987588bbb20443f84569905e15a22edc82f0f6116d641787548b57206433540158e0200522b8c6f9002915a637a80148acb1bc400a409f80c6027a2b1d3bb2601151e355861c847b021c11e42db80ae0b6a2a2c0ed24a510be044842e8a871a3c2ee42e18d260b82218c089086110d60448434841301ac1044243810e090a2a0c68d0d91138634884e08a7f1b2c2a044e78d96150a272c6cb0a89138e365853e827f01a409f414580d205120a3c069028d01e603380788137020c04d4099810602620a1c06902850506034814089bf1a3c2f1448d8d1e177a244c68f0bc110fe34884e688771a4427144378d22137a219c69109c905be042816e82e702140b944238d96151a20ec06b2449106e0088dec882b00446f44413802237821adc0111bb90cfe0088dd2867700446e6433980223722188c0111b7d0ac60088dc0853b00446f84299852e4e5a12ec19104b301a454e425580d2064409f423f8646099211cc3670dbd08d635686c884534ce43b441f781a6018c0da825124de07d20e0c1c1068604dc2b4873702c60d020e0c5670aca4f6c1a041a58b0e162425e854483472b0c3a2417181da128a0b1c7f30f3d02a613f8063030a0cec91b875f103a1e6a051c7a10f99027600792e905050086416873e801f003c9e3800f013a3ac40548217043e4f1c75486cd0da20da496b80210d0619dc17f808102ae05c49af85b5083a058c9688ea11d3a0b943c793e70ec61fcc37e8e3101ea028a0bac01512da1d8a0b1d2d71cb902a69e38282814f00c41db40a3808a005204ec00f278e0894141402180c2018c730400f8022003c01082171b81008600780110042003c10b80a306260274007930f014e02a410680111ba61b443658dc904ca05d2054c01126d6491a053c0111bc2029c6fa40a3801e4c3c00882171b9d0276108800e81230644066408f80660eda010c2171bad003e3658021001e3a247478e8726be02040478091248a3a4423180db013a3a6474180630022370433f8677043e08ac74086011d2e06d42f58dab11de0ce461e409d9d063a249af86cb032a1204749858b09d24914748846300223704031821f1d0206d40b18e8c8123023c0078e8300c63a3c04080211d124d7c0488e95013a3a6437080a300223704337867f043e02a40578e811d2e177474585cd1b49028e74c8e8f01023a1c0b88e910876036c11a84170e4620b43e792590b1e3a4a04ece8901463a0c743847b1d2a38ac04880111b824d7c10f8e810346034c6fe80490139068e0da806311de4d242f2824703461982051ce951c563a240488e8300c64d7c74380111b823a4406d80a3043e3a040da88ef26361794063865883470a4474240a9802208ac6e040a39d12024474380631d2a08d4391882d0ee6036c989408f9cfe003e010807d001e3d7477e8f39014602a45288acf011e1cb406d81a514a23bf433f86770c123d6c0d185f102ca30f20d2c0111bae087c76981b504e6018c47785eb10e9023e04780a99dfa3ce40088dd7015206543968f61034a087c76941a58d9612042c584e908c609cc03181b51eb6058e1b883dd02c502a677e807d1f0a3d8c23685330022375c337867f043e02a40578f590bc237ec7698f390022375c36886cb1e4209941238a9f0b9a21d2057c04f248502a679c80111bae087c76981b504e6018c7af80db11de179405482910cb102a679c80db1da63c84052c2472691028e0078ea8811f00446eb8f630a6608ac528867f0cee18040d1400f80fa008400886cb030a4d7c04780a3001e065492280a51bc23c247a28f9f1f26018c23480db015e1c8c416877326364c4c7a240a58042023c051800f032a029400880a926363732054c07d030a00849af808f0146003c0528195034a02a498d806308de1b2c9229321015e1c9c40e87b900221b2c9228de500c611bc6ee83710be20f2c1ee8de8834b004498d8df4814b1b2c922935f030a01f433f867706a2029423780a9034a08ac30081c127363c3415287790fe61cac9b186f6838308ac18181c11dae36aa0e0c1c1066e50ac61e41c1976e19245dd41a580223734990806312b502a6008866f0cfe19dc6e98ef9043e08ac76786010bba3d4c2f585cb1b39029e00893d11b9d02961a886cb248a00446fa8f571f56039410f846301b608a40fb83111c4d003e0478011001e37847cf8f990dc208ac7cf8f090cfe19dc11c400f834a028c047802100220954054800f014a37b41158f150cfe19dc3008fbb0bd64ccc61e832d1b550296237935f030a1a0c33f86770a661b842da82ff032208fc03e896f0d9624fc0528713016e02bc0d787290b1a20443f88570801f008404780a30152069412a86cb0d0619dc12c80a71e2a3cbc21b83130c6e10540e08c25115e097400740a7811e028c0d282550d0619dc29993b30b6a3bd4053825d83220bfa12cc0111b9e491c9d98dec84ab) (q (ReplayFast.packedGroup 6 0x47c0418087010a37c40b08177111a41541288852911b211c44481111119214e42990c3216e0b9410690ba9be341b48729133226a0b94128912f041a44aa42cc3091bca37c4701823310b1380e0148019023e021c858808721d2052c8a94df180520064184811f010602147018df11c1a41aa6f8c3090052006408f8e03017a02ec0418313069e37c2706c249049a449410e91209c13020c042904d04920934855821d214d0d2619b834882ef020c043907f02ee4302703c82125561bca701c0871c06381c0bb90b09c0f020c04390709bbb02f405d8089069e003a4bfc60b0a85252628f8933895e1342444c089010a152c70448539266425c1ae909c908f211c08981111111211e423811710a524ce84d83132129248e354928e917312b428684d084d3237c45c826910c6058449e8ddd0a92152c4a489231c1a0afc044808502320b4c3be878324621bd45ce8933097a25fc21183371c0d377646f826910c6058449e88b9011202146ee84e709ca24cc2aa84ab096e248c35481330a1a044c27a928709a1386e257851f022e38662688e1585a6383e38087de84d309a44314e09896e139244cc083010e09aa134c2691c12020c0148019010e0214184811f1132044482690a7049a42a2704c083005200640438085043a0c2408f8899022241348558249215109a643e8083010e382443e83210106021c1344e0d86122262704c2ad04cd37ee1918dfa9c0f155494d4dfd8642020c0438dfc9c07021c042912284d30874134482d88d620b26ffc63f10b121e64b3863f10f137f6156826892a3254431d89669bf7077c1354df5a19605dc8444df1a16605dc8394deda51220e2385c2eb0e1620aa18fc693063d37a6253845a9bcb00a405d813e9bc3156c29b4ddd811202146ebc4bd09c9374e34e82bf06524a5a6e7c17720ed072e25a8500839307240e5868a9b9b162405a84a48f6f11ac1b883d10f6e10922b2c063036a15926e4c46f06e217c41e84dc58be20f3a6e0c27f031a4dc26dfc0d31f8d07560da81d49b731a7c3724d83832603326c0c0eb1aff06540664315862a206a026c04d00f135f63098ce49a9b190c6d24ca58c2218346704c459b46190c55f48339066207a612d221235217c49034c2380d2140a610c8ef2459304e831814d209522c64588536802b028c00a477181da037c83042efa222444c2f590f685cf0b9c33282ee8cd719ac3b84c1180ae04920b4c18301f205a25fcc087051e03325f9c5690e212f9e02d803497af16fc14fc6b30d1508a6138829f04522efa5dec271036e091c11b4bb588e617a41e54b9fa5061e9a5cec4ad0a0e13425c7c54f086d2db625e853e825303f40b741238252006c0914b65886e2d06342927a95db12dc3c64acf896e10da561c0e309490ee63128540875f0ebc00f83b8956b0154227837307612a8e2a086790a852a7e2ad8592953b152c25b84e0952b12dc219431b865a0c6a539c1eb05c129961d3843294bb0a543304a5b8742296625a843a94a31584288859294970e8421f49ad856e0cbc1754981896a138218fc31f0dbd25b61d384888f271e4c4b5d2830405258e1d0927a92c34a7c3f4495b851e0d2a4a1c7f70ff208c441184d10cc61afa49dc93b05a524fe2de85bb006924ee33286be926f1a3c36f48ef957a0d52464ceed0e91230e15c831c915f01f403d817c90eb12bc29d400b80c61ef49b492e726e2002c0b348698106037c06644598dba116241ac54d09c920c602a809a8e431c84a0a837324a920be0768784905b0dc41f388258796207612580728c9f0654076864e8e8b0184278874524c604da397c72f0e31206601f80d707e601ca40bc0490135205608182549027065c081816e902317a432845ad8b5a1b542d3480d897a15242ba84e2901303f40c7816e821305bc963810909c51da61238768900f1c3c0394803a49606aa3fec07d00c609fc0c292e28ff706441b081ae8fe700f403947f18b861a2a3f5c0c7034d1f769c783c88fb312d421b47cf83221f3a3eac19f027d1f3e1b281a6812301a404847cd819612823e2c5530dbd1ec60d087b08eb706dc11b875b03ad1f0e25a878c8f830db41e447bf81f6051a14cc19d00d20a623dcc76307691ed6240878a83f70b8c0fd47b1852e49723d7c2b9062d1eb62a984e08f5702dc05a834a86bf0d7c36f47a180660eca3cfc4f1026d1e76392936e8f3700bc0f7479985c60d0a1a2c1b9260607d417183448f2f070c0f7478f8d261a34187478b852e197a3c2c59d03591de6080878c80a7014c06f826301311dbe23884eb07911db6a0280728ed309c40db9393046d1d9e38d83548ec70ddc1ba868a8ebf064c0d3475b8e4e1daa2c8c6f90b211d46069804304a21d423acc0d304e606d412881f526061dcc14f835124bd1d5e0fd8755a6ce0f2a0e0c18d03811d4603d933c890701ec241474f80c623ba3a5c08128051bfe03286fe8ae711d42b9465384fe194a3a2c46d263d1d0630592708e7f11949e1473d80f6509a39cc011248d1cde1fb926680e7017c039416980fa05a20fac06303e9024e03d8092846f01fc11b416b80fa05aa0b6c07d02d90f3603283cc879701941e54421810210821e4c06507910f4603283d0879f01941e741f980c607e20fec06303f907ee03181fa826f018409b441f8102107a11dc07f0475) (ReplayFast.packedGroup 6 0xb74130859a85bb019c3a0904284c30f841f39218837b0f4c0de8e8b04c2167c1f083db07ca0b7477891f10b3247b275ec1b90e9d0b760de8e8b04c2167c76983d307b60f9477a82dd1d793bd67618f709d7b004436f459f837a3a2c13082dd00220f4c2cf8ef507e20fdc8f28f7f1d793bd600883d323fe3e0c1f691e71d7b3bc477a459f837a3a2c130859f0b3a3af48b64ec184f24e1a75ec26107e23a2c0de859f0b3a458c1e98e8b037a09842cf859905ba004476186df1da606f22cfc2dd00220f4c9028f8707e20fdc8f492011d7a3bd22cdceaf044e46fc1fb91c085bb0b741f083e50b36485c2d1917a8b37167c2cd917685bb0b74034910d221e0fdc2cd910a85bb0534902859f22d9098674581bd07a6019c760826105ba3be4819903107d240a477e859f1fed3bf60338ef11bb63bd277cc0671d8209841e98ef91bce40f41ea902d1de23bd4033859f1ff93be60338ec104c20f4c1ee83d720563be42cf8ffa9df33bc40338de31deb3b4c36f4ef1804e005c26e8ee98aa20ec23bac5b50ee93b8e12893489dbf019c76bd03707ae40ba16ece8b037a3b041308023002e3b5c76f924905ba047a76fc0671bce3b6e6ed83d71bb13b5e0de8e8b1d820f4c761826124923b4e16e8ece84c30314060806904c13b3e0118017023d3b2e033809d067d3b1e34e93ad2521049e0118017024d3b0e01380170d221a3c1da4ec1984639bc4974ebd804e005c22884dd07613ae601180170d261a44092409d818a019c0139417013921fe43f82029d173a2c4a24eb590423ac695592909d5f3abc1fb83f9240d3abe8ff83fb24053ab686983f721a9251e11884d6837b019c0de8fd300d2427c0a690d4837b06f41e989471c923a9e1f283e121b9251e0de83e507c2437c86e859d216906f60338fd9128e06f473049479d16019c7ec8ea7037a14b44a34ea780ce3f5a0dec0671d4e3f320ddc1bd037616aa754c5ab103d3a9e2ce8ea39fae0f747ea4e8b8b1a14a47454ea187b240aa74ec5b90a853a6634286790a0104b6139805d0fc64b9c09681f49d173a2c1e980c50166129c06080b3035245da303d2ab05ad180e30386790c053a562a989809d270f4c7244e918cd219942794e8b9d160fdc7318e7a9d1f05248864a65896a154c5324e8d8d2e1b8a745c5291d16019c8194e8b9cc20f741ef897309521b02744c6f90b253a1e1ae81ae9d0b0cb49584e8386e2107a740c87b112e07444a9423984721b02412c629120504c60098005104904b6098812d25d539fe09991189cfb045c26b4e7b87c245b247fc8ff0a0e146c47e48ff91fe14244944e6ba7ee0a8a730ce6b1cc139a606280c100d2162473485869cef0c9c17f4e739ce624a429488fc9ce7144c28b88fe9ce301a40e54e61861a398406080b3035e45ea730ce61061a39ca730ce61029a39be034806720823fb427790349cc301a42818e6f1ce2398406080b300ce06bc7ff4e6180ce0c144538e6106ba3ffa738c30d1ce239ce06080b300d206bc8784e71818202cc0d7814d22f539be034806b00ce469c809814d21f539ae06280c100d216242c386ad1cd312f42804e678046005c0904e63818202cc0d44e6180d2019c7f682e52049397e72f91ad234217a48d74e5f9cbe482c2f5920c9cbf17b42f892229cbb197430345918dce164441d4e5b8e3620f272cd2ab05a539462f690ec9c9b01ac2dc86049c93031405984a69c8f045c5ce4e4184e61d3a37fc6ff02cd38f60c18185252d38e61b683d7079138de0da8e318502059a716c3cb015a059a024c04901ba01e23e3c01f004e00b4019922b08751ece3d987c6938b0a4c4e247cb86e610ba2f0c4210ca217843e54e2b8a6605b2713c18301f204da710c06103161f8a70fc0b301620dcc02c80349c33016420783b29c1b23bc3604e098c7a2e12701cd150c8a2ae2688c63d1a2137fe07685a89bfb18f46784de58c7a27d2589cde50f2927fe5898111022e27fa589c99702262c4a6f8cdf1108a045c4284df1822604444434de980d2050401480cc9bcb1bdc29b4ddd896a235e35a868a918f1bb493448c58cc6199470c48c1896e167429f8809153922fe0c98bf891531a5c35d486d8b7221b2450c6b509f50e96163811b05c10e4e1c983a50069029e00d80a6911b0cbc1aa48738106021c0f5826a90e3044c45c486d8c3249ea433c2790e49219605f80b10112020c6f442698c42103211cc8212556080a0bbcde5061a09a40bb88d71bfa219c1848865057e1a7411c886d10df1494421c117110108e644488710612219415f8085108608e4088816105a642543808133105621bc91f884710e52206169887f8e0220ac35f485983c6099a429c2b702220b4a11cc02900320c2408f4177861a09a46f2817704722282424c6b10a0108e634e808900520064043830911020adc08f884902220b4c3be87830e021f8437a882b247e231c11c88bf1112231442388c10a3204cc25984f5213642842998e08908f153c4c042398112149426888b9095e230440688c482ef0c246ee8de5017602c40148019023e21641b2835d06c606a46ff817710a6382442386910a9e08e2429c0290032047c04181610626223482c8249218905de05d80b103520d8c1ae83650052006408f8087010a05dc43f81111c6e42a40b088a90a9208e20bbc0290032))) (q (ReplayFast.packedGroup 6 0x178623785e09b83018c6e04dcd88f237323a2c18b0e892046239881089ef1a6c27b4cdd890a33723fdc0eb0ff50ef602183bc8b370f9c2cd4ddd9de23ae26e2c1871c5523062a788c09b7f1a446ee41d5807a07526bec4731b8927163068d7c8ae706342b9482f908e3a9a3e7c19102811e660ce89c48e7b035c6df4505865e4a6a20dc0e30135104e0ca882e86b703ac3e7431181a21cf20ccc6cb02e600c496380c9282a066400740f9804a030c121802301824b04991806900ce0c4415880f906b6009c36580c5282a104c2358ecb00d60cec13985050836162c2748183001e4b643828799069d21ce19188729e3b17c437f4f1980fa01fc4614f1589020a4406647098e1248ba788c11711713c36450825c9e0b04c40fc4f018d0e1812757c36d079937d623f82910cb51bfe09886fe9a17342c6cf86411a29342e31e863b1a1513de28584ad09ed373e6fa91389b5b373c8944ce38a9e1382352c6a50d361a846d64cdd87c23a2a3a0c2610e811cde130903f0e6e410a4f4cafb196e04644f4426184c23aba652cce3194a337277ec1b504fe07d240bc0dd102d3be602580fb02413aa625b853e9d47066c0944e938d161d8c743c5c10069399e34b92c50dc5398e074840500f108f60e3823c8cb306fc10446578cae032c32c4e4984ea036c99f4e318b6a1d72710c50d0a26146469a49298352231c0d3491992522464288891692531474285892891ff129420445a39d521af21d8c5f11c61004603483d30022388473183b107ca0f8488b8e4900d2398c710801107620f941f091170b4644642ce90ee8b4701a41d883e521de0f4c1d883e500d20f6c88488ff1cea019c18885550b463a1a1d8c06900ce0c4408583d3018202cc6de8feb07ba0f5c7f48fe307623f9c74988ff1df2308c7518fed09d6399c49886eb0fa1399e03480671fd6030401185211cce249c29992bf1fb93be603480670b3a3f7a77ac71d0e4e075a774c5530865133e25784ce9da73b4c41447e58fca1b8a76fc68f118d398e00881491cc53a9e0348503018a03047534ed38df2165a753ca9d0b0d398e008814b00ce388400880c101663ff4769902d07aa40f40d3810b1cc6168421f8ea69da7019c7fe80c1016606a41e980671ffa379c20a88ff1da60d9c1b186de9da7019c7438ffc9d870b944534ea184a6075a1d8c027002e11242c28a9d076138867108ea100213a9e1848df09d4301a40a78e8e9d173a2c1f683f324053a2e8f283f923d53a1e06080b3034d39ce1f98f6a9cdb308c4984e6780d22a7448b85030aaa15d473089190a4e2482710c01100ce01a47f2814b206523fe01380170a9e3ba2420d27b0b4f1a14219459f8aa612d4219459b87be3a82282c555018a03040348067004e008c34086770d960c44a0b92c10a0a13c439c8926877b094404942dd8462134a096c1b503e9027642384a6802300441e980270046005c04e85510a9e0ec4096812105b906f634d86be825b008c00b812100ce04b47e983f1219d04b61f283d71fa1027604e8011037a155461183d3018a02cc2508451025a39cc16ec0671fae43541ed90d0825b00441e9809d018a02cc25085531ccd027600881bd0aaa308c2cd809d1cc604b42cf82dd1cf647fa16ec3d300d223fc1f883f723ca442c26e84ed122d04b62aa809d1cc6308c1e98067025a23fc1f283dd09d60f5c48b84dd205504b674583e122ed027601180170a9e0482008c1bd0aaa308c035806900ce0274008812d0b4e11c416e83bd203640f47f5901101b609cc27888410442388480392e7036a07d417182e5204639b476f85a49cdb03040598e871d150ef62d382dd0aaa308c1e984eb1ce6308c1de45a780ce1d042aa8c2300d240c48198fe5206e163c2768929077b3c142d2412d80d204b41de83f7029a442a1dec555077a398c8b643bd818202cc2d285a70dda069a096c555184601ac034847104c20f941f091a5222e4714110818b09e2035c8c6884100de06d472083bd025900461e980691d4e00447498e6d07b60f9477a8ec321463b4c92590ee9d8706f473684f10aaa3b0a736cea71d2600440348ef91cda427c769924b21d93be67538e930022053486a8f8322da3b4c9254edf81860304376834c9d4f3a4c0de855500d2019c75390331fd613c4761cc23125d3a9e0de85551d4e3b4c61183d300ce3be476f8ec31dfa0f8c14e924b1e013bf603480671df93b7e0338edf1e130f8c1f790289df315547698c2300d2019c77c835b1bb63f9427686df1e0b1b1c29689309df3155461184eb125d3ab634284889d4f06f42aa8c2300d2019c7e98f051f953a8e06280b3094e168e37686df06c616a204ec067013a168c7e98fd707c6089c7ed45a3813a168c1f383e5044e43822d1d0d507f6089c86c459b8b363a9c756459b80ce3a8c7e9409d9da602742cd42dd80ce09843a082dd07ba40fa04ec1bd013a0f4c06280b3044e129c2d18ef91e120f9c1f2917c9e1306f42aa8c2300d2019c7808feb1e0b13c44974f0180ce0f8c8004ef98aaa308c03480671df240cc77ecfe509da24ba77cd17107f645b275cceb923ce0fec8f54eb987e20fcc903409d9d720272778c3db07ce0f948f9409d813a1b7a130c3e504c13a2e0338ffc8b3f019c7fb459b8536019c113859f0e6e3a2c2cd90309d170f8c1f2903e8b3f) (q (ReplayFast.packedGroup 6 0xb1401a4941929625042ab89348a0f2494283893498b71ad426082cb0d152d3e196832f169d315662a8c5b18f6146c64a4c5598e6148428e8c5497c314845f052dfa5be440a970c32d062d4b7e0a49022a5bb0cbc1968b5ca5b3322c2ad8c9481ff03fc080868aa4c30ae415b8b529c0f381c4654d658d323592563cac7066e2b5a41cc8391d1932f665e85230a1a331a390cd450a1a35b2213c45b0e42109c9304a6b8a4a14b45354cb98a4a14b465c52d78a4a14645404c6f989e145463742cf859e135296ac6b10c0132f6692851719792a6e546850d15351f5628087d509f54b4e34b92d18d3635ba967c6970d3a2f0a966c60d16794b2633d8436a58b02dc05a834ca587183c6d444f58d4213d267dc41719f549fe2b384b324fd4b0655f81d116854af672d86e4a55b0cbc954c7671f6d492605c858a8937126c24980cc9d0f1ac434585bf8b7e3a1a73bc5c1249113d63f092310966159c27a86e7025639da953c395086515ae35081330a0a15ac27a4e938d623a4a7b4c6971ed14a7e3598207252f16fc302471f8e3e1c62949c0db04ee4d226cbc63b1b2d22c635084b30ace22c43734ab9856e045c169479b80ae1e6a557cab90c7e18ec5574acb8d421a8c565528f86aa2e7e5cf82d28933124424c52898216135a943c629046949f615b8e1aa4e3045c70a526b8172162291ad2350d7d49a62948cbc8943032425052678c4608d292ec1070285496607681af24a70324252524f8022240a246c1e50919493608b82d6a49711f4218509b8b72426a4a4c1171291492610086049bc314948744a45a4fa1afa520ca4114890a7e34785b9053d2a9e2578de094eb29d4553524783ce137a545cd410c7e2a2a7c0c51f0a46336269bc52b1a6d3c8e12e84fc98e731cc2938c4e8a1314247918f81248d142692592490a11492e68f8d350a2a32d2924c50b0a42330a284ccd90a123562923cd250a1e32f2921c6970d3a1a645dc4b1b8a56146458d523f8a3214b4661515ba2be163c8ad52378d3a1a6c5b14fe79fce1172912c62724f5488e1b984309c0736c431f8ac094f7380c31e863f14f548869538536a42f36bc31f8abea40318fc529461b8d66081c2dc861b0c0147a633d854094eb18fc31e8a74a37f182c5b251af874221b2554c63f155146b635c8a39234343146d74acf8a962b3a89ac37308693e4625a8f909573367c3218ab8a027404c16b5133905648b2553cd030c8a2a9a6a5c55b1a9544be08890aaa2571acc2e0868a87eb0fd41f783e323c944962b38d54a24712a435f512180b20eca889c10b252144462de81db0a851d0635f81cf0e81344e34b86991a25443e358868a970318f45c0510b822e1342884c05b076943ee31d8d0ea1db192434f86e2a1d3045c7d150e58cda19c42ff50d9904204443034e159c2a135a869c5610dc53d9e1e186110a2a1afc41386e10be534e615b86a70b552a262db86491ecd298e31f8a62950b2a1454486431a712a2631f8a85950a18ec54450cf897a2282858c6b3216141ce839922ca143022c0bf4d098fbe1bec0a84b078d324282556c2b705a129e68628d90948318fc31e8a4094ef29dc55686430c8229e2556caad0c8a342253bc63d0c7618fc53b4a45948a191458350c58a3a430e08c8fa2a1830a6c13250bb8a3a3e8a64cc641193142de23b85a4a163081c3024fa3918a3e8a855c32f1f2d340631e863b1a01319631d8c64a1530dec2e150a7a55a1aea4a1c9430b2d428630686bc966b2c1431e8b34a13f4a9c26a509b8d6217fa84ac63b1aa91d9e3b3883ca0ff078c1325073856e4ef2838c553089211dc21b84b9096e5052786cf0d0a0541ae23b84a6a06b080c16982b716a93d861908f60a04b1d0435f5013a55a1b027f6c61315f93fa630989ea9fcf505423b845e99a714ac2968cd29fcb03241a64fe38cc61b9a7eec52b19a9352e2b08d4a9fb703f408f4809901216a27aecf5d1b5d30861948c209fb300444834fd5865e30827e9c979128a15844974fd199da36ac3078da49f9700c400f81249f8718ec6d24499893203327dfc697119912fe25f80349f774af435f48cd822e23327dbc6a3065e1b927d7c6b109f5168e2db86990b451ebe94987ae9eaf080c95688ca90733d5c41c4fab8d0a19e427d4fa9a5224a543724fa5873a21b27d1c6bf1f3f2084753d2ab04623a9a7cec66909a13e6607684a69f2f1c1c9484f938c4a3d1279ec2ad1e793e4635684fa9f1b08941364f898c9233927c3c6491a7d3e163248b3c9f0314442938cb28e83181c41047378e821cda7becb9f06ad3dee31d89d698eb18ec63a47f5a5161fd27bac11311992cb631d8b2c9ee74aa426b4f6f865a1b927b6c8c325261bca7b4c8330d7d3d9e1e185f29ec715842c94f61855a09b27afc61b0a853d7631d8da29d6b3ad49164f5b87563d660f684889eaf208c4654f53947604646a24f4f831e0332733c5ed1ccd3d360f184889e9300444414f4583c6137a7a0c1e30a853cf60f1826c9e73004442648fb802223ea79bc6210c053cce7788a389e5f189c26f4f2d9e42328a794c11921693c9e31d8d5c9e4b02dc05a8243005e05ba791c51b0a3a141c6634f218c76326a78fc2af04d93bc631d8a2e9d7718ec6c64eb79d6e163c75d4ecb8c7634ea75ccb3d0c922d12753d2a709a138ae59b863b167d) (ReplayFast.packedGroup 6 0x8c43448e981b6122a45dc05f27f122ae06d82a30916178c3bd48a588e238e2447c087051a0332445c46b06e20f223cfc18b0f3d221648c87a490af152c75448558406383c5ce485181ae01ca427c5550b2520fe2e4875a8a0f1a846f682c083633b3c06280c10b12251403481b1109e141c41f884f1d9e03140608589111621444838a9d122e249c7d1485180d2019c88c90410292437a427c83f0a56251241fc945036220fc2b08e6112e520fe41f89451d9e24c47308907153a147c48b483f83623b3c06280c10b1201a4033883f111624c47308907153a245c08b90a325e60304059806b035e045c1ae830521963b0c85f483f928a01a4283c5611cde44640a490a483633b3c44d8935128a0304059806900ce144c97981af061a25f40de8821105208c437c8e47124a2a74483859282fb3ac441b4127a50a05ea02ec17d0186030409386af069a1ab4730890700ba25140d88ecf153a141c6f88513114e42ca0bec94500ba14ac0be46e3a52a080a0bec897024e05f402e886103621b8c4988945018a030403488a50b1243c4277916e8dc71ad445b897d2156223c08c89208713396c974405d907e01741c480c509d203042c48e6112fa25140358069240a469c88c88ab0dc520fe093805d02fa0e2473080c50186030403589310d6a1ac445b895f12fa0d3419791d1232a17c432f91e08713049c02e817d128a030c060806b0aaa0e2473686af0d561ab41a68885125a24d419791d1232a1b142f691de871301744a284e9114a049c35789450ac222ec06080b300d206bc09990ee82fb251447a8e610d5a05f202ec12700ba23fc2aa8945184605f6474856111ed017647f805d121a1ad4483405d928223fc4a2805d0a96153434a86bf104208c40be90c5123905f600885550cf201a4428884d109e140c42a927706fe0e24912885680bb23fc34a89450d7e20ac38d835710521be42cb80db00ba0d5413a818d08ce19ec2aa88210e5620fc29f815700221e7442e844702f920fe457883e928323fc44d8555128a01a42b08503111524ae0f985f4921b049c480c6b9061d229e474832f114d1d5623981b50ea923fe4a286952245049e4a281271202250447f890d095224d2486c8ff018a049c060858912822514480890d095312a4917490d80d6469c902890d125a1acc453892b1ed123fe09388ff120124ae0358069234e0b9488c49198f22254a47fc9450a2223fa484c119252123fe00888fd0cf60314059806712321e3448488ff002223f41d0892a92a70ae418c492b8c8224aa493c92710a9253629593269283049c7e949278232042c54e8916921b17c473346e38d2a1b9c37182e50be222dc359895e92170f6c8f74907928a25042b0855b124d24061868127060624c44a285130022241c34a806b12fa229435b86210c06191c37188ab9d1220ea452c97d0ac224c2442c8a70ac222ea093c127110a223e35680c501823f643e18c231226161c56783a10c82254a442c1270d6203140608011110a24043e18c23121a161c56783a10c822532443c553086d221609388850022240c35a80c501821f0c611882f0b0e042c56783a1110e0adc447890b255e2c1a447c641129d221e45286411155221606280c11846161c5678f490f860e844428641111d049e3568695128a308c2aa8127112e221c46dc51d2245049e4a281271846155434a852b2245049e3568921024e1ab435a86b112be218408c88b712fa030c060806b11b60d3c10183370efa42f486492310be236e29a9c0690a0116ae15c85aa900f00f42b28806a6a3152c36f4bf397e601ca9a7c2bf06520ba29a6c2911dfb07241214175836a05d477e4f3d86423cf294fc621253d0ef606983bca613152498447cf81f61f3a0e0c06103810d1613c83448eab17c43aa83b09efb3df4101534b8a9e16ba9a3c1e31d394d160888202a687012c03c53418c3e150299fd27b22220e4a99ec11904054ce619186dea66703b49cb532fa56a4cae942820291df23bc35e532985724c9e0888880a64712bc08984d1251b4a3495a5321851636025cfcb9f25d122a66d7863d1a3120ce41988a8855709b413582ab04854c7e2ad929aa63b020c044845ca637021404484e4a5cb377481692e520854c6609d8e98a62f04ec280531588da14cc7415313874e49ea986c5b9216107fe2dd839924f507362de81db03fe07322fec5fd0d154c2e25b84bb257d35962de81dd0a8533be02c81248d4b1a946b24427884e1692637c52b19dd3146637850b0a423142984c57516d93a4e25a8e92a60f199437352f981124be2980c6cb26012936197832d14994c161968318a60348d446b52ff88f2162297dc32915a935a633d860491af12f446b41a5834a139a250c0b50941065e0cb81409aa3065c081813e99f7354467d8d68a5f30dcc01a4435886a16ec1b98488a5e742d4978d0ef25df05247fe52ed851e090a975d417001d0b4638382d0a49302d492445318f22206c2988318935b1a8c4d652e9865a0d52972c3d920651c2e34b870b25494b7e96f90caa5bb1acc91a868a96e34b745b84b4b865a2d2a91fc52b247d4b8e083868aa4d30b141638034a46b0b241658034996b14942958cb4a3771a5c91a4f81a376477c18991408fcb1a5c3f24b7197b60cdc5b84c95890e165a639cf8124d234d24a5c3a505c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf3c27484ef09d6412c8328191032e37a499087b1209a0a5482b9059030a414c06d8e409c7338e475ed06906d623a271cc0e50ef6119440783cb079217b427484ef09d6414c8259065052a06442408de8901f0acc072877b00ce11943de936925ce1f4c71c822520ae203c2474e39a6d21f4c3bd8465090241942c7848f11d3089482b448f81b6123a407c58f20ca0654066826f05220a5482a905303721ede2f681668ef70f7483142a3848e0a8a335c5e90c6e1edc328c4eb20c509f613e82370cd619421bcc47d06f11dce03f8ebc8cab1954394c0db05020f8478e472388923b0a32ac21f1f890dae13b80db06d60a8c2f484650caa203c71c465584ee036c1b582a30bd20f7c39486430c290dae2f483df04ee036c23287770ee61dec9b487230bc62ed41e7865511d2123c1b583710ac210e482f924b20c9204682b827701b60f8478e9053041a415c96d906707c209dc23280db20a200f4039870f0e2e1c8c2f188110c7a23a296dc27701b60f8478e821920a540b67e28d3187ca418a65ad04f04aa040c826818525b6416264ec3b120b91e4e3c9895282d3389c9e7816898e731cc81683e123d931ce1ea83db207930fe639852d19692ee65198d3d18724c8c6bd4b6b8a4a14ac6984b6996d630fc1948bb896af2ecc64e8329187129865308b69066e2f4a530c32f065a2d5252bcb6b065e0cb45ab4a4d949a295c1948a6097a348b45d94b6796ce0cdc5e85097829a053c84b4a7d98f6277c08c8af0924b190453e4921924224929c6cfc11f1617c478b538980b60eda9aec0550d1e1a441b9935c811f1a3c348801d011d4e1e9c385eb0bda3e3a9c3cf1b0bd23c0a9a3d36d1b754bc613d879c9333280408b8998a103045c089899e92c312bc4b0853496a70cb41978b52834b161c0d280cca0db03a49a14b4b865e2d2a642cb8d181e0ca463e4c1d983a2e6c1948c84a05f0f841ea902e92bb0fac8ff42b392a221e430582b303c6137c1ce891085672414159860b0c224d1c4ae496783ca37b2488c9110c7a259a467c4ad0a161342119c233119d37ee04180871bf5233e0448083010e0214046908120da105c0b088ce9b5b36b485a503987422d045c750098aa60e9c98e4ea987421f62745c54f1495396e72d850488b70224041845a834b1b2c05f80bb011202140d243058106021c36b826a85670acc185897685670acc1828976973f0ae45cf49578c160f9c7454305860a02ec05881a712ad0c16182817692af00a405d8ea912ae01b40a792f09d530064014811f017600a485a814d212e255e183813e90b317b481c42b3a0122544305885912ae05dc2dc8f41017a02c4159495790b208944ab895c90b3254442c887892af02f405f86610056082475485ed12ad2166041808710b13c0633e8f00a13304cc84c53858c3a1d92806d0510b9a416a804c30712ed255e05e80bf0cbe02f40158209011240340439009202e17a44ab5009a01218dc80b53838daa08d2754d0390bd6402a2d3c553074e169c4b648358062130c41a8ea909c53d661d68f5881c309ac070809aa70316f40ee896ca6ff0c8c0ef8264a57b0cb495e92e8821b0af408682d2910b0cb444292e8a6ef37bc9bb8fa6a6fb1a3434886931ea73d4c5a1404d81ca01329bcc6090c554dde1f08f8aa6eb4b3459b537381b2035c7a341f9836a07e29b7c69d275a2ab265cc63b19711d667a88eeb1c461d6478b536d8d224db49b7811114094dbe3488693162d4db634686930a4a045c089899ca6d73ddc1eb8f8aa6cf0a041398f54a6c706d49b0c27302cd4d7e6c686411a093ace6998eb71d654d7622783b681bb103420780dd26b7114c4184a318d1e1a343498a3091df1a7447753598c2634ea9abc68d0d2235129a9c525167146261328aae96731a3c3488d3b0c1a34fa518cb39023228c2860c66d0ce64d4a06ec0e301ba103a29ec6b305fd0d4e194922706a608bc860437986f214f4a0a4ea39d46138a802d00507ca46223d0c01d0f414d560858980a6a3154c1d38436a643120499052d785760b4a746c1831fbd39be06b8e6e8f671a4436593508843156c746438d86de10843d9838ca57f12d44c0843700b249d2957c8470a9e489602c8436a4470cdc15f8316a2b70944069926e99431ddc1514bd581fa040429f47578bda09fc3ab4b6b99422f5419b8b6a9e3b11cc78e512381a201ca878c2910485437e2a9843e9cb7396c4464dff9bfe169277ac04304a23bd41de50c9805e047a85ec0ff023d42de18f811e833f211c2a7819f09c212ec0a050a58a5e4afa158c19905613f4e1b8846b07953d7e05a80c909453b3e08381469d8711dc9114e8980363a22758c2bf06313aa60cd816e845306dc12382289d1300c41d94e6f84e20a92736c4490945399e8ad915c832f040c0cb4e618096049271bc5eb1c6e1d9430e86149c8f002c1e5874f801a004c3a74e398c7e19426f6c5b91ebd20fe318883e973b03ec0a14ac3822e3962555c577216e138a54dc0d71cd601ca3a0c74109bd2a0e295902492fb016c0f7495f8dd608d24a0c10b19c524b608984d686f71a1429f84e506f6492a493c6890cfa13fa492ca8d0a3e2aaa490c52b0a4a2a0a3f7d2d7153515be2b7816b25ee1fba48cc55308bd24362608500920f113456148ff8dd6150247bc6a31bda4a6a47ac18f02de) (ReplayFast.packedGroup 6 0xf9c6be84e90282304a13dc1fd019e3b0c83082b30eae415c8069069019a417423b823b06e2417a11dc3e7176903be077900c84531eec833422384463f12050c0a10bb9084e2f8800a81430284609400b80161d3c1e8419d8f6a4192083c10700e5061e4288107800a07d2081c2790f0902a6108905281470b940fa40a1a0ba028c0549069052a414c050829120aa06e40ce828b20ae059c2f69067052e416404f82e3020641341898757044241441338247149a08a2050c0a3015241a414a905300c6040c826829720b20a4482a83130516415c3ab80a1019601f40ce80f300621d7470892f70bfa4dc2054c1870eba028c0839057050e414c14280a8830f040c82680a3020e415c1449059050a4154189828720a606e405080cb033a03cc018938b25ee08ec0b686370bf5041e82e82791f8a017c081904d01461d5c05080b700fa06740fe84730fc64cb40838351034e413a083c7570e6902a682a81b91939028605180b7020641340ce8023005202840c3818520ca413c82c87b1001a0a4c8348fc520a641746988f1c8147417408390690052008c0fe80a3019a02a4829819d209e033c00687710ef63c747e241078cba028e82e821320c202a48298107067a415423080630206413403e819d04f641a4240847f20ca417c0c3853306e250340518633084909ee0dc8461020641340ce83b10be21d943b9938f030e0d3c832837108fa417a109c107067a415423080b9042641640549053020641340ce8029053211e482e906920ca17c40c38772820f084c82c80a920a6040c82681071d8609ec830906908f211dc82e90650846417c2f8853304f23f1406b9057209e418c1f28f05199a12543fd434f88c21dec1e5433d805e090a109c103209a03cc0178213069e4c442b9848108fe419482f8dc506260cf22b9c34f2622084c13d8103209a02a4829802f0ae6179482e833d030a0674079803106261dcc2fec16d08d617ee297941520bd15ce32f8212869f084c081904d030a01f40ce80a920a6018c13d870308c21d84017865f0bca3b0419e427b804600a40fe80cf1d86033423d90608427040c82680a920a6008c01481fd20d209ec0678ec3019a418423c847720ba419482f85330ca23724109857284f741a4054905304f617c482e427b820641340c280a920a60674017824320aa4b8c3b940a985ee41746fb8df9020e041401782090bf641a4081904d033a02a410b8fc504f600bc76180d720c2415c23b8479042a417c83290670a6619ac19ec24320a909ee10b827b1f8902a66fb8df9020e041401782090bf641a4011802903fa033419e8fc5015203a4830433d8052008c0fe80cd019e041c082802f0412040c826819d04f50bf6107905084f737dc6fc85fb20d211cc2f2807d03fa0514358868b0bee419c1f38cb50679067697e827b20d209dc0ce42fb85fa04da13dd2fd04de03cc01785fd08f6120423f906120ba419482f827b04120b8c3bd82fb209613c43cf82fda4c6222a17dc02f25fa09bc13d82091bf237dc08382fd05f641649a692da84f717f42f2847f20be1204832905d25fa09bc079802f03fa090c82a827b20b20d3c3cc82e30e8a412a2fed2fd04de008c014802f03fa033412190550cb639246f445fb8bf617f297ed05304e6415c13f905904de07f497e5321831a32d417a9058a5c711cc82e52db84f64152806c28b272d3c1632382270c05029603f80a49d8703642ee4ebd8bda41723ddc22b1f891e166098fc489431124250475781ae177239ac277054907f60fe85dd9f8a09e6006904e842717743dd41fd98260644827419d8422415a0a3c19d028d065e1f385ed1e0902a6109821b20ae0dac833400d842e418c39a90530456419c15980e500ce3af482d83ef001a418423d905d06da02a482a88bf05224164327809120ca412c23882e50ead02a6829822b20ce41742f68735001a418475e905b07de0acc072806703fa031c14b905904f23b048258765271e3abc27484eb028a065c83282e3209a1e141a880a884f30b9404f8765271e13bc75741fda0a606e413c847b2666193c04881fc801b08ac006906683fb064c0c7904b20ca416482684ed05ca4fcc0fe47758eea075a39ac7351d7b418c1159067015e4184006c00d20b91cd6115906720a641a482d906307de087c828900d1c6d07f60fe87351c4d398e82582fb20b139267248fc501ca413a724d05d0bf2419c067803d07ce01cc38a8e41265a415c151c27105453906075904e9c7304149714a97952e01ca3fec4e909e21ff240ac18b030e412c8268815209d203e4078fc49bd308348284be78ec62f9a474c2f72095163e0da827301b6120423f906520be413c040846500ca1dec2c787bd26d24b9c9b881f50316061c171904b102a41322c7c3710b1e0f2c2f69066901f1dec82b80db007a01cc38792f5102241a4240847f20ca417c328888a8ffb051c825458f86e211ac44583cb0b1e41a42f8821b20a5163e274858f101e412c0c887fc901f13bc83147fd81ca05040cb81451bd2006c82682e305160a5c14882951cc6415c82c905520a6418406d81b90ff9163e240865120c90f3e06c8072801b0acc072877b00ce11940328e39001a004c1b8905f1d7a203c23f83cf0bda414c14a80cd030206540c9906520b2163c72488e8879f03943bd806708ca)) (q (ReplayFast.packedGroup 6 0x3f2c1da447d803a00bc0904461816e1faa212c2df1821108e4cc811302222c5220dc329066e31721f6c3db07a3207444543cf820212fa1e6c6410c7a36821e4cea31bad0dae49f81eb09110d8619181eb12950d3e028841a868b037c04dc05101350cf6349926925d61a2a17ecb4f16c50bee2c987f50a69001600282fb0c2618446ce42fba586368a151c32911dd0a6699f9111127e0e4c923429187523ba2143c1111ef90a161038f3684f71b040a8873b105109e634b8d86849b0c8c53942498062007c08f42378226045c4ca42298452044c08b899a845328140888b168447088c4fd8111161d088e0898117132507ee71081fb0a4a14ac68f4213811211f46bf400b8016421c83d82472105082e51d8111168507ee71081fb1ab107f624b925483f7388428f8d2483f333f43208d7883eb310451c8b3f265236ba0f4cc7307da40ca0e3c2b7264d068e25a9350833b046495984d6832f1a4c99c418ba7760d2a0c3c39b21bd05ae33c8962827f33dc3208d5482074a5494d40f58c7e2a42078d223276a08dc0d1816a81570cdc15f81330a321c2a054c2b71586208491740a583421622050c1e9023a0b8204ec1e31bd9024614b8d828027113c89a400d81ea0b940ba400b801646c41269184801709441249182800b32944e28cea8007040c0018e4120ba415c048905304e6002c27480050e1e4bd4981809d014200340b380130799028600584e9000a1c3c97a809d20ae0244829827304f2000c98180a120c203c423283c9002607d41718254813b09e48164005814207f409f82791f8a415c0489053001613a400180cf016602c40508df91bee0b8c35a809d20ca13e483183e5068a01cc828803f000a070c5f3905a813b09cc13c8fc5000611c482787710ef6065c0c380070fba1d92048c0a103fa0bdc09f400b814207f40a0400380064172002c0a103fa0bc409f4003814207f400180ab0206002c27481408007000c829800520c20034054827304f23f143ab8d310dfd00362f880908017040c034800b08d6003482f400b800a4184054800320a609cc3ab800b042602462f6809120d10036002906104f23f140fe93371a62001483080a90006414c13982791f8a1d5c78e906901220a442f690551d821d94981938f0e1e0f340038850800b02a4001905304e609e47e2875703fa1ca400683e108ca41a437f85e5014a41540438291019a01a4825818b013a017c9b888bb264a3844002813303e9062e0c4818b20b10296001905304f23f14054827308ca1d5c1f086ff0bca1ca4834800d014a1e2c82c418b83160672052c00320a606e403f846504f23f141f080a904e61d5c02f80a103fa02949b893251c2213a40fa82e50282412a052c46504f23f141f080a90006414c13980a103fa062482580a503ea1d94981870f10a2001c0a084e90fb902960c4904b05c632d2001c0a9053609e47e28003052a41a40529061102241720dfd32d05450296001828d20aa0a5483480a90eae09e47e2821920ce08348288769054618dc3bb905f0c961c8c40c905a800701ac0fe800320c24cdc82f905d0006418403581fd014a419423c888f019a4154159809120d218dc159809120d2419c23c80a904f23f14698829905f9029613c8fc51a6211ac040800320c201ac054875704f23f140529067012241a413b83d1117600f417e40a5815209e47e281fd0566033423d90690bd209dc0df874a800701ac05482791f8a07f410c906705660fe406681c720ba0dac83480a5090211fc104906520be0b8c1a788e909e20bec4458003271e1c5c0cb41c7a0ce41742f2846104f23f141fc80a90eae07f41b5906908fe417c95087bd26d24cb43e9848f0b1a413c0d783511cde0a9c82a8245047906fe990818b209502a60549056832f0f841e740a981520a1a077c1b5007a0f3c0eb85df0e2902a60548ebd01dd041e0fc803d152d03be07782791f8a01a460940ef815203bc83482b304f23f140fe8281020e0334142905d08e6065a083c28104f23f140658461020e41740cbc3e70dfd041e13c8fc5014207f4609827b0f7a4b9c0fd813e81df0acc13c8fc503fa03bc1459061019a3b0c230847f0902417482f9065254202043de936925ce20b401e90510416414c13c8fc503fa37040cb905905c60d341b0904e801b4174829800d20a206fc834872906d608a2006c27300ca3b0c23080a103fa1954834847f0902417c832808106e21dec0068e470fc61c949b885ed25ce1c3c9b4906707921ff417181070445003605081fd0316413c825800d0ca23f1444587bd271e4b9c38b833d020d06fe14d858f101d0296834848120ca01947618461037e071c828905504e202941e8c815069f062c0c68e62868b00f40678072867b0b8c09f4299807a09dc3ab8f1d00e6414c387806b24ca07f413b8bbd1e3a41544479052813b37d4040905e8123419c1439057209e418c3ab847b0122027482a870f067a414c14a8298813b00347e280ed08f602840fe8df91bee0d140398c13006e00fc01e82550282416c82882f905e20ffc2ec809d0f710d161f2905c867b02840fe9303013e0b8c12a904b05ca416414b835d068902460068fc501da11ec04382910122304a14cc5f90cb50a1e1139066850b3f143ab9057014207f41458287050a41a482990550bd63b043b2938f20ba) (q (ReplayFast.packedGroup 6 0x10465985750dc60c8c19087dd03e90abe6cc851f1a8907d67158cc10c7628e46a091a11b2901061918103196615d437183c900820c1c0fa42639376273c4c789f913ee0ae458641f5987e3152020c321196615d40d583230dc6048c08186b5097a01041838c3f04c61404183809d0646204c6d68ef103e9098e0818041097a1b6c368888f0dba20d46598575064632dc98d809726024c6401a40418dba32cc2ba8323020632dc2c0857f055e0c840d586e302461ad41e484bd26361b6c1228501102604ec6eb830705e20bd461f88c9008236b41318ab5012e35f449f90b5229245942e789e8808330fc2118d7d0081108e4f789cd13da30244dc40418356048c85a916d225245548ae9077084601941e08275030a010406984829afb01242268ab503d1341e1c3819c961b1a5c666888117de04644dd4ad995b233345864cf58c76345a678c9f70b2b33cc58581190b2932966048c7b9a0e27e48628cf490672b9456c8b0d16160cb44194c55961208a46788fa31a3130263bd92a487734cac3b843179396303c8628c4a82071b8c1918321062e040c5ec83b9178b302c4e3811915bd0ee662490ab15bd040e18b83210dba1b8c1e48323077232ac5e2833718be2b944e78ca5023215540818202978b0c5c19083b919560cdc15f84bd181219e474c8bc509f5302660487dd0dc60c8436e8c0907720c5c1918cab066e35f415f84bd1b8231540f18f410912182c1bf8d7f253620cc41b8a7d128e31ea6e0c6ad09f614045e2c555025623da5d4c3890a090ee636e831706520ee465285550dc6396c6a38a3d02323e5a1dcc323062e1b746bf8e5b16890c5e1918ad10dc630245d486d7062e2d344d090c507722d7218bc6e318122ea436b8317171a26d486283b917890c5e1908b6f0dc60cb415c84bd0dba2e7c4d88119110a0d540ab87a50f4614fc3c892310aaa2e2418b862f0dd12ea636e8ba91afb15d46524c0986421b746be4909981224244e14d7d9afa360e7e18db09afb3cb46be8d7f8aaa32926becd7d107a1c6c4468d549afb14146aacbb10c762eea371c4bd0dba0c8c63686e306463476190830e99ef025c08f4cb58486099a0facdaf1b621a5c0fa4215842a4c3c13346e386461b8a636c6ad10134afc28046e3953a12f435a850101f6203a2cacb0b17fe31b45cf8d1c89fb3c9413340a384e606d48ad80a2855f0aa415781a48793165437184fd08722a740ff86dd097a0f249258ca489fb1b8c54e85950dc612f436e84370732174c1d686d710120c8c65a931b06421b6c95f84fd196e4c041874cb5897a1ab43ec8981075a49d428046e38b2a1b8c36b83b98d5a0ee2371c63d19ee32d43718c40996b0c8c5a18b170a3a2cbc984857519691b8e67b863d06421b8c51d8d4519520464698cb9f1b691b8e1908d410a3a32cc2aa85751926289c6cd81190dc63a1267bccf71a6218f46a090c3147134c631e8dae9a3f0dfc0ce4cf78c7a0c8c59f4ccd865a3da25abca2f166e34ec8618da294f334f453c8a3294c329845ab459586420c8c3208595198328bc61a8c9b166e369469d832d057204649474cb780ba39a265ac8130a05165636b86dd153a202465985550b2932ce36e8ca5897a2db440984fc90134c242ba8808993b0cb44a945958c820c8c54e810b0b2a2a7408583230642326c639cb37173e30d22cac641187228cc6c88b3b04061e0c37886f90b2a05fa62ecfe9145d304e19b8fa882df05bc2724b9b866e4a6a2fac69d0d2e2e6a13fc69f0be9028e13f80a296c71a848694b3987be40ba41ac42b10692aae2a48aaa962b1a146b44b0f88d63a0a050c32301412b0e2a992a6952f2ce49ab4a918072448a541c6b1252d241e23b8906914b13ac45246a58d721a92539c4b5255d19de33b867f0c0a195a071c0e326b529363488e92938b153c21f42ab86420aaa234c4692525266634d8f6692c71a8493f48e981ae20b246bc14b25dd232636588d68d4b1a5c352474b8e9632f2447c2c9225520766608cd10ac2332a40ac0df1061204602b92a2901f047c0918059159d203602a8373089e0eca3fec4771cd91fee0698ee283d307a463983e507ba0f5c81541e983d21fec1f883e920611fee8f283f7205107a60f491e68feb153c37585a48bf74ba455e85fa8b2315842c847e386521f8a13dc13304f51fae9288479016a16223f3c51f0b251f8e15f89228f7f3b3c3df84e08533189c14c47dd873a1f4e3138f448f7b189c24a47bb92da1a149a847b99f4a0274520479f8d1e48ea3ccc61f04691e1e2a785a48e13044c38488ce8f0b48bc3bdcabd25d107a60f491fe8ee70c84156907e8ee304640bd47699b0e058451e47659b12058451f47619b5219246d7475788f6129a2fac5b70c9217d22e0c5c104851d3e2928d268e9714b428c852519651d1618081228e6b12dc4238575101a1c8c78685ac8e533c8c2d447258b72443a385c50101f61f52176c13305d90b5615c82d48cd70a4c104465582c20ca495a88c91d61194631d8a6e85d31e1c17442cf84620b3c40d45fd8d2e2a0a0a9c06100be054a2fdc52b2549177e38d92e88bbb1f0c5e445d98a4e4a92160c32d0581163e2928cb68ae7044408b89d089f3044408b89bc897f09242e19281003a047a24ac39d09bd123e41b87910fce4aea0b7c16f02e6066c271447f80b2) (ReplayFast.packedGroup 6 0xac05e80bf0566212c45e88eb11f223b447885c30cc2058432485d322891a5619085b91e59175e191832115dd110e22189e88773058408c83b888870184020832306421b5c2aa844318e214942918c8b0ae74a1c629444388862f2c57389d109a30584088857288871b5c22189e10a461cbc94389cc88871b5c22185250a462f6c222d287178d110e2578aef02c214dc08c896b0fd110b65898eb0869705842b9431382323032137c323178907d656289a102322d320eccad5136a04645c64165819e10b20acc1d903c200d2067c1f513c20cdc4d1406186420c8c4f6815902ca0104191812313d215f42bd806100d209bc86a90b500ca4b1c857806906421b7436d86d1048a11842ce892924be21a41a590dd019e03ac7eb8dcf000611948638039030a09d434a84830626436a137d2c70646048c190826f08c221a4221834b1b9d09be191826f04460584963912880c301044f4857d258e0c8c0918165064201843d581a7216a09bc894828782c2088a030c04113d215f4963857b0646048c0ac816506421b7436d86d10dae091414385af1252033c07280df01d6373c030844384de0cb40888ae926462b9a030d0af2146431c86e8fd700060614030827500721a5486d83130906119486a4313887211143e590d0850f01049638323024649146d6825f216a44a48ae9153062609be088811315b5056619086dd0dae05640b4c5a913aa0baa0aec4b5171d056622186dd0dae13442d780410afa4b1c0b4816509d20c8c190912900fa05840ae8159191a044485a820302461e0c25a8b8f257e1cec2c280e321de05548b9907701a2175c143826f06860b8c19486e288871b7436b84d10b5e01042be92c702d2059419182451856044489490b502b6048c25a8b8f0b0a02bc07191731ffa41dc06880390bae110c35146e3868e4572137c26f04ea0d2c8ae46a391ce238c4708c01090609bc24d45d788d645b2268c0410afa4b1c2aa816902ca0c8c19086dd0db61b4412284610b3a24a41a580cf01ca037c07584d111c230ac088857302b6175c42390dd1fae373c00190c7181e00e413a89610d2b111c23184828baf059402086d10db61b74190832302d215f449480df09a2044409184b514e649d434a87011056175c9168c6d18951a5694885d786562d7a2b9c17b0e9a1d24941928b244113462be84610696167496384d1191a13e60b08111024d1346268812302224374001932f1a5e0674223837f24aa33fa268c4b514e6211c085927509a244e40b0883318da3622268c84702160ca49978ba506571ad40e5416982ca0104274832306421b7436d86d102d215542be857b258e2bcc595889f15c6227444d932302c22c648948a73108e11842ce8929023e042c93a8d81069644fc06780f30caa4ad4873913722721d2413a832b25160d0c231853882d30594020832306421b7436886d70dc616a417581910326249c86b8af316562b8c9918161163244e46df858082cb0104191832102ca267c36b898913161b74604899d02d2048c144c4b518d905a64c4898b065a264c4228847132205a42d285af0afa15ec230886906964ba484491db0f4a111c118898f2572133a0b4c1690256211c4c9895f060e0a22175cdff0fa10a264c4898b065a0d1c4c390cb057e1a8c17588f70c4a08843c4853113fe17248c341699312262c1968169068e432c881814909f20c3a0b4c98b02d2167428141698b521554666830713390596020832306421a544f4855502ca0c9c1a381691ed20c1c4e4416993d20c8c02086950aaa05a4666832102ca0d1c1838a3a82d31b7436b89e90afa0c8436886db064601040b287ab034e16bc1a58289068e256c49d84b5171e29cc42380e3023e099c62d89db0bae3dea0b2c04113d215f496386dd06420c8c34a816509a212d453988470216047c07d816904061c04955882b0f4a4a949748c6d13bd05a627489b722ba44a40b490ee89a315f496384e90246134227cc95f0456408a268d15d216a1344196857282cb01044f4857d258e155436886db0dba0c84191869509d209142ce892901ca03ac4f6812309a224ec974832d110a2e7c3d191db204646f403e82232462017c0b284690dd113464df89bd09f2232425784d1025634224f6c6dd096a29cc423927518da072c35a830e93d31b5c36886db0dba37fc2d4892913ab0644281493b93a627442b98812919326dc27c90a3219642bc0b4c32f02d11a5650f89cb057223245048a73108e042c08f82d301f61c0441581cb0d2a1ab435f8a3e91934204409483598964c8c6c4483386aa1e943d392ab104624ea409d2b312651cbe4e989d113be3efc4c546e38dba1b6c36886d71bfe16a40c78928824f049c1014595865e0cb45624581a5f62b8a2bfc111173d0f2694183c888474c1c98243c994fa080c57842f58e5e024a131cfed168507d619683291369040e4e6851b13a901060818307196615d42aa86e307920c8c19081f500821654678860b10660bd41318c5f194a2fba17acc6308462fd2131c60b10664314131404183ea010465985750aaa040c35a86e3079212f436e931b06460c8417a8d650b0215fc2caccf10a4a31ba2bfc2630b2a344c35f882110524aac37c857f17924d1457245818da221b414f8e4d05960e4a2bfc4230b262fd2211cad9199a31ea17acd0b03eb)))) (q (q (ReplayFast.packedGroup 6 0x30b418d818502d2049c004851d181500267d1800913790c6e0c2812702d20c8485d8bca85eb05540a8817b02fe165c06c803d1c4e111c17a418586422f64020812702d21b740c2831b0a4e26e43e18ea9137619044e1431b863626fa18ec7c31a150c6e18d88810d2e272a18dc6650d7e20a437c8a9f1395061609381690a56002600483571f761e943328e5880130c6c00490250d2e3122004c83304ea172c18e86bf0cca0b4c3c186f10df205ec0bf88af0b26165c0c28467088e1fec0048ef4863b2084414872b25561be40bf92d70b2e111c77a431b906609d412286c120262084414872b0df205ec0bf85930b2e061402180d308ce111c468848286332d2c5f6426f8c822ff2093c12704de01840208323064205a418c8aeb16464ad437887a925d22cca18cc26f00820c8c1908169050e2ba42fd8b2a850f14ac0b092b50e9a1d2437e88230e5a4a2c77687ff0d7e1b040a981550b26165c331866507f203642ae85590a760c6418e8081087a4bc2137c06106461b744ca826f0a4e14744c689910f863aa418d426f86462624190898b1812267a0b4c0f100820c8c0b4826f044505a61918061050e03c4211816906422b9c2fd8b1884df0a1c191806101e2108c28f81690642044c4c5826f133d108e11b8b10869718f4582431b932e19044c74315863a0c6c18a8538863718cc63b43158ab631f2143c11701e20c8463c8111050d0c4e1968788857f37f46a04287850e14ac030810b0dba260408b89fc850f05a40308287181228aa143c16900820a1c1378a3c850f302450f427d813a3172137c55b199905f6309861114420274511416982161b744c0826e824f0c8c56f40f7821626dc56b811913022f2a078c6dd26a902fe4ee811115dd018602084e906460c84122858d00c202fc0b4812702fa0afc19483130216211c18d869d062a0d2c2f092ab0f222ab49138eb1036e03dc71e828704fa2ea42b789fb015a132c26682cf0c6203c213ec3290bc21e449558aad244e06dc34e82bf1cb614c4318869d06524af44778e5b08ea179c13e434b8dae1b74085884706360ca41a58a1f141212bc3b4853508590d2e085884702220c5634e83290bc21e449138eb1050e26444c984af062a18c459f431b8216211c7a94313824e02fc0be8329057e05a4020832306260c6c169877d1dda3ac45cf876486372d1c594899d02c24ed43ca86f106950c4e09380bf02fa01040b4832303b22d142218dd30aaa04ac28141d986520afc947417d83b202fc09389e90aaa0c8c6248adf02fa14120ecc3230216211c5e2413d95c20c4c4e44127817e0c8c09e804102d22d6c09381d90216211c56889b102322e1c0b0888483b30cb45cf8acd130e2b4c0b092b50d2e1d249188eed0dca0c6c3178b3e82d304f40208323084605a45af8127974a26d456a8161024e042c42381d882d3108c05f804106460c8436e86d70a6e05a42aa84d1147a0ca42eb85e18f4a0d52268c99f16561954089810b09a1175e15f92ab0f220b4c758810b02c2211c39745379892108e19086dd0dae108c29ac55502d1108e35683230dba175c05f8e5b12be04f405f806108460cb45a686290a462d2a211c13d017e01041918423024614d2211c1f50bc22b344c38ac902c212bc29b87ed0dee1c4c41d84228bc30ae408b89a7170e058498287950e261bdc41e8fe30a6d14d609e80bf008217845a88b4d095e4a64918928b0dd214d43168b588bc302fc09e804106461f444d4898704061df43c192ab24624a2c37a87a50dd21b9c5d0869f134e09dc257853509aa18b41b784410bc11f4609e8321068e0104866857d258e42b405f832302c22e7c56644d1908e13423e5cfcf029a42723d5c08304cd13462688b188f470584696811916511e261aa8abd11951cbe69781191655177631e8b0888870cb45cf83550f4a1e8c395923125620d2e59492b5133904f62ee806100820c8c19086dd0dae0c1c34a813d0e5e110c2aa834b1412149451f434b869614946c483b9168d0d2e58c834b1a5d1cbe19186a3a10228240888b18827b0c8c05f85dd060e1a5409e8f530d461554196872e8d470c8436e86d70887110c175413d8bba02fc19683230642010403083070d2a048c35a86dd0dae1a8c2aa85a905d604f40c98927213a0bfc10b814d1f9d1a8e5cf86a30a4a1e244c846a396521a8c4ce4789865a1a8c594872f87124ac2351c32d02c24ad43a492311dda108a34aca73108e047c07d832a89a334bc2688a088bbb0c1c36e86b50646175c2ee4661986e18ec62145dd80c2302c2928c468baf12d44044443827a140a05fc6d10642110c2eb80bf0cc21b6c36e832300820a24423810b14e61774169877d0e023bb441586950d461cbc4ef46a385a61c0441587830de2232c4f092b519191a565ee88cb17b5198615a82b7057236fc5a445dd86421b741918443051219845ed869517a6184c32085dd178d198619080410886211c08586d10db61b7419182890bae02fc53982030efa3bb433086a30e5f322c656816112a62dc462d811e8d47110c19080610d2a1a8c3e18c9b0dc7190463546a38a5a316234ac60b017e3d02330c60b0642277c3308f4113ad19863098641139a1f0c4e7437784f21dfa05fc6950886057419083230082211c53980bf097e19e4738893f01f63a6205fc377010a) (ReplayFast.packedGroup 6 0xf5490c43c982c222c21c6c69b0be90d0e1a184f109da47421a1d1d309de477218bc4c5098600d218acde514710bee03f808123710bd68c091710be24542174c5af032a169216ac4db098d0ad66088cef0911082e1058c47195234c45a1429f9a8a06745a142899d1a3fba143c0871e29088e0da87b6800309cc06b8001153507ce06b8e6b1031059605a80c9094d033e0b280cf139507068928d9082fb156c2ab8cc882b71a443e2413da45a48cc7db412789d248fc2898cd8822b1d846da4103a47e331c2948d5881ef13ac276910081e303c46868645156103c6321892480c32e3c21f80418976047a004c0f1001228ec0308009008203c409380f7185e1b74081844102160c52081c3b91aed03de02080f100123614078800901ee058462340f7824e03dc08c84c90012010407887710e9a1d2494187db25163bb40818aa7062e0b541c688c282074cf461440f78012010407881031a5a30340b0800901e203dc6068423024d040e08180f7001201040788127022204f2081c04101e2002461480f7024e13a436e8245022a19a415b82bb057a056c294810317d5056e08881f305ae056c11187a882b704440f982d711b223741aa835704ea05f43fb87f90e561cb40bd817f02a2056c06980431c4e0d0c0e0873105f610642b442238e761bc437c82f483e71e0c37c817d953e312a08ac11111b20b4c947878325561cec37886f90f4a05ec0bf835702b6034c13a810317d614a464a859302aa1564037848282073aa43e18c370c822ffa078c0f7024e018419183210dba0a24081817d022a03c20b4c2e906a90456183811509f22d348978c0e822b048c0d5851f1e5103c60be81030dae1b7419180f1051203dc0938245250e088c15b8e1b13c628044de85290d4e0ca40b48355251e0b443c887a70f52045491387330df24d3c2c981f3107e14c2111ca051c360ae418389a082d31e940b4417d81ee010436e83230512049c0be89bf057227ec08b928f06520c1c4d4417d8dba0c8c14480f7024e01040be8c05060e088c143417d824e046407b86d700824a1c0be8be305724a3c194830716e905f619186dd0512048c093811902060c8403081ab0a3642d2081c04100c21b5c36e83230512049c0be8a171a52307c9438ccb0a46341c0818d7282fb1b5c36e8289053e27046038119250e0c1c5f292610a4605f4169429f8d5a1b5c27c89fd022e150440985230c52279a07bc0610642324c0208321024e002419186dd0dae03dc64589d3179e0a24638829f190e15cc28d8d06853f03dc02083210dae1b74191800919160a246388bcf13a6049c9338c530a36040e68f8f9281ef00241908ca90dba0c8419180f7051231e207bc0610642049c36b80f70a360a7c3568541088a0ee43148102853f1324004806100820c8c1908bdb13be058414f929d07921fa207bc24506420c8c09386dd01ee045c40940f789d203dc49987df04621bec3fb927d12921f7c37e8701022e080c16b82f5136d05f67078932824f1b74191812705120184020817d15be2cbc5938b170a3e4c8a0bec3231335049e1918009168503c6004806100820c8c0be80f116622ca4093855b168d049e191800902fa03c4570812700822ca40b0832115e21c345708af1065a2d1a14fd2d9195903c6190800902fa32a4004817d01e2110c14f8b5d2156312a14fc04102fa00242218c29024e0184617842d01e21b44625829f0f061bc437c817f153e495c294844717d61f0c5ff429f896a0b4c15a829f0cc1110e0788009008205f42218b9f1b11110e09380f1265d11069978d76885b03c40308009008205f42168126871b12bc499929d10ea135428d85590c6611042e78047071910b609e8c2f1852303428f842d0fee2a7c41a442d895e4aac11882d71266135428d837f0b9e2fac4368c36827b080c3c192ab0de21e940bd816125d23622078c009008205f40938323023203c409e87a3084722146a44315930234d2143c2b9170e0ca494741278012010436b81270f322872093c00914760c1c0934169937a4ba450441278646266c36b832100c200240b486dd024e05f44e489b305720ca493e928f26aa281a0bec6d70f3105a635893411451049e3cc89de801305f41438127001205a421685270472184430983150642327a18ac321013a326a13ed0a7040505f6143852d050e01040b48127001205f413e82030efa3bb4030887f04f20584211427d84061c0441587830de217643b4817a82fb049c0b48009050e018413e817d1eae28aa13ec12702d20024101870110560a1c1e985270bb21b0495b827d146d0a1e093800902d2010436e842d050e080c3c186f903b20c5422184cb1d521f0c25a84d10a56213c45044d1934a19044d544cb84064aac3d28355065a27ba221c20325561e943c186f125d24ad466886dd1d521f0c0fc4315824e05a4004828704061e0c378842d0082110c95a8314888705a4093842d2176281218ad0bb04064aac3d292e91a5d0a1e216812702d20c8418a90bb18b231e40b4800900820c843e186e313ae0a1c643431580820c842168127001205a436e83151d52316218ad0bb04061df4776928b057231c44e88161062910b603083211926049c0b4800904061df477680610082289c21181611ae9108e64e8d9a863705fc13a8185877a4cec9bd400980c2)) (q (ReplayFast.packedGroup 6 0x6f6254811b245e208440f92ab037a0c044cd41bd8a321a6c0de8a05138e21fc2b985c6837b12b408b869b037a208411884d32049171e37985c70b5518b632092728beb0c04966455f822218b2254c11b0bc217d42548d5706061a6c3098c93245e20a44158fbb0e761c6c1aa827506022cbc088902502aa074c0e88a9a8953046c2fa84a90abe17f61808b1e8abf04442e585fd1add12a6181811b0bc2157c18084a90ac22d122afc69b0c260b342af80bf0c5b172c812455f8d3606f47dd84a9105220ac2af86f90e36165c1aa82750c86190445545f5947a17845138a110ac212a2269c5cd09a5178629585191aad0a2e31d8d6682371784316828b1b4a18c42a7898114e617d40858633023631ca319c301023d18c66ce8699145e34ec7ba86311af10a2e1458ce10a5a36941818c9b181230d2145c62d00eb1ad4159860b040e4a7c85882851cee4c647d58035273201d4145840d00b608b2318c575219d18b61818c9b1aba36943c28c348bf7046c01a437b8a921b2c3488aed153a203c07e837b01fd17d61818c9a8bcf158428887e48bc336341808c351b4a28bc59b8697057225322ecca2f1a76431459b448f866e4c7c2ad8161091d175e25a854f0e52211a2e8c5510b5d16fe40e855b0ace330a2d0c33724623bb42d0929a8a0f04cc28345a18aaa3ac40ab88568b3302cc670441b8a4a32ea18cc31916c20c6420d8bc686330c641948b4b16f915ce25589408a6b12d429a456f818213822aec0b90192069a2accaff0a322bda23ec52b19ad0a1e23e82e08023004414344418022110218bc011062d14ee008881082b300440ac436180220d821b5c01106d5084e0088212879f00441e74537802216fa29ac0111d0d0cf6008833c8a3700445f340918022024227cc01125b91326008893e834b00440d2429980220a6224dc0111499126600892f888a3004493443938022126a1b1c01112950d160089234863f004424c427b80220e4a0d8c011117d049e0088d80824b00445fc4109802221a2081c0110c9d03e600887b0819b004406640c5802248e201ac01100690306008922a816718ec67340998212139a035c4c90c861942034c1270205019e0c781a6804b0e544434023868a047c3bc8122802f38e40a0401180220c34060401181820c24008863f12c9004600b8023023e019c00880c1055a21ec0128525105e21aa033c0670022005c0118559023e24bc28c802480cf005c0118559023e02cc00880c1055a0264034887b10c224c444b8111000602344898067044e0c0c7ec8495116e3a0484c4067843a004202ec36d0ea9009e28c827a804b0304034806706ca4bca008c973063e00442ac8535004e02cc0d890c100ce1034035822d018a1294012839d08a20172013c067081a01a40138023002e125c29b8125076e1a3c07c85990b42308c28d92f281f337c400b8023024a030437680f90dbe0d8c27c90b48a6f019c206806b045a009434883a10a9e017602e897c80230c7c2ac80c100d6019c0118017045a073c18180111fb23d24451853720e6157408f882e863f25cc305855901820c7c6f88537060614ec44880c106061af441092ab252222ca18fc5590a6a008c00b811f105e06c42a7831f07fe10fa2b4c1eb04d914d629a85598612030229dc69d0d3218844564535912214d40608303116514d64b9853b0a69017606080f9118e017229dc69d0a762084955885310b914ee03386bd0c16103a29ac53b0ab215a47ec831f908e153c18f855d018200447a488fd0a6a0c0c45145358d3614d218fc0c10dda03e418f45698a7615642a780c10dda03e40118017216d1576296851911f915664a28fd90022030418188a30d3a14ac1848f49038e213229dcfd90a6f030400888fb06060c2445188830a4a1a7429ac1c71e71030e06182e08a0704443bf44f98a4a247226ac54b152910be47f867b19c50bd6981870f10a106be297842e82d34d24322879c81871a2421940c18022030406189030c422562061c169018601ac30180c50cb905a64ac80c18a060c1c27c850301861794062865f01820c2c0b440c1818202cc035806905ea13540d7895f0a6e14d487e85f1223d14d606180c1069a019c0a684ef0a6a409a29bc06b00d2019c81b814d05dd05a606180c1069a1794062865f11e625e444888b30d3e0adc19781690bd614da281c50312e513e628184f912e514e68f191990a6f17b48eb45038d32140c00880c50166019c481894f0c4e1034207837f07420e7448e84a50a4a1afc4108231099e49dc49c892f0aea308a281c01100ce2c1c410882b0f221c6c29c85370602240c459840d044223cc32185028a731904583882104624aac29c837f249e224429d890f0736247229dc117213d14e6008890300ce1024487849700b914de30685b3160e2084400837f0ba2190c0e7882b0e3620843c888f3060222cc281c87706460d4c46943438686441202ec05d00d206c473485028a6b229c49a451b8a4a146448b44f98022209226ac06b18491346278911c89970d0c88144c7898e40fc48592028993337c31f8a6c898f337459c9036898b3eec06b815489870e9c2a98840888f188c1d085410daa2d92222c113119d110e50b8a0d0ace28aa220c0851e9d10b62208e950859110674e83b4885b3a741d9442387b2257220cd1f3240e) (q (ReplayFast.packedGroup 6 0x1cd603a87348ed308a44a145119b1a14446ae47418e82176431d8d410a3a36523b2c3a10fa51d8603a89008eab33e431e8d668e9f0e6c2a9878d030e2bb425c84bb19ee3f9a3a4c4971a151d0603a86b91c562d5c39ac5cb0c7641cc5dd4731813a342a396c27315351ca62e68e368383352c0e0469994ae2da226ac69909a91c4e2928d3c873b1a2416387d4850f0b14143411b8d720acc305811b073a001439487130d3a1cb46b28f4124821a1c2dd837f049a042c2698cbb0a4a3dca394c11b0d7200141ce80750566182c3088bb70e5235947a092410d0e16ec1bf824d0a5a48b408584d31042251c69f44d58d361a745c9439d8236182c1ce87310b321cd40f184d509bd175e2ba85d68e6b186c398c11b0c22184c6ce839d0c161ca40f184df074e130a1cec11b0c161cb43988599073a32ec0f184df06fe27ac38982b70a4a1cba398c72d023601d430586130c22367459e8bb71a7e078c15b852109be0dfc51a872f82323852396c61b0e53184408d864e8e2701d45bd46558c7a2bd208dc11b013a1952380c63d16e5195632a85988bf717ec54e46e98dd229a431e8a6e8dd318fc3228cae8cab14b408d809d0c2601d432a866199362ec47ea8da48cab01d45d892cf0612195208dca7b0c16046c55785b92625195659b81c7145d179e1f1901e8b374b2c00745358d2214d21afc9570b3640a41f590308237046c04e835f1515163e091800286bf0d7c290861a86bf0d7c0e7811b00ea48a4839920117750d7e1af811b8caa179c08d8075176230d41848c21193506f63098da48237163c08d81bd0dd201d43308bb28dd301d43098b7d0cc31a742eec2b710dd163e2ee8cb90b1d177634b80750bce177232ac5e70b1d17662ec8d8c8bcf184c2cc458f8a5a163a2eecb37176234ec15b884285e70bcc11644d5874e1354261cd111b4d0b76260863083cf0e842a791be80eb01d40f384c307420be416e83a10e01130e16e80750c160c04986839d95fa184459e42f983ca0be216ec2dd00ea079c32a83a10fa6182c9698a7b092a130c81c81cf0216178481242dd83ce01d416e83a7073a135630886e885bb19540f380750bba18446738cc519da192428c85e70fca335c2aa85670a9e333c26a8bd505b9177632a92d30cc201d43058ce50a5a177232ac1e700ea19541d087c30e1b1f4c53d4655873a184432a8ce68dd31ba4673465583ce01d40d186e8873b19840f380751b4e3394296839d0cc236ac34b80750c16177651a81110e81076e25d81da873b0e9c68841e7860201d40f38655167a184457e8b3f0e020e742ee4701967e1f4c37bc63f148d0cc63228d1a83cf378433081e71a7e351c48d891f1a4618441818c7906622812374c63d19610c5e18b84e28cc301d432ac60b2619079e03a86610dd2079c37b86110e02195418084f28e030c0457e46f786022cf232ac60b0ca91ba603a86f703c61ba237bc07503ce182c26f837f0dee184438685250e011c3634c86bf104208c473e870199761bf624a82be8def378469f46e98dd21494545466180ea198491480750cc2078c33186e9a1d22a2a330c663060201d43058661092a1ba4279c4f316111ba633080750c16125487482be8dc7302c4668c268cc714942958d328cc301d40f382b30cc21a142dd86310992076c180860b09be1ae461f865700b2198c65d8afd19da339c08b8f8921c5198e3088d93167a34fc8628a348cc301d43058f4103ce193c308861b99ce18fc53841e78d1e182c2dc82070c362a0c33b8c5b0cc1076e0f381db00691986159860b1bda44440f380348cab0e7424b84068ca3040467742f98c16137a09cc5bb0b7a134a00bc2f90272005a327cda70c7e2ada319c0b7019612921afc5b912fd0d661ac835e898b134c1b042dd898a182c0ff868f056649ec342867f0cf20b72318c6b5262d13ce31e8b3e898b0acc30584df0a860eb42644467874e2d049a843c5817203240d643338a3214946904331a45e20ac38d835506660cc4414873b103e1f8441092ab0a321a640889327021a0554262902525ae19a401e8bf311760f142b684f282d314ac35f882b0e3620a437c85930b2e3eec1aa846701b6063413a81688a93152436f462d8ac229120e0c1c11ae517f625f90bc8bf712dc2a5816f82de03f427245f5816a49aa2e3c6910d161b3c27045c18d221b2c25b868a8ae712a401a441187461044025843e8abf138c36c868a8a770a3c2e044d3823a17ea0cdc58903361392254d22509c10b7629d843284c714643a741bd9602184c59d411b997e184c69e40758d72046c0de8075000a183435c82631bc217d2131cd3f0f8618b203ac6b9037a046c30984a900ea33b416e8cbb108e057408589eb0e6a333c1318613265e2fa216ec6970d72149416e8262895306f408d8613095201d423e44a98d72046c30984a919da27ac34b855f04c512a603a81bc86f718ec6a041bd8606046c0de85f5023606f43068c9f1ac648bc415871b10521cec28c92d30c26134c51a41bd837a17f418181bd06022b7c57787851689098e180826282e703f40b941bd837a0b3435984a90236184c2e38cc5022215cc2928d2306f6353c9978c188b8f146408d81bd0ae74b4c2af44d3822240947dd835502aa074c0e88275153506f60de8a1085bb045c35f9025110220842e6866905b9) (ReplayFast.packedGroup 6 0x1c9c65040cd920203347048d55092b189c0f2849482d31c244d840cd82d21164061857d1a46170431381e5092a29ec9168821046221cc3e980cd06fe1776944824c8b831a74557832303be166e5088113015115f60b4922d10424aac2be8ab9163d15f60b480c31a4505a622c81690e1248b440f87810fc6271a2bdc459004e09ee31d827a82d324040618ecb0c4e05a222ccb6f0d721164013830e88b3320c061923700c21aec40f882108b21f84118813318f2111427b89d90786316224dd11b028a06448be445992023c8431381e5092a0b1a147c63d18c1030e0618451051d0de624b8b8f0dae11641bc8786851f3554061828f08a3189c1d0840d043e137a147c061051e114424d44c5963a214c50744519e421354793863b0d76207c3c087e318690e962db864d12550b8631d8c7e85b30b646b040c38186240216ac63d189904e64b690090271030e06182d503ca21e453d896d027304e42d342d98fc630ea16acaaf01871ae4061830e823b2eec0e38a38818714740f185c5048a0a3c35c81ff018606ac3dd849f0239028619183a505b2122434380a0823b45248bb82190456453c7fe8e7b01dd030e0f181ff10e61a442a786b701860e641d685d305c211442e082d50d1608ac20a40c386460e9416c811d018507fe43981ff1aca137c1d684c48a3b3554269c6610c76126e6518fd51b05033631380cc87db186484d43cf89b619421bac62302d50b561ba82d486d712e456143618da209aa19ec27322b50036031800c82eb018c0ba431d807e0fb2170c87306c1071e34e81c685030a0478e42d990e60daa162ce3103ad0a3e0138900850f04444d542598a4a14b4627423f812a3c7a0f3c01f012e01647f34121911a2e0a013c309063a1884269830103be0c8c04e851d1bf6009c2be8227047e09b4143824321e2025c06380cb051e079c35882c505c2096409083cf00623a6419e42c58d621a1c30442a9812e09ae136826b0552090a0f3c6b90e960c040ef832303cd009e269851d063a009c1808347096a1ac419181df074a37ec349857d044e0b1411f80a10a6e126a013c4d30646077c180851d1bf6027418e86210b32018416282e1021614b479680271aa90b1634482d90589126e345859b0c110c7618484d30602077c191857d063a3c0435882e10c0a1a14385431d89a60c740ef83230afa3c041708301173a02743b0857a863b0c24269831d0a3a15f46fd85530646077c04e8599074a126c061811d0a6e35a4443457d83be4c3c108823e893737ec19181df074a0c0404e83950752114401a8537040215f424d867725a915f60a1852d0af70d1c030911b2352477c1728a610c764cc218ec30909a61ae428e831d0dde154c0cb86810f19147639884d392ce2aba246c32f1c19009e706832f004e35ba218c4311992142c65f44318a2a148469342c595860b14269829108a110462d781fa85f3078c53d42c78c7a31aa13dcd9f1b3a369409ec649027905a60f286fc82373ae459f40cd8d0e0b14163827b0919018606680610236182c0f2849505f205a418a42f980ea1d020b4c0cd0c16046c03081e5092a0be40b4838d8a4a0afa17cc3a105f105a6066860b023612549168821046218b415f837f1259033679980cd0236182c0b48d0b063b125c1cd840682d301d46aa869d071a033408d831d0bc205a475d8d9482d31afc414873b10421cac08d83d302a63cb44578168873f35743068d62871f2b3c57684b7155617ec1c88430819b03341c6c30900c10a6e09984f6819b018403a8aaf0646077c0f38525019908162928b8a83cf3cb47998d550d3a02a408980cd9d963502054c6bf1f76208414d872b214209b2030c0610152046c28e937503ce048c59f8b3d162e08a42928b450cae192487140a9823602a403087b8815338ac030c51d023602a4305838d0a9e10440f380610736342a054c0a90236378469f860d1a762a2c3ee82be8153046c0548fa50bb102a603a92cf0bba01d428e92cf071a046c159860b1a161e141c7839f01521d8420786b100ee39dc01a84c11f5e15ec2ba857d019a081430186470dc614945c58d470452304a054cd0b0f0a046c1cf838f0a3a01d496782b30c1602a43588e77006a13047d7857526521b8a054c0750e6a02a23c2c38d0236182c20347618a32149469140a9976234ec0548d5c8bb3027453d451d82360e342ec851d0ec20e84305855308be102c3ee93648ec3176408d851d074218b6386811a8a3b176408d860b0a3a18b491484948c5b13cc28ec5d9023614743ee87608a3b1e1415f851d0c591e1603a87411d6a0afc08c83148e832e1431e8bba8bb338ac08d87411a161f0c2f080750e6a17623b4ca350c1a28ba3b0c0750ed11d2603a8bb10c1a2eda1c6c7490ec2182c233874902361d843058495092e0e3403a92290ed31da46a091ad1b291da63b4863f13051da65458aa90c7e046428e8eb514a51d861c68a7a8e930e3455745d98a221da21c6c11b071a17643b045dd80ea17721c6c11b0e920e323bcc51917211dc628c8b96871b1d8408d838d0bb31f4c0718f3c871b046c2ec831d0bc20e32316cd050c7a36521c6c11b0bb20c742ec8485023601d41c6862d0ed32cdc5d88eb51a16042c0c345d98cc612142ec8735165e1da458b45dd940a17744d8462d8e6a2cbc58f862d1689))))) (q (q (q (ReplayFast.packedGroup 6 0xf848e840e781ce09b21b1cca71af50d7e68c86411b450d4e3218da28697490c35e431d81ae0c7212ec25d0a0107960f2908e864714cc81d41ffa5ca377478481fe85c329ac2918a8c85b300c41da42d5a03647141f091c0815730d46d28bb1015635720f2c3f707c2422a034c1e500d105a60b48ce683cb48fc0f242c78a9e231a13dc27b201617a480b42a3a00e46341f0918a853742fc0a490f884f717ac42c425984b2403c1ee900a84b30f941fb919c835306a4808424da022467c1f091a48353466c1ed919e818f02dc06381a882fb16fc40e817d19b508161af84c683ff377476b41eb88f216a20f2c5290a2e35620efc3a7093d07760da833d26c106ee343837c82d33e24676413d890e346209cc4c9068a36fa090cc4d1512319a08dc2e912dd044e1cd837881eb2f5c29b84f8817f18f45fb40a997be145460140a18eaa1454658406b896634e2013c02700d6028428c852d0a4a14ac5ca8b7917122e9c3e1854f17063aa43208bae814301ac01380610a4a028463b88ef065e350a050c0a9004e14ac296806b0d3a018407a86bd10561c6c05080bf111a33a205fc54f0d3a018435e882b0e361f0c75480bf0c8222346d040a18d3a018435e88212556289466a88530f862cfc6818a750c8202846c540f580d6315c64887c30a9e31a47548c988153009c28c806b0d3a018464086bd10561c6c4468d6a80d701ac0138205004e14ac296806b01521dc40d180f50a9e3aa438040f5834618f45bf40a9804e14b403580a902d21f0c061c63b170102a631d877880d701ac054869d004e018429280c30d7a207c918811301ea18fc08d41138a4a044a08dca6b151e3edc324864707da2a1a089c5190c7e2a0207ac027015201ac2928a848187009c292806b0152298a035c0a9004e1464296852b00d6030c2a780f503463aa437440f5804e02a428c863f1531030e07a81a314e901ae013852d015201ac01385191e4d01ae03587c314ed02a605481130186009c292806102361a7435e882b0e3623bc4468c84823707ac01382590c7a1ef462f411380c2009c089869d0d7a20ac38d80c30a4a223431d8d3c8227030c013852518e9030e013852d0152018406182a3022602845f44113804e14b42cc869d00c2030c35e882b0e3618f444681130f8643ea089c0c30d3a018435e882b0e36223401385190c76357a061c0270a5a02a406181eb0272028416a40c3804e14b42cc863d01861f0c63240c3804e146417040a183d60e8405040a9804e018405480c30a4a1a7435e882b0e36044c4468b188227149434e86bd103e1e0441092ab056e1dfc429814b135a2822061c5250d3a2b9c08989d0815302a4013852d0a321a7403086b90a9e1af441092ab0186046c4238ea90346042c948865482371d942ac885313c9030e34e80610d7a208495580c3108e042c31d929115f61d3c1a540c38d3a1af441092ab0c761312054c0270a56149434e8061015227f40898b108153009c295869d00c21af441092ab0152030c2a9863d1606214c4f940a98a5602a42a98d0082270adc28140cd83ba1222061c52b0a5a14640618af90236330a061cea91496444c58d40a98a561a7435e8821255602a44c0810b25222cb2054c52b0a324252013c0271776009c90080270186002448081df0a3a2dbc31e89b1259e2e1409c80a902262e2a013c027019a01842468db082374d5494840cd804e328a05fc1211a2d009e01380bf1faa380a05fc1d5004f030c0dd80bf004e018434e86bb104208c408d824d03fe079424480cd0279093608d80c30376018434e80bf0d76208411881e518f2033424481ff8d0a1a1c33c870b049903361bf84d702160334126411b837602fc6fd80c30012018434e86bb10561c6c40f923110421e440f286b9027202840ff83ad07320d8c26e8227045610540cb85690dde205407185ad0aaa0b1c1a98505189102fe0dd80c3017e018434e86bb10424aac13d80610d3a1aec41092ab0c7e18f414d8a46817f02fc030869d0d76208495581bb0186078c004811b0d3a08a494880a91335046e030869d03761aec05f80c3013a207c91888212556046c31e829ba522042c532811113e902fe030869d0d7620849558aef017e4a4209ecd47027a34fa13dc63f15162ae4523411b82363edc5a241d58c7e299a0ddc901004e09ec79041678542003a066c67d0739030e06180cd02ce2e245ca8709135d059e0668d6702ce0a6c2698061004e135406686bb104208c40618a8b0646018426a86bb103e1f843c0813309ee06ec67383c305b106ee24a8a7a82cf03346b380c3019a0a6c01384d509a607946a084ad048a018435d881f0fc20b3409984f70936089c115821926fe17047f590f521fe43e406b803d04e606ec0ea87530b6a4c0c3888167078601ca191c44513b50a6e0668b3f01860a6c6f08b888537018406686c110424aac59f80c314064a420b4c63b16ed033606680c3172e05a45c540cd819a182448080270646186c916881f0fc218fc3278a9907860a6a191c9010af607943048459245a208411883232482150c1bf86870bb90c8e19181e50d3a08ac11382190afa04cc2cd457b8af62402304c0c300c22404691813309360884115822704322a2c2bec2cd048a4dfc2be85c18286051401780c7048515f687a90ff21f23fac13981d501ae) (ReplayFast.packedGroup 6 0x12544294765889216143fe87a1075e3a2470f8a9c899727fc2238f5281ef03dc2654755803a432239ec075088d186e30d873d1ff60f747fe473d87c20f948bb461ba2d63fdc1fb916c84b3096412644299782111c5d8441b8a5e160a1c4c429149102ce4f5873d071233ac059847d196219043228ce103c629c2059c38919d602cc65d861b0836059a30dc38900c233aa059c0b319c22414344861a8e9f1ebc1014689a7021a249a8438987121d3c1838b7a8e9f27ac676912f0e791d0649187338e661e9c1aa4389861a3162160c38905811cf61808afc898708c495584c28e6b13ac278911a85470a8c80283f707ba400a398c61f11fd1c868cf84ed21ed0e3619b838c825b09cc096470d868a0bfa2ccc6dd1f190d8e02d859883830d8c0e08d5e829b053480046e98dd20f641f98ff68e13068c6cb8d8e8e0301fc433436383820d8a225c44b0dbd13de979909709ee235c7ef44f7a12e3f321a1c4f722b903de07b83428dfb40648db83db23691ba68b183e71fe91b8e8b2916d07b63ff20a5c34702961ade28b82fc8d4f4b7c0a5c7cb029e052c7f042d980360b62345c0b70f9907de13981f68bab154c53b447b88f6197a050c7bd0141169e1d384de8ab7169c05044f3805e006c0f740cd819a1a245c742a98992175415442ab8ab613ca0f6c01d03da025c15540cd8b7a0332344c6851eb20302327c2490f8d193608a865721c518f608c928d1265076e01287bb03b64d420eac1d5194515de519857716750eae1cb83ab068915de08c8d3c892b4a140bf4429951a04644c2436b892a127a0fec24906d502662bb8429013101060c381fd008118b63d683b3087504f66cc813d19d517660e480e0805b006401683b5263916ae2e28f2c810f021c3d540418f1a01040c345919b662a422bec5251a6d157e6a884fe83e307c43014515a3aa17c48cb444780c2111c285c5c51b05111e31d8301167e232c41092ab088d13ce2b08a0a89cf0e1c316432580120c92261c11905ae173c84f44b3860212661478b3688fb07ac68544479472214c5dd443589c212a421b8e89023d0e9635383a4804b12e4012437586ea111a210c3010f2d0036022800c842b1b2c2af402380a2008a107c20f04290e363508590862f14840b342bf8c82346a147c64116110216042808909cd07ae2ec80a0815302a42858be082bf193c53f412189320c5a08ec1eb0b5d028615f80a1024215f4296864d0c7a3f72050c121057e04741808695051e028431e87550a2a339a090c2bf02420e84386412182be11f403082bf071a108468d8d130d8220ac38d881f2462209c370812088431ae437786c1103e48c453d84c300121ecc68d8d150c9234142108cfc871b057c03086c110521be431e8ce7192a36520afc2bf02be0a3e1d08ead171d057e0af8d1b02be0c0408e82bf0d2a130c68a85b70c921d544cc8cb082bf10d423e80610d8220ac38d863d19464ba46204121871a048414792e917ea057c5b1438d98d24ba45fd428fa5d20e32090c63d02420a3a1c6cbf10c7a305a147c28f19010c5625985aa857f0e341808061057e13cc0b383148d03108c29081688c630eb41cc813881df0f840774487896a26042548631023d11f6181811c886b18f46d84167823223147cf86ba823b009c1a883010b8a1ae453d82451ec21dcc04e82ad102e10741168627023a048c0b3849f187e08a47eb90dd217e431c85c80d9007a06d413987750549059e08e802714f63d8440b82ad013a1dcc20e822d0c4e0c8418080610d1e0e74114841b259e1aec41092ab0462059c94882d31f3a2e2a0b3cb1712662c9a08ec02714f63d8440b82ad013a1dcc20e822d0c4e0c040308167023a14b423e411d886a4b3c08e8e090c7a0adc99389f4886b2c245978afd0d82121c7694167855a0274190868f058e0e7421a865702cd19de29685191989198617e831907861a6232ac22704d9194636e826c8c9f1914560464d9962149c68243b1836a0cf41d8430f86020c3a20dc52d08350e76376839c8c5b148426745c18b82297a311cd711426306c2478b988c3314646b740b5816a494a306c7630bb90c7e18f840e8c13154c0c38865018117760e187f0802b0dc400a8b0e8b8319145fe45bf94a619145c245ad818a16ba2cdc0c706d115662ac8abe8b330154135457d87423cba29bc54f0a6e1e1a119c96910c6237c43e8915046624f22bdca8d19e6023450345698f421d8c2e145598c8a34622a4c403086d14de924849a804300840b6430b986a190c52f430186020c2a194c32916a62d9a295cffd22aa45fc8a7916d22ca1cf41ed82808a3b0e6c48c430b8a3a0c2c1848027195236d45e0832f022a4aa228ec9670612009c1858f5c8a07299c3218c9a83fb016402881fc89ef3fcc0a690ea89af1d8439044d584a22afa269c3e723a1131e58a84e083cb07947e444c5809e01e2256c1910f7d126e17481a70b5d0f161e28f98892b41ac22e448d81963f92211cd471f0e350220cc5eb0bd2464a0ddc68903750ca66188c9706522eb21fac0b70172197a17ecc1d05fa0cdc5a78bcc87d310641fa83e923de0f748f544198832108c8f683df23cd0fa61f483d724050386070826488b3115c13542af8cc60aba222d1d9236618dc8f043ed970a346c19b8bfc873b1b2c2a4437d8c822e121bcd1db2046)) (q (ReplayFast.packedGroup 6 0x24057819709e2095c7af843903fa0e9c1d480cf0a821c3418740cf8cf619f4671811f01e614ac183824d2826033c22281b90d6e0c620dcc1cd0371111622a8f81088a09ec29b80b314c2134a222c69901ee11146b0445588aa13f461e85378c1e02ca295c30f0a7a1466002820b09be3e0422a4509a61e084413345078742044c68540cf819e03dc50844fd94c203dc5c88b1d1abe44bc63f44f184ce4c3c11640df86421b5c0d580090a6d026e19081ab09e2037c04d44f18dae0c84230855d021206540d5809709e2038c3c344f18dae1b4436e81970861026e04d88311389110622088f501d613f2066cd0b1222033453d44df8bc218643b084df084e073c03086b91196208495586771d16042c16b84c889bf137c28c8d5c89bf18ec28c8d6689930c0420f4489840630b2237c301165d11b62ab8a1e873f1d24099839e88b30c040b781110ed228ea06cc4b50e15035622c80d901aa3f1a22ccffb01a241d222bca4f088e295222ad141242648749038dc50f924c52227d1f709e24452226c0750d7910c604c843e884f1eec0f540ff80b2092408f91210ba603fa14dc6e9053503361d080cc858f1a4416340a19bda02820edd00903b5107e00b8b42824318243d64085810a0482170c3d305c10f56088817a872f141c334856a87274e0c4c042f5807a0bd40964379839e042c6f6855a802b078c00a81ea866b01d44654313862e34ca17dcc0918590ad66da832d19510aa66f78f8b07b63dda14fc16f022e01d46a2429ba2e2459c1ed9000851f10e423e425f9ec21bba126c6ab0e61083e1d0854f1d16015c04c41ef83de11b423a91fc83df47e4237920c839b07341fd83e523a907362f39026837303dc66241b38d1e1c920d6c0250ae506a67a9858e802f2d1434b8017162e06a45938f75133506a671581ad035207aa0d6c017162e14945a281ad165e005c03086c11042266c41486f90e56153458b869711b63d8c2aa8b1f16da055c114817a835b2cfc56f80610dee153471586cb0d1e231c5778313168906a60f18a40802f06a452081ad166e06a400b41ad851e06a67158b3f0dee2254344419d80a23f6a0cdc1231c9505f6019801f03dd05be9ba8b4282d3035c5de803d0ed904062aa84fe81df05849da40cb8e3e107a064c19b0b0502a62978584813f0fc405940998246047c0808436812b0c0408f40918c2a1cf430b40699caa394c36f401783c607aa00ac30103c61f7400a8f410cf2005c2a085a70246137c004874b00d208a4870406986fe018406440178d1e004c0f1801509be359422c86de802b1f7404e83010026189400a801706421e7c04840178c4a005400b85d30fba078c009868f00d248ec3dd80090602048c7a98ceb0e96434486a822b07b63f5a034c3010c4a005400b85d30d0a1f740d580950dba0024034843702463d4c85a4095802a18943ee809d0602004c048c15b02463d4c61f864c802b005c2de81e300260054004879f11320aa404882dd004d02462de82ad0ee64bb42cd8242802b078c3dd809d0fba005c2e9862500261a3c00a865701220c8479e86df0f3e153422a85090b06486c8fa9209243e0f540be40918cae009c18087450e9608a48714015844e027400b87dd0d02191c2e985bd03c600541338f3d041e090c230822b0a5500560f18087013a005c3ee8681084605a42e9860b0602004c21c868f012e1324079822b03d2115422686df0642097c01382fb0dfa1b0441082190e8a08c40d482291266018c0dc90b921b6435486880470029005e3ee81e3013a004c122868f0b8a3d6c4b68489072e089c043845700120c8400b825f089e114c0488027068a073401a80f3012a1a0410c830104561d1431e40958c16195c35286bd103e48c404a843118a23dbc054409585f6486c8e4919124124854115821901b60dc482291ab07c2201a040c06501020052048c1e30912005c2298095089e1a3c009822708ae097c4b687dd013202741bf86250b8a03bc04880091979024651d8da90012021c180824519d6032c1e191c123ee462c8ff91b704e2036c23181b704560864819824d00be00f43ad81d70c6e1d4c904926526061c040488bbf013e0cd41bc40ef84561a3c00981e30912089c22b86251476005c229844f12da1f74004830101de17440b740ef8d1e004c0f18489044e115c312801708a625b43ee8009048a17142e883010a1208647a980ee819706746924017844e189400b80ca833b306c0ce8b2081970c04347801303c6122468e8456802f078c113868f0026122422b800912da18943ee874b03c61224043839712da3d6c18084390d1e171411582190e8a005c1148003072642e200bc1b3006a005c06581b5200e43d40a490b881970a6c80840c994760a7c62340998d1e004c0f18489044e115c19080090dba021c4b686250fba0c042e280cb0eea099c121802f03660ad406480b9060210e404c81ad0a1208a48a4800307273bd486340998192032c1c98099084d1dd606480b903c612243478013044e115c00486dd12da189418082450b8a114c11582191a3a1d1449484110c7b08a4077d0b921ba43547eb80ef217d05be28486dd19de04040b78c471a8a361431e8b4288af1b7c22b826c802719fc36586d1013a078c7a0865709120a8400780130ca90a8611382a08ee3078c13544958222) (q (ReplayFast.packedGroup 6 0x368a16dc6910d26048a165d37701650b26197874085874dbc1bc8ec68557111c6c642a1965e0c4c51040178602005c1148fa28523087c115854283eb24240fa41078602041c520421d8a420872102c1cf040900b62a8802d092e116a142c301002d0a0e909921d0a664502137c4990de609ba13dc47d039e4aac24c86f3186909ae22386b9002e10a40e38a2e84bf018423e81cf26de030e0618bae840b0814520425b8c7e28e2093c27b024d095e27584d0849303dc6b182490a71033e067844305562852126c15f0695092620c8514848715440098ede840b1bcc2e0415f80ea232c0af92d10899057e102801500ea232c560815f00ea232c6a6415f840a068c102801500ea232c0af807511960cc210ec5271a65081603a86c10a4a01d44658d4680f719c43479378801b01ec006417580f605d20ffc07b117507f603d846883c301ec2b241cd80f61c0a0e4c07b26e1071603d8570838701ec9a440a5890202920dcc64113e1065e08c83768317078c0504173822e3a9a0aec6d30db60da43c74159884a0b7c3cd414d80c23d7209dc301045104e67a980750995049e80a90370be24122083d0730b7d03d629180b2811b2c2c4ce808d1491031e063810281cf056c091407f87820f1c662407d839e11f203dc30101ea01ec0938447020e01ec03e924300c21af203ec07b00fa0184465407d80fa01fc4aa88e501ce37b2093c10700f60cd44bd410791aa0c0441087911e3203d600b807a812b048c34890bc80f7025442f897500fa01ec08881790e9a4a0c42983071169039e0e78f6c81ab045c85540958602224a02bc489165d007e00f8057043e020e110840c80af1f6436a92870f8611f43e9835e803f1f0c1d08d0a802b12d435a8083002a007c02b805b012a19fc0b985c6812b00a40418015003e015c1c8805b0d6a12d434881c30c1a212409d851b038a02f432e828480af1f6452c86cf00ae36fc06a84b502722122014c3030d2212d435a8083002a007c0148307012a18340ae8dbf038642a410f81ab09d20874110800522ea40048b39171063a455a04ac3010d2a06ac10f82828053007c0f08083020e025401480f4812b041c0738553010614d44328095108d041e00f867f0d6a08341108604803f007c3e180e7802a342a06ac301097d007e1818127003e0c1c2cf847d1151007e073801f0bca020c0938847060e0b8c25a8691029a1b3c2a98bd7035611f42168055009e081c24f813d01aa45dc8bc8ffb228e45341fd8106829b12d409384e081cf049c00a8009096a039c36784330caa0b8c0a6880d001e062ca0982a0829b09141a882ad04ca09b49878049101a0cec19c833f001e04b4139835d0e0a49b2073c00901ce089c13240e78012226400f80831b7e17dc25a8691111e0054183812701ce14d4148815881cf1ad409d92ed05fd007e00a83070c56007c25a81270f59007e0048083024e211c00a86b5096a1a4407384330d9e02cc6df814d032e007c3458efd01c1039e0938015060e020c0dc800501cd06e635a86910ad236fa073c009096a1b3c14e8433009e039a0cbc01501061ad43488dbf0ad2020c6df80150d6a002425a8691040a039c00f814c824f049c19540f5896a1a4416e80f4824f049c00a8307159e04e40ac855303cd04e609d8094802b004c1838009096a078c09c83ad14e6005449b843300a2097a00ac3070daa154c00a88a8827300240f188990106004c6df85bb05ba04e20b9c30105ba047a0a6c5c30bba00742ec40838d0e020c7a6814c82b311f41af414d85860b2416580831a16053408f859e8107056416482cb02e6020c01a83950d0618c4685417385861a5416482cb02e6342c16480090ee105ce25a87c30aa621940d64159859200241b1414d801212d404b829100ae09aa073c04901ce01e20a5c0d704e649bc09641278602044e09184dd090d04268be8105829a43ca067c4e90886158423640cd887e012c2184031896a1f542808105098200c400d8a590b8e174c316409b98720c5459d405383fe02ca026c09b0dae0c840d586dd009a338c25c84bb00a6126c058815880a70c840d586d70dba167417580bb02b10136026809b0dae1b4419084610aba06ac36e819700121f3c02b843100a6167405782eb0326033436b86d10dba065c124941502e61b5c36e86d1032e015c08f843103c63a2421c832105d60f3c16d824904b6002434894130212093418385dd0cb208840674109844210e402b811f01e614641068602819b044c06640538dae1b7436881970136015c21883210aba0134124941500a606ac92d80cd0dae1b7436881970492505492d81e32241013604d86d7064206ac1c788c1009a1b5c1c7822101bf1cdc059409b8dae1b4419084610aba06ac36e81970882026c44488570af2049c0848267153a090c017880e8137052c06f809b0dae1b44190846103561b740cb849b086203ac00e8cb48297037c36b86d1064206ac36e81970b3a10c44e282eb03ce03347af40df81361b5c190855d08c211040d586dd01be16741758191032614242c285070dae1b4436e832105d606e405d8009015e065c3488f5f03fa0e9c1d481cd061e093411386c504ce090c0e483cf0166052c35382fd0d320f0c8869033029243520a5c14b016507361a2853d060e18aa0dcc6d70da21b7419082eb0176) (ReplayFast.packedGroup 6 0x3b347058e3b0af602341898388814b020c23e80eb0db609b434686910d2606a4041847d0d1a1a4434980891ea638ca044c68d09a9019604180651bbe4d742248088807f182c338866d052a17fc01f40658056017430580dd00ca020c044cdc701d637446db82510db609b43478691014e1a343498cef08fa0e246dd406580ba376c1b880d10106371c0758dd1005a0f4c015843908a636dc1de871d26d22ed47e98df30bca297202ec08301d600ac305868d0d1e08b4002820701661a44349821108fe132c72283e71b75011e6e385cd1bb1010e14a847a807f1a3407586db051a09940308abf066a3d5477782471e6900b6015860b010602f2015c02b01621a3c2488d0a8057032c05883d3005a020c0158fb11dca0ffc7b882a900ca00f40758f4b10a21c3c97a8f8306da192c06b805f0cda19cc13982f500ba07841718fb501e61ed47d684fb08e2051c0e487c1026a39d2015c0cb01620f4c01680830056011c1ff803f024a010c08180c501d64bd498180a50112035c42893630e2a06fc77940a59d8a3b04764404387a603ac082870f25ea4c0c0218ecd1db23b1405d80d705020a5c777404387a603ac02180899e7e3bdc79d836d0465010e1e9936300863bfc1b68fd31d5e22941e58f0709d23c4c2398089014a3c6a092c0830162032c0158219008d041607588511d49040e07681b0818b1c3c1e9885105c102ee1e98ed91daa0db47e98eaf114a0f2c76e84e91dce11cc0448103014a3bba023c3d301d63d44775840d1f16035c01e80730e1e4bd47e987231f3500ae06580b107a6020c07586d90db61b4c0238f511dd610347c580d7007a00ac274936d07a201a47cd8059067100ae058804701061794016840d01d60bcc116866b052600ac017808f063e051c0c98104808f011c16f8318808f020c01680b10bca063424e80470342049434780eb0db64622023c0b1019600b404180eb0db219b4369868d0ce613ec2d480470326031414980bb09be035c08a8f54831b17943c540cb8162032c068cddb1bce19c433686750d1a19cc23b84790922377c6f584fb042a137c2758cfa819702c46f783ff010600b41e986210f1637cc10c80d08163020c05980b11bce3b6c6e38de701d63744059868f0db61a3434883af08a609b40658db681631a3c3468083031a18ac2f2818d016603ac3478691016206940ee418d9bde3bac0d28fb0810f08646f7404381d63cfc9b18f02805b00b40418043010e18847754087808600b404386211bdd021e021802d010e18847c54087807a00b402182a907a6179407586710cda06341ff8f511eca181487280d704ea3afc14a8073010e03b43878fb925ea084c7e98f9a831b00b41348042810f063404342e187a603ac3498073018e3a940a780231c750aa61e985e501d63ec46f38f4b1f060ffc01e80d71ee201cc1b6870f25ea4c0c1e584731f6a17e47878233836a38b2021c02d0bca020c075868f0d2202cc05880431f62379c0eecf4b1f060f6c7b883af08a638740ee806584323c3a021c0b3010603ac3478691034a37446ea8ddb04ea01941eb8dd9075e112422984391bbe36dc235804301a60944241818d1b8615146f541a5816603ac34786db0d1a1a441f883e51ed63cfc1d7845304da384c065c25105c102c66e38ed907ca3b92043c3e508e207fa016c02d0d1e342a016c08301d61a3c36d868d016209b41328453034a19b40168657010603ac33983d3046613ec043930f0176035c0658f54846703ac6f78f511dd63d947dc8fc101ae00f413a818d08ea07fa0d2c0b30c560aa20bec591077903466ec8ddb1b8e01746e540cb81d63cec79f8ecd00ba3bda063c0eb01ae034470540bd81d608b205dc3d30cae020c336868d0ce60ffc01f84fb00e61c3c97a80bb022a137c7c182811e1d02ee7c78fb51ef23ef41b6876e81631a3c55740878cae1a346f383311be5011e075868f010e2aba016c08301d61b64347868d0d2219cc23c8047016202ec05e931b010e0694016847d0465011e23c808301d6032c01f80471eee37bc7a88eeb01ae031c07685450b3a12941e9843900e61c449d085db077a388c4838f9b06de0e2c36c86db0da61a4c7d884cd004601a2063cebf008f031c041817d1b863a6c347868d0c560f4c07586db0da60da410c8e9f008e0bd20bec0eb1d49011e171878e807f00fc6ec80471b8d031e2ce80c681971a3c34680cb07fe18aa065c08301d637bc7a88eeb01ae00f475f8545020616741e9863300e610e422987111c464e841de408384420834346866d0ce218140418da90cae4e1c9c640838106083433682210ce2016c302833906fe03ac34786910d26018432b8f8b1f3637bc7a88f171f824d9c235837101ae17c421186ff07a6148412683af2212208421c845302fa08c47118245099e032c18840a58db21b4c14b81a10b5a029219dc5ed1b510cae72285ed1c690c76346869109ad020e041822101660aa418e80b307e60caa18ec2210166376418e8f7086731a3c348837308920eda19ac68d02290cc626f811486570fbc6f3431d87f60fc47bb403f807e00f476a4211842239cc6ed421187b20f9c6ec40eb844e1a3c34686910d2603ac75f8123027238ba075c2110d1a0d9418780eb0cda19d41ad875f05fd0c66347868d1eb90c4e0e88a3085bf1a4433142dd83a2)))) (q (q (ReplayFast.packedGroup 6 0xb6005866d0d1a1a4433984fb09ad0046347866d0d2219cc39e84fb0665002e32385550016018441c400b81d61b6c0008007043e03940ca801104ca1a44347800b0e261cf401d822b005900ee2928a8e801703ac36d8001000e087c0728195002209943478f4b1dca3cac123822b15661cf47d840078d22191c34980070aaa002c01d88390d4500ee01d8007000203ac159807500ee03e40ae403b8016001c2aa86470d1e02cc9b6803b0fca06f201dc00b26da00ae000822b1f61002e005802a80671a3c3489358805700040758049043e0a3c16d8e3b000638cc10b8e3504e60612005c0070aaa1a4432380010db21b6c36982db1c9e01840348839080a16bc2be4007801600043368673000e0b6c015840509f600cc01d936d1f6100ee348868f0d1a1a4c09c40338d1a1a440fd8e4e8057001c00586910d2600ac019803b1f423adc11b8d3280771a442668eb280670b6c0198e4e805700ac019c6910cda1a3433984fb03f500ae000868f1f423dc475b84031f6201d4155400780161a4400086d90d1e19b43498673016608740038fad1f4200ac75b8f711a662cbc02782d9076a33bc01984fb1c9e021408c80ce80571a4410e868f0d263e8475b83eb1a660e1c1504007800e0002005c6d90da616a2003c0e90ead0006000869301d600ac0219373007e002c00386911d3e09cc0238351054a1ddc32580730076048c71740478016001c01f804300023a7c139878f05c60bd434786db0cde1b4c34886931d36088475f807526fa38bc7e58159048a039c0f993891d550006075802b00864dcc01f800b000e1a3c346804706a20c0c1ae84290002091402f8efb04ea0a943bb864b00e600ec02e405f8d1e1a4c13982a50eee192c3f9807300760b6c7198e3f09e60b9412a8e28800303ac9b986d90db61b4c15387770c961fcc039803b00ba000416d8e3304420cac034405d8d221a4c02e404781d600ac0219373007e02cc005800700be08b43058621008e018c039872d15361c5c78580ad04ee09c42f1848b1e363bcc6fa843d1e0d018e349803b007200f471980231c01011e03180470d1a1a4c20f868f0d2209343218821105634ec64d8da525561c6c44682f52499018e1298ec480bf0884015803f081e02ca02ec1231c69011e346868f06a5010e021803f016600ac204404380860884347868d029a37ba021c02b0016001c6e5827300c6378c06d803f0d1a1a446f38ddb08ca010c02384e909ad011e9ae8ddf1bce02cc348869326da222c6dd936919de067401181c901f60a22021cde701d6001c6e38dcb001600ac36c866d0db61b4c34686910ce609b46db8251067a24843f7812d0b5e0b8c12e9346807f00ac01f8de31bb60f746f3403f805600fc7bf83e51f4100fe1f083f71f05002e0758dd101d60b6c71d814f1e95001e003802b0d1e1a34349800b04323e9c0b7806100860b74075802b000e1a3c346800b04323e9c10686db0d221a4c01f8265083a0a7c0cd400b841a002c122823d048a0864347868d005a0184622402d81d63d4477582471e61002e10c820d01d6002c003868f0d1a1a44349802d083a0bcc17b804700c20a7c02e87451c650176347868d0b96368a023c0eb00564dcc02f8f511dd63d9473c803d04ea06240fe8fc11bea0b2c7cd83d308c607fa016c219041a03ac01586db04ca00fc9bb821901d6001c36d820d04ca00fc016800a807f1a340308abe805b03ac7a88eeb00ca195c7e0400b841a001c10c8def00c21a3434780eb1ba200ac6f18da312e21a4c0b780db0db6371c02392c103a209b4132935d083a377c17982f708c637546de82750312070a003c007010e0864075802b001600b400385e50db63e9c7c5937700ba083401f4065807a09dc1298a9a801703ac015806526e6080401680070bca1a3c34982191f4e3e2c9bb805d08ca25f40988eeb007a2144387871125ea16d47e98f9b26ba08f4798800b02d218ec0eb4065800e021a02ed377081602ca01fc26d1dd64d7401e88511f36092c950402d800e00ac0758f511e8e374479f83e10c4202ca003c02d0bca00ac103803f07a6083402e80eb26e61794402861d25ea1c5c03987f3000e010c39f8ed880bb185c223861480870834770403f81660f9c1fc8f7e805b00ac6f1802d01660f7c6ed402d8c16103c015c02b0c1601742068083007e010c0168f94808703ac7a58ee50db64d74224826d1c3a11f4044402d80ba0f4c01f8de701d63d2c0418ee5007a214438792f51f0600b4015837111d208ec2f280431f6900fe01f802b0c16037402e403f814a023c0468065010600ac02e80c7007e029c76c8e01007202c2053c0c701d61b6c136868f0d22029c3468693007a02c4709825119de11f41c48e4481630f4c47483d10bca143454b403f810600ac016803f00ba0f4c0758f3f1d9a00f41e8882d09de179473282f7041102960468065010600ac02e802d007e0f4c159860b01d61a343488439092e1244229831f018e06040528f3f1d9a00f471083d0814b031c0528ed91c0211ac01c81ff11d20f4413b82750bca13ac7778ed10f6a3b9a052c03d10a21c449d083bd1c2623a42f285e90cb63892046c06500ba0f4c04180eb011a10e422484531dba3d0c0be8e16811b00ac02e860b01ba1a3c34880a7010603ac36d868d0d2609b4677847d014a) (q (ReplayFast.packedGroup 6 0xd5a043c23f08f902161f480b28107323c17d8d90810308ac8be407b82321e4a03bc1e9081202ca039c11b0b5d0006000880280e300042fe406d800203fa034c00108950196000839c80c700041ac405f8002108202ec00109f101460008762808f000436f40458f2630b2021c6a905d90106314840c807f164c6cc403b86020e6c2a9803b003610c201dc301030e154c1cd811f00a21474838845c806f154c18084308047078c0114003806e076c001403780460be4001402b893e07a405940238006109c013800303d602cc011802b043a090c545402b8602008c35c841f140a071c5c54023800637b403080b30a4207ac21c830124861aec41386e11042202c35c841f02ce28e44d88a35147a216c15b936f1d8e16dc1d2864904fe168c022810f0be60d240da84b1095e0714040876b0c7e2efc31c40078a9a0032001c447000e000c5d84007816600dc00380230a5a111c020882102e62a12011c0b30a5a00dc01184470055008e01f803b001a111c0038037254a208440f92ab0f221f840218eb5155a042c42389631526008c60a4043a556111c1439034807f1ae42148447006e001c01d800d19a6010441486f9104200fc54f8da4807f4aac55687911b222a940118c2c80770c24223803f007501069528bd0807f1bb42eb8447015500ee669826a80572ecc0e38a32800f0c2401b802b000e02cc156821d0d72111c190842920e63ad453c92a5039e208413292ab0f2208bc91181f4800f111c0158d8d0166001c01f803b001900fe00386b9088e10a40598527254a207c2d08c348077149c95288290df22a7a015c6ed064200dc223830900c200ec5d982b70d3a4dbc3bf81cf021615dc015847c8077000403086ed064200dc2238309007600fc91e839d001a01044658ec710424aac3c880ef0216338c0fa4041800200dc01d8321007e0e740068551118e0664223806116aa0584158822b1d2d00fe223825e8077018422389ab145a0adc4658821103e48c400087910d2e0c841ce89c3001a0d245cd8337244618d42984037888e0c2459b40338a5202ca016c2b70591008e127922280430cbc3834011870e02ca006c011060200840598033005a0034020847d039e083c0118a19164a43640af400d806600346f08d2a805b00b40198d870602111c0af882b0e3600dc9748adc806f00840598301002200dc01d8041037100ee01980371bc227ea01bc033088e00840af8821255602cc18080111bc2044416b81cf08fa01046954021804200ce0198d848043286c006811104f214b4010802d204a20cc7dd86bf038e4ca499381cf04ea208440f882905760af4147872b0fc21cec0a9815502a23bd40378071031205e40b687430e8e4c4499a81c502c6073409b83bb068215b474840218a5a09e450d800d0222111c309815f04fa2084414872b2556190c303873b021a073c0e9828f02aa0544038817f02f6024c0c180210e3100ce50d802d001a0c1c6c3912f174500466ba8301164e309c15c80111912286c6c392e9065a0b045cf87a505a2353c08581190f22073c1928d2b25c22964117824f1d2a2a840fc83ad01c100b6644801186060042015d23d19c5004618680111b0a008e2238d7880230c346c2800d1746286c03082b70586065c695400d86022c9a005c3cd19ea343a003c4471b49000e171802680031a4434981230002001c00683d30016000c36c86db0da64db472b8e43043e085c1158e331c6a1ca4034400d8002001c201800321ca002c36c866d0db61b4c34686910ce60044280936d1df2395c722806926a60032008c31d0015001e0008011015e000c000868f0ce219b43468007004602cc9b5800a8023000c059800b0d1e1a3400390e5000a3e2c1ee8fa68017002c008800300021a3c338866d0d1a1a447d88ef91c9e085c30084588047001410b86008023002c73a80031f6a1a3c336868d0ce63ec47c1850121ca17a41cf8da8801b17a46d4400780060004336868d043601ea001c001043e000c003937c8007001c00080030016085c7878fb10ce219b43468f830c0a0cea005c22b0001000e000822b0d221a4c09180eb0db6002c13680070d1a000c55f400b8d1a001c347800d0022002c16d8e330b9a368a005c00b0db21b6c369869300d2008c75f400d8002002c36c866d0db61b4c34686910d2602bc00680690046398477c890d0821004600586931c86008c755400d8002085c00580070db219c433686d30d1a1a4434980af0c0a0abc6d485af00460caa001c0eb1c6638ec12880028017001c00080eb0db61a343488693043e01241368f5305b606a471984d51c75001e0058007001a1a44000806d0d1e1a4c03a873d002234f459d8bb3022e055437d9132801b0004003822b00161a4433686731f6213ec1314007805a00ac006802d0c8e46ec0008007043e1a3c34686910d2601d439e878f006600dc01181391c9d00de07586db04da0d44075868f0d1a1a4c7a58e1d04ea09443a88457038e290a019c001043e3b92006c647005a46ec1938001000e087c07280b3157601e4024801b006e013c115821700760954223803f0c2200cc77280eb00863cec7328e3b1dee0e04006404384ea010c77f8e05070a0612021c1b526c21d742da8ea0807f03ac7118f511dd63c5c0518e7880770004075866d0cea0b8c03a875905fd) (ReplayFast.packedGroup 6 0x2e741869291004235bc6d585b30216010e948877d0f020adc03580c1026639440214079801e0e8403c8307018700ec04b407980760df4061400f801e182c4af842f11fe1abc5ce906d00f2358c07580fb02662eda07dd10d01fe3faa03cc00f061a182c4af8301085e23fc35786eb0a9e14dc07d8f5f00f2167417540fb874e35746d28b37193600b45d840798dd6047429b860b12be2e7483684a307ea4b14077807901f617a407f904481df369464d8bb1065e0d0a060c59d01da019c0494079a0da1bac08e84a307ea182c551820d024e03bc8b6400f800a03041d38f5f073201e400780cb0225003e03c81190226158c0074113858e191403440c18c16029c002846700f20c041cc83ad0a9e0acc1879111018200d42b7811301fa020407580e700461c8c8fb841701b9046623b81ae822b055c006409187a60242059c3bf016504461ef80b2821f0f74059410d87b602ca083c3e1016504161f280b280df01bc059410387f202ca07fc3e7016503ee1f180b281f30e0c05940f387ae02ca078c3f7016503be1fd80b281d7145c05940e7878602ca071c50f01650386297858a801b14fc00640dd89ca003206dc42b0019035e2ba800c81a3152c00640cf897a0032065c6cb0019031e2c48dd70b0d03162a981ac810f021c32b862b000a483a05fd1df09de441a05ec0bf018a02f417740c58bd21cd205fc25705de13b490440bd8e4213b42f5920681770a6c0594085880e0212058c40d00a501160228b2e80030004311403f800200fa056c001056902ae0008f52814f00046d440a180021c2204dc001027902660008558812f00041af409580023112047c0010415022600080f0810f000408a4083800225da040c0011ad901f60008d5880f3000468c4075800228a2039c001147501a60008abe80cb00046cc406180022eaa01ec0011b6900e60008c46806f00045e0402980023512013c0010016090c7ae4023800236ba00bc001242d002e00088a880073d74000c003004e005c00581db0006057c00080a700fa0c2a005c15f10424aac011800186020194000847d03c6002c0af827b104100060148017007602cc044852d00ea08848be8017011201d4014803b016614b410f822120863ecc0018261009a0002014c017007602cc2968029006e00e400b808905c600ec059873705460864113825903ee0b5201cc01700d2022403a803b00f2039404040378052005c0448075007602cc01b81e50456424a01bc301002e01a42a984310052021c03080890076000c039880d0bf6020a014c069002e02240af88270d9201d4171803b016609140328485006e0dfc071852d07fa00a484990790432089c01e907d210a06d4162812c8053018401c8951005100e61228439002e00ec059808900ea01a401b837f090a057c41386c900c2019429683fd06221c743938039089217ec00688290df220843c88003060206ac8a4859703ae06dc0474029802e02240348025068a021c030803b016600a42968037015e10540ad84490bf6003407180750d72124c026917d0432089c31582670d66354c2d88094806f00dc00b4069802e021c01d80b30aa60c0400e83a9012e14b4066845f08ba0d84034804d0dc5025603280a102be207c18080650d3613d404d4087802e022405582070d660c1404c83a9072a0d1436b80870d9a01d40018301015a02c493a80950a7a1d7c05d8227021102ee103853d0a760992058c017011200ec014830501320ea41ca83450156081c05686d7010e01842a980030c5a131c25d822704da038c058853d0ebe13da058c0b30282064430d40ad802e02641d486d7010e00ec03c40ab802e02641d486d7010e1b34030803b00f2005c01d808900ea02cc35c852d0c5602cc0018737000245f204cc0170aa60c04567843f03ce0262050cf271ab5023625b800c80c3076c00b40238602081423e4003860605dc00b800300c2008c00b862714b605ac14c80fb0395008e0308023002e000c26f80a1039e022408340618046005c0448a7680470c0c005c01700460224180847d039e002a00bc0ab011a005c0c580b30a5a0184142813b0472302a055c2851bc2019469d408d9c060184465882125562a2c142808d039e0b5c08c80aa811b0184545808d050a028405983170157096c4c1408d950a005e29280168047062c011408380ca057c41486f9011a005428881c10b26020a046c065001a2dac04640a780ca3692047c065165e30b44618161144102365dc8a9f0105022601d800280fb01943bd8c9a801701840328b350016381c05f8c3280cb111c180815f10424aac03285c500fa09ba032c0890c760a14223815f10420234032801509863502032c63b00ca359a044c5c51e650196223850b02be022431d88290df220ac0468c410bbe16ac190806514a23652044c285088e057c41092ab103e003404486f3014e172404740a7814e111c04680150515029e223815f1042003411880ab0166139c1bd4089814e02ac059852d050a111c0af882b0e362084395807508722f644e381111c1a022430340ab815600ec223815f10420a1430392ab04060b4c33386690cca173c1678c0a815700ec14282cd0451023604680a78606111a052c4e30019024e42b800c811b190c2e28503011a111a047c69b062902360af85c506161dec56040898636))) (q (ReplayFast.packedGroup 6 0x16e02d8b5b0afe26c206dd1fb241614cc89e4011802249c2039c0110e5e01ca06cd2050a6644ea06bc009000a12b205ec06b01790346227921080c703bc06880f1021e407a025c04b0b02018a068d023020e474205ec249048202c405e8e5e805301e45cb81d91831009e0148026819f00a433040c780521d7a062c02924b1030e01481d4816b00a419440b180520bf2056c0290ab9019e0148066800310bc00040ab80523cb2053c7f5000102860148460813f00a4530409b8052104a04cc8ff0001025e4af8000812b47a400040919f260002047c5470001022e2a0800081131b1c00040878dd60002041c6c300010206357800080fb1ab4000407b8d56000203cc029190501d60148c7880e700a44ee406b80520d1a034c0291935019601481a680c700a457940618052328a02ec029193d016e0148b6e80ab00a4649402b84e617b40158222807b00f45024051805206aa027d0dd207a052488b404b80521654563404180522bba01fc0290aba0654070403d800200f41838b8a807b00a463c803d225e351a01ec301162d00e61838000806f18a400040338c4a0002018c0af01d20daa015d385012100a61868000804f2c7c5778b4500f22b42003c00701b9006e00d8027203e027c8e8402781e60434811401ba39a407408291ca803300245ce925d09c1002600086d50aa6153c00485410cf6006c013801914ed009e00086d50012150433d801b0aa6009c06f837514ed009e00086d50012150433d85530cf20a4400d8a76801300043148008803b144c2ab917a8013000431280088017187c00040098baa00242a78553093e008a004c4d90016002200dc00b0036002600084dd0a9e001418681ab003a18a4312822b001213da00ec0010a9e0c1c26e8553000a00740578001061a06ac05a814509ed007600e840f01bd007640b821f0b31006e21b843b110e007400d80230162205c2cc4023845601da00ec34f0036194411282270161006e10f8221016100660008375093d002e000800b074610ec0258040801712a42a7801d0032006c06280230876012c00540238952153c00e80190036031424f84a900b60154328804f044e037a00bc6c50001002e02c802a801300042a986cf07663a240a183010d5e0bc402840018602107c000808e8007038c90340018186002400283030006002c000807c801700f401c80030606002c0308337079201d2005c037091e01ca001c009000600ec00591af012d000e1818017000600240469350802f0024002809b00ca00e401e8081006e038c1c6400b8016029c00480050076076c04380e701010056068808d0a91004e046806a8013002c00184c9002a01cc014800900720584056807a8013009c00b80090026005400389370072033c0398029015a1bbc03d80d70229005600b803d00260c0420f80730052020c0138023006200e40f6933d07721df43c18007019e48c43788015014e43b42aa800d02ae0f5200ac0cf0b72005402e83ab01b606ea018c301083e022c79e40278072009c032808100520c0420f80ab10a9009e011863f00520204034802700e600e401e80ad0d4200c4372862f0602107c055874e806320dc1188870803f041c86a4015819e06ca002c0c7003e00c403180050d62005425a80890aa63a5408580d90612107c95f80c3006e13fc94880a10aaa1e0c01986f9007d018e018809501b2002404c8015043e088414e80890aa6056c031836722c200dc01e8337007103be81091db020a473a04cc3010062005406c8095083e3d84045c08b0131025601880c7012903660188015061d031e0d18088813300dc24a8072811300c4005401f803e00ec04c80318112260436a928707261ab400a803081131ab406c8015860e00540d18088802b005404c408986020c1c044405180a2193a044c4870aa60054044408f859a023a061c30d002e0c3401340c1a08e0c8c7f840a5814a45ac8bc80ff1ff50296052810702224002052cff7020645c204ec54f087e16bc2d480af033e13da017c60b001e027435588ff018200bc01d8d0a805f00bc23c860b013a003c35588ff0a8205943b286d50b12031c0948392805f182c04e800f0d5623fc017830d078900be04e8f91005e02bc04980a901de029407f91690a66449a052cfef0a663fe2017c60b013a003c35588ff093e059405280c3214a00bc07e812081df3ffc07f916e8187182c04e800f0d5623fc0b2930b0eca4bfc03540a58c16027400786ab11fe0e8c1d4849e813b000c1d3800f013a0262035c0d10149003e035800f0182030c00240798a261584197839680d70c3400780ef093e154c0b280c100f20b8c305811901f601ac97f87bf01ee044a08cc00f018203bc08c8079065e3f4208ccc9f0a6e326a089cd630a6e357207dd2c5091a129a077c00f018201e4171860b080200ec05a8633061a0d3407d806b028a496407740fb861a182c17180b50c660d3403592ff028a49641a180fb192632ac64185130ac239fa07dc32f057d01e60078307018201e45d840c18742077a03cc30700f214dc01d837c80f30c1c5db406b87261ab406c40438216008604680d109c1003e00783a100f2008401d84b28043182c061842f02160c3437582350042326c8558da48043182c217810b05c62e741868021193e320c2d980428043182c217810b05c6) (q (ReplayFast.packedGroup 6 0x40028039000e08ac1138219044200340048bb11716045c3218123218e42e47eb814b217d0026000800d006e001400382b7001201d4039806880130adc0078da500220022007c02d2559003601b80f50013000401e40078006002c59e8b450072012c020802d0ece36e2002c03300070c040008229000600e41808ad100020c040018b17000a025c180803900062cfc0258b451596001c09988b90fae48c43c086e505ce191c0f88f84800f001404b830100062c7a002c003060200e4025800100d6048c02890b280070014001803900b5001600180391785000e0008005000601d415b8e1506fe030c04880aa800b000400180750a1a147c03c809700a9000e94892ab0f4a223400180050a1a147c6cd80971add0016000929125561e944468d46800742ac0008d4725221e0c37a8f1100064a443be92310f061be437a8933221612ac3c082e300fa025c04586d5000a001c2aa87e71b35001e03e855f0019001603e89ad0a0a04ac080400381aa35ba000c0390002000c2c680508007000c0228009000a000c000858d000e106c0108b9d00d60d0c00a802a8013000c00280010b1a001c20d8021173a003c047806b0162358c1a18015042e45848ac85ed2295001e001800100d6001400c80091cce001c1a14009808a000a003c009001e101420092c90115000e000858d001e00140048007011619ec03d84e1173a000c06f8217268602dc05c85f50cbe02f2001c00f000e022c03d80090cf610dc000806b000a00bc8b080b1019e000a003c005000216340358007002e004c20d8e67000a0064057834280270024000858d00d6001404680210456018c0218093002612840944017800a007a003c009000216340358005086e0234115841b003602c40718557208247c408692048003001400b80070002007400fc0b10016033c075916c803b005c05a8007004a0004002800f011619ec03d8b8f019e00bc8b84001802e02d40038025001e001401b808b000219ec5ce8b8f005e10040844007802e02d42a7800f000e011c21b867b006e022a003c017016a003c00e808b000219ec0038b8e803b00740778017000a033c12080d70162007c83680070432088401980eb00b201bc04f910d23ce462c8cf82e5025e03e40ba401f802e02d400e859d01de0014067854f0162008421f8ce3015200d407580d8803b03bc00b80b5000a033c12080d70a9e003c2d282e900520074010843f01c202e426280b101d601640278e8f003d0076115800700ed005e0358017004600742a780d7006203b4013843f098a1a9a01ac18f2615009e00380348047005c0358023003a013401a906d005e012481391df020a4752011c025003b001400e8d56802f001400e84510076005c0118025027d008e004800f008e10dc33d80230115005e03580370012003c045867b09c210dc00b802f22c10076035800f000a0074013803f0012014c5ce843f09c20ffc04a4053807600146e680f6807f00fc00e404388f24bfc25080c8807f0014013806b00321fac07b402780d6009c01f802f00860124026c00f0139012600283ff00d62e7483683428087001400091d5173a02fa01fc06b001e27145c7867b011600dc01ad06d0035009e2ce80d701ed0076035801d004e00c602680298002021401f8006804f0074035800501ae009c02380f700c617d426240278012001421b808d083603da00ec02508de009403582cd003a009c6cd856722bd009e01280930042055c0858030804b003c9a5401d800a106c2aa82cd1b361a8437388372556010c02b400f810e003c228803b26be00e40358035001e0094023800500320c040448087003a00840858049005600a4013402b8686144c10f8225042e00aa024c039001e011601d845107da190404f401d80d6106c733801d016100d60078025008e001401c8019011202bc01781088063399c02240258daa0c040078089019a1032007c6d5010e003c0248031001e085c0028039003202240438085098a02dc05c85f50cba03c405e400f801e03a404480a4801f003c0748089010639dc05d80870daa127c4328025000a059497f8089075200bc22480350ade004c07e80c0801f001401c801901d2022406f8053001e042202cc0e701d640ca016c0dd005a19241808b3e805b19240308649005a359c03e832f056e1a7c3999279135a17bc0958e5b0aaa0d543d2881b095613fa015d19523be461c8de802b23a1013601b822b00c5011e028803f802e0024270867b006e026200bc01708020394033803f012606540324017800e00ec1c88451006e386401d80170102026c002830101de195c3e780a10eaa082405e401781320312003c007074e2aec18080ad02e200fc06f80cb002e01b2003c0ef1576001c06f80170602016402380cb00e1011e003803f800a014401f80a6800f034455d800509b601643e7800901de03b42298449005e026c033800701821ce400b8089008e013405080c7015a089c02f865f043201fc05180eb1532190c6ae407f83de02cc03f8d6281a30c0426d80090869028e06c80a301b614cc88a91c3234642348ec80d101a6194a06dd131228644dc89683b120dd028e8c79119238e477484880a3234d036606c91f681830a0c060810501b503be00580ee81e301ec72e40ef80f6022c074c08700a10376180803915a2) (ReplayFast.packedGroup 1 0xc040018001000e001401c8a351b5644bc5db40038002000c005805c800b002c00140018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38423 : (runProg 6 (evenMask 217) (s38423,get4 s38423 0) p38423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s38423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R Z6791 u16 16),(R u1 Z3 1)⟩,⟨(R u84 Z947 84),(R Z5016 u78 78),(R Z7824 u99 99),(R u84 Z947 84)⟩,⟨Z1857,(R (R Z5541 u93 93) u127 127),Z1857,Z1857⟩,⟨Z2661,Z6046,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4260 u93 93),Z6976,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5268,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5621 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),Z6240,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4494,(R Z7258 u99 99),(R u65 Z422 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5362 u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5732,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3327,Z6420,Z3327,Z3327⟩⟩,⟨⟨Z705,(R Z4929 u78 78),(R Z7488 u16 16),Z705⟩,⟨Z1714,Z5458,Z1714,Z1714⟩,⟨Z2440,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2440,Z2440⟩,⟨Z3566,(R Z6636 u99 99),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,Z6851,(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5036 u78 78),(R Z7851 u108 108),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1894,(R Z5560 u93 93),Z1894,Z1894⟩,⟨(R u84 Z2702 84),Z6092,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4316 u93 93),Z7047,(R u7 Z304 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5289 u56 56) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2078,(R Z5646 u127 127),Z2078,Z2078⟩,⟨(R u57 Z3030 57),(R Z6300 u16 16),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4582,(R Z7293 u16 16),(R (R Z488 u76 76) u78 78)⟩,⟨(R u126 Z1541 126),Z5388,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2256,Z5755,Z2256,Z2256⟩,⟨Z3380,Z6460,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4952 u78 78) u93 93),(R Z7615 u99 99),(R u71 Z751 71)⟩,⟨Z1752,(R Z5484 u117 117),Z1752,Z1752⟩,⟨Z2495,(R (R Z5859 u117 117) u127 127),Z2495,Z2495⟩,⟨Z3613,(R Z6674 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3939,(R Z6878 u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5197,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u54 Z1930 54),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6136,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4388 u93 93),Z7107,(R u71 Z327 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z5672,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6344 u16 16),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4646 u127 127),(R Z7393 u108 108),(R Z541 u76 76)⟩,⟨Z1579,(R (R Z5414 u117 117) u127 127),Z1579,Z1579⟩,⟨Z2344,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2344,Z2344⟩,⟨Z3443,(R Z6508 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4972 u78 78) u93 93),(R (R Z7714 u99 99) u108 108),(R u65 Z843 65)⟩,⟨Z1771,(R (R Z5506 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u121 Z2548 121),Z5968,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,Z6710,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4114 u78 78),Z6896,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5234 u93 93) u127 127),Z1114,Z1114⟩,⟨Z1977,Z5599,Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),Z6184,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4417 u93 93) u127 127),(R Z7168 u108 108),(R u71 Z363 71)⟩,⟨Z1339,(R Z5338 u93 93),Z1339,Z1339⟩,⟨(R Z2185 u108 108),(R (R Z5695 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3231,Z6382,Z3231,Z3231⟩⟩,⟨⟨Z609,(R Z4706 u127 127),(R Z7459 u16 16),Z609⟩,⟨Z1640,Z5431,Z1640,Z1640⟩,⟨Z2407,(R Z5807 u117 117),Z2407,Z2407⟩,⟨Z3503,(R Z6588 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4990 u78 78) u127 127),(R Z7793 u108 108),(R u84 Z902 84)⟩,⟨Z1825,(R Z5523 u93 93),Z1825,Z1825⟩,⟨(R Z2611 u118 118),Z6008,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3716,Z6755,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3800,Z6806,(R u1 Z10 1)⟩,⟨Z969,(R (R Z5020 u78 78) u127 127),(R (R Z7829 u99 99) u108 108),Z969⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5545 u93 93),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2665 u99 99),Z6056,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4276,(R Z7005 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5273 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R (R Z5629 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z6260,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4518,(R Z7268 u108 108),(R u65 Z431 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5370 u56 56) u120 120),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2244,(R Z5739 u117 117),Z2244,Z2244⟩,⟨Z3337,Z6428,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4938 u78 78) u93 93),(R Z7547 u99 99),(R u7 Z722 7)⟩,⟨Z1729,(R Z5469 u117 117),Z1729,Z1729⟩,⟨(R Z2452 u127 127),(R Z5837 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3574,(R Z6644 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z6856 u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z1015 84),(R Z5040 u78 78),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1899,(R Z5564 u93 93),Z1899,Z1899⟩,⟨(R u84 Z2712 84),Z6102,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z314 7),Z4340,Z7056,(R u7 Z314 7)⟩,⟨(R u84 Z1209 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2082 u120 120),(R (R Z5650 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3034 57),(R Z6316 u16 16),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4594,(R (R Z7303 u16 16) u108 108),(R (R Z492 u76 76) u78 78)⟩,⟨Z1554,Z5395,Z1554,Z1554⟩,⟨(R u12 Z2260 12),Z5761,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3386,Z6476,Z3386,Z3386⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4958 u78 78),(R Z7628 u108 108),(R (R Z806 u76 76) u78 78)⟩,⟨Z1756,(R (R Z5491 u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2503 u108 108),(R (R Z5866 u56 56) u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3618,Z6684,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4068 u78 78) u93 93),Z6883,(R u65 Z62 65)⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨Z1951,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1951,Z1951⟩,⟨Z2836,Z6148,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4405 u93 93) u117 117),(R Z7138 u99 99),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5317,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5679 u127 127),Z2136,Z2136⟩,⟨(R Z3118 u108 108),Z6354,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u12 Z548 12),Z4668,(R (R Z7407 u16 16) u108 108),(R u12 Z548 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5418 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),(R Z5788 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3451,Z6516,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4977 u78 78) u93 93),(R Z7729 u108 108),(R u65 Z854 65)⟩,⟨Z1787,(R Z5510 u93 93),Z1787,Z1787⟩,⟨(R u54 Z2567 54),Z5976,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3666,(R Z6727 u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4197 u93 93),Z6900,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u118 118),Z5247,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1987 7),(R Z5604 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6200,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4434,(R Z7190 u16 16),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z5344,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,(R (R Z5704 u117 117) u127 127),Z2189,Z2189⟩,⟨(R (R Z3235 u61 61) u64 64),Z6392,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4716 u117 117),(R (R Z7468 u16 16) u99 99),Z620⟩,⟨Z1656,Z5437,Z1656,Z1656⟩,⟨Z2415,(R Z5812 u117 117),Z2415,Z2415⟩,⟨Z3519,Z6600,Z3519,Z3519⟩⟩,⟨⟨Z907,(R Z4996 u78 78),(R Z7800 u99 99),Z907⟩,⟨Z1829,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1829,Z1829⟩,⟨Z2619,(R Z6016 u108 108),Z2619,Z2619⟩,⟨Z3737,Z6759,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R Z6814 u108 108),(R u1 Z16 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R Z5026 u56 56) u78 78) u120 120),(R Z7837 u108 108),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R Z1870 u108 108),(R Z5551 u93 93),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2674,Z6072,Z2674,Z2674⟩⟩,⟨⟨Z269,(R (R Z4302 u56 56) u120 120),(R Z7031 u108 108),Z269⟩,⟨(R u71 Z1171 71),Z5278,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,(R Z5634 u117 117),Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6276,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4544 u56 56) u120 120),(R Z7276 u99 99),(R u12 Z452 12)⟩,⟨Z1458,Z5375,Z1458,Z1458⟩,⟨Z2248,(R (R Z5744 u56 56) u120 120),Z2248,Z2248⟩,⟨Z3352,(R Z6436 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),(R Z4942 u78 78),(R Z7563 u108 108),(R u71 Z736 71)⟩,⟨Z1740,Z5475,Z1740,Z1740⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5842 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3591,(R Z6652 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R Z6864 u99 99),(R u65 Z32 65)⟩,⟨Z1025,(R Z5045 u78 78),Z1025,Z1025⟩,⟨(R Z1920 u117 117),(R (R Z5571 u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u54 Z2726 54),(R Z6112 u16 16),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4355 u117 117),(R Z7070 u16 16),(R u71 Z318 71)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨(R u57 Z2091 57),(R (R Z5660 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R Z6328 u16 16),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4614,(R Z7328 u108 108),(R u12 Z499 12)⟩,⟨Z1562,Z5401,Z1562,Z1562⟩,⟨Z2308,Z5768,Z2308,Z2308⟩,⟨Z3424,Z6486,Z3424,Z3424⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4963 u56 56) u78 78) u120 120),Z7641,(R (R Z810 u76 76) u78 78)⟩,⟨Z1760,(R (R Z5496 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2507,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2507,Z2507⟩,⟨Z3633,(R Z6694 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4082 u78 78),Z6887,(R u65 Z66 65)⟩,⟨Z1088,(R Z5218 u117 117),Z1088,Z1088⟩,⟨Z1961,Z5589,Z1961,Z1961⟩,⟨(R Z2848 u56 56),Z6160,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4409 u56 56) u93 93) u120 120),(R Z7148 u108 108),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5324 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5686 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z6366,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),(R (R Z4684 u56 56) u120 120),(R Z7421 u16 16),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1606,(R Z5423 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2388 126),Z5794,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,Z6526,Z3458,Z3458⟩⟩,⟨⟨Z882,(R Z4981 u78 78),(R (R Z7778 u99 99) u108 108),Z882⟩,⟨Z1791,(R Z5514 u93 93),Z1791,Z1791⟩,⟨(R Z2584 u58 58),Z5986,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3690,Z6740,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4224,(R Z6934 u16 16),(R u12 Z159 12)⟩,⟨(R u7 Z1132 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5609,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z6212,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z386,(R Z4456 u117 117),(R Z7199 u16 16),Z386⟩,⟨(R u92 Z1370 92),Z5350,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2207,(R (R Z5714 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3317,Z6400,Z3317,Z3317⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4721 u56 56) u120 120),(R (R Z7472 u16 16) u99 99),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2425,(R Z5816 u127 127),Z2425,Z2425⟩,⟨Z3525,(R Z6614 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z917,(R Z5004 u78 78),(R Z7812 u108 108),Z917⟩,⟨Z1833,(R Z5533 u93 93),Z1833,Z1833⟩,⟨Z2632,Z6024,Z2632,Z2632⟩,⟨Z3754,Z6777,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z6825 u108 108),(R u65 Z20 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5030 u78 78),(R Z7844 u108 108),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1882,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1882,Z1882⟩,⟨Z2695,Z6080,Z2695,Z2695⟩⟩,⟨⟨(R Z294 u78 78),Z4308,Z7039,(R Z294 u78 78)⟩,⟨Z1177,(R (R Z5282 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2069,(R Z5639 u117 117),Z2069,Z2069⟩,⟨(R u57 Z3020 57),Z6292,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,Z4562,(R Z7287 u108 108),Z459⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5381 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),(R (R Z5750 u56 56) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3372,Z6444,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z4947 u78 78),Z7604,(R u71 Z745 71)⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨Z2482,(R (R Z5850 u56 56) u120 120),Z2482,Z2482⟩,⟨Z3608,Z6664,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z6868 u99 99),(R u1 Z36 1)⟩,⟨Z1047,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z1047,Z1047⟩,⟨Z1924,(R (R Z5576 u93 93) u127 127),Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z6124,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4364,(R Z7091 u108 108),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R Z5668 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R (R Z6336 u16 16) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z531,(R (R Z4638 u56 56) u120 120),(R Z7366 u108 108),Z531⟩,⟨Z1569,Z5406,Z1569,Z1569⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5775 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3434,Z6500,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4967 u78 78) u93 93),(R Z7674 u108 108),(R u1 Z823 1)⟩,⟨Z1764,(R Z5502 u127 127),Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z5956,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z6702,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4108 u78 78) u117 117),Z6892,(R u65 Z70 65)⟩,⟨Z1105,(R Z5224 u93 93),Z1105,Z1105⟩,⟨(R Z1971 u118 118),(R (R Z5595 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6168,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4413 u93 93),(R Z7156 u99 99),(R u7 Z341 7)⟩,⟨(R u92 Z1317 92),(R Z5329 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2167,Z5691,Z2167,Z2167⟩,⟨(R u126 Z3205 126),(R Z6374 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z602,(R (R Z4698 u56 56) u120 120),(R (R Z7454 u16 16) u99 99),Z602⟩,⟨(R u92 Z1633 92),(R (R Z5427 u93 93) u117 117),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2403,Z5800,Z2403,Z2403⟩,⟨Z3495,Z6572,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z891 84),(R Z4986 u78 78),(R Z7783 u108 108),(R u84 Z891 84)⟩,⟨Z1821,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1821,Z1821⟩,⟨Z2602,Z5998,Z2602,Z2602⟩,⟨Z3708,Z6745,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4244 u56 56) u120 120),(R Z6955 u108 108),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R Z5264 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R (R Z5614 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z6226,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4468 u127 127),(R Z7223 u108 108),(R u1 Z398 1)⟩,⟨(R u92 Z1377 92),Z5356,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2228,(R (R Z5722 u56 56) u120 120),Z2228,Z2228⟩,⟨Z3321,Z6408,Z3321,Z3321⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7481 u16 16),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1703 65),(R Z5450 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2431,(R (R Z5825 u56 56) u120 120),Z2431,Z2431⟩,⟨Z3550,Z6626,Z3550,Z3550⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5011 u78 78) u127 127),(R Z7820 u99 99),(R Z941 u20 20)⟩,⟨Z1837,(R Z5537 u93 93),Z1837,Z1837⟩,⟨Z2646,Z6032,Z2646,Z2646⟩,⟨Z3760,(R Z6787 u16 16),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R Z6799 u99 99),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),(R (R Z5017 u78 78) u117 117),(R Z7825 u99 99),(R u84 Z948 84)⟩,⟨Z1860,(R Z5542 u93 93),Z1860,Z1860⟩,⟨(R Z2662 u99 99),Z6048,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4266,Z6980,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z5270,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2024 u99 99),(R (R Z5622 u56 56) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2960 121),Z6244,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4502 u56 56) u120 120),(R Z7261 u108 108),(R u65 Z424 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5366,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5734 u117 117),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3328,(R Z6422 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4934 u56 56) u78 78) u120 120),Z7510,(R u7 Z716 7)⟩,⟨Z1715,(R Z5460 u117 117),Z1715,Z1715⟩,⟨(R Z2448 u127 127),(R (R Z5834 u117 117) u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3569,(R (R Z6638 u99 99) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z6852 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z1012 84),(R Z5037 u78 78),Z7852,(R u84 Z1012 84)⟩,⟨Z1895,(R Z5561 u93 93),Z1895,Z1895⟩,⟨Z2706,Z6094,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z305 7),Z4322,(R Z7049 u108 108),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5291 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2079 u120 120),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3031 57),(R Z6304 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4584,(R Z7295 u16 16),(R (R Z489 u76 76) u78 78)⟩,⟨(R u126 Z1544 126),Z5390,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u12 Z2257 12),(R (R Z5758 u56 56) u120 120),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,Z6464,Z3382,Z3382⟩⟩,⟨⟨Z754,(R Z4953 u78 78),(R Z7619 u108 108),Z754⟩,⟨Z1753,(R (R Z5485 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2500,(R (R Z5860 u56 56) u120 120),Z2500,Z2500⟩,⟨Z3614,(R Z6676 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4056 u78 78),(R Z6879 u108 108),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5202,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u54 Z1934 54),(R (R Z5582 u93 93) u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6138,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4390 u93 93),Z7109,(R u71 Z328 71)⟩,⟨(R u121 Z1265 121),(R Z5312 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z5673,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u92 Z3104 92),(R Z6348 u16 16),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4648 u127 127),(R Z7394 u108 108),(R Z543 u76 76)⟩,⟨Z1584,(R (R Z5415 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2345,(R (R Z5785 u117 117) u127 127),Z2345,Z2345⟩,⟨Z3445,Z6510,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4973 u78 78) u93 93),(R Z7719 u108 108),(R u65 Z845 65)⟩,⟨Z1773,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1773,Z1773⟩,⟨(R Z2556 u117 117),(R Z5970 u16 16),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,Z6712,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4116 u78 78),(R Z6897 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1119,Z5237,Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z5601,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6188,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4418 u93 93) u127 127),(R Z7169 u108 108),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5339 u93 93) u127 127),Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z5696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6384,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z612,(R Z4707 u127 127),(R (R Z7461 u16 16) u99 99),Z612⟩,⟨(R u92 Z1644 92),Z5434,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2409,(R (R Z5808 u56 56) u120 120),Z2409,Z2409⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z903 84),(R Z4992 u78 78),Z7796,(R u84 Z903 84)⟩,⟨Z1826,(R Z5524 u93 93),Z1826,Z1826⟩,⟨(R Z2612 u118 118),Z6010,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3722,Z6756,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R Z6811 u99 99),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R Z5021 u78 78),(R Z7830 u99 99),(R u84 Z997 84)⟩,⟨(R Z1867 u99 99),(R (R (R Z5548 u56 56) u93 93) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2666,Z6058,Z2666,Z2666⟩⟩,⟨⟨Z247,Z4278,(R (R Z7018 u99 99) u108 108),Z247⟩,⟨(R u71 Z1165 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),Z5630,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2964 121),Z6264,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z440,Z4530,(R Z7273 u99 99),Z440⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5371,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2245,(R (R Z5740 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3339,Z6430,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),(R Z4939 u78 78),(R (R Z7548 u99 99) u108 108),(R u7 Z723 7)⟩,⟨Z1734,(R (R Z5470 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2453 u127 127),(R Z5839 u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3575,(R Z6646 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3864,Z6858,(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5041 u78 78) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1902,(R (R Z5565 u93 93) u127 127),Z1902,Z1902⟩,⟨(R Z2713 u120 120),Z6104,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4346,Z7057,(R u7 Z315 7)⟩,⟨Z1210,Z5296,Z1210,Z1210⟩,⟨Z2083,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z6318 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4598,Z7308,Z493⟩,⟨Z1556,(R Z5396 u127 127),Z1556,Z1556⟩,⟨(R u12 Z2261 12),(R (R Z5765 u56 56) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3388,(R Z6478 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4960 u78 78),(R Z7629 u108 108),(R (R Z807 u76 76) u78 78)⟩,⟨Z1757,Z5492,Z1757,Z1757⟩,⟨Z2504,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2504,Z2504⟩,⟨Z3619,Z6688,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4072 u78 78),Z6884,(R u65 Z63 65)⟩,⟨(R u54 Z1080 54),(R Z5207 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1952,(R (R Z5586 u93 93) u127 127),Z1952,Z1952⟩,⟨Z2837,Z6150,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4406 u93 93) u117 117),(R Z7141 u108 108),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5318,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,Z5680,Z2140,Z2140⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6356,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4670 u127 127),(R Z7414 u16 16),(R u12 Z550 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5419 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2380 126),Z5790,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,(R Z6518 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4978 u78 78) u93 93) u127 127),(R Z7769 u99 99),(R u65 Z856 65)⟩,⟨Z1788,(R Z5511 u93 93),Z1788,Z1788⟩,⟨(R u54 Z2573 54),Z5978,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3668,Z6731,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4214,(R Z6917 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u118 118),Z5248,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6204,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4440,(R Z7193 u16 16),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),Z5345,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,(R (R Z5705 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u126 Z3302 126),Z6394,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,(R (R Z4718 u117 117) u127 127),(R (R Z7469 u16 16) u99 99),Z621⟩,⟨Z1659,Z5438,Z1659,Z1659⟩,⟨Z2417,(R (R Z5813 u117 117) u127 127),Z2417,Z2417⟩,⟨Z3521,(R Z6602 u99 99),Z3521,Z3521⟩⟩,⟨⟨Z908,(R (R (R Z4999 u56 56) u78 78) u120 120),(R Z7801 u99 99),Z908⟩,⟨Z1830,(R Z5530 u93 93),Z1830,Z1830⟩,⟨Z2620,Z6018,Z2620,Z2620⟩,⟨Z3739,(R Z6760 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z6815,(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R Z5027 u78 78),(R Z7838 u108 108),(R u84 Z1002 84)⟩,⟨Z1871,(R Z5552 u93 93),Z1871,Z1871⟩,⟨Z2680,(R Z6074 u99 99),Z2680,Z2680⟩⟩,⟨⟨Z270,(R (R Z4303 u56 56) u120 120),(R Z7032 u108 108),Z270⟩,⟨(R u71 Z1172 71),Z5279,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R (R Z5635 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6280 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4546,(R Z7277 u99 99),(R u12 Z453 12)⟩,⟨Z1461,Z5376,Z1461,Z1461⟩,⟨(R u12 Z2249 12),(R Z5746 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3353,Z6438,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R Z4944 u78 78),(R Z7598 u99 99),(R u71 Z739 71)⟩,⟨Z1741,Z5476,Z1741,Z1741⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z5844 u56 56) u120 120),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3593,Z6656,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R (R Z6865 u99 99) u108 108),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5046 u78 78) u127 127),Z1032,Z1032⟩,⟨(R Z1921 u117 117),(R (R Z5573 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u54 Z2729 54),Z6114,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4358 u56 56) u120 120),(R Z7073 u16 16),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),(R Z5302 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2095 57),Z5663,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R Z6330 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4616,Z7332,(R u12 Z503 12)⟩,⟨Z1563,(R Z5402 u127 127),Z1563,Z1563⟩,⟨Z2310,(R (R Z5771 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3425,Z6488,Z3425,Z3425⟩⟩,⟨⟨Z811,(R Z4964 u78 78),(R Z7656 u108 108),Z811⟩,⟨Z1761,(R Z5498 u127 127),Z1761,Z1761⟩,⟨(R u57 Z2509 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R Z6696 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4084 u78 78),Z6888,(R u65 Z67 65)⟩,⟨(R u54 Z1089 54),(R (R Z5219 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1963,Z5590,Z1963,Z1963⟩,⟨(R Z2849 u56 56),Z6162,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4410 u56 56) u93 93) u120 120),(R Z7153 u99 99),(R u7 Z337 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5325,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2160 u58 58),Z5687,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3200 126),Z6368,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z4686,(R (R Z7430 u16 16) u108 108),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5424 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),(R Z5795 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3488,Z6528,Z3488,Z3488⟩⟩,⟨⟨Z884,(R Z4983 u78 78),(R Z7779 u99 99),Z884⟩,⟨Z1818,(R Z5515 u93 93),Z1818,Z1818⟩,⟨Z2589,Z5988,Z2589,Z2589⟩,⟨Z3691,(R Z6741 u99 99),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4228,(R Z6937 u16 16),(R Z164 u20 20)⟩,⟨(R u7 Z1135 7),Z5260,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5610,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z6216,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R (R Z4458 u56 56) u120 120),(R Z7200 u16 16),Z387⟩,⟨(R u92 Z1372 92),(R Z5351 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2210,Z5715,Z2210,Z2210⟩,⟨Z3318,Z6402,Z3318,Z3318⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4722 u56 56) u120 120),(R (R Z7475 u16 16) u108 108),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),Z5443,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,Z5817,Z2427,Z2427⟩,⟨Z3545,(R Z6616 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z935,(R Z5005 u78 78),(R Z7813 u108 108),Z935⟩,⟨Z1834,(R Z5534 u93 93),Z1834,Z1834⟩,⟨Z2634,Z6026,Z2634,Z2634⟩,⟨Z3756,(R Z6784 u16 16),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R Z6835 u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5033 u56 56) u78 78) u120 120),(R Z7845 u108 108),(R u84 Z1006 84)⟩,⟨Z1885,(R Z5557 u93 93),Z1885,Z1885⟩,⟨(R u84 Z2696 84),Z6084,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4310 u127 127),Z7041,(R Z295 u78 78)⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨Z2071,(R (R Z5640 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u57 Z3021 57),(R Z6294 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z476,(R (R Z4577 u56 56) u120 120),(R Z7288 u108 108),Z476⟩,⟨(R (R Z1471 u30 30) u61 61),Z5383,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2253,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2253,Z2253⟩,⟨Z3373,Z6446,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4949 u56 56) u78 78) u120 120),(R Z7608 u108 108),(R u71 Z746 71)⟩,⟨Z1749,(R Z5480 u127 127),Z1749,Z1749⟩,⟨Z2488,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2488,Z2488⟩,⟨Z3609,Z6666,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z6872,(R u1 Z37 1)⟩,⟨Z1049,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1049,Z1049⟩,⟨Z1925,(R (R Z5577 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6126,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4366 u127 127),Z7095,(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5308 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2119 121),(R (R Z5669 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6338 u16 16),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4640 u56 56) u120 120),(R (R Z7379 u99 99) u108 108),Z535⟩,⟨Z1574,(R Z5407 u127 127),Z1574,Z1574⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5776 u56 56) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3437,Z6502,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4968 u78 78) u93 93),(R Z7683 u108 108),(R u1 Z825 1)⟩,⟨Z1767,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1767,Z1767⟩,⟨(R u121 Z2541 121),Z5958,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,Z6704,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4109 u56 56) u78 78) u120 120),Z6893,(R u65 Z71 65)⟩,⟨Z1107,(R Z5227 u93 93),Z1107,Z1107⟩,⟨(R Z1974 u118 118),Z5596,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6172,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4414 u93 93),(R Z7159 u108 108),(R u7 Z344 7)⟩,⟨Z1322,(R Z5330 u93 93),Z1322,Z1322⟩,⟨Z2171,(R Z5692 u127 127),Z2171,Z2171⟩,⟨(R u126 Z3206 126),(R Z6376 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z603,(R (R Z4699 u56 56) u120 120),(R Z7456 u16 16),Z603⟩,⟨(R u92 Z1637 92),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2404,(R Z5803 u117 117),Z2404,Z2404⟩,⟨Z3498,(R Z6576 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4987 u78 78) u117 117),(R Z7787 u108 108),(R u84 Z894 84)⟩,⟨Z1822,(R Z5519 u93 93),Z1822,Z1822⟩,⟨(R Z2607 u118 118),(R Z6002 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3710,Z6746,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4246,Z6957,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z5615,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z6228,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4474,Z7224,(R u65 Z415 65)⟩,⟨Z1384,Z5357,Z1384,Z1384⟩,⟨(R (R Z2236 u99 99) u108 108),Z5723,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3322,Z6414,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z7483 u16 16) u108 108),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R Z5451 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2432,(R Z5827 u127 127),Z2432,Z2432⟩,⟨Z3551,Z6628,Z3551,Z3551⟩⟩,⟨⟨(R Z942 u20 20),(R Z5013 u78 78),(R Z7821 u99 99),(R Z942 u20 20)⟩,⟨Z1838,(R (R Z5538 u93 93) u117 117),Z1838,Z1838⟩,⟨Z2652,Z6036,Z2652,Z2652⟩,⟨Z3762,(R Z6788 u16 16),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,Z6801,(R u1 Z6 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5018 u56 56) u78 78) u120 120),(R (R Z7827 u99 99) u108 108),(R u84 Z950 84)⟩,⟨Z1863,(R Z5543 u93 93),Z1863,Z1863⟩,⟨(R Z2663 u99 99),Z6050,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4270,(R Z6988 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5271,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5624 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z6248,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4504 u56 56) u120 120),Z7262,(R u65 Z427 65)⟩,⟨(R u92 Z1427 92),Z5367,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2241 u99 99),(R (R Z5735 u56 56) u120 120),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3331,(R Z6424 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z719 7),(R Z4935 u78 78),Z7520,(R u7 Z719 7)⟩,⟨Z1723,(R (R Z5461 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2450 u127 127),(R (R Z5835 u56 56) u120 120),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3570,(R (R Z6640 u99 99) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z6853,(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5038 u78 78) u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1897,(R (R Z5562 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u84 Z2707 84),Z6098,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z306 7),Z4326,Z7050,(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5292,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2080 u120 120),(R Z5648 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3032 57),(R Z6306 u16 16),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4586 u127 127),(R Z7296 u16 16),(R Z490 u76 76)⟩,⟨(R (R Z1547 u78 78) u93 93),Z5391,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R u12 Z2258 12),Z5759,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,(R Z6468 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z794,(R Z4955 u78 78),(R Z7623 u108 108),Z794⟩,⟨Z1754,(R Z5487 u127 127),Z1754,Z1754⟩,⟨(R Z2501 u108 108),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3615,Z6680,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4058 u78 78),(R Z6880 u108 108),(R u1 Z43 1)⟩,⟨Z1076,(R Z5204 u117 117),Z1076,Z1076⟩,⟨Z1937,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1937,Z1937⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6142 u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4392 u93 93),Z7119,(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),(R Z5313 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z5677 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u92 Z3106 92),Z6350,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4662 u56 56) u120 120),Z7397,(R Z544 u76 76)⟩,⟨(R Z1600 u93 93),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2346,(R (R Z5786 u56 56) u120 120),Z2346,Z2346⟩,⟨Z3446,Z6512,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4975 u78 78) u93 93) u117 117),(R Z7723 u108 108),(R u65 Z847 65)⟩,⟨Z1779,(R Z5508 u127 127),Z1779,Z1779⟩,⟨Z2560,(R Z5972 u16 16),Z2560,Z2560⟩,⟨Z3663,Z6713,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4192,Z6898,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u118 118),(R Z5243 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1984 7),Z5602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z6190,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4419 u93 93) u127 127),Z7176,(R u71 Z365 71)⟩,⟨Z1358,Z5341,Z1358,Z1358⟩,⟨Z2187,(R (R Z5699 u56 56) u120 120),Z2187,Z2187⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6386 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z615,(R (R (R Z4710 u56 56) u117 117) u120 120),(R (R Z7464 u16 16) u108 108),Z615⟩,⟨(R u92 Z1649 92),Z5435,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2412,(R Z5810 u127 127),Z2412,Z2412⟩,⟨Z3506,Z6594,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z905 84),(R Z4993 u78 78),(R Z7798 u99 99),(R u84 Z905 84)⟩,⟨Z1827,(R Z5525 u93 93),Z1827,Z1827⟩,⟨Z2613,Z6012,Z2613,Z2613⟩,⟨Z3733,(R Z6757 u99 99),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,Z6812,(R u1 Z14 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5022 u78 78),(R Z7831 u99 99),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5549 u93 93),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2668,Z6060,Z2668,Z2668⟩⟩,⟨⟨Z267,Z4284,(R Z7023 u108 108),Z267⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u56 56),(R Z5631 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6268 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z446,Z4534,(R (R Z7274 u99 99) u108 108),Z446⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5372 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u12 Z2246 12),Z5741,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3341,Z6432,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),(R Z4940 u78 78),(R Z7557 u108 108),(R u7 Z725 7)⟩,⟨Z1735,(R Z5472 u127 127),Z1735,Z1735⟩,⟨Z2454,(R (R Z5840 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3579,(R Z6648 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R Z6859 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1019 84),(R (R Z5043 u78 78) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1918 u117 117),(R (R (R Z5569 u56 56) u93 93) u120 120),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u54 Z2722 54),Z6108,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,Z7059,(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z5299 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2086 57),(R Z5652 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z6320 u16 16),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4602,(R Z7316 u108 108),(R u12 Z496 12)⟩,⟨Z1557,Z5397,Z1557,Z1557⟩,⟨(R u12 Z2262 12),Z5766,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,(R Z6480 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z808 u78 78),(R Z4961 u78 78),Z7630,(R Z808 u78 78)⟩,⟨Z1758,(R Z5493 u127 127),Z1758,Z1758⟩,⟨(R Z2505 u108 108),(R Z5868 u127 127),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3620,(R Z6690 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4074 u78 78),Z6885,(R u65 Z64 65)⟩,⟨Z1082,(R Z5208 u93 93),Z1082,Z1082⟩,⟨Z1954,Z5587,Z1954,Z1954⟩,⟨Z2838,Z6152,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4407 u93 93) u117 117),Z7142,(R u71 Z333 71)⟩,⟨Z1288,Z5319,Z1288,Z1288⟩,⟨Z2151,Z5682,Z2151,Z2151⟩,⟨(R u126 Z3195 126),Z6358,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z555 12),Z4674,(R Z7418 u16 16),(R u12 Z555 12)⟩,⟨(R Z1604 u127 127),(R Z5421 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2382 126),(R Z5792 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3454,(R Z6520 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z4979 u78 78),(R Z7772 u108 108),Z859⟩,⟨Z1789,(R Z5512 u93 93),Z1789,Z1789⟩,⟨Z2576,Z5980,Z2576,Z2576⟩,⟨Z3670,(R Z6733 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z6920,Z141⟩,⟨(R Z1128 u118 118),Z5252,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),Z5606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z6206 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4452,(R (R Z7195 u16 16) u99 99),(R u71 Z369 71)⟩,⟨(R Z1365 u28 28),(R Z5348 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2196,Z2196⟩,⟨(R u126 Z3306 126),Z6396,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z625,(R (R Z4719 u117 117) u127 127),(R (R (R Z7470 u16 16) u99 99) u108 108),Z625⟩,⟨(R u1 Z1663 1),(R Z5439 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,(R (R Z5814 u56 56) u120 120),Z2418,Z2418⟩,⟨Z3522,(R Z6604 u99 99),Z3522,Z3522⟩⟩,⟨⟨Z909,(R Z5000 u78 78),(R Z7808 u108 108),Z909⟩,⟨Z1831,(R (R Z5531 u93 93) u127 127),Z1831,Z1831⟩,⟨Z2623,Z6020,Z2623,Z2623⟩,⟨Z3741,Z6761,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,Z6816,(R u1 Z18 1)⟩,⟨(R u84 Z1003 84),(R (R Z5028 u78 78) u127 127),(R Z7839 u108 108),(R u84 Z1003 84)⟩,⟨Z1876,(R Z5553 u93 93),Z1876,Z1876⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6076 u99 99),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z289,(R (R Z4304 u56 56) u120 120),Z7037,Z289⟩,⟨(R u71 Z1174 71),Z5280,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5636,Z2061,Z2061⟩,⟨Z3018,Z6284,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z454 12),Z4548,(R Z7279 u108 108),(R u12 Z454 12)⟩,⟨Z1464,Z5377,Z1464,Z1464⟩,⟨Z2250,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2250,Z2250⟩,⟨Z3357,Z6440,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4945 u78 78),(R Z7601 u108 108),(R u71 Z740 71)⟩,⟨Z1743,(R Z5477 u117 117),Z1743,Z1743⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3595,(R Z6658 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R Z6866 u99 99),(R u65 Z34 65)⟩,⟨Z1044,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1044,Z1044⟩,⟨(R Z1922 u117 117),(R (R (R Z5574 u56 56) u93 93) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2732,Z6118,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4359 u56 56) u120 120),(R (R Z7078 u16 16) u108 108),(R u71 Z320 71)⟩,⟨Z1235,(R Z5303 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2112 121),Z5665,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),(R Z6332 u16 16),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z512,(R Z4618 u127 127),Z7334,Z512⟩,⟨Z1565,(R Z5404 u117 117),Z1565,Z1565⟩,⟨(R (R Z2316 u46 46) u61 61),Z5772,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,Z6490,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4965 u78 78) u127 127),(R Z7663 u108 108),(R u1 Z814 1)⟩,⟨Z1762,(R Z5499 u117 117),Z1762,Z1762⟩,⟨(R u57 Z2512 57),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R Z6698 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4086 u78 78),Z6889,(R u65 Z68 65)⟩,⟨Z1103,Z5220,Z1103,Z1103⟩,⟨Z1965,Z5591,Z1965,Z1965⟩,⟨(R Z2850 u56 56),Z6164,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R Z7154 u99 99) u108 108),(R u7 Z338 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5326 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5689 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6370,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z4691 u127 127),(R (R Z7440 u16 16) u108 108),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,Z5796,Z2401,Z2401⟩,⟨Z3489,Z6530,Z3489,Z3489⟩⟩,⟨⟨(R Z885 u20 20),(R Z4984 u78 78),(R Z7780 u99 99),(R Z885 u20 20)⟩,⟨Z1819,(R Z5516 u93 93),Z1819,Z1819⟩,⟨Z2590,Z5994,Z2590,Z2590⟩,⟨Z3696,Z6743,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4240 u117 117),(R Z6941 u16 16),(R u84 Z183 84)⟩,⟨(R u7 Z1137 7),Z5261,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z5611,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z6218 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R Z7211 u108 108),(R u1 Z389 1)⟩,⟨(R u92 Z1373 92),Z5352,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2212,(R Z5716 u127 127),Z2212,Z2212⟩,⟨Z3319,Z6404,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4723 u56 56) u120 120),(R Z7477 u16 16),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z5446,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,(R (R Z5820 u56 56) u120 120),Z2428,Z2428⟩,⟨Z3546,Z6620,Z3546,Z3546⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5009 u56 56) u78 78) u120 120),(R Z7814 u108 108),(R Z938 u20 20)⟩,⟨Z1835,(R Z5535 u93 93),Z1835,Z1835⟩,⟨Z2635,Z6028,Z2635,Z2635⟩,⟨Z3758,(R Z6785 u16 16),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,Z6848,(R u65 Z22 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5034 u78 78),(R Z7849 u108 108),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1888,(R (R Z5558 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2700,(R Z6086 u108 108),Z2700,Z2700⟩⟩,⟨⟨Z296,(R Z4311 u127 127),Z7044,Z296⟩,⟨Z1196,(R Z5284 u127 127),Z1196,Z1196⟩,⟨Z2074,(R Z5642 u127 127),Z2074,Z2074⟩,⟨(R u57 Z3022 57),(R Z6296 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,(R (R Z4578 u56 56) u120 120),(R Z7289 u108 108),Z486⟩,⟨(R (R Z1472 u30 30) u61 61),Z5384,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2254,(R Z5752 u127 127),Z2254,Z2254⟩,⟨Z3375,Z6448,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R Z4950 u78 78),(R Z7613 u99 99),(R u71 Z748 71)⟩,⟨Z1750,Z5481,Z1750,Z1750⟩,⟨Z2489,(R (R Z5854 u56 56) u120 120),Z2489,Z2489⟩,⟨Z3610,Z6668,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z6874 u108 108),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u54 Z1927 54),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6128,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4372 u93 93),Z7098,(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R (R Z5309 u117 117) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2121 121),Z5670,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6340 u16 16),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z538,Z4644,(R Z7381 u99 99),Z538⟩,⟨Z1577,(R (R Z5409 u56 56) u120 120),Z1577,Z1577⟩,⟨Z2332,(R Z5778 u127 127),Z2332,Z2332⟩,⟨Z3439,Z6504,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4969 u78 78) u93 93),(R Z7701 u108 108),(R u1 Z827 1)⟩,⟨Z1768,(R Z5504 u117 117),Z1768,Z1768⟩,⟨(R u121 Z2542 121),Z5962,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z6706,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z6894 u99 99),Z88⟩,⟨Z1108,(R (R Z5231 u93 93) u117 117),Z1108,Z1108⟩,⟨(R Z1975 u118 118),(R Z5597 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6176 u16 16),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4415 u93 93),(R Z7163 u108 108),(R u71 Z361 71)⟩,⟨(R u92 Z1326 92),(R Z5332 u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2180,Z5693,Z2180,Z2180⟩,⟨(R u126 Z3209 126),Z6378,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z605,(R (R Z4700 u56 56) u120 120),(R (R Z7457 u16 16) u108 108),Z605⟩,⟨(R u92 Z1638 92),(R Z5429 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2405,(R (R Z5804 u56 56) u120 120),Z2405,Z2405⟩,⟨Z3500,Z6580,Z3500,Z3500⟩⟩,⟨⟨Z897,(R (R (R Z4988 u56 56) u78 78) u120 120),(R Z7791 u108 108),Z897⟩,⟨Z1823,(R (R Z5520 u93 93) u127 127),Z1823,Z1823⟩,⟨(R Z2608 u118 118),(R Z6004 u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3713,Z6748,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,(R Z6967 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5266,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5616 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z6232,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4478,Z7225,(R u65 Z418 65)⟩,⟨Z1387,(R (R Z5360 u56 56) u120 120),Z1387,Z1387⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5729 u56 56) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3325,Z6416,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4730 u127 127),(R (R Z7484 u16 16) u108 108),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1706 u99 99),(R Z5453 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2434,(R (R Z5829 u56 56) u120 120),Z2434,Z2434⟩,⟨Z3563,(R Z6632 u99 99),Z3563,Z3563⟩⟩,⟨⟨Z943,(R Z5014 u78 78),(R Z7822 u99 99),Z943⟩,⟨Z1844,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1844,Z1844⟩,⟨Z2657,Z6040,Z2657,Z2657⟩,⟨Z3763,(R (R Z6789 u16 16) u108 108),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R Z6802 u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R Z5019 u78 78),(R (R Z7828 u99 99) u108 108),(R u84 Z952 84)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5544 u93 93),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2664 u99 99),Z6052,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4274,Z6990,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z5626,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z6252,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,Z7263,(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5369 u117 117),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2243,(R Z5737 u127 127),Z2243,Z2243⟩,⟨Z3333,Z6426,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R Z4937 u78 78),(R Z7535 u108 108),(R u7 Z720 7)⟩,⟨Z1726,Z5465,Z1726,Z1726⟩,⟨(R Z2451 u127 127),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3572,(R Z6642 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z6854,(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1898,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1898,Z1898⟩,⟨(R u84 Z2708 84),Z6100,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z311 7),Z4334,Z7054,(R u7 Z311 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5294 u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2081 u120 120),(R (R Z5649 u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3033 57),(R Z6308 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4590,(R (R Z7300 u16 16) u99 99),(R Z491 u78 78)⟩,⟨Z1553,(R (R Z5394 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2259,(R Z5760 u127 127),Z2259,Z2259⟩,⟨Z3385,Z6472,Z3385,Z3385⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4956 u78 78),(R Z7627 u108 108),(R (R Z805 u76 76) u78 78)⟩,⟨Z1755,(R Z5490 u117 117),Z1755,Z1755⟩,⟨(R Z2502 u108 108),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3616,Z6682,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4060 u78 78),Z6881,(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5205 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u54 Z1940 54),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2825,(R Z6144 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R Z4396 u93 93),(R Z7124 u108 108),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),Z5314,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,Z5678,Z2131,Z2131⟩,⟨(R u92 Z3115 92),Z6352,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z545,Z4666,(R Z7406 u16 16),Z545⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5417 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2347,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2347,Z2347⟩,⟨Z3447,Z6514,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R Z7727 u108 108),(R u65 Z849 65)⟩,⟨Z1782,(R Z5509 u93 93),Z1782,Z1782⟩,⟨Z2564,Z5974,Z2564,Z2564⟩,⟨Z3665,(R Z6716 u16 16),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4196,Z6899,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5244 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1986 7),Z5603,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6192,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4420 u93 93) u127 127),(R Z7184 u108 108),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),Z5342,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2188 u108 108),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6390,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z618,(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7466 u16 16),Z618⟩,⟨(R u92 Z1651 92),Z5436,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2413,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2413,Z2413⟩,⟨Z3517,Z6596,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z906 84),(R Z4995 u78 78),(R (R Z7799 u99 99) u108 108),(R u84 Z906 84)⟩,⟨Z1828,(R Z5527 u93 93),Z1828,Z1828⟩,⟨Z2614,(R Z6014 u108 108),Z2614,Z2614⟩,⟨Z3735,Z6758,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,Z6813,(R u1 Z15 1)⟩,⟨(R u84 Z1000 84),(R Z5023 u78 78),(R Z7832 u99 99),(R u84 Z1000 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5550 u93 93) u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2669,Z6068,Z2669,Z2669⟩⟩,⟨⟨Z268,Z4290,(R Z7027 u108 108),Z268⟩,⟨(R u71 Z1169 71),(R Z5276 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2055 u56 56),Z5632,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6272,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4542 u56 56) u120 120),(R Z7275 u99 99),Z450⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5374,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2247,(R Z5742 u127 127),Z2247,Z2247⟩,⟨Z3351,(R Z6434 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),(R Z4941 u78 78),(R Z7561 u108 108),(R u71 Z733 71)⟩,⟨Z1739,Z5473,Z1739,Z1739⟩,⟨Z2459,Z5841,Z2459,Z2459⟩,⟨Z3589,(R Z6650 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z6861,(R u65 Z31 65)⟩,⟨Z1023,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1023,Z1023⟩,⟨Z1919,(R Z5570 u93 93),Z1919,Z1919⟩,⟨(R u54 Z2723 54),(R Z6110 u16 16),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4354 u117 117),(R Z7064 u108 108),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2089 57),(R Z5659 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R (R Z6324 u16 16) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4610 u56 56) u120 120),Z7320,(R u12 Z497 12)⟩,⟨Z1560,(R (R Z5400 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2295,(R Z5767 u127 127),Z2295,Z2295⟩,⟨Z3422,Z6484,Z3422,Z3422⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4962 u78 78) u117 117),Z7631,(R Z809 u76 76)⟩,⟨Z1759,(R Z5495 u117 117),Z1759,Z1759⟩,⟨(R Z2506 u108 108),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3632,(R Z6692 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4078 u78 78),(R Z6886 u16 16),(R u65 Z65 65)⟩,⟨(R u54 Z1083 54),Z5216,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1957,Z5588,Z1957,Z1957⟩,⟨Z2839,(R Z6154 u108 108),Z2839,Z2839⟩⟩,⟨⟨Z334,(R (R Z4408 u93 93) u117 117),(R Z7145 u99 99),Z334⟩,⟨Z1296,(R Z5323 u117 117),Z1296,Z1296⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5684 u56 56) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),Z6360,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4682 u56 56) u120 120),(R (R Z7419 u16 16) u108 108),(R u12 Z561 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5422 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),(R (R Z5793 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,Z6524,Z3456,Z3456⟩⟩,⟨⟨Z864,(R Z4980 u78 78),(R Z7777 u99 99),Z864⟩,⟨Z1790,(R Z5513 u93 93),Z1790,Z1790⟩,⟨(R u54 Z2579 54),Z5984,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3689,Z6739,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4220,(R Z6928 u108 108),(R u12 Z156 12)⟩,⟨Z1129,(R Z5254 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z5608,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),(R Z6208 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4455 u117 117),(R (R Z7198 u16 16) u108 108),(R u71 Z370 71)⟩,⟨(R Z1366 u28 28),(R (R Z5349 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2198,Z5710,Z2198,Z2198⟩,⟨(R (R Z3315 u120 120) u127 127),Z6398,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4720 u117 117) u127 127),(R (R Z7471 u16 16) u99 99),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5440 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2423,Z2423⟩,⟨Z3524,Z6612,Z3524,Z3524⟩⟩,⟨⟨Z915,(R (R Z5001 u78 78) u127 127),Z7810,Z915⟩,⟨Z1832,(R Z5532 u93 93),Z1832,Z1832⟩,⟨Z2626,Z6022,Z2626,Z2626⟩,⟨Z3752,(R Z6764 u16 16),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z6817,(R u65 Z19 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5029 u78 78),(R Z7843 u108 108),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1879,(R (R Z5555 u93 93) u117 117),Z1879,Z1879⟩,⟨(R (R Z2691 u20 20) u56 56),Z6078,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z292,Z4306,(R Z7038 u16 16),Z292⟩,⟨(R u71 Z1175 71),(R Z5281 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,(R Z5637 u127 127),Z2067,Z2067⟩,⟨(R u57 Z3019 57),Z6288,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4554,(R Z7283 u108 108),(R u12 Z456 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5379 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2251 12),(R (R Z5749 u117 117) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3359,Z6442,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z4946 u78 78),Z7603,(R u71 Z742 71)⟩,⟨Z1744,(R (R Z5478 u56 56) u120 120),Z1744,Z1744⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5848 u117 117),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3596,(R Z6660 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z6867 u99 99),Z35⟩,⟨Z1046,(R (R Z5050 u78 78) u127 127),Z1046,Z1046⟩,⟨(R Z1923 u117 117),(R Z5575 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2735,Z6122,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4362,Z7083,(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R (R Z5304 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2115 121),Z5666,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u127 127),(R (R Z6334 u16 16) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z519,Z4631,(R Z7349 u108 108),Z519⟩,⟨Z1566,(R (R Z5405 u56 56) u120 120),Z1566,Z1566⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5773 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,Z6492,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4966 u78 78) u93 93),(R (R Z7669 u99 99) u108 108),(R u1 Z817 1)⟩,⟨Z1763,(R (R Z5500 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z5954,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z6700 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4098 u78 78),Z6890,(R u65 Z69 65)⟩,⟨Z1104,(R Z5221 u127 127),Z1104,Z1104⟩,⟨Z1968,(R Z5594 u117 117),Z1968,Z1968⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6166,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7155 u99 99),(R u7 Z340 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5327 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5690 u56 56) u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3203 126),Z6372,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R Z4696 u117 117),(R Z7442 u16 16),Z599⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2402,(R (R Z5799 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3491,Z6532,Z3491,Z3491⟩⟩,⟨⟨(R Z887 u20 20),(R Z4985 u78 78),(R Z7781 u99 99),(R Z887 u20 20)⟩,⟨Z1820,(R (R Z5517 u93 93) u117 117),Z1820,Z1820⟩,⟨Z2596,Z5996,Z2596,Z2596⟩,⟨Z3707,(R Z6744 u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4242 u56 56) u120 120),(R (R Z6942 u16 16) u108 108),(R u84 Z186 84)⟩,⟨(R u7 Z1139 7),Z5262,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),(R Z5613 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2954 121),Z6224,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4466 u127 127),(R Z7220 u99 99),(R u1 Z392 1)⟩,⟨(R u92 Z1375 92),Z5354,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2213,Z5718,Z2213,Z2213⟩,⟨Z3320,Z6406,Z3320,Z3320⟩⟩,⟨⟨Z657,(R (R Z4724 u56 56) u120 120),(R (R Z7479 u16 16) u108 108),Z657⟩,⟨(R u65 Z1695 65),Z5448,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,Z5821,Z2429,Z2429⟩,⟨Z3547,Z6622,Z3547,Z3547⟩⟩,⟨⟨(R Z940 u20 20),(R Z5010 u78 78),(R (R Z7819 u99 99) u108 108),(R Z940 u20 20)⟩,⟨Z1836,(R Z5536 u93 93),Z1836,Z1836⟩,⟨Z2643,Z6030,Z2643,Z2643⟩,⟨Z3759,(R (R Z6786 u16 16) u99 99),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R Z6849 u99 99),(R u65 Z23 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5035 u78 78) u127 127),(R Z7850 u108 108),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1893,(R Z5559 u93 93),Z1893,Z1893⟩,⟨(R u84 Z2701 84),(R Z6088 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4312 u127 127),(R Z7046 u99 99),(R Z297 u78 78)⟩,⟨(R Z1203 u20 20),Z5286,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2077 u120 120),(R (R Z5644 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3029 57),(R Z6298 u16 16),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z4579 u56 56) u120 120),Z7292,(R (R Z487 u76 76) u78 78)⟩,⟨(R u126 Z1539 126),(R (R Z5387 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u12 Z2255 12),Z5754,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3378,Z6452,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4951 u78 78) u127 127),(R (R Z7614 u99 99) u108 108),(R u71 Z749 71)⟩,⟨Z1751,Z5483,Z1751,Z1751⟩,⟨Z2490,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2490,Z2490⟩,⟨Z3611,Z6672,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3899 u78 78),Z6876,(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5056 u78 78) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1928,(R (R Z5580 u93 93) u127 127),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6134,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4384 u93 93),(R Z7103 u108 108),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5671 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6342 u16 16),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4645 u127 127),(R Z7388 u108 108),(R Z540 u76 76)⟩,⟨Z1578,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1578,Z1578⟩,⟨Z2342,(R (R Z5780 u56 56) u120 120),Z2342,Z2342⟩,⟨Z3441,(R Z6506 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4971 u78 78) u93 93),(R Z7713 u99 99),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5505 u117 117) u127 127),Z1770,Z1770⟩,⟨(R u121 Z2547 121),Z5964,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z6708,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4111 u56 56) u78 78) u120 120),Z6895,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1110,Z1110⟩,⟨(R Z1976 u118 118),Z5598,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6180,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4416 u93 93),(R Z7167 u108 108),(R u71 Z362 71)⟩,⟨(R u92 Z1328 92),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R Z2183 u108 108),(R Z5694 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6380,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z606,Z4702,(R Z7458 u16 16),Z606⟩,⟨(R u92 Z1639 92),(R (R Z5430 u93 93) u127 127),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2406,(R Z5806 u127 127),Z2406,Z2406⟩,⟨Z3501,Z6584,Z3501,Z3501⟩⟩,⟨⟨(R u84 Z901 84),(R Z4989 u78 78),(R Z7792 u108 108),(R u84 Z901 84)⟩,⟨Z1824,(R Z5522 u93 93),Z1824,Z1824⟩,⟨Z2610,Z6006,Z2610,Z2610⟩,⟨Z3715,(R Z6749 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4256,Z6971,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5267 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z5619,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2958 121),(R Z6236 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4486,(R Z7244 u108 108),(R u65 Z421 65)⟩,⟨Z1393,Z5361,Z1393,Z1393⟩,⟨(R Z2238 u108 108),(R Z5731 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3326,Z6418,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4732 u127 127),(R (R Z7485 u16 16) u108 108),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1712,Z5457,Z1712,Z1712⟩,⟨Z2438,(R Z5831 u127 127),Z2438,Z2438⟩,⟨Z3564,(R Z6634 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u84 Z945 84),(R Z5015 u78 78),(R (R Z7823 u99 99) u108 108),(R u84 Z945 84)⟩,⟨Z1856,(R Z5540 u93 93),Z1856,Z1856⟩,⟨(R Z2660 u99 99),(R Z6044 u16 16),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3764,(R Z6790 u16 16),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38423 ok38423)
