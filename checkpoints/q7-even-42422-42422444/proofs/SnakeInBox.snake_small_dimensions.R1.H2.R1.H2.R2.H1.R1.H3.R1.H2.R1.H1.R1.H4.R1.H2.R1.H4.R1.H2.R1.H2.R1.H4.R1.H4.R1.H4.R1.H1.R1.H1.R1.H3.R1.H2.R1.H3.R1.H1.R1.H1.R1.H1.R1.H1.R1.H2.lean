import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s18226 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116553870213164) (lf 155653) (lf 155653)) (node (lf 7010591510958326464662) (lf 16443179112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 140202699579599) (lf 3506553)) (node (node (lf 1695879) (lf 1116992771199598646) (lf 1695879) (lf 1695879)) (node (lf 125907840311491) (lf 9127657480) (lf 125907840311491) (lf 125907840311491)) (lf 7181459499) (lf 981886982408585274)) (node (node (lf 720660063086346376) (lf 1144050653250650176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 120410282221763) (lf 10738270240) (lf 120410282221763) (lf 120410282221763)) (lf 2039929) (lf 963853888912719896)) (node (node (lf 10847144912193109417990) (lf 16442884116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14430150867) (lf 3227943) (lf 15033172032))) (node (node (node (lf 1597603) (lf 1035944469373550636) (lf 1597603) (lf 1597603)) (node (lf 1414164371814629418) (lf 16845946950) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123709958095056) (lf 83571943931928)) (node (node (lf 14161191059) (lf 9371972910223507357750) (lf 14161191059) (lf 14161191059)) (node (lf 56630687899719) (lf 82473304375316) (lf 56630687899719) (lf 56630687899719)) (lf 17114718415) (lf 1026930675263766600)) (node (node (lf 2214846487) (lf 1117004865827848268) (lf 2214846487) (lf 2214846487)) (node (lf 990906280989769924) (lf 107764488405060) (lf 990906280989769924) (lf 990906280989769924)) (lf 137455329837244) (lf 9371900836136794882072)) (node (node (lf 90067113590792198824411146) (lf 1130491477735243802) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1098999269653364932) (lf 3350935) (lf 126457528238156))) (node (node (node (lf 11074183301) (lf 963869282075672628) (lf 11074183301) (lf 11074183301)) (node (lf 69823350956087) (lf 1130534363252768862) (lf 69823350956087) (lf 69823350956087)) (lf 57731139018789) (lf 1105984)) (node (node (lf 954846693886673028) (lf 8486484160886587736122) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8486466157489772093574) (lf 855785094336987158) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2056419) (lf 1035945571099918422)) (node (node (lf 15033704600) (lf 1008926170412744794) (lf 15033704600) (lf 15033704600)) (node (lf 14027448523) (lf 8191291225207982391364) (lf 14027448523) (lf 14027448523)) (lf 3318163) (lf 13690830892)) (node (node (lf 3959857203) (lf 16845635616) (lf 3959857203) (lf 3959857203)) (lf 1108007568553951382) (lf 3539285) (lf 139652607492186))) (node (node (node (lf 9740205143286557491204) (lf 8486529193584326639668) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 5033746499) (lf 90169080578056) (lf 5033746499) (lf 5033746499)) (lf 108203214755541699262988326) (lf 98965106720820)) (node (node (lf 963853893275631750) (lf 1035940071326974016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 114912455598217) (lf 7674728324857902694426) (lf 114912455598217) (lf 114912455598217)) (lf 8523800679) (lf 98966247473176)) (node (node (lf 29140078338083) (lf 1130512367248523272) (lf 29140078338083) (lf 29140078338083)) (lf 12396644407632502259728) (lf 3195157) (lf 136351522422836)) (node (node (lf 169328347742228) (lf 1130534359494672422) (lf 169328347742228) (lf 169328347742228)) (lf 14832804045) (lf 3178857) (lf 1008905279020367916)))) (node (node (node (node (lf 548883) (lf 139646432968748) (lf 548883) (lf 548883)) (node (lf 9076653869361651826838) (lf 16845881406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1144037465621446862) (lf 3416479)) (node (node (lf 2214731785) (lf 918834386655871030) (lf 2214731785) (lf 2214731785)) (node (lf 125908377215173) (lf 7305604284502109274124) (lf 125908377215173) (lf 125908377215173)) (lf 876621) (lf 116557292929088)) (node (node (lf 828750302635262088) (lf 9371927884122838220872) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 119860459299010) (lf 855785095410728998) (lf 119860459299010) (lf 119860459299010)) (lf 25233924200) (lf 1116976278525018136)) (node (node (lf 1035927981061849222) (lf 1130488178931875862) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698602707) (lf 3260715) (lf 16643981376))) (node (node (node (lf 1409359877) (lf 123152416636972) (lf 1409359877) (lf 1409359877)) (node (lf 103916399583387) (lf 1130517869235929162) (lf 103916399583387) (lf 103916399583387)) (lf 123709823778976) (lf 981868290710913048)) (node (node (lf 1220629) (lf 9372062982216054931510) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 12349243412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1949904) (lf 1144024265575612488)) (node (node (lf 4228112411) (lf 8412679184486756958292) (lf 4228112411) (lf 4228112411)) (node (lf 990906280989720716) (lf 13960151120) (lf 990906280989720716) (lf 990906280989720716)) (lf 1720444884563509310) (lf 9371909843336049639448)) (node (node (lf 1400994) (lf 138001058578458) (lf 1400994) (lf 1400994)) (lf 1761367) (lf 3506497) (lf 123159530176596))) (node (node (node (lf 73735) (lf 7896107282434980642868) (lf 73735) (lf 73735)) (node (lf 140200551866551) (lf 81372987424776) (lf 140200551866551) (lf 140200551866551)) (lf 134155788370084) (lf 15301640199)) (node (node (lf 954862087250813060) (lf 1008908578226700346) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 57729259987013) (lf 855766399552307222) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 119855827992666)) (node (node (lf 2617548835) (lf 8486529217773582450784) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 111063962566726) (lf 13893198023) (lf 13893198023)) (lf 3383707) (lf 15033172012)) (node (node (lf 12282405043) (lf 1130496975964553252) (lf 12282405043) (lf 12282405043)) (lf 1794139) (lf 3490135) (lf 136354475212896))) (node (node (node (lf 106507) (lf 7896044233139708969014) (lf 106507) (lf 106507)) (node (lf 14161584323) (lf 12349145096) (lf 14161584323) (lf 14161584323)) (lf 1108016365720846534) (lf 1026919680147488820)) (node (node (lf 1253401) (lf 1026938369496236096) (lf 1253401) (lf 1253401)) (node (lf 110514207752328) (lf 828753601639006240) (lf 110514207752328) (lf 110514207752328)) (lf 7986798647) (lf 109961363914776)) (node (node (lf 12148056227) (lf 16845438984) (lf 12148056227) (lf 12148056227)) (lf 15101206735) (lf 3227927) (lf 125356540198966)) (node (node (lf 9002839869819446395028) (lf 1130514568553513002) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 69825498701911) (lf 3309935) (lf 100059853537324)))) (node (node (node (node (lf 1204357) (lf 963882476215304236) (lf 1204357) (lf 1204357)) (node (lf 12416639129) (lf 1103490773510832196) (lf 12416639129) (lf 12416639129)) (lf 193520556818512) (lf 3441023)) (node (node (lf 1543675923) (lf 8043744286519220420662) (lf 1543675923) (lf 1543675923)) (node (lf 117111747289221) (lf 12349177868) (lf 117111747289221) (lf 117111747289221)) (lf 630829) (lf 126452897726528)) (node (node (lf 10404368998033136959498) (lf 954875278302806092) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 44535388921869) (lf 122056931524646) (lf 44535388921869) (lf 44535388921869)) (lf 16712106168) (lf 8486322012608304431128)) (node (node (lf 1368201) (lf 1130507970141470742) (lf 1368201) (lf 1368201)) (lf 14698569875) (lf 3506485) (lf 117661166649416))) (node (node (node (lf 2483200005) (lf 126450951569452) (lf 2483200005) (lf 2483200005)) (node (lf 9224218816401005428890) (lf 1130534361910591562) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15504023779) (lf 1035911486239457304)) (node (node (lf 99516071190675) (lf 8043681238323460374586) (lf 99516071190675) (lf 99516071190675)) (node (lf 118211393167559) (lf 114359142055956) (lf 118211393167559) (lf 118211393167559)) (lf 679987) (lf 1008922873824018516)) (node (node (lf 6375858207) (lf 9150611997831264501844) (lf 6375858207) (lf 6375858207)) (node (lf 6376005711) (lf 108864402407486) (lf 6376005711) (lf 6376005711)) (lf 1148555360443547838) (lf 9371972893730832941080)) (node (node (lf 3154468903) (lf 16845586458) (lf 3154468903) (lf 3154468903)) (lf 12618104422856248672326) (lf 3211591) (lf 136353669906516))) (node (node (node (lf 1122439) (lf 7896125296833490157620) (lf 1122439) (lf 1122439)) (node (lf 17047216310) (lf 7674539163777948139528) (lf 17047216310) (lf 17047216310)) (lf 61029942616135) (lf 1106026)) (node (node (lf 84023517438318590189256710) (lf 1035930175990972474) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57729259986953) (lf 8191246163922941165590) (lf 57729259986953) (lf 57729259986953)) (lf 2007269) (lf 1117015861950873696)) (node (node (lf 6644097059) (lf 1117019159479009382) (lf 6644097059) (lf 6644097059)) (node (lf 16040714439) (lf 130855172161606) (lf 16040714439) (lf 16040714439)) (lf 3326217) (lf 16643981356)) (node (node (lf 12282388643) (lf 1130534359360454692) (lf 12282388643) (lf 12282388643)) (lf 9224371956933029675210) (lf 3375457) (lf 139653278580836))) (node (node (node (lf 24740152582149) (lf 9150422830154240180278) (lf 24740152582149) (lf 24740152582149)) (node (lf 15235342531) (lf 8191237149027105013768) (lf 15235342531) (lf 15235342531)) (lf 1108016365720617126) (lf 100064618348598)) (node (node (lf 18143619751945) (lf 1144034160575987776) (lf 18143619751945) (lf 18143619751945)) (node (lf 50033081294923) (lf 7305793446681575456800) (lf 50033081294923) (lf 50033081294923)) (lf 16712130775) (lf 119856968712216)) (node (node (lf 15369281669) (lf 1130534357481406472) (lf 15369281669) (lf 15369281669)) (lf 15101206729) (lf 3162395) (lf 125356808634426)) (node (node (lf 34638307581975) (lf 138000118644778) (lf 34638307581975) (lf 34638307581975)) (lf 123710025195735) (lf 3424627) (lf 1026920777309929516)))) (node (node (node (node (lf 1335431) (lf 1117004865827602476) (lf 1335431) (lf 1335431)) (node (lf 16711622809) (lf 138001863475268) (lf 16711622809) (lf 16711622809)) (lf 193520556703776) (lf 10201653272)) (node (node (lf 5570256915) (lf 9371927874227233570870) (lf 5570256915) (lf 5570256915)) (node (lf 8412634141899923931268) (lf 108861046964236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438291535) (lf 918844284206678088)) (node (node (lf 14631002258) (lf 1026932872340865100) (lf 14631002258) (lf 14631002258)) (node (lf 112713566560397) (lf 891817192172601406) (lf 112713566560397) (lf 112713566560397)) (lf 2056413) (lf 8412616101106624823320)) (node (node (lf 1515657) (lf 1130517865746268182) (lf 1515657) (lf 1515657)) (lf 1531270608053633044) (lf 3424567) (lf 136352864600136))) (node (node (node (lf 13221568645) (lf 7379535397975390371892) (lf 13221568645) (lf 13221568645)) (node (lf 1564735) (lf 16846143582) (lf 1564735) (lf 1564735)) (lf 15504007331) (lf 1105964)) (node (node (lf 117108257235077) (lf 8043744288718243676218) (lf 117108257235077) (lf 117108257235077)) (node (lf 127008023109831) (lf 828750302432985110) (lf 127008023109831) (lf 127008023109831)) (lf 2056439) (lf 1144030862645379156)) (node (node (lf 10625756950164884619280) (lf 9371972927815693402198) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7449731147) (lf 108864805060676) (lf 7449731147) (lf 7449731147)) (lf 3195139) (lf 12214255660)) (node (node (lf 7449468967) (lf 1130496975696117792) (lf 7449468967) (lf 7449468967)) (lf 103367511432038389123694614) (lf 3195211) (lf 14362165334))) (node (node (node (lf 1122313) (lf 8412679166894570913844) (lf 1122313) (lf 1122313)) (node (lf 21475368992) (lf 7305631303900850290696) (lf 21475368992) (lf 21475368992)) (lf 61029808136231) (lf 98965106622508)) (node (node (lf 118207768879251) (lf 963880277192015936) (lf 118207768879251) (lf 118207768879251)) (node (lf 57729796874249) (lf 720660609754202138) (lf 57729796874249) (lf 57729796874249)) (lf 8523817079) (lf 1117019160485757030)) (node (node (lf 11476983971) (lf 1130494775062216712) (lf 11476983971) (lf 11476983971)) (node (lf 53331750395977) (lf 13959495760) (lf 53331750395977) (lf 53331750395977)) (lf 3162383) (lf 123157382692916)) (node (node (lf 1482805) (lf 1130514568285077542) (lf 1482805) (lf 1482805)) (lf 14832853205) (lf 3514795) (lf 17046683754))) (node (node (node (lf 13691363460) (lf 981884780365217846) (lf 13691363460) (lf 13691363460)) (node (lf 55531042054213) (lf 909801898499457032) (lf 55531042054213) (lf 55531042054213)) (lf 66527500755017) (lf 1026920779659116598)) (node (node (lf 84122774184073) (lf 125351439925312) (lf 84122774184073) (lf 84122774184073)) (node (lf 99740291179273090748661770) (lf 891800694129475616) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114783927) (lf 136349643374616)) (node (node (lf 56628540203047) (lf 1130512367516958732) (lf 56628540203047) (lf 56628540203047)) (lf 6107603027) (lf 3244321) (lf 13690830912)) (node (node (lf 105015777091735) (lf 138002669437008) (lf 105015777091735) (lf 105015777091735)) (lf 140202833862863) (lf 3408249) (lf 102258876825644))))) (node (node (node (node (node (lf 286725) (lf 117653516058668) (lf 286725) (lf 286725)) (node (lf 9076653869361651925158) (lf 1130512370872401982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008928926708973774) (lf 3539321)) (node (node (lf 1687686) (lf 900819988146356278) (lf 1687686) (lf 1687686)) (node (lf 125908377182403) (lf 130851011411976) (lf 125908377182403) (lf 125908377182403)) (lf 7181262891) (lf 102263641948218)) (node (node (lf 828750302635278484) (lf 8265105225299742343240) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 981897982156300482) (lf 999887085186564128) (lf 981897982156300482) (lf 981897982156300482)) (lf 206716307161192) (lf 981868287690637336)) (node (node (lf 88859811120685952352403462) (lf 134700107366420) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14698586323) (lf 3260711) (lf 15301640256))) (node (node (node (lf 873787397950718084) (lf 116555346772012) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1414164371814629402) (lf 1130525565549002822) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123709958095008) (lf 900803497418096664)) (node (node (lf 10403111059) (lf 1035927976967716918) (lf 10403111059) (lf 10403111059)) (node (lf 56630687883331) (lf 828750302298767380) (lf 56630687883331) (lf 56630687883331)) (lf 140203773452495) (lf 1035937874518523976)) (node (node (lf 4228128799) (lf 1144026463994724428) (lf 4228128799) (lf 4228128799)) (node (lf 936861435992506508) (lf 13289062470) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826438225983) (lf 8265105198911463276568)) (node (node (lf 90068884478223274941366282) (lf 1130493676758532122) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1098999269653364884) (lf 3375425) (lf 13691076684))) (node (node (node (lf 13221666949) (lf 1008905279020466228) (lf 13221666949) (lf 13221666949)) (node (lf 69823350956079) (lf 138004682096744) (lf 69823350956079) (lf 69823350956079)) (lf 6778560549) (lf 14228185172)) (node (node (lf 954862087250813074) (lf 981886980462428218) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8486466157489704943750) (lf 12349259798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2056403) (lf 1117010364392734806)) (node (node (lf 1835169) (lf 1035947768177016922) (lf 1835169) (lf 1835169)) (node (lf 14027448519) (lf 122058944790596) (lf 14027448519) (lf 14027448519)) (lf 3449251) (lf 14227767340)) (node (node (lf 3557187619) (lf 1130525562998865952) (lf 3557187619) (lf 3557187619)) (lf 1108003719927611542) (lf 3359063) (lf 125359358771296))) (node (node (node (lf 10268778629) (lf 1026919678201331764) (lf 10268778629) (lf 10268778629)) (node (lf 6644392003) (lf 828753600028393480) (lf 6644392003) (lf 6644392003)) (lf 131407143526599) (lf 900818890580885556)) (node (node (lf 7896026202252887867526) (lf 112157300195392) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 114362699792580) (lf 882790196339834906) (lf 114362699792580) (lf 114362699792580)) (lf 8523800663) (lf 100065759117336)) (node (node (lf 29140078338053) (lf 1130514566271811592) (lf 29140078338053) (lf 29140078338053)) (lf 14027448525) (lf 3227925) (lf 12214337590)) (node (node (lf 103916265447573) (lf 138001058709546) (lf 103916265447573) (lf 103916265447573)) (lf 1826911) (lf 3211625) (lf 1035926877187244076)))) (node (node (node (node (lf 548899) (lf 954873077803057196) (lf 548899) (lf 548899)) (node (lf 9076653868811560468630) (lf 1130525565012131902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1144036915530088654) (lf 3359103)) (node (node (lf 5435957257) (lf 9371864823832450269238) (lf 5435957257) (lf 5435957257)) (node (lf 117111478853765) (lf 7305658327697637818380) (lf 117111478853765) (lf 117111478853765)) (lf 876589) (lf 117656804573248)) (node (node (lf 1269787) (lf 1008916274808094792) (lf 1269787) (lf 1269787)) (node (lf 119860593516738) (lf 12349390886) (lf 119860593516738) (lf 119860593516738)) (lf 16712122612) (lf 1143997876691894296)) (node (node (lf 1368229) (lf 1130491477466808342) (lf 1368229) (lf 1368229)) (lf 14430134467) (lf 3375413) (lf 17046683712))) (node (node (node (lf 2483101701) (lf 125351439925292) (lf 2483101701) (lf 2483101701)) (node (lf 9224227824150620029098) (lf 16845979722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1859683) (lf 1008889888475185176)) (node (node (lf 46732801155093) (lf 981886979388473402) (lf 46732801155093) (lf 46732801155093)) (node (lf 98531217821735768226848774) (lf 101165002719252) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 974931) (lf 963882479503720524)) (node (node (lf 6375596059) (lf 9371909876321398472788) (lf 6375596059) (lf 6375596059)) (node (lf 1695823) (lf 14899675230) (lf 1695823) (lf 1695823)) (lf 140203773386943) (lf 8412724187497681911832)) (node (node (lf 1523883) (lf 1130507970409906202) (lf 1523883) (lf 1523883)) (lf 52232641470487) (lf 3522881) (lf 125358553464916))) (node (node (node (lf 188423) (lf 8265042163909842763828) (lf 188423) (lf 188423)) (node (lf 12819316918) (lf 828744803935240200) (lf 12819316918) (lf 12819316918)) (lf 1099004218327990436) (lf 15301927012)) (node (node (lf 1237015) (lf 9371954898024021098554) (lf 1237015) (lf 1237015)) (node (lf 40136939708425) (lf 7305793441184017317910) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 1117012563415990362)) (node (node (lf 2885984291) (lf 9371981942711529554020) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 114362497499206) (lf 14966972619) (lf 14966972619)) (lf 3178761) (lf 15301640236)) (node (node (lf 12550840499) (lf 1130507971080994852) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 3391835) (lf 139653010145376))) (node (node (node (lf 221195) (lf 8043618185729653817398) (lf 221195) (lf 221195)) (node (lf 15235326147) (lf 104462731952136) (lf 15235326147) (lf 15235326147)) (lf 1108016365720846502) (lf 1035926879402246196)) (node (node (lf 18143619768341) (lf 117654858416192) (lf 18143619768341) (lf 18143619768341)) (node (lf 114362699792520) (lf 91270202834976) (lf 114362699792520) (lf 114362699792520)) (lf 7986667575) (lf 112160387203096)) (node (node (lf 15369281699) (lf 1130525561388253192) (lf 15369281699) (lf 15369281699)) (lf 123709085556937) (lf 3277079) (lf 12214681654)) (node (node (lf 9002857884217955877012) (lf 1130517867088445482) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 69825498701903) (lf 3482023) (lf 900819985864507436)))) (node (node (node (node (lf 1335429) (lf 1008918473160097836) (lf 1335429) (lf 1335429)) (node (lf 16711622839) (lf 1130512371275055172) (lf 16711622839) (lf 16711622839)) (lf 193520556818464) (lf 3506559)) (node (node (lf 1812111379) (lf 8412679167994082541622) (lf 1812111379) (lf 1812111379)) (node (lf 125907840311429) (lf 101164465848332) (lf 125907840311429) (lf 125907840311429)) (lf 1957999) (lf 9060565056)) (node (node (lf 85232590957989897410068490) (lf 8412679180088710447180) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5167996941) (lf 11140923430) (lf 5167996941) (lf 5167996941)) (lf 2089211) (lf 954846689523925016)) (node (node (lf 1515685) (lf 1103490770423824406) (lf 1515685) (lf 1515685)) (lf 1744981) (lf 3522869) (lf 119860189937736))) (node (node (node (lf 4630814725) (lf 1117019159478976556) (lf 4630814725) (lf 4630814725)) (node (lf 9224227823600260169882) (lf 1130525566220091472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15369789635) (lf 1116976279532273688)) (node (node (lf 117108257235091) (lf 8486403096093294919738) (lf 117108257235091) (lf 117108257235091)) (node (lf 127007486189767) (lf 122055723565076) (lf 127007486189767) (lf 127007486189767)) (lf 1666396739890462770) (lf 1035944471588290644)) (node (node (lf 1318945) (lf 9371972926716181774420) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 114361960628286) (lf 7449747535) (lf 7449747535)) (lf 1148555359906676926) (lf 1116976278525526040)) (node (node (lf 4228243499) (lf 1130525562596212762) (lf 4228243499) (lf 4228243499)) (lf 12618104422856248672278) (lf 3227975) (lf 139652204838996))) (node (node (node (lf 1237127) (lf 918833287144243252) (lf 1237127) (lf 1237127)) (node (lf 139650796044470) (lf 693629116385280008) (lf 139650796044470) (lf 139650796044470)) (lf 61029942616103) (lf 868363)) (node (node (lf 84023517546408279848181766) (lf 9371981919621785370682) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 57729796874309) (lf 891795196571336726) (lf 57729796874309) (lf 57729796874309)) (lf 2007253) (lf 1144037459715145824)) (node (node (lf 11476967587) (lf 9372063008604333998182) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 999907975907491910) (lf 16040845519) (lf 16040845519)) (lf 3178765) (lf 17046683692)) (node (node (lf 12282388627) (lf 1130496976098770982) (lf 12282388627) (lf 12282388627)) (lf 9224371956933029675162) (lf 3408225) (lf 15435907174))) (node (node (node (lf 9887797105876965343236) (lf 9371783759039157452854) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 14161633475) (lf 108860778528776) (lf 14161633475) (lf 14161633475)) (lf 9076870067985174806694) (lf 900819990092513334)) (node (node (lf 1261025489527685140) (lf 1026943867054456896) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 58829979639883) (lf 882793494874718240) (lf 58829979639883) (lf 58829979639883)) (lf 16712130743) (lf 125354526933016)) (node (node (lf 1026919682161262724) (lf 1130491476795719692) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1008921229322191048) (lf 3195163) (lf 126456320278586)) (node (node (lf 11437512784544503578662) (lf 1130534359763107882) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 140202833862875) (lf 3506547) (lf 1035927976698888236)))) (node (node (node (node (lf 1597575) (lf 1144026463994478636) (lf 1597575) (lf 1597575)) (node (lf 1116994424628740248) (lf 1130514570432561222) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 123710025212113) (lf 810731504870522904)) (node (node (lf 10134659219) (lf 8412724203990356328502) (lf 10134659219) (lf 10134659219)) (node (lf 8412670170696942895236) (lf 891789699013197836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503584176538181550126) (lf 954873081225707592)) (node (node (lf 14631256219) (lf 9150611993433217990732) (lf 14631256219) (lf 14631256219)) (node (lf 121510062301381) (lf 12752191550) (lf 121510062301381) (lf 121510062301381)) (lf 2056381) (lf 7822338305145354944536)) (node (node (lf 101166211170440) (lf 16845553686) (lf 101166211170440) (lf 101166211170440)) (lf 1531270608053633044) (lf 3522871) (lf 139651399532616))) (node (node (node (lf 10000375941) (lf 8412553066105004310580) (lf 10000375941) (lf 10000375941)) (node (lf 35738356244535) (lf 2007144) (lf 35738356244535) (lf 35738356244535)) (lf 1876069) (lf 360459)) (node (node (lf 117110136316053) (lf 8412679170193105797178) (lf 117110136316053) (lf 117110136316053)) (node (lf 7896134315035445444742) (lf 87970996813846) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023651) (lf 981902375571374166)) (node (node (lf 87046201075363972919787536) (lf 1035945569153761366) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6375989319) (lf 7674755369545411149892) (lf 6375989319) (lf 6375989319)) (lf 3227907) (lf 12482723884)) (node (node (lf 7449600047) (lf 1130507970812559392) (lf 7449600047) (lf 7449600047)) (lf 122609976533143) (lf 3178833) (lf 123159932829786))) (node (node (node (lf 9739988966106397196292) (lf 9371909858729212428340) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1597507) (lf 7674566185375712411656) (lf 1597507) (lf 1597507)) (lf 65427854647335) (lf 109960223064108)) (node (node (lf 118209782161559) (lf 981894675969933376) (lf 118209782161559) (lf 118209782161559)) (node (lf 12101532530700077023300) (lf 765696606027989018) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 8121147495) (lf 1144040758250029158)) (node (node (lf 12013887651) (lf 1130496974085505032) (lf 12013887651) (lf 12013887651)) (node (lf 53331750363153) (lf 999913473465630800) (lf 53331750363153) (lf 53331750363153)) (lf 3211535) (lf 125356405981236)) (node (node (lf 169328347856932) (lf 1130517866820010022) (lf 169328347856932) (lf 169328347856932)) (lf 14832853197) (lf 3539297) (lf 900818886352863276))) (node (node (node (lf 13691363460) (lf 1026920777310011446) (lf 13691363460) (lf 13691363460)) (node (lf 117111478853827) (lf 114358336749576) (lf 117111478853827) (lf 117111478853827)) (lf 66527500738633) (lf 1144014369970962486)) (node (node (lf 101715094462613) (lf 1144039658134208576) (lf 101715094462613) (lf 101715094462613)) (node (lf 99740291233317385855918090) (lf 909815092638990368) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16577781975) (lf 139648178307096)) (node (node (lf 10846928735012479320070) (lf 1130517865075179532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5704933443) (lf 3178789) (lf 14227767360)) (node (node (lf 105015642841239) (lf 2007224) (lf 105015642841239) (lf 105015642841239)) (lf 122610245099727) (lf 3424633) (lf 102261695397932))))) (node (node (node (node (node (lf 548869) (lf 125351036977196) (lf 548869) (lf 548869)) (node (lf 9076653869361651925142) (lf 1130514569895690302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1144037465621479638) (lf 3187075)) (node (node (lf 1140957193) (lf 7896125297933001785398) (lf 1140957193) (lf 1140957193)) (node (lf 117111747322053) (lf 999873891047030792) (lf 117111747322053) (lf 117111747322053)) (lf 61030076604459) (lf 1116994971229945914)) (node (node (lf 828746454143238280) (lf 8412679177889687191624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 113263389532354) (lf 108862657576996) (lf 113263389532354) (lf 113263389532354)) (lf 206716307161192) (lf 1026904284635430936)) (node (node (lf 15503646887) (lf 137998642249748) (lf 15503646887) (lf 15503646887)) (lf 14295916739) (lf 3309863) (lf 15435874368))) (node (node (node (lf 1089541) (lf 1026938369496236076) (lf 1089541) (lf 1089541)) (node (lf 1414164371814563866) (lf 138001997692998) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1013431976714698912) (lf 954846692946640920)) (node (node (lf 12013723795) (lf 9371981917422762115126) (lf 12013723795) (lf 12013723795)) (node (lf 56630687948871) (lf 87970862596116) (lf 56630687948871) (lf 56630687948871)) (lf 139654017630414) (lf 109960223342664)) (node (node (lf 6375612447) (lf 8043744303011894837332) (lf 6375612447) (lf 6375612447)) (node (lf 990906280989769868) (lf 13557497930) (lf 990906280989769868) (lf 990906280989769868)) (lf 1720444884563640414) (lf 8412679151501408124952)) (node (node (lf 90068884532267570048622602) (lf 1130494776270176282) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1098995421161226388) (lf 3408193) (lf 139651667968076))) (node (node (node (lf 13221798021) (lf 1026919677798383668) (lf 13221798021) (lf 13221798021)) (node (lf 69823350956063) (lf 76974940848136) (lf 69823350956063) (lf 69823350956063)) (lf 125909316706469) (lf 14362402902)) (node (node (lf 7822230218758660702340) (lf 9150566947541339553850) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1646665) (lf 101165136936982) (lf 1646665) (lf 1646665)) (lf 2056371) (lf 1144031962157006934)) (node (node (lf 15033704600) (lf 9371981937213971415130) (lf 15033704600) (lf 15033704600)) (node (lf 14966989007) (lf 13154189380) (lf 14966989007) (lf 14966989007)) (lf 3514795) (lf 14362001452)) (node (node (lf 3557187603) (lf 134700912672800) (lf 3557187603) (lf 3557187603)) (lf 1108007568553853078) (lf 3408215) (lf 126458870415456))) (node (node (node (lf 13490135177) (lf 9371972909123995729972) (lf 13490135177) (lf 13490135177)) (node (lf 13356277955) (lf 91268592222216) (lf 13356277955) (lf 13356277955)) (lf 131407143526567) (lf 918833289090400308)) (node (node (lf 963870386017198214) (lf 1026937269984591936) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 936859236700815496) (lf 936833391868379162) (lf 936859236700815496) (lf 936859236700815496)) (lf 8523800631) (lf 102264782405656)) (node (node (lf 55528894341157) (lf 1130517864806744072) (lf 55528894341157) (lf 55528894341157)) (lf 123709085573321) (lf 3162391) (lf 116560447045686)) (node (node (lf 9002857885867424759972) (lf 1130507971483648042) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690034775) (lf 3342697) (lf 98963160465452)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002666804314156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416639157) (lf 138001460822078) (lf 12416639157) (lf 12416639157)) (lf 1843297) (lf 3383707)) (node (node (lf 5436088337) (lf 7896161326730020814902) (lf 5436088337) (lf 5436088337)) (node (lf 125907571875973) (lf 7305676342096147333132) (lf 125907571875973) (lf 125907571875973)) (lf 827469) (lf 119855827861568)) (node (node (lf 50031738740763) (lf 1117002666804592712) (lf 50031738740763) (lf 50031738740763)) (node (lf 1679437) (lf 104464745218086) (lf 1679437) (lf 1679437)) (lf 136905708437688) (lf 7527091320773662916632)) (node (node (lf 11208532105) (lf 1130496975025029142) (lf 11208532105) (lf 11208532105)) (lf 14430134419) (lf 3391797) (lf 112163608428616))) (node (node (node (lf 4630585349) (lf 1117018059967332396) (lf 4630585349) (lf 4630585349)) (node (lf 9224227824150620029082) (lf 1130525565817438282) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6913040483) (lf 1026904286984699928)) (node (node (lf 46732801122309) (lf 102261695447098) (lf 46732801122309) (lf 46732801122309)) (node (lf 98531217821735768159698950) (lf 107762072190996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974899) (lf 1117004866834595916)) (node (node (lf 4228112407) (lf 8265123246295321624660) (lf 4228112407) (lf 4228112407)) (node (lf 5436465227) (lf 1507432) (lf 5436465227) (lf 5436465227)) (lf 1148555360443678942) (lf 9371954879332323426328)) (node (node (lf 12483649698) (lf 1130514567479771162) (lf 12483649698) (lf 12483649698)) (lf 47834326425623) (lf 3547567) (lf 126458065109076))) (node (node (node (lf 319495) (lf 8412616116499787612212) (lf 319495) (lf 319495)) (node (lf 139650796044470) (lf 82472499068936) (lf 139650796044470) (lf 139650796044470)) (lf 134155788124324) (lf 15301640203)) (node (node (lf 47832447000599) (lf 1026922976736215098) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729796874311) (lf 107762206408726) (lf 57729796874311) (lf 57729796874311)) (lf 9224480056518695862450) (lf 1144034161180262490)) (node (node (lf 2886000675) (lf 1117018059967381604) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 122059079008326) (lf 16040714443) (lf 16040714443)) (lf 3211529) (lf 15435874348)) (node (node (lf 12148170899) (lf 1130514568150859812) (lf 12148170899) (lf 12148170899)) (lf 1558297154224275530) (lf 3211615) (lf 15301689444))) (node (node (node (lf 352267) (lf 8486340043499488362550) (lf 352267) (lf 352267)) (node (lf 13624729795) (lf 7453367386077380771848) (lf 13624729795) (lf 13624729795)) (lf 1071983720075411622) (lf 837769590141796359)) (node (node (lf 13745439023113) (lf 1026940568519524416) (lf 13745439023113) (lf 13745439023113)) (node (lf 114362699776136) (lf 12349341728) (lf 114362699776136) (lf 114362699776136)) (lf 17114800375) (lf 116558433779736)) (node (node (lf 12148056197) (lf 134699302060040) (lf 12148056197) (lf 12148056197)) (lf 14027432137) (lf 3293463) (lf 109963645616186)) (node (node (lf 1499191) (lf 16845717546) (lf 1499191) (lf 1499191)) (lf 69825364451415) (lf 3359091) (lf 918834384642424876)))) (node (node (node (node (lf 1597573) (lf 1026932871938015276) (lf 1597573) (lf 1597573)) (node (lf 12416622745) (lf 16443277380) (lf 12416622745) (lf 12416622745)) (lf 1585320401457250336) (lf 3539327)) (node (node (lf 1812127763) (lf 8486466144289054965814) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182341) (lf 7305793435686459179020) (lf 125908377182341) (lf 125908377182341)) (lf 69826438324327) (lf 136348502523968)) (node (node (lf 120409073868947) (lf 9371909871923351961676) (lf 120409073868947) (lf 120409073868947)) (node (lf 114912724082885) (lf 12349423658) (lf 114912724082885) (lf 114912724082885)) (lf 2056411) (lf 1026904284635594776)) (node (node (lf 1351817) (lf 1130512368188047382) (lf 1351817) (lf 1351817)) (lf 186922681647172) (lf 3359031) (lf 123158724870216))) (node (node (node (lf 9463472261) (lf 136347495776300) (lf 9463472261) (lf 9463472261)) (node (lf 12685107381) (lf 138002668781648) (lf 12685107381) (lf 12685107381)) (lf 15369789603) (lf 1143997877296545816)) (node (node (lf 117110136283283) (lf 8486421110491804434490) (lf 117110136283283) (lf 117110136283283)) (node (lf 127008023060679) (lf 9932963860) (lf 127008023060679) (lf 127008023060679)) (lf 2056437) (lf 116557293109332)) (node (node (lf 53330676293657) (lf 8412697199984778100822) (lf 53330676293657) (lf 53330676293657)) (node (lf 5302214727) (lf 122058542137406) (lf 5302214727) (lf 5302214727)) (lf 3162371) (lf 1143997876692402200)) (node (node (lf 7449468971) (lf 1130534358689366042) (lf 7449468971) (lf 7449468971)) (lf 12618104419007622332438) (lf 3293511) (lf 123159664394326))) (node (node (node (lf 1368199) (lf 954862084163272756) (lf 1368199) (lf 1368199)) (node (lf 21475369022) (lf 828750301493461000) (lf 21475369022) (lf 21475369022)) (lf 57731273252903) (lf 16644104312)) (node (node (lf 84023517546408279781031942) (lf 1144016568390074426) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 44535120437257) (lf 122055857782806) (lf 44535120437257) (lf 44535120437257)) (lf 2007221) (lf 1035953267681312868)) (node (node (lf 12013838499) (lf 1130485978969063432) (lf 12013838499) (lf 12013838499)) (node (lf 8781650092566125297862) (lf 936859780147445834) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195149) (lf 109963242962996)) (node (node (lf 12550824099) (lf 1130507971215212582) (lf 12550824099) (lf 12550824099)) (lf 9224362949183415074970) (lf 3440993) (lf 139653412798566))) (node (node (node (lf 1155204) (lf 918834384642506806) (lf 1155204) (lf 1155204)) (node (lf 15235375299) (lf 7674755336560062316552) (lf 15235375299) (lf 15235375299)) (lf 66527500755045) (lf 918834388602028086)) (node (node (lf 1261021641035644936) (lf 123152416636992) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 58829979607107) (lf 7674737335355692335136) (lf 58829979607107) (lf 58829979607107)) (lf 17114783975) (lf 126454038577176)) (node (node (lf 30239724199971) (lf 1130507969470382092) (lf 30239724199971) (lf 30239724199971)) (lf 1728595) (lf 3244315) (lf 12483117114)) (node (node (lf 11437512784544503578646) (lf 138001461477438) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123710025162959) (lf 3252619) (lf 100062672109612)))) (node (node (node (node (lf 1335443) (lf 963886874261880876) (lf 1335443) (lf 1335443)) (node (lf 1531963) (lf 1130517868967493702) (lf 1531963) (lf 1531963)) (lf 123710025113761) (lf 819738704125280280)) (node (node (lf 10403094675) (lf 8486511180285328752694) (lf 10403094675) (lf 10403094675)) (node (lf 1630279) (lf 9396092940) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 963880280480464968)) (node (node (lf 119859250946194) (lf 9371972922318135263308) (lf 119859250946194) (lf 119859250946194)) (node (lf 114912724033677) (lf 999903583229689918) (lf 114912724033677) (lf 114912724033677)) (lf 2007261) (lf 8265060162915189489688)) (node (node (lf 1400875) (lf 1130525562327777302) (lf 1400875) (lf 1400875)) (lf 186922681532436) (lf 3359035) (lf 117661435084876))) (node (node (node (lf 11074117765) (lf 837768493851426868) (lf 11074117765) (lf 11074117765)) (node (lf 35738356244527) (lf 16846274670) (lf 35738356244527) (lf 35738356244527)) (lf 7047258181) (lf 12080701492)) (node (node (lf 117110136283269) (lf 8265123232001670463546) (lf 117110136283269) (lf 117110136283269)) (node (lf 8486430125394151096454) (lf 7010510428015306260502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023635) (lf 1008923973335646294)) (node (node (lf 1319064) (lf 9371981935014948159574) (lf 1319064) (lf 1319064)) (node (lf 7449731143) (lf 909834883848290372) (lf 7449731143) (lf 7449731143)) (lf 3252619) (lf 524332)) (node (node (lf 1466419) (lf 1130512368859136032) (lf 1466419) (lf 1466419)) (lf 1108007568553951430) (lf 3391829) (lf 125358956118106))) (node (node (node (lf 79791760533807327459983364) (lf 8412724202890844700724) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4765294659) (lf 87970057289736) (lf 4765294659) (lf 4765294659)) (lf 108203214782563847118798918) (lf 112159246352428)) (node (node (lf 118209782145171) (lf 1008916274136809536) (lf 118209782145171) (lf 118209782145171)) (node (lf 114912455614661) (lf 12349292570) (lf 114912455614661) (lf 114912455614661)) (lf 8121147479) (lf 1144050653854679160)) (node (node (lf 15235113123) (lf 138001058430984) (lf 15235113123) (lf 15235113123)) (node (lf 101553310987325458780586000) (lf 14899019870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244303) (lf 126455917625396)) (node (node (lf 169328347856916) (lf 16845684774) (lf 169328347856916) (lf 169328347856916)) (lf 15101305045) (lf 3408231) (lf 954862082686615596))) (node (node (node (lf 647185) (lf 1035927976698970166) (lf 647185) (lf 647185)) (node (lf 125907571876035) (lf 8191291192222633558024) (lf 125907571876035) (lf 125907571876035)) (lf 1621353597059760200) (lf 102263641604154)) (node (node (lf 88520954929289) (lf 126450951569472) (lf 88520954929289) (lf 88520954929289)) (node (lf 99740291233317385788735498) (lf 936836690403262496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781943) (lf 83567179038744)) (node (node (lf 10847144907794593103878) (lf 1130525561656688652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6107619411) (lf 3162407) (lf 14362001472)) (node (node (lf 100617327796375) (lf 2056376) (lf 100617327796375) (lf 100617327796375)) (lf 140202699612375) (lf 3449251) (lf 1144016568389681196))))) (node (node (node (node (node (lf 286739) (lf 7114063916) (lf 286739) (lf 286739)) (node (lf 9076626847213796245654) (lf 1130517868430622782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1144037465621479630) (lf 3219847)) (node (node (lf 2214731789) (lf 8265060179407863906358) (lf 2214731789) (lf 2214731789)) (node (lf 125907840344261) (lf 7305586270103599759372) (lf 125907840344261) (lf 125907840344261)) (lf 876645) (lf 109960223064128)) (node (node (lf 828750302635278472) (lf 8486484168583169130568) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 119860593524939) (lf 11006705700) (lf 119860593524939) (lf 119860593524939)) (lf 25233924214) (lf 83569997611032)) (node (node (lf 127005875298467) (lf 1130534358286712852) (lf 127005875298467) (lf 127005875298467)) (lf 14295916691) (lf 3195179) (lf 868416))) (node (node (node (lf 872488965) (lf 1035945568885194796) (lf 872488965) (lf 872488965)) (node (lf 105016045559963) (lf 1130534361642156102) (lf 105016045559963) (lf 105016045559963)) (lf 123709957996704) (lf 963853892201398296)) (node (node (lf 7748434236364146507923) (lf 1144014369366818870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98530627489893313900199942) (lf 720657311219318804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958097) (lf 1117002667811340360)) (node (node (lf 2080595991) (lf 8265105231896812109908) (lf 2080595991) (lf 2080595991)) (node (lf 990904631520952460) (lf 111063023288394) (lf 990904631520952460) (lf 990904631520952460)) (lf 1720444884563640382) (lf 963853890255241240)) (node (node (lf 90068884532267569981440010) (lf 1130496975293464602) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9003002017000365523092) (lf 3440961) (lf 117661971955796))) (node (node (node (lf 1105927) (lf 98963160563764) (lf 1105927) (lf 1105927)) (node (lf 69823216705591) (lf 828743704423596040) (lf 69823216705591) (lf 69823216705591)) (lf 134155788370116) (lf 15033491552)) (node (node (lf 954862087049461892) (lf 9371927876426256826426) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535120453701) (lf 7305766419586253045782) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 1035947770123173978)) (node (node (lf 1335331) (lf 1144034160576118874) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 999906876395864132) (lf 16040730831) (lf 16040730831)) (lf 3547567) (lf 14630469676)) (node (node (lf 3959873587) (lf 1130534359092019232) (lf 3959873587) (lf 3959873587)) (lf 9076798001593970114710) (lf 3424599) (lf 15033253984))) (node (node (node (lf 900803497552822404) (lf 1144013269855191092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 13624713411) (lf 855785093397463048) (lf 13624713411) (lf 13624713411)) (lf 131407143297191) (lf 963869285364187188)) (node (node (lf 963870385950048390) (lf 116555346772032) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 936859236700815496) (lf 122056126218266) (lf 936859236700815496) (lf 936859236700815496)) (lf 7986798679) (lf 10201071640)) (node (node (lf 10773348927599370608644) (lf 16442785800) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 14027448521) (lf 3211543) (lf 123157516910646)) (node (node (lf 9002857885867424759956) (lf 1130512369530224682) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825498701915) (lf 3285391) (lf 837769590141796396)))) (node (node (node (node (lf 1106053) (lf 954875276826345516) (lf 1106053) (lf 1106053)) (node (lf 101717107974297) (lf 1130534361105285182) (lf 101717107974297) (lf 101717107974297)) (lf 53332689952801) (lf 3408255)) (node (node (lf 1204243) (lf 8486457137089800208438) (lf 1204243) (lf 1204243)) (node (lf 125908377247941) (lf 855785093665898508) (lf 125908377247941) (lf 125908377247941)) (lf 827437) (lf 125353386082368)) (node (node (lf 10404224882845061103626) (lf 1144024264971468872) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 44535388921925) (lf 108862791794726) (lf 44535388921925) (lf 44535388921925)) (lf 136905708437688) (lf 8412535036313332006936)) (node (node (lf 1515687) (lf 138001058545686) (lf 1515687) (lf 1515687)) (lf 14698569923) (lf 3424565) (lf 116561655005256))) (node (node (node (lf 1409392645) (lf 1144039658134208556) (lf 1409392645) (lf 1409392645)) (node (lf 9224227824150619963546) (lf 138002266128458) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7181492323) (lf 1026904284635267083)) (node (node (lf 10182981044251920580612) (lf 1116994970222854202) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 127007083520195) (lf 108861583835156) (lf 127007083520195) (lf 127007083520195)) (lf 811091) (lf 963886877550231636)) (node (node (lf 6375596055) (lf 1026937270387376212) (lf 6375596055) (lf 6375596055)) (node (lf 5436465223) (lf 7305793463174249873470) (lf 5436465223) (lf 5436465223)) (lf 1148555360443678910) (lf 8486529178191163850776)) (node (node (lf 12483649698) (lf 1130517866014703642) (lf 12483649698) (lf 12483649698)) (lf 52232641372183) (lf 3162439) (lf 14227947604))) (node (node (node (lf 581639) (lf 9371846808334429126708) (lf 581639) (lf 581639)) (node (lf 17047216314) (lf 7231817306008113594376) (lf 17047216314) (lf 17047216314)) (lf 1892455) (lf 868359)) (node (node (lf 84022336846697872777953286) (lf 9371972912422530613306) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 44535120453641) (lf 108861718052886) (lf 44535120453641) (lf 44535120453641)) (lf 2040053) (lf 1035951068658057312)) (node (node (lf 3422871587) (lf 1144039658134257764) (lf 3422871587) (lf 3422871587)) (node (lf 14966972615) (lf 13288407110) (lf 14966972615) (lf 14966972615)) (lf 3227913) (lf 868396)) (node (node (lf 12550856883) (lf 1130525563267301412) (lf 12550856883) (lf 12550856883)) (lf 1558297154224275482) (lf 3318163) (lf 136354743648356))) (node (node (node (lf 614411) (lf 837769593363054646) (lf 614411) (lf 614411)) (node (lf 14161600707) (lf 107761266884616) (lf 14161600707) (lf 14161600707)) (lf 1108012517094375590) (lf 837769595309211702)) (node (node (lf 18143619768329) (lf 1035947767908483136) (lf 18143619768329) (lf 18143619768329)) (node (lf 1663051) (lf 101165808025632) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 117657945423896)) (node (node (lf 15369412773) (lf 137997836943368) (lf 15369412773) (lf 15369412773)) (lf 15101206733) (lf 3408153) (lf 117660227125306)) (node (node (lf 30239992635415) (lf 1130525563669954602) (lf 30239992635415) (lf 30239992635415)) (lf 105784551419033653416149022) (lf 3391859) (lf 963870381587218476)))) (node (node (node (node (lf 1204359) (lf 1035940071326973996) (lf 1204359) (lf 1204359)) (node (lf 16711622837) (lf 1130525565414785092) (lf 16711622837) (lf 16711622837)) (lf 1585320401457250336) (lf 136348502523915)) (node (node (lf 5570224147) (lf 981884781439172662) (lf 5570224147) (lf 5570224147)) (node (lf 7822338331541218279556) (lf 7453376395475658784780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826438324303) (lf 139647037456448)) (node (node (lf 12483518610) (lf 1008918473831350348) (lf 12483518610) (lf 12483518610)) (node (lf 114912724082829) (lf 11409358890) (lf 114912724082829) (lf 114912724082829)) (lf 2056379) (lf 1143997876692058136)) (node (node (lf 12416491657) (lf 1130514567211335702) (lf 12416491657) (lf 12416491657)) (lf 186922681647124) (lf 3408183) (lf 13422641224))) (node (node (node (lf 11074084997) (lf 139646433312812) (lf 11074084997) (lf 11074084997)) (node (lf 12685099188) (lf 1130534362313244752) (lf 12685099188) (lf 12685099188)) (lf 15504007363) (lf 360455)) (node (node (lf 99516071190661) (lf 918836585679126586) (lf 99516071190661) (lf 99516071190661)) (node (lf 127008023044291) (lf 7305604289999667413014) (lf 127008023044291) (lf 127008023044291)) (lf 2007267) (lf 1117009264881107028)) (node (node (lf 53330676293649) (lf 8412724221582542372950) (lf 53330676293649) (lf 53330676293649)) (node (lf 6375989323) (lf 12751536190) (lf 6375989323) (lf 6375989323)) (lf 3187075) (lf 12080021548)) (node (node (lf 4228243495) (lf 1130494776672829472) (lf 4228243495) (lf 4228243495)) (lf 12618104422856248573974) (lf 3457353) (lf 125358687682646))) (node (node (node (lf 1630343) (lf 9371900851529957670964) (lf 1630343) (lf 1630343)) (node (lf 175926223028256) (lf 7231844327605877866504) (lf 175926223028256) (lf 175926223028256)) (lf 61029808365607) (lf 17046757502)) (node (node (lf 100615582834835) (lf 9372062984415078187066) (lf 100615582834835) (lf 100615582834835)) (node (lf 57729259970569) (lf 10067181590) (lf 57729259970569) (lf 57729259970569)) (lf 2023543) (lf 1117018060974129252)) (node (node (lf 15235063971) (lf 1130488177992351752) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 13556842570) (lf 1712209) (lf 1712209)) (lf 3244301) (lf 112162266251316)) (node (node (lf 12550824083) (lf 1130512369261789222) (lf 12550824083) (lf 12550824083)) (lf 15101305051) (lf 3490145) (lf 16643981418))) (node (node (node (lf 13691363460) (lf 963870381587300406) (lf 13691363460) (lf 13691363460)) (node (lf 1613893) (lf 111059801817096) (lf 1613893) (lf 1613893)) (lf 57731273498697) (lf 963870384875814966)) (node (node (lf 88520954929301) (lf 1035953265466703936) (lf 88520954929301) (lf 88520954929301)) (node (lf 99739700883462732043010058) (lf 108862389141536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17114783959) (lf 10201415704)) (node (node (lf 56628540137507) (lf 1103490769752735756) (lf 56628540137507) (lf 56628540137507)) (lf 5839167571) (lf 3178785) (lf 13422362688)) (node (node (lf 11437512780695877238806) (lf 138002266783818) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 140202833862871) (lf 3375481) (lf 1144014369366392876)))) (node (node (node (node (lf 1597587) (lf 1026937269984591916) (lf 1597587) (lf 1597587)) (node (lf 34638576050203) (lf 16443293766) (lf 34638576050203) (lf 34638576050203)) (lf 123709890896033) (lf 837753102634795032)) (node (node (lf 12013707411) (lf 1026920777712959542) (lf 12013707411) (lf 12013707411)) (node (lf 56629748359235) (lf 828744804740546580) (lf 56629748359235) (lf 56629748359235)) (lf 16040911055) (lf 1008916276754251848)) (node (node (lf 2214846491) (lf 1035940071595622476) (lf 2214846491) (lf 2214846491)) (node (lf 121510062301325) (lf 13154844740) (lf 121510062301325) (lf 121510062301325)) (lf 2007229) (lf 954846691000483864)) (node (node (lf 58827831877675) (lf 1130534358420930582) (lf 58827831877675) (lf 58827831877675)) (lf 121510330671253) (lf 3391803) (lf 125358016593996))) (node (node (node (lf 13221601413) (lf 900818886352961588) (lf 13221601413) (lf 13221601413)) (node (lf 69823350956091) (lf 138003608305758) (lf 69823350956091) (lf 69823350956091)) (lf 7047258149) (lf 12214919222)) (node (node (lf 810731505810817156) (lf 8412697184591615311930) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466154191170060422) (lf 91269531746326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023603) (lf 1026938371845161046)) (node (node (lf 15033704600) (lf 1144031961552863318) (lf 15033704600) (lf 15033704600)) (node (lf 7449862223) (lf 114362363281476) (lf 7449862223) (lf 7449862223)) (lf 3260675) (lf 13422362668)) (node (node (lf 3691421747) (lf 1130514567882424352) (lf 3691421747) (lf 3691421747)) (lf 999917328870719638) (lf 3490133) (lf 14630600794))) (node (node (node (lf 9740205138888510980100) (lf 1008905279691817012) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 5033730115) (lf 720650714149552136) (lf 5033730115) (lf 5033730115)) (lf 108203214782563847118798886) (lf 126452897726508)) (node (node (lf 819738705199775878) (lf 1144024264971190336) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 110514274869385) (lf 7305793443383040573466) (lf 110514274869385) (lf 110514274869385)) (lf 8121147447) (lf 10200907800)) (node (node (lf 1351717) (lf 1130507969201946632) (lf 1351717) (lf 1351717)) (node (lf 12396576851988690042896) (lf 15972810856) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293455) (lf 12080463924)) (node (node (lf 1387137825643986964) (lf 1130525563401519142) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101305037) (lf 3457383) (lf 963869282075574316))) (node (node (node (lf 81605370723245044590002182) (lf 100062672191542) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 117111747289283) (lf 122054918258696) (lf 117111747289283) (lf 117111747289283)) (lf 7449960523) (lf 963872583899070522)) (node (node (lf 101715631349909) (lf 139646433312832) (lf 101715631349909) (lf 101715631349909)) (node (lf 120410416455883) (lf 122056528871456) (lf 120410416455883) (lf 120410416455883)) (lf 16577650871) (lf 954846689523761176)) (node (node (lf 10847144912192639614982) (lf 1130534357749841932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 5839151171) (lf 3211559) (lf 14630469696)) (node (node (lf 105015642742935) (lf 138003608961118) (lf 105015642742935) (lf 105015642742935)) (lf 140202699612367) (lf 3473785) (lf 112155286831148))))))
set_option maxRecDepth 524288 in
private def p18226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c4e64c5d868e130425c85131346309262dc34d010527360d782cf13b2054c0db89cd189b01fc0158c4c98b330ec2538a1c98af25fc5f28a3698ab129c4f54c53843e06962428c49034931464ce83cb132d30de4cf8339132d283e61b8a0e97b314545ec4c4f98420f2c4f74a0f93ca06d45074c4d8ab218142a5805e9897012407780d0984f0124012805e936b146c61389b485fb121417e4c37836630da17cc30b13d106960d2849105f130ee2898c3a989306cc10f80090016044c17a81a68a6f012429b4c47972628b25fecbfd144e0cd45184c458ab201fa621c2cf06c131065c98a02987f30fc0dc81bb13a930fe4f081b7141d301e6038a2c986b145428989e513d2148c1e58944834712140d14be3890a230a478cbe302f9068e0d1849105f5182607f80c08bdf18242f784b2915714542898517186a08ec12088c690f31454289851710f223c412388aa985b01246164c3d875210342024c2d8056016a4e8c9f3185a274261dc467094930e62428a2c986f06ec4f94bdb867e2f6a61ac5150a26145c44c823f10d515d66008574985b054c6164c338c0e30c62ad807e97e701fc5f9810e985f270412c4c2d8a2e06b2615c095019d2e661be83e5079d272e11f82549347145c4d1459f8c12167a4e0c5fb0b4d268e0ac81ae93371d7c466c6f701561eba453c99b138203bc4b445458a8a16fa43fcb990825172e30485ca8bf717f42fd483d8b92176430945bd8c1216f23fdc0eb03b9168e0e081dc878b145c2d18c2d07891676026851717c205ec60589a68a37146c5f8859d13561fec2898837047e201a2cec7fb098a12e408e883d031e082c2ce85a38a2630ac28988a7047e21fa2cec4c1096a20f40c98449023a131425c818f0416272c50688070b3a10fc44f459d8ff6071c11182550b46167241ec11d098a12e410287fb0a2620f443f88ff048e27d241ec4c5097208143fd851313ea08fc11d88a68ff7145c3fd451b8a26145c127851b078a12d4260851717be26ac4d48193134611244668165107a08344568c2d848221ba5e5cbcb03b530a627183e90a51219e0e081da908f281419c8a0e8a3730a45ef8c2d0a3608fc61789a3135212d4260844910fe0834423816511f1146e25a84c10a26229c61789a30a360834433451b8a3612d426284c10a2607944334c2f832626a2616c5131857091c11d88fe90cf219c0b28449129d30a65f88bdf1355309e4d3848513592de65bc8956984b11bc2524c2386a6101a60dcc1b1312047c4c54c218a2a27a45c989e68a9f17d42a74c1f8a2a0ce419e89d91726275a5ffc04b00fe2ffc06a43178a2a2e4c1838979062e287260ecbcb0a09306e090812713412f365e685049833276422c8a1a8aab181c2aa4c17943a0eec5194c15809a30221ddc34f0775304e01f8078982300d403a4be586822f925fec339067a286a29ec55d00fd14de03f85590aba14dc29e854b0b662ff402f4c0f80fe0aa42ae85f50b6516d62c285cf0b693036026804f13ad302e0a381ae981305340be4be58a2a2f921ddc5150a260eec2054c079726288a602c3410105300e5ff807e980317d42b44bff8ad217d42ae4bfd800a0aa25fdc06b00da269a2b2c6050ac92fa6025802b011203bc5eec05b00fe2f742a5457d97d215f25fcc127019d2fde302857c97eb18142d74bf38ae6181c2ad4bf18a2e144c1274bef807a01d25f6c09b01bd2fae2b585e70b052fa6302854a8ac3181c2b04be78a2e06aa5f2c317060d15062a0858497c7161403f85410abd047628b851502392f860a6817a97bf145c28a811a823b028c08e4bdd8c0a156201dc03b00e92f6e28a833b066e2f665138b9314612f5e5b5850297ab130425c818508d5166e269828507c20e822a3c5470b352f4e2df85070a8b1514300460b89b22f3c2a4c5490c152f4606d8206979f13642944ba5974a16725e6c1dd179717e42c6c6090b192f262fc85068a8717ec2a18bc78b4e09522a4c5490bee141a5e2c4e705420ec25e1c4f317452f062a285d708252efe267850c977b13fc5d14bbb896207725dcc4d90a0d2ede0aa80228b4715242d14bb589ca14a25d9c13504ad2ec62d185958c1a16522c7c58f04ae150c2d34baf8c1618342c54bad86ae12a25d5c1bf03b92ea603282ea974f03340fa45f18be212ca5d2c60d0bed2e8e267850a8b87150c2cc81f4845f18342e141d58a2e08b411781d503512e862fe858e973f05740d44b9d89d603341d94b9b88222e662fd85fd0ba9111e2688446972f139412081f2972b0ddc1ca4b93869209b41854b9194f60b3453942318a2e08c25c7c5e70ad52e3611a81cb03c9055e040802282ab05540ab84cc9717015c1a482ba97130d2c1854b8780ae142c27784f105852e162548b8386a6020a5c0c4bb098e0f0220ac3e708292dfe07e813e91ab0f7c1944511899e1442287c4cf09da143a1e2c5130a2e23521dfc3c5097a0efa5bec41f0a412dee20d852096f3258c1e5896a96ef13540b7844c96eb0f041df84fb05b92dc61338b7085bb0d0c02b82dd04ca0af25b9c41d068a101a170c05105c2019a5b8c31506820c0a5b7c3df0a410d961b2808296db149c5b5c5f716d318343054b6789ba141a5b2c4df0a0d2d8e1c2838700452d8628384ad03b508860e3823b04410f361f2837d07990b6e1ac82a105b5) (ReplayFast.packedGroup 6 0x21404589b9043e01f4183897b062e0c645b989bf137a26dc02b83bb13a2082c4c589c7116707c4242886e86330c1c11c83e3098a12e428b8a1d1452305c4cc89db00ae082c0f889d110de121451b4307868a0d3c50e407d828e06ec0448085011625cc4dc821f00b2145426084b90a2e0a7403e897b116e28bc62b847317ca0c1c4ed831908b2286417288b292f70154041407d828e0d2c03e49738a2a144c4bd8b7312e528be14e8515098212e42898517116e11cc1ae8b73137e271c4db848517e50d765148a37090a0d724dcc5150a2628945b98be7137128965f389ea916f130425c8513184901f60dd808b00fa051c02483450b5e28a41308be713d6069430385b1116e28bc15448b781161a0e1688a34834b15cc2c385b903490d7614e84c10972145c61089da85e3122c0d041bb828e06ec1a582f8837728ac0a381bb06ba289428a85130656101c10f851706720cb417882f3116e1a0c62c836f146d1a0e28b8683065608e426284b913a22ff463089e1077607c4105886e93a3130425c8513094a27442374a25866a28aa1aec1bb036604a4035804900fe156c30385730b0e16e4613835d037606cc0358129009201fc2ac86050b76051c61e8a3d18ba14542898407081a316461d836105b2289262ec147037606cc035812913ba053462e4999982e2662630ca270776267a1afc12900d60d7a62ecc3d188631545134c438092144c6324c3d869e0d4c513435d837606cc0358129009201fc2ad86070b72161c2b9835d184f069451540058092001402f41a5843e06cc094806b03490d760dd81b300d604a4024807f0ab218142dd81470a2a144c1ae8a3106a6129c2038a29081a310a1aec1bb036601ac094804900fe15742fa85b30ab6181c2c385730ab218142dd854b028e14542898c49187a0b3c1ae82a7061a0c441d48c2708160d4c03c897e987b012428a85130b5e102c1d482ad089e129451e45af868a0d4c51b435d8092145428982cf054e30f41ae41bb828e06ec28a834b0616008428b81af13d906ee0a385af03762ff462ac05713a106ee0dd8bff934627b20ddcbff028e2f9c0dd49d1869e020a0ddc1bb00d604a4024807f0aba17d42d985150a2627a44e98c5513ce0eec1a789d11319315602485150a26098422c82ad12fa0ea44f5834508152ffe0a385af14792746205809503e20ea45ff40198aba17d42c085590c0a152c4f989a313c208e461f80490a2e27440a48c2d035e05ec0748019003a07b40f880df133d16be094806b0a2a144c1a98407081a31844d18c3b13ce317463389f10b5e0b4430285bb06c2315262ecc691436279c1968c5d143931a614e8335065e27a462e8a2898cf1454289835308160ea402489cd04c20ab422784a4939b0a744f48c5d139931862898353098212e4252846f18b7015c041435f812a07c45ff4147828e285c1af4c53829a1164478449b97ce27ba1afc1470936290426084b90a2e28b41af808b14662fc45058be713de121410f868301060d0c5118469147e11444684c4d93be290426084b90a2e288c610c47317e71164468435f893628b41af81470936290419c806b009204a40dd807f0ab6181c2b985870b722fcc4d18c5313dd2fce0a3849b14820ce40358129009206ec03f855b0c0e161c4ef8be713de121410f814d034d126e0a38a17093528be2288a34942f12a4469c34105f117a622a8a428a6f116429b455f8a2e06ac4f9449b879628aa0dac55f0b9e17a451881b517b6148c1a18a1b1462126c2288a2e919728c426084b90a26145c2398c1911a5054e51485190a26145c21289bf081e232a0a3cc75094e051c51985130a2e054c5f389ef142e04a463c4a17828e28b450b835e92fb0cb4024826112f9285e28984a5089e0cb4045806b009206cc03f855b0aba181c2fa85730b0e16cc2c08c49139e288c61d8c0913bd273e024897d859e0aa20a9c147145a28cc0a9835f97e2282a0a9c14706a2288c167832d011601ac024812902a627bc0d9807f0ab218142dd835f061a0c3c1888a17182625f20a9c0490a2e268c0d789df02a606dc62689ce94330b441658a1885f3145463841478a2a0be46388513028e0f2c63742f9828e0f2c2898517069a31820a3c4a70a2a31cc0a381b318b60f2c09582f900d601246288a29012a022c1988bf2828f0f2c095806b0a2a051c610834d00360c2a62dc4a700a60be461081b318b60f2c095806b0092144c514808b066201fc2ac855d0c0a17d42dd85b30b02319c252844f18d2286c61d8c0913b131a6198808b00920b3c1b083e50555319e03583cb1452022c0958049066201fc2ae85f50b66156c30385730ab218142a5805306a2286c167810f011e002400082a700ba317e1d480e901c130861e5812b00d6051c6348c5f1841051e28b8a2913d20cc44d181af139a051c63342f985f2144c28b8c6d18f3093c5054c77803206ba17cc2f918eb1454639c34d18e30c2c00d808285f30be41e5851318df145c630c24f14090be61e585150a2e087c6308019003602040d782f898db145c10f81ab13dd31ae029808298c3145c10f8c610356313a634c517035e008428a834d0615319e0248513143628a44ec835101160cc40db8c65894a318e22788f098c3087c0868c5f068e020a62fc33b079601ac62d89cd8092145c4f48a291346)) (q (ReplayFast.packedGroup 6 0x268c03e806b17fe06ac1a2834b0b5e051c51441a386a60d1c519401980b200044d1807d00d601240d18a0f00fe156c30385b9003227945038a3d11a6051c502401980d6012403f855b0c0e161c2b9807d0a2a145c00c821f1186044c00382f08033016400089a300fa1454289801913d6148c469894708fe27a20d1c5150a2e0d341a38a29140e068c4f541b58a2a145c51189ef14822e4c10f8be3145906ae03e806b148227bc50b814714590166000897b17e201620a3c26105f904ae28a85130a2e231c45e83e9117101665d68001134601f428a851706a60d341a8805d00b2280c4f381a314350176094812b14150166035804900ba01fc02c8147036627d20a3c001134601644f1405d80b20b3c1a980011346156430285bb06c227fc1a682cf13c627d403e85150a26145c4e6821f07d2231a02cc18f00032fc403e851500020164503805d0656129c4238147188101760008059140e01f403580490a2a144c02e8a0b04a60d1408f84a7081630fc0a383a900fe280c2ae83bb0bea26442b4897280bb000402c8a0700fa04ac02e84a7028e316c5014147947a275409dc515098212e414e845908e61b1c041405d8002016450389d500d601241a08343068e28145018c3f147a098422c807f0aba17d42d982a905a2283202cc00100fa145426284b90a260164195805d063204ec5108b930776082c61b8a3d183e07c444c8497112d04ee14e833d17fa234c51b405d8a2a01745ed8a41067a0ce4623897880bb0cac28a88b71726129c5198337145101664ee805d000206ac094806b009201f418c8c3f00fe15742fa85b3147a051c2ac86050aee14542898407081a102c1d483e300b2131425c835f13322dcc51083bb0416262c45388ab027506ae03e8515098212e42898517068a0d3c1a985af060e276c23984591182251411f88ee80bb04a4000807d00d61454289805d035606d44ef89e10a461b3404141b5825201ac024800100ba06ac61f807f18b630fc03e8515098212e4289851708e625e40da84591182251410f8523093506d62ad86070b0e01f403585150a2e006410f814d05e2230a0d5c4a717ce276c4f581b7029a310a02ec00100fa1454289851700ba30fc0d589cf068628cc51b8523118e087c51241ab898212e414e847313ba04a4035804900fe15742fa858100fa14542898517035611644608945043e091c29189ef1816060a0d5c12900d6012403f807d0a2a145c5208a3700320d040da81a3843e120c461405d825200040358049069a0d1c1a88a2913b6287413081b700fe15742fa85b3000a1a0c154400588aa28d2000c0011411000e2d886070b710006001800106560cbc199832d06322f62000c00300020c6461f8c5b0a2a144c20583a9063201ac094804900fe15742fa85b314420124167897c800304a4001807d00d601241a78353069630fc03f855b0c0e16e400089d713b227841308a18800301ac094804900fe156c30385b906960d3c03e851700020b3c61e8a1b061e0bec24281aa800301ac094804900fe156c30385b90ab218142a584b906a613041a784730696020403e800114360c3c00282f6800301ac094804900fe15742fa85b30ab6181c2b985590c0a152c03e85150a2e068c10f81131182023c0048001012a1164153805d18be267a0d1c06b0252012403f85370031000e03e806b0092145415181a3066222c450589d5140604ac02b8b93140a000c61f8a3d00fe15642ad86050c0e152c2dc8a1304b6002c00282c5145d000e28984a517ce113c50689e505b206c400143318a2a0cc41968c069163068c151807d1162304e62d8978945f318c15e48b198b622da001c04900fe1564302854b00be000c47841a3854601f403580490a2a0cac4588a0b140604ac5c98351140a30fc51e807f0ab6181c2c385b91426002c5f381a313c9284e17e89d091630a8c024807d11622eb24e7c07d12f3145428985171446289c29188c7043e06aa458c129065601ac28b834d06a2286c4eb81b700fe156c30385730b0e16e418782f7189206ae0d589e6861f0c3418783111426304c4bc42a380fa01ac0248515098212e4289829d065e0b3c45888b7187e11cc1518a0b13aa28f4095845900fe25142ac855d0c0a17d42dd85b306c20fa44be42a3853a22c445b8c3f059e0cbc03580490a2a04a403f855d0bea16cc4be8c710aba17d42d9855b0c0e16e425c829d098211cc197807d00d60a8c4e78a3d1832116450cc2fd12110a8e28a851304c20a8c5168a310a4625124bec29d054e0aac12d82610376306451848b1859e0cbc14e807d00d6012428a84c10972144c4588a0b13aa04ac4be8a3d187e11cc22c807f128a15642ae86050bea16ec2d9836107d20aaa4bec32f00d601241a68a05143225f4515c455141928662d985f50aba01fc0d889d197ce27924e6c0490ab6157430385f50ae616cc4e682a692132f9c4e948b1859e0a741ab807d00b21454289851705d622c4484823f11b52736094807d00d600241308113043e27324b9c095189501f65f8807d14110c6662a88b684a714542898a0716e626ea0ffc10b0a26145c08f8c1b137607fc12943178a2a144c5b98bf1140d051e0a3825b04c228ac0ddc5150615051e19e85150a26102c1d48049055a11644ee407d828e145426284b90a26145c11c81bb0112) (ReplayFast.packedGroup 6 0x644da84c50972001c105808c81fb145425c851309860472046c21f011a12e426084730a2e03f44f08485078a22b207ec51703e226544cf808b17e5023625c84c108e6145c437886d090a0bc203ec0010a2e25644aa88b312e100d600c89b5098a12e4003820b00b2000428a851312b627944f489d3131a27cc026809503e200d414e807d069e102c1d480d50ad6179c2c18195139205240bd407d8a2a144c4f78c4f0a46226201ac9f3098212e44f3847300fa11fc4514019803204ec4d64019800e00d400c807f80ae01fa00cc4c50972082c0ce8019011a03e60cc89f4811b130c25c819d078e145c10f825318a202344ec8a1b145a07c41d78868811b0f2c51c4019898a12e410580010a2a145c4ac895512be2de400c4035898a12e4105800112b627944f489d3131a01440f8803500ff0d440414035931a145425c84c3033a279c1e389ef075e0f2c4484007800e26d463580070366146401a807f011a0d3c1a1842116fd023601a81a301fa044c1fa814480ff06cc003832b00b22fec0a383bb068a303403f89d914360be46298a3080ff12e400384c117f606cc01a8147077611cc1a283e300b201fc4ea8a03147a116424287d280ff032c10f807f06ba266203fc21f097213042398c0d0656145c07c8485034a2344303855b00fe02344db8459137903e61958053098a12e44e3808d00fe156c3038573021e023c049898701f204ac06f414782260a741a18147140a28b4518821f0a46054a0a3c519084a0cac02c81471416277c52089c3146601340468c330349051e28a83cb0356051c4dd8a3d081e12144a041478a2a145c10f825b117a103c4e3411386aa0d5c0898a05145a28c410f85231195044e0898a0b1482087c2428c4c822712e42608473079606ac08981b5090a28f2089c5150a2e087c12d8147118100d60008515098212e428b895912be258c4b8821f090a230c5bc83bb08e62fcc4b0400780a6020c08980010972130c1a98351000e00d44ab400786a20d4c08980010972130c0d38007006a25aa0d3c0010972130c4b18035877a068a003c351181a0cac08981b300b22fec1e580070c0e156c2d885cd00fe00d407e81a307520fbc2068144834703f402984c509720394095c199040500d61e58351181a0d4c19584a70002146428a85130a2e257c4b28961043e09844638035084222f201ac3e9054d001e1e583510656129c2dc812b000e281c501826105ee0c341888975006a01e2003c3530b0e15cc1e585150a2e087c003848b118504ae2c3800112b2257c0a6821f0906069a089c4a700a6016409589af134202340898082825731ac25381b300b20d4c1a8811305460be409589c3011a068a17cca29011a26fa095c21f0a32109425c84c307960ef409542a786b60a9a151ca07011a26ea0d9c00112b606644f1405980b206cc0d889d480b301644f2411397f600044f681130546255c0cc89a885470cac1a88c0d00fe15742fa858106a60a8c4ea8a0314563022151c1ed0002094c5bc819913ee0f2c4ff411386560d44606807f0aba17d42c081130b3a2692089c32b06a2303403f855d0bea16041a984c50972044c1018be113aa27644ef83cb04a5001e00381a082270cac1a88c0d00fe15742fa85810ab6181c2b9835300020a8c10f8007033205ec4ac4007800e053408989d90796277a151c0010332257a0cec353116d022e045899e8277269c241851a823b0f0c205400197be00044d8408b890a263203ec9f308b2274a02cc1b713a500160968131133a04744d9400197e204ec03e80010116001402c8515098212e40ce805511a60be451e8083140a0d0c1518485141a11a4228894285f301f4000808b000a01640ce88d30276145428b821f118625ec1a282f904b630e217cc07d0002022c0028059033a145c28a897b068612d426084b90316063c2248a4308d2143445f88c108ea23120cec13b00fa0004042808b000a016428a819d12ea28f45f28a05090a1b240da8343010506d64ea8a3d0a2a130425c8473140611644a1419d8276067403e80010116001402c80890a2a144c28b821f11860be414e8b9305f6096c24281b516e626fa17dc51505f22e4c28b807d0276087c00288c3090628c217cc5170a2a01f409d821f000a144c46388c3098212e423988c1092a0bc64f085e9144d051e2f489e0827701f4000808b000a016404484c10972157c4dc89d1027601544d189ef11a6020c1a181ab13e211a42288c34827700044848089011626e4002855f00fa051c09d8c12828f01f4000808b000a016428a84c10972144c1a18473139e11644a281470a460b4451f41478a2a0d9c48340598a2a145c5038a37144a087c12d88c314661214514834b00b100162538001011601f428a8517140e289410f8681010600140c789f8800b0d440a38515098212e428b89db000a11bc4604253915621e20ffc2110405006610f81f110d50006000805500320cac041405985f228a200cc00100b2006409481ff17e20c5c02e40198a26145c127801900b200044d1805500fa020c0d5c307028e06ac12982a304b606d2151ca070686280a12dc5150a26145c10f8523118d094e0a38a370686289a0d5c9eb0686279a0a3c34706a2287200ccbf1000225ec02c8001134601ac02480190346283c03f855b0c0e16e402c81a30002))) (q (q (ReplayFast.packedGroup 6 0x3ac525460d8c1a03bc0788a9e8c1b2a8c0768ab88c0f14a4302c2090c2517f60e7824e8beb09045da85f384aa17c618b86148bdb16340ee45eb8d3e188c09a86868bd3015c02a849d08e1177e2ef86188bcf01540298249039e082a2e4c05500a60724103453d886211ba087c4e7021e2f1202cc14903720162231c35103cd0fee133830282b305640d4435d87b60bfc1fd41fb87ee0d7422685130a7614f42e4842101ee07ec1c084d3077a06ac16e8463099917963ad86f301561eaa2efc63d0156190a2ecc49d09ea0a9a2dcc381095b13fc26643a385d20e8c17644ab895612b42dc45d78862111a2b8c2bf088e01142b8428d89fe0ef20e6c1cd016a07aa13ec27d051a008a2e7c24104ad173611783b28b930e041fb84f707810bce17982fd0729171e0b782be8b870774188c3110c06141a2e0c52d0825160626985808b7f0de41cb45bb89d62e9a2dcc3970b6f07742dac3110b8116ce2e186108a8f141c2a386028a7b0fdc21143cf87ce0f3a0aec4f1177d056e0ad815d09990cde0378337063104c60db81310a7916c6549802f1555169e2d285a70b1a17ec5b04037806e019a2d7c47916be2c4c22c8b4e8b57014c2d545ad89722d922d5c057077d16861d085568b3b13f42664599869e05f22c9c1211806034a2c4c4110ba617542de85fb073a0e5c16484ab0a05161e5d085a68b0b2da42924583861e184a2c0c3dd0a4115f61ee81aa81930e2412940c3819200440614577850e111a2bac4c7088d15ce1c1859a8ae3099c14b456b974615a625d82be8ac70f9c209456187b20e0c12d455f86ee15762de8394844b08fc11243c781b613fc1e3455b89fe08122acc381036514fe0df824103e909a626382bf088e011413482968a770f7429cc38104b514de14781b48a6b13fc06d83c08a670a242234531886a008a297c06505d914b62e985d50b7a17ec1cb84ab0a0d146e21a8433004514661c1822a8a1b0dbc254450b89ba141c25cc9c104ad12d61b7842087f317ec28343f387f20fcc041801702310fee1fd84b3871208aa0b9c0a3022d05562668155004610cc0b9449b825a07c4067427184e209bc266435f86be0a5a24bc34303cd120e1c081aa88ff12841534473829230b42be817a855712ec5df417f855605fa226c4f707ee0a8a07dc0fb017d112e1c0859a81cf026c0734061808a0a5a012c02500c10aae2da82aa86570cac2ab44498ac202ba0c1cbeb03050fd6068800d971e00321f7c265052d0446068857502210f5613280d487a70f8429043d186a20f1613281e687771354267821a874f0bc42c543a5883a050a1d1c34301a9029600e80a5034a05ca087c30705e5025604a811f0aae154c600807d019e043c0f6821d04950e862a7805a80f30c7403c4361862e095a1afc26b04d213321aec4f707ee0a9a104c30f0821080610084bf04110aa60c085b505510d6e02688f086ab04845f44339899e2e1a038c12100e10cce0908c4a80bf012402f405b8092016a030c04900c1043e035810e82f701340bd411180d60442154c04f05510ab602782ac8557013c155417f809a05fa0c1c04d03050606026818081a3012c06840d38096034a067c04b019d0bde03782f680e701a4039410d899e0432198c5fd0be10cbe2fe85c6865b17f42cc42ef8bea0bba195c5f50ac50c663028c448587181416143178b5a16aa188c5ad0b250c3e2ec85d6860f17642e442fd8bb216fa17dc5eb0bbd0be62f585b685e3183417842f58b421792170c60705c10bce2f984b285e317b4259400d8a7e0032177c53b00190b8629c800c858714d400642c1812a012c5fc4093823e024a15fc4d1089107a626a81e883d713540f5418980aa062215ec5130a650aee289852e845b145c11642a78a2614b2151c5130a61096e26983a284a714541e942338a2a0f52115c51507a1079e02b82bc81cb014c07240e780a6039a033c05100cd038e02980e281c3014c07041e589a211320dac4d1089506ce26983a48357134c1d041a789a60e9a0d2c4d503cd068e26a81e48343145c119419d8a2e08aa0c7c057057d05f602b82c082a7015c15d408d85de02320a3c4ef174504ee26a8b8c825709b45c541298002258a093c00112c10476000896e81ef014c07b8bec812701ac049810e8227026c06fc05301bd0436278850a81f304a402681f11855035602b82c2811b2fc4002408b86da0c8203ec6050ae101c604880eb019d00165ef8005032200040c7895c80bb00e41704059809a05f201ac73d09161e1a00cc00112d1001e1a28082800b2f9c26084b90a2e001c00289b50252049c02e8a0513aa279451e8991077612142398a03036a116408688d0800b00d44d5812d000a00644c440358252049c02e899100330eec0ce400797f600040038019136a00d404680f9098a12e410580590a2a144c28b821f00e227644cb8a31009a053404a81f110e621bc2918495145a060c1a7840b0b0a0ea42e7856d01a901c626284b90416016414e821f00fa01c44ee81f10332263a038c21f0a2a144c28b866d10d621bc17983cb0116121417a809513c2290461e814d08160ea41af80d50ad6179c29f8589001a0684012807100ea25fa046c001011a03e607c895e811b12e400c84c108e600d44da84c5000e082c28b821f011a27644cb8a31183207c4436408d806a) (ReplayFast.packedGroup 6 0x2a6a03ec355058a020409c8373061a21a400080f1011200a402b805500fa2a2c049c5a100e501f61aa82c5010204e41b9830d10d2000407880890052015c02d854b0a9a01f42aa807301262a5418a810e8127015c63b821d0452024c544410f81e20224014805700a6011c02d854b0a9a15945fb855500e62a1c54b8a8d01220ccc03881b1029a30540f7833706fe098c0874355801e01d209cc869000203c4044802902720e842bc4139881a21a400080f1011204e20a6c06d029a0b82039c08700e50cfe2d586c28427089c08b41b98036003c1ee835a82c3111c0a8c4c7034d04fe2de839881fb067c110406f8a8a1422000c00101fa01bc162805700a22aa45348b2309ea0b2c58f400180de0b1400d8017001e00041ef83dd052e04fc06382150181000607e806f058a02041b9831b000204fe02b805114922abc1658aac800301bc16280fd01020dcc18f83e106360c3400083e30b56014c028813f06aa03a40a88645075e29341658acc82a3015c0288a7315ee2a64044887281fb01bc00083e300ae005c007816101fa054409f805910d22d2c57b82d50d92103c59c862b073e164a0a8c017001e109c1ee860880df01440378a4900de22aa07ec05702a217a4557406f800203f403b8057042622441f185ab058a020402b805500a6064c321842306e6129c236806f05a22c4c56b8b5f075e1164360406f80ae015402988b9062a2c1457b8acf161e2d445a4833f037201ba109c05700a2129c539805500ae11b41f185ab00a601445268a6504260ebc360416180ae058459182cf16510166001805881fb0b1402b80fd0536179c45e8a1e81fb04a4290407780b2000c07e405980ae01445c88a8080070b3c1688b58800311c400180770cbe0b3c1688b59058a0b3c165841b0cd60b4400080570a421ac4448805500a6064c5838b0116262b5c015808901de016c2a58bf7094e2d7c22c8058883716145a1841b167d1ac620e8643165519ae14d8a148cbf11c400180770cd6015c00082c516462d2c50f82d50cbe2ce2335c00300ee19ac02b8053083a2c8c5678af7011203bc5a7805703262c14015805700aa2c3c02d854b17ee129c5a8845300b119ae02b8b4c81fb015c4534077800611c402b805100ee29cc0b080510d0603f4162896714f60b1c537865f8b0a10a4290864381fe005c00781e3017d161600d800f073e0d6e1ef829682c30144534407780a229a400184710d0616140288077148a2a0407e841b0c86078c02a805114ca015c5398455083a2974043806900a6293409084a708da2a0c0c9865f0cd606e419e8a6102c20d6a321c05112ce148203bc00f00ed179e028896681fb020402b805301f916161b780028537006c00784d309a20a6a27ac01b001e0c6c1cf829682530204028801b03760236046812888b713e42f343118622168a001c86d09ea000c2c282cf05a2116c45686ce88b7015422d8b128b0b000c27a815d0da201442c286cf08f22a022c2c0810c861a0c17b840888b7057436882a108b6116435e8503065617dc2c286d2800721b402888bf000629bc1648a80800713d40ae86d10d62014445f8a7f10da0b1402b801b001e09dc14b800317221b52001c30d00a20c5453b805500a22994540800308aa1b3a45fc4f502ba1b4443682cb05a21ac436ac6d50a1122f616882cb168922e659c82d7169d21b627a815d0da2015c5a7886d08f21b3a45bc5f9116716345d548a796960b645a746d58bf216f41ce447188e2229c0a845e9859e2ac20a8c0511491053e0a8814f05e1162617885f68a5701440298133020113d6206852b00ae0144539852b0bd20b140ae808100aa014453d8a7f14ca13d41b982c908aa0c34537831514ee000c36c85890daa0a3c35944f58a5613d2458c431057d1b5623c847b0da921e626384bb07850d5600b800f018101be03783548a5717a42958879115a21b2321c4fb0c8522b6162808105962d145ac8b5d06e60c3418a800316ad21e6168886d8102015c5a682f7081213ec336452b9156225c2f480570a5621b443c813f15ed21e604482d7058a020402b8053159e2ce45a580ef06e60c3418e88731531164e10a80c68a570b2c1688b4505a222ac44b852b160204fe07f813e8a57057416282d1010217a45ac8373063a2a74042831516ae0cd4037805516262d740298ad7008e03bc43c82a108b2164c5af8b370a56102433684ff04a121e643c86d8915711c4453c2d1156922662c681e08007098419a8081089e0bdc204840707520f2400182ac88e3015c557446d88e212ec236489780ae224659182d1165921e65cd850890e7009c2d0807290df03bc550486b89b214922f4c86b05b217a4436459383e206dc2c9486d80ae2d3a435c5e910d3014402b8a728bd30b3c16684f580a22a0217bc4f50bd1000e00182f6865713dc32140af80e60cac057484781560e72364c05700a60b3c56780ef15ed1b1e10c85108427015c0288a8308b229ca0aec15d04262e8a336c08100ae014c204866d080d1a7e11c820a8d0f0154029805114ca2afc0778aea8c87015c02983810785084e04084f10c85057602a8b1100a62b54341815d0d0e051457f80ef042618740f88b350d020942343c21902b91a0e0288a7e8d0313b45d1415d82ba2caa336c389078505760408bbf02ba190e27684088c27)) (q (ReplayFast.packedGroup 6 0x149231cc1bf0bde2f22131c18504c5182605583188b6f00840d4419d8352067222ec48b105d0c062a68615061509262db839c844f0fa429240358d920bfc01a879f0d6a020a064c2a108f2089a01ac0350d920bfc42a80c90ca2020a064c45d07b6145c2688521019209242ec86090602122c31c4227844e141a31cc6390e9a1ce43a2842f09d206fc1bb82f10b161b3c0af84b488bb0bfc24586590105089e2ff82fb08b9032627b80c9044e0a8a34dc1bf09d20bc201ac035102914c6473848b100112d60f282bf052614c201ec03d0d36123c497403d903e121c41140358d920f6c25a80350d92215417f803d028e2e8c25d8447062a0c1e25284a8858f0c3c18382fd09c60b1a098c73f09161e5a01ec85f0d9221541ed8609007a218c09887d709161d42098c4d90a0e180c18b8601061e17dc11785f90b7a0c64055886d09161f1c3cb86f7058e1ee409888690ed521b626c85070c060c5c300830f0bee08bc2fc85bd063202ac3a4873f0dbe0b1c3a281310e7221a61208254858f0ddc1f482c690c71d4c24587d890bf1cdc173c48b0ebd00f61ed8517007905560e784fd040d00f6143836d0652111c60884c905ce015c26882870652111c0f284c7097600f40aa482b890e20aa3a5c74b0f9921563f2885390561f322d0c5a116c920ae247874e8fcb121c3a5c48b0e950cd619a87e5091e218a40cc36d09511f763ee848b10a920563d7879f89161d0a3abc03d00f51b8624586d589121d02368c1650d9f06fc0ed46c98c56179c32fc65f0c57153431546bd8912122c40c46b19162062c23646a586e212a234dc4870916207a131c4fd04c5179e2f3882b09222462335c4910f45198e41a84911241197e244848709162052255c7e50922214a18cc4ab063113d612084f48bd317a44a6464b8912121c48d464389121d5a315c3050c2b0d042a44609872204541294249849213e415145b98b72121c2f345e9891a24822f3c48d0f4516e63e684890f3d16be1a684a486c30d8430a45ad97de07922d0c1bf1795164e1f08315068206ac1c283830615104620885068aff0f842bf458f86160d8c194458984ce06aa1fcc4d907f1161611d85ac8aff0a3c0d5457980021a9a2abc0010d49077e0df81de8aab30bc283452789ca0904293407d885e136c03e455387be12d22a6c27504ce111a2a4c34d0951151626384bb077914d614385d68633141c2fc858d0b7a0c6227ac58f175511c62438864883f0f9c1f48924883b02ac37d4411913217e2163c39507620b1c2084139871a1332001c0030271106e05586e6881f2eac2c382588743121c479436b86d610821cbc28703690dfe45b8b6485cf0db414382e686e71154087435b8002198a1aac0010d350cde243875e866b121c3ad4333826a1b8218fc7c7090e1f0a18ec85d090e217a18ccbbb072d029604d80a482630e2429a404d809a04c210ec4c9043905d626e8174861b134c2dc41fb89ee07ea177c241176901c602580708453072c114429b8a8a2d9a131c1cf040508b625e8ba2845308d40ce421d973e0682109c4cb040d06c60e58235045903261fe80c882f70104063417586ee0ed20a6c3dd04b5052627384dd09c6254a001c003172104e654080038006229a093c149036e05ea091c38304a5048621c8022821f13645eb8524815f00fc03a407d8b121412000c05300fa000405782d115ad02be0298051149902561bc8394810f049c30040598a921492017c57f02f5000603e80590002021c01780ed00a202a40298122805f00bc03e8087000203b420e85ab012a189c1d780ae812b00bc20e85ab026601f404382d1021e02bc1d780950d1630bc28440af80fa0b445ae4095875e0482017c001010e03b403e810f005e02541f183af0b5604843134095805e021c00080ed0152014c028815d0c6601de0a18100805f01f40178095010e01dc16882cf00ae015445686cf094e16ba04ac3e3075e16ac35e402f858a020403b8373061a01f4043800101da0b4416780a900aa011c2848601061e22f458980af012a2d5c54e833504c200bc20c4127861e1062092c4490acd048610c86c2810f021c02880010152014c090812382021862090c07d00b201f40a18051083a16ac53f83af0c89021e028800101d203ac09e8a5c80e7014c561402f805e01a4048812100e6021c2ab855318020bbc18c8175019d043e028889714d1024e09783af01a101f602b8b2300fa21a40498000815f006c007831516e2158414b4095801e01e2049c05701520b14040801b001e024c45388b906e60a5c14c841f04b6131c0c982be8127015c453836f028501f603e805715ed01f603b805700a6005c03e8121023e048c55b8ac7042601f4090805300ae0494568899310d20004028812716f6014c02b80f1011200a4162808106e60c3456982d71596016c18e854d150e1554039407d90d20004078808900520b140408057002e04e41b9830d00fa024c0a680af021e0f6c18d8119012a0b5c0d8855700e62a6a0d8c0f1011200a41d0409580ae014c54a8acb15be01cc04880950aae2cbc600849a815f0b1402b805309a20a6c4c98a1112ee024405782790c95053604082c506e6015c18f8a1f021f015c02881270a41024e02b8055161d01f61aa82c5010204e41b9830d10d2000407880890052015c03e82d70126) (q (ReplayFast.packedGroup 6 0x199c36182c10cee13b40548bcf1166183a276c2c112be19da160c4d901520154029860b0472082c0e783110cfd049e08b86bb01021024276863d09c602a402b805500a6005c0078b4d16222b541d685cd017e04640748ae7058215b42a0860b024e104208bc081081213bc322838306020c2408b815d0af2166c14486790d59045e271805700aa014c5a68b1115aa0eb42e6805507060f641298053002e045c31f81cf0d7e082a277c64707d20e0c180800112b60cfe2cd86aa86130c2419f84ed82ba195219fc3090a56191c02b805507c616ac19f84ed09e613bc27882510dae1b04362824116622c3422a8b368b5716ac18486548b57191c1f483090a56015c02a84ed09de1b6c2d58219165a2c8c22a8b0a8b5713cc32383e909da19ec1d48053028a257409a80cd157514ae323869502ba13b4278869707d21a2a184c52b0cc20c241f1864709ae12ec34685ab0d160fa434b84f90ce216840af85070bf216f40df85a10b8602a434785610d111a3e5ca8277088606d4347468d87c6191c02b80530d1a0f941df868a8d9b2e543668418901f0f8c2d54691862e203a295c6910c8e04d430c83090c7a135c3488961037e170c054852a92c3191c1f1896107d218fc27c865692c325844b2c05700a60efc33b496189fe1912348c4d70aa919be11f866e8613258426b85070bee2da418484fd09f21a4426b85070c060c5c12a805500a608e410882008d27180c18b8137826e0962184c63d09ae25840298051028618fc08081bf06111a4634886970a4a1a4a4b1c68b048219da4b0c61909ae191c32081350aa9257e02a8053162207c456a46bf8472182a355c2890d56123435f437388b20dca2e6c60b03e217345b346cd84ee0d5c17246bb8c8e1b341f483e70d75257631a83e90c4d256e34e83e90d511b5e33b83e90cf519e624686d68ceb19d424686788cd30a24332c665091a19a24acc05500a6132425d820692af071c11d81f28abf157c2fc495580ae015402984fd12a722a4264820a929b015c02a846c86d70f7c1b5408b87c2022a0d2c235034907ee1ee81fa928f111c32f827c928b010c14b44a18942020a2e3c4310b8d250e5548a6901da2b0a4a0c0dd10f124f606e83c303ce0f02497cb2b075e2c8a09cc8ab027124b606b8206924f06341034925852621b2491c4fd030a17ca490c4330506111a46bc29510d91ffe46b87fe9233122c2ab4205899212ec1024911849e081200dc00f00360a5a480c4ff01b60f0a478c8b108620614454817107dd22a627e846e900f22a44804613839e24621c5c4ff071505260a488f0844b067c112460d8c1a29543098a468fff201c24487fe91af124424588e29113145444447e7848208fc3f3488991560e22256c4bd11110e261c484ac834b072c0d240df8146037a437c0eb154a21bc52440d181220342075c0eb149a03c455d40eb81d603b452e4005837600120f3c34f03cd14fe272853e9153235c11d88a8920f08fc12b48af839212b2369c4fd11561332050c0a10da504e627f813891570744455407980aa241a01fc03f00f122ae0e9802291031364455405989b20162369c8af048e22021acc3590831107e20f89108d9b1b4c36683e50d89246e1be83ed1789246627f8bd0922f036c1004911924e0fb4496487187ca1ca2050c241047e21c204fc09f01421332484c1d30405241e029824f040123c626d893c8e37122438d48ef869e0baa473c0df0785234e000865a91a309940c7469f89c61a7a465c37105d5231e27e846a918b05a40d148c38c22149a1b0c24106c2149a40dc48d103520fe23d883e824310dc090408b850a022a34fc22f16d20df41f683b30a52032c34f427f84fe069a460c4e3019a0bbc45fc83d07650fe661483f90c2117362e685f6874f05940df83a682d305a40b68022855f13f40c28437055e11ba45ec1bf09ca0cc2439c4ff10e522e61bc842f0b6922de24588f8905b20b4245894c906b12742ec8007095118e62478487106916d626f8638873716d41cd43a789d60e9c36741dd837e02ac0ee445d88ba253a2c3c58703b9143e10b850e915b0f041e1834f080d22ae5b6850687170e2c26648a7826a104a44cc37d07ca2e7244bc27d088d224613b81e486970d2c1824889871217ca43bc4a106ce12a2439c21117a1208e27e82b508dd203e09a82588feb137c40747ed8fda124424487f48fdb222424587ec901f2f4c04a46599736141a321c6430922122441146439222122c40744ab8c8612aa2cec4d1086216721e7c379079d185630a865890db05c40f24863837e137c0f940f781ee2dd2311c0010c4520de0288053020d20a626c84df09b622922c7c4df09ba21da193c58f064d1af635e84890916206a35ec8370922248a331c6bd0cc5207e27e8185086211aa409c3ed10d518562458489102517ce237846b06a2054a2f3c527048217ca184c0a90b8509ce14485d6806b185401a83090ca215342f34035806a09cc30ac6510c2a18ac2f34659922e124441446158cb2194401a885307060f6414781a700760ca22c4c48f100d09ce1f08615061609cc2c446c9848230a232cc593006908c60d482308ca31964328426784ce010c14c46b581522eaa32fc43502d60afa32cc7e5006a197c147830187060f640d54035806a0c0442a465186021f92292c49509c2) (ReplayFast.packedGroup 6 0x1a72309c05300a2041c1358622884b000433981330a2215e426f83f78aaa19021e3c3d7084901e602980550426015c30983c707ee01e2330c3dd0841130e11a8b6e8787137426f867687230144029810482c30a3c1f08160871713fc1e188790986132c09c433d84ba0cf209cc38b02710cf6027833d181d0e3e28a84cd07220e3c0114115822a0e4405343d389a60f4a314cb6516d6149a28cc0350a3112fe3148b80864b0f7c1b780ae864312fc264846a815f0c9405783208c7318e4416464b8afe131c29b464589c20f9c29445f18be2095a2e9c48d090e238a215c42b036913de27b83f70ba518fe04d8910818f003c00b8051018d18f646d847b11d918a60f38878818f031c082405f858a017a1d7c79b08f61f421a4c3490df1088e11d8222863f050418f83af090e18a437943af81861d7c1d788cd154918a606185e5154a04d43c143a1874223d2310c769090e1daa30fc8fb090e23fa303c3af0f8d131600085ea835f1ba43bb81350f29056e25f84c50996056c0d744fb890e242a05cc0b30172008a22fc4e108bd0ab609a82ac844f138c11344ad898e12b21ffc4b707fd10de27d843684ff0f8413f412389f6048a0a4c501029114661ec8518879b13dc1e640c989ba0322256c38f0959173e17b8834814b0044052456589aa22ba1c4c5150711052626c81488a9701045db4043817e030c0218300842712f4109447f893e0acc35843ff8976132426085ce875f1bdc09a878685db123c38342ad920e27045dc417987d2181a034c23b00d103de43f8b6681a70ffc23f409385da0f541754085850e14ba034c1c70b75016e07b857c809323c42eb402784ee175a004c085004e016c2a5856517ea01a4024812f0676024c1d78bdd0012034c0bc82ac8c2f13ec1e14589890e162222fc42f092a117a211c211041a030a07bc42101ee108a305c3c30136239a0fbc0cd03ed17c65d881f28bdb071c2f745e9824e11aa0e8c4c903a6074444b432981561dea0a9c28703c9007613881528027004c00e80c086170ca41ed830b0645174e12582a28b9f09c40c745cd83d616de0a08aec84fb251c32f851b04fa21b2107c6cf175e149a05bc1c9041e02dc0f442b5856a16ce0c2846c886f10dc15b84688b57007c00a80be84d709ac57645a3870215fa2cdc5750365160e24388c88adb2ee42afc2410a85150611c888082ff12344434127899212ec1014119813a0462036c1cb024d002e0f8845505a20ebc036800b02fd03561a880d4869b0d342db83048a57123c40d42478a561fa43fc8247101114ae3f387f704761ff2050c0a1100d13be36f874301561cda276c6f50f5a02ac3ae449b8de6123437544158b061052110cb65174a0882239c289090509b613682ee88df061423784c9040505461f0828f02a214da22dc4df183a1b3a01fc2e9007e0baa209c42d0d35100e24387968803084450043cd880211fa1b9c35109510d263d880ab0ec10d0e12080ec865f13f4105431182b606a209cc13900450b061c089008557138c45f852885530ddc2718c2907d222fa14dc3d7023106de02181aa830306dc0c0406d88aa06dc154406b80da01ac56d417d868605f214cc32d065e07d413ac4b1076909b62f885ce84d729a40778ac281f7026c07d426180220982111c1c70445098600f8298847b1f1437a81350f09028e05180e084670d2413680d484331df409a86ee83d71e2c3e581350df5070604d80e2830702ac2f6415d85362e520a7c21702de0aac15f412d89920afa08bc215022d049e11a81ea824710dc15b846e822f05bc32f8b77057e07a413580430162008a080c4c704a608cc13a834a81f3157c5dc40ed89ca16cc5da40cf8c9617a2048c3d902450206322800d0d02024404080cd0c31024604081ed00a6086c5614081801a191c040809107c6100c0ae814501da187422d80ce81db014c0288017001e03ac43780c506020e0c07c845b01da0d6c2cd866881db03b434a8685026a168c5e0859081db2d9c0768601061e229c33e40f9843619c409a8aec819f186c31980cf0c3d0246048805300a2005c0078145017e21ba076c4dd06210246323809107ca003430d861d0c52116c30f80cf0d0218ca067c1c109ba2d9c18885f9015216342de856110ce18940af8377172a17bc2218277085606d43164091801a191c0ae80910c66186c30e8b6708b617e430186210c3e163418b869310ce01543418b1108e608f412a409180a61a0c56a80ef028a2bfa023c23912a900a627185b31851003604084090c8e045c006805300a204144a1895d1655003608b80810812191c02b805500a60b0400684d9177217dc5b4864507d230a43418b4d16222b54559895f036e0eb41b98091025a03b4067814f030500361608117010210240298051001a1b0c10c81270c4d0036323805700aa014c028804707d2138c0ae8683169a2c4456a8ab30c2e00a41d680ed012218cc080813309361adc2b086cb0826174c2e885cb16d2053c1e68b991852098400680f889370eb427183e90826174c2e885bd16d2053c5ca8c2904ba003424d42c1822e014c02882c1020204cc27682190db913b600086a90d8a191c02b805116ce17e430085bd061e104c35d85610d9a1ae2160c05300a218d4093c14510dd045e32b8017001e031c04084090612045c35d815d024e))))) (q (q (q (ReplayFast.packedGroup 6 0x13f4074821100ca0bdc14d844f058a009439587250c5e1c545b384dd06ee17e42fb85bd045e2e542e78731014a0fa413e8243048a0ec4349833c804b113c162847d05ea15442f08bf7030a0844032819b02be0a9c15880250303219442e812710b100960328211055e0b140c284fd089e07b415a8239030207fc5318025018d0ac647988e9024e23ea153c2bb010102de26a81c9016e07fc09082a684170df427e820b07da1324158432b815604fe28384110b8617e422084b1027d0aae1bb80ab09ba2d9c2fc85bd05561042154cb670bf216f4154430997e20012093c37707d213f409342a9887a2e52093c2b10992049c103823901960aa2158c4d909fa22a4235829d09260ec441e886a855711041cc407380e602041588ba8816b02d4011420b87da0df410182070472032c155410189fa0dd426384cb1152082c14e80cb0769027e1c981d90bca0c62021c3d70a2a134c2b9856100860274080809e85ef074c49642e589fa0fe413e8493047217a2160c7250c1224a215ac5a704a905b645b8804814b1cc41fc88810e4a124c15a400f827605b411a84d5039e145c27e8185040e0294007812104e222a215dc2b3094616ca153cbf1115209c449142a3830a208a05bc16d016d0a6e05d819a84fb0fa402c426b921a122c406405b87020f7402d853a84970dbc1ef84288427033401440ed819a0fb40764209833600e601c806681ef1e5407b8790800300041c541e380020e3a09cc00102710746000854a8173000405c41b980020742090c001024105a60008c04828b000436941338002146a08bc001022d04a600084a0820b000413e40eb80022222063c001115502ee00081688163000425a408780022e0a041c00117090206000808280e700041b240238002008a02bc00116c5015626a84c2800f000427c8007054d014e5a38b3d07962b8a028c1d701b20452023c2150275006e058800f80022312006c187118d002e0df84e50482149c307861106c2163419687fb03e9002609a84168003006c00680010c82015c029805100120bdc34086a30c621b64175800f06ae191c0a2813501d610642ea852d0bf61acc5b3832b0d81002600d80090002015c028807300161aa436d82eb094e2532005c01b0002002c00785790d46015402b846d0926000432086291102011c339400b80360034000805700aa014c0288145010215e431184c50d4611b43438b011576297457b849300b2220419d800a8103191c00d805700aa014417583570102129c23640818c82003431886d9026a021c5dc40738002051c351800f00e5006e00680090002006c3408ba309e202ec354800f042e020205dc01b0d022e8c279825109e2003400480010c82015c02a805300e6003c31186730d3a09040668abd158e1154564401b80360004353800f001a0514323864100ae01543198135020901ce5d182170611006e26d8bc900e60034000858d0b7a006c05d86230d42111c0f2812916ee131c0af835b0afa07840558354803701cc13b84db001a015c028801b0c4618b4175800f05120d5c3238625172a196440786268037136c006864100ae006c099800f0c8e051409a80c70d0d04ce00086a106aa0a3c34c849111a504a6006800100ae01542f58145020b2bac063caf708aa2c0200dc2770c820e4c28380c7001e006c0dc836f085204cc61740c7801a014c028814501d60e72062c23b04a902ee02b805105d101e60f1852080e7123424784870002015c028807305d6155a039c65b06da1972006c00d1232234a01fc2770601003600482150c82015c02882eb06ae0dc425386470612003415d82a704720f8c12a82090b510036184805700a6003433683be802f2bac0f88aba801f015c02888ca801309ac30c8017084a015c02a805300e60024007821305820cfc2be400f80e60024007805100a610940838391026602a432080790cee00fc27a86c480f3015c0298051018a0efa007c425072202ec1ee866708e6112c332400980e6003c3578079001101ce0288053084a041c02b80c7125e01ca063c05700a203161d282ea807f1904099805500a600fc10084f90472081c12b81bd0b0d00fe01f8425018a015c02882e505120a1433a40c586e2109201fc6410266103a007c511001e195200bc143106d00262128391018e014402981070c82015c00b8009047200fc1df896512c608ec362867f05460af40d8822906d612f414d8119069a08aa01fc2390c8200fc33b896304761b1433f83f3036100fe1f18239026611341f881190362195c136866e801309ac212805700aa014c02880c515822c645848a67007e0bac54783a500122c72062c4d5084a092c11a812900ae01445be82ea801f0144212800f0c8e015c465400f801e09ac0628105026620dc0298055040208e44ac82130252186c2b285c90c4e13e41fc8634820b10342db805300aa03141008239001e190425c81050b92135c1fb41058a16199a062c0c5020a12e41e183f68973015c02983bf07220f8c05485c0820b0314206864104d6015402981450c3a2ae45748b6503e212e2062c26b026620dc30c400f80a6014400780a9020a07641c985de801f07641c98017001e031c0628aa8818f014c063426b80a6014413580e902791096309813d0286014c02a8425040208e409986410a2215e400080790a16) (ReplayFast.packedGroup 6 0x111c25d886d042204cc0c582f680031344022844705020a4c32f80430001011621984be80870b7423184a880330d8c040400f800a13f42eb88b1086201140078043124217cc0c3818d003202d2021c0050092003c0918004801f00142eb88b1008a10c427e84d1016e04e4007804312420e040758303028a019c04641398bae22c40228281018e003c09c8037003104e6022843109a205ac09c41238bae10c41408922808713f4268829704d2048c21b82b700860ef2041c0830cc1056e41784911239055628b8054827f0dc45d4852f06e60f52090c50d0b5e0c92002c0050e9504061e68080800b11d400280ba81f72ee43018317139502ee247874c816f127c15c8468816b134c02b8144814b0d9c040409f84ee2e52043c0bd016901fe1b480808087119c232861703fa0e246114033836e096a00ec36f0106154a002c01d030a001423682b9010100960e881a6803b127c040400f830a036c1088873122e0554190849d049d00160078033003a056c002883f10890016007801d006600940ad80fb16ce17dc11780bb000a061404f84d901f613f42498881047208fc08080430a2e073c19780a303aa068428f8310808720e423d883a804b003c0028033013e003c00e8033016e02ec0c0807e803b00cc0218025001e0484002818509fa021c5dc85f7014a04fc2498321003a1a7c1b4813d078e18f209fcbb90bee08bc5b4802509b213f44408813047218f408083d70456094c09580a312a502960c283e300b2124c236834f0039021e0198043004a003c09081d9000a0614108820b0c7a0f5c256808708da0074095834f0455021e03f818507ae12b4043822b006a093a021c033001e001402183af014a124c04fc09f00390296052879108f61eda052c05907c6220411f8bb90bee2da40ec8813014a04fc23d876d0a321e4a09fc7bd0a321dc2052c0a50079038638d871e814b18240bd409f86d212a200ec18509fa2f54190846b08da12dc00e40438066003c07040338066003c0ad8334806700cc0078005030a029404f815b09fa010c3c584d9027e2394400871302ca0ca4208413f88360c62019c00f000a0614052809f02b613f40198239027e150c5dc403382e613640c280a5001e001404f815b09fa010c01987a70dde0cac3db403389fa003c002815b013e0614052817300860b1401e8bb90bee08bc2fc85bd09b20614227837702f60aac0c180ab0c9a11f432481bd038a070c20883990bc60cbc01982e1019609741da417b85521bca0b9c185014a003c002809f02b613f409fc043027e05ca021c3710cc2010c205413f89ba1f443d9841d027d05ce39486091255029624f82b308d9027e1b8809f1751003e0c2849d0bb231542364005830a13f4002800f040205cc05280fb02f607fa0b9c173017508060078005030a084405b80bb01f60b940ffc84b08f6217207dc84908f6216205dc84f08f62192007c005001e03ec0ad80bb1085056e0c284fd014902ee0c2817b1081003e002800f09fa061418e80a5839208340ad400f800a03ec05d80a503fe0834007876f055a1bba0ffc75f090e21620c0c4930a81029605280fa81770abc00284fd030a084417b8065033602ec19a40fb800a03ec3e8833702e708342e640fb855e13f40c2821105ee01940cd80bb08e21d7a012c8e908f62362002c005004a23a424388ea804b009400283a1014b06140bd40258c3e00160528025000a05cc0c080fb126e11ec48140fb81f611ec3c840fb9772180c18b8601061e07640c2890512521c9409a82ad1766158c1ac88bb047224d448981cf04c60cbc2b08301052203ea0c0c18502f61f0c23d84fa82f72ee42fb822f16d213641fc822707d208e40bd4173875e001605281731772180c18b8127000a1ed45dc8603062e086412c4005977217dc1178b6909b20abc01284fd030a04040c087c30f52134c1008493093e07fc00281cf065e1334051821c840313645b4822f0302061427e85b306420a74197869f0196028c1db83e301221eea0ffc881047e160a0c0c185044e0fa40bdc4930b660c8414e832f01960eda0b9c0a503d61f440b984dd0aa905ce243893e814b0294084412191be11ec47d41098b1205b2052c0a501c3048403f40a580fe08e4108818500ca066c0af82550b4a16340f080a9014900962e7802501c20424106875f090e219442e884d10b22ee41638600821300940c284fd021207240adc00f049e080a084c17308f60602070c02502120382093c23904a90386070829b0f860e4c1608bb90c021824163871881c3049c3048730804b0a9c012810901c2083414d8336824f1824154872881c304240708127001e093a093c10907260c7a084c5cf021202dc03f8211030a056c23d81730242237446c812711bd05ce425884f024e212203fc211030a13f40ff846f00fe0c820adc109016e08440c282b102b6060205bc211030a13f417b80b682b7084427e818513f604840ff820104c62c6c0ad81730ee22c5410f8adc824308444fd818513fa13f417b823902f6018c0908923115217f4138429b8c120aa4247870082f706140cd815f056903860c284fd12120384100410987260abc0c284fd0422019417b819b017605ec052c1430211027e1598080804b061427e8025013e07241068203001e173c127409f813e1d6a012c2af030a)) (q (ReplayFast.packedGroup 6 0x2c020a4c141001e05163038b0080d318843f280e300ca003c28185f70b2a1e1c37b87b90f9a01a4246877502aa1e8a07bc0f70ec504fe24387688277063c13781aa8037072c00d404588620112006c439001904a61c2827e822b13ac14c410b8f061bcc09a87c281ef1d9c09a86e281d70ccc3ac40e3820e02ee280821b001e2cb2045c0cd04ea16ea041c0e303820e1c0a6401b842a08d400d81a480ff0e8c1c2857c80930a240f2400f801e012443b808080e70db40a982870aee2fbc219830a80cb136c032406386e2020a02cc1d700fd003e045804900b2018c00786bc80c7018c23a845c80c702ec4a5405981ee0164000808b1052012428385f70b721ffc0318b69020a197c0eb8073095601fe11a816f04620274036407380021fb4120852708a601fa02cc0730d7a01cc000808b1052141c2fb87ff0b2a01640758629092a114c4ab877481d700043f6407381160124000800f01ee01cc23a80eb114901ce03988a081ef0124007800101ed03ae075861e81ef03dc084408b8116041e2e38854820716f45ca864280ab145c02a40f78ada1882075cb650c060c5c434825500e6123c123408b8092022c29a84ab011622c40af80010b4201ea046c3e304d9022e19a808b0b4210fc3a5408b80021882008c36d050a022c2b9801080cb137426f889480b3023402c8489102e238403288b481bb0dbc14785ad11a9036e06c8044809304c423c8049016f1d3424587d2816b220c24587ea811b228c24587f280ff151c4314049809222c40af800102de01ec03f85a10ebd01fe24585a10e6d01ee3b5805789161ce2024c5cf00ae012422e856d02d9015602a85b880e723ec4a7882f119e01960cf822080930004024405788f6100a024c7f10916227a000c001000f04a40034025886214f413285f2800f001c254402387fa12ca00ac65f02e2008a008cb9305c500162198435010d0006002800100220dc43528015004a0c1c1a9813d084d0096039813e802b11fc0404011802a001400080490952004400fc3dd06a61082008c4a9060e0f74008865f00ae248424f80248023004414a801f0169018e3708059923e1244418402589a210c41848144803f24842688447098e130425d8024802b0014000801500c601640c98195031604840b88065003e111a032c005099212ec099820705ee026c0c3813d02d5018e0028001009212a400a812104d212941a88353051901660028001002a0484024805903ca007e13b801f0d7901660008005095200541838353024207941e882690519012603f8000802b13f42eb8431030a012414080150be5007e02c864306ee1d1424587b8802b10c427f80b70101000600a8001000a0414008865f00ae0a2400f80d716ee041c0d9401f802a000400281b9020a007c13982890022197c02b85330976023424183d9115900560008005020a06e400a820d02de07a409d85690c7d00560318065002a05240008005001e141c2fc807b020a007c0f28195074501ee13b807a811b07941d18197011901ee0b9807a811b111c0f283a30976249a032c005000204140dc80dd00ca08340b781810ab501960008005020a0e3406e8063001e06e406180a70216019408a86bd177212ac30a86430bf20c642e580ab079e1bc2032c10b0d7a2ee425586430bf20c642cf84ef133602ac20d82250dc9018e00280010422019408280d701d500560008005020a004432f800f037213442eb84fd116210c423f881f054609dc0f1806307f6124c046859d06ea005435e40d58266111a03dc5bd073a190a03ac0d50951018e16f818d0a7901665dc85f90aba190a00acbb900b217e42ae841e801f0a1c2bb836d0866249403a83230a920c2a000c005001e000403d801500c61e6a03dc65f041a07240b78b77057e07a42198087128900560028015001e197c03d81031242235c02b802301b61e540d7879107d203da081c6e90f1e18243aa407b800a005400781410cbe11e403d892111ae015c01180db031e08f457b806705a2297206dc4ff127901ee0a080c309da08f45524015800a197c10880151242235c05c802301ae040a031c4790fa9018639f84910f1900560078001002a1e943ea848908f2243a00ac00f000204c4002847902f608440308063002a10cc2b8807b164a2a4418987a080c7063c59182c905a22c7c5348063052d0186134821101b62404022806104ca111a093c1c9022d018626c85070c060c5c0308127040901862238061057d05ee470848911f9041e04d80bf008202d207dc34b006902d60f28037857e0a540994001801e001405a80010272197c4928141020e007c0e9818f006e108c0c3806710de028c0fc80190352000c0d0879b0eee03ec3b64037801e001432f8925020e02d40a0817b013606440c3803702d50646002865f124a041c04d81e50412061c0c8816a82f7001405a800f027205040bd816f0186061c01b860c830f1ba423c86f482f7001415f820502f6060609d824e82f7001405a813901862aa40b9c4ef0916266a0b5ca69155203c45764139851e15d42bf4001801e001432f892500020374083c02302660a0422340b183ca0a0405841038286040a05ac107032a001405a82930502197c01180d7042203aa083c005016a0a4c140865f0046035c10882bf09760bdc0c880eb8286041a05ac00503ca) (ReplayFast.packedGroup 6 0x174035863880cf01840b78083124a019a01cc193007201e602e8638808f17141da4039820204b40308083057e12ec1ff807f00ba08540418005124a083415f84bb01ca2ddc01c84c70a26135408d87990192000c053804700f101fe069808080d323bc049406180fe023c0348bc300c1023e28780608027004c042407f842e018602e8662807700ec193405d802e0174030407d8a56056a039c1350e9101761068016808701a410b80170cc601a410b807300fe05bc00b80a1057e10cc2e381e5049a0854041804304d62cdc598807d05a20174535408b8f1204d43e44073839608d403f865f00e5021608c823080ff005c03482170c7101ce128819c80d705bc15f84c903d101a6035823500d1019e32f806700e5015e02b883280fb2cc459982cd166d01ae035814f10a901ce0c4819a80d701cc0b7806a80e7068c26482bf00d7005c31c40698a22005c12680a116350196246871c8047008c399406180022cb202cc1950239015e245895080ab044c1e0403596ae00d458b4051879629e2024c04900a20b4c16a8a8080a329ec16b8b58809f2c0454080ef15ad01265a28b3f05b229ba023c31b06bd00d62428b5e8047122c3844017802e1dac02b80178046013c01e80168047008c00780350f0e01243ba4035802e008c027875f09be003c28281bf179a02a42fc858d0d9e057c2de874f09221e8c0a887af008e1efc01a80b100a21ee2027c02310a5012626f85050c060c5c062403586ee00d45ca404786f21fd401ac5b504ee10aa011c0eb001e1b8401a83a9002e03a43f285a30046122c3a184df0a0a17dc2ca85f90e76167c11d82230b0a047c2cf84df038e088c02481f501320de408840238fca1b840758035002e011c02a800f0046122c02787368047173c24580230e9a1cdc45c874680470f6c01140558b461e7a011c02307fa1942027c4df0a0a17e42c6845b175602a402784df0abe1412027c15f116206fc3ea807d06f21f0402880b0806b00d400b803d0fc9011e0b780468093137c11084810bd900d602487e5002e015401a805909be003c28285f90b7a122c3ee87df009e009e0138b9480b3137c00785050bf216f422d815f03ca09dc24580690e85015625580490fca137c00785050bf2116c0af848b0912079413b81031021013e26f800f0a0a17dc11785ff05f6122c3ee87e300fe1f6a024c04909161cda024c4df0912122c007845b02be1f9428285f90b1a2eac05481510e8100f608b816f025900d61b6808480632e2401a4017802e00c43b54017801e137c01885030c060c5c01e804f0092016400b805500c205bc15f84330cbe2ddc0aa8073128a01b202ac00f09be140c301831700aa018643484f70fb1005e0188049009e003c26f85030c060c5c30381410b0a095c11c8775045206c40ac80df002d01660188049001e137c28185f716d200f402c80fc80b70504580405983f6016c1f182ef0fb1013e00784df0062140c2fc858d0ebe2eac03088cc80931e1c018c0bb10aa05bc0f282bf020e003c01e84330cbe122c24487410106010c0188101024100c625d84c702de076421d814111ce182c5a78ab5160e0114580808f00b2013c01880df047a06b40b3806b162e15ec0a582c3053e04c201fc5e5175500f601e87b9017621540b7803d007e1ebc448815c807b00fc024803d0176041c42a800f00ca140c2fc85bd16ee09dc4688b4f016a022c2458b950fdd022e44682a1111d01fe1bb84df00fd00f601e8b650bf216f405d885516ee09dc2458069972a1d1201ec0bb020e00fc024800f007a2ddc4688b4f0916202c40e82a1104100f601f803c8093012405d80690c42020e0b7815280d301240348489110901a600780490176041c03480650a0617e42de80830c4101a6024803f0ec9012605d804900d205bc0a9848b09122042039c059020901a60458049809200fc05d806916ca17e42de80730106121c245870480e703842b6872110ee01cc01e4083813e2dda03fc42f00fa0a8423081ef02e901a600780cd01ca2b5a024c7630b1e003c28185f90b7a00fc2808b2d043604245bb827701ca2b5c03480cd172a1c4a01fc03f01060a24280800f01c601fc024814101ee02f2041c0490ed604fc024c03f01c6003c041804901ba03ae245873c81bb140403f814105122ddc0f2821b02be2bbc2d080ea817b2bbc5bb821a8093003c01f80830a02038c03f81410c0e2bbc10d816f009101fe144807f03ca065c59640838fca1f3408480e300ca003c2818603062e020c303825881071ee41768083001e033456b408b890e1eda034c48b100501863af874f10a616841bf815f01520544335403f801e00fc280821b165900fe034816f000a1fb4071806500d205bc00280dd00c2003c28185f7045e17fc17c808b0f021e143be86e70ef2226401f82da811703740a0808b00d205bc0718065001e140c05e82bf16020ffc5a782a1028b08643da40dd80d205bc00280dd00c103f60a08144811701a40b7800501160182002c0050a6d0376034808b01ba1b8205ec16f0bf2167c3a680fd0ee608d403681cd017a032609982be8117038c032800f0a06022c2fb4005800a0542045c22f0b2a1e1c37b87d30f72033415083b7076a022c1f184af0472090406487d909260af201fc03f0efd01a603481498292050400784870216))) (q (q (ReplayFast.packedGroup 6 0x174a010c78106da001436380c100ca06fc12080ed0b76015c2cb802104b500d604a836d004e007c03e402580520254145836d045a043400f8009003a009401a848d122900d608687b5021a1df41208357000a1b1c10c803500ae096c05f809d011a0242014c10d00120074014406187d209040624029804e007c1ab80050d8e1bcc014884510ca030442c824100c100a601487b6812b0434013801f001200741ab80050d8e025404c80a10e4a1cc438a872b07d217d2050c01f0142211443280c110b20904364805b019a045430840a189d2007c0df80290efa24dc49c8241026a17c422983608053007c3e887c3019a06fc01482410f050266012894b1292218439788f707d206fc0668342812b003c012801f0faa1f141f4823d082e17445b482ef0f0900265e1801d012a1b1c050810d004e007c1ab809910f62284449870f07d200242e88b690a4a227a04cc01d012a1b1c050810d003e0b741ab800f06da05042468885111621d438681350132114457b40a1804e226c007836d02fd025600e8bc3113a007c452810d004a0fa41ab86c70e2221f400486910bb500be00c805704b50006017800f0001022e1668130810b0b2c0984083859e04c203cc2d5026101ce16c813080e30b44098406f85a604c2036c2d70261016e150813080b30f24203405787b202d2025c34101c1010e0588932807b012c0694039810a04c2001c0030261007e3408007800e122c00f400180021f3a018c001011500be000805680470004067401f80021d4200bc0010cc5003e23b8130801b000431c40078fae000600780010036192c0038043002d001e0a4801b001e0f841b780af001e006c002806d0a1a007c0dd80070b01000600e8000800f00c411b4001802e0004003803d005d001e007805b0b36016c0118017017a17dc11785f90b1a001c000815f001e0a2422281310072076c0de806f02820164186800d0ac22c0405a807303d608f448d84910f3901be007801702be02f42fc858d0072076c000821100461d5c02d85b101d207140f0892103da0e4c00a80d7158a01bc0a18aee80df04940384039804600e202dc023002e02f42fc858d02be02a40f08038805f20ac085805a804704e40074019870602d2007c0a7001e03c400b80bd0bf216342de88150032057c017802304ee076c2588394805f02f42fc858d0032057c078800502e60782011c017017a17e42c680f10032057c433885501ee007440a821103b607840e181c5015a2c842eb8603062e001405080db164e097c011848b0f8e193c3e9878701ca03742a1813701c5008e2ff82fb0e9e1d3431b873d08be00bc1218542803321540f2881501ee02f42fc85bd01e209dc42380f9004600f400c87268047215400d8083102a09dc03780b500f20a4c4588023012a250409940f7800e03dc245875281ef001c07888150c1200f439a40f1800a217a071c243048a038a077c22b0169024604880b481d7293c1e58a6c8047008c1c440df89d607da04ac3ef06ba0f12037c06f0129031e13c8130816b1efc2458746814f07b400b4023899e134c26a80c701be27ec0cc8023016a030c0538980816b147428f84d309aa27144b680f10169008e51d84cf004600041dd40df827a031e0638017001e1002063c4cf09a218e205ac0c3016902c60038681126102863ba848b0e7500d620a8644804f02842b54025904e122c49d4007800e005a009c195057d00360128273001a02f42fc858d0862037c0af81db096214d42de85d704ee004a006c431001a14cc012400d818e00140588001017a007406085f90b7a009c3af80eb04fa124c315800d035200d2075c48910a1009e42d802710ad00be072802e81a7034c1fa404d81a60132072c0d305c1038e0698c3081c3164c18240a78692000405340df872e006a06ec3eb0932043a06dc54d0061034e31d848b0ca50326225801a8117022c37c40bd8002142202ac34f0671012602485ab0186079c1c08054809302f406140038006234402440bd8702182a039c6df00e61cf204fc3710a22051c0cc8069013d00ee002821a8033001400d8019090e032424585bd0e0a02f401d86ff09de16fa01dc01907c201b40b0828f0075032626c8bc8817b122c3814033845a00ca042c085017900c601880fa818f14d4091401f868e007a062c21309622302060c2e70fc102f657c8af30596297a018c0190061007600e801a810310cc0da401980320bfc040401980320f6c05740bb87922dc205ac98513061482058c49d103d029e00b83488143064c288409f8aa6006a04cc3e90c0a089a049c3c90809023e23184970951021604282c905ae2962042caf105a2295a041c153003501fe24a875e804b13f42eb8185004901e61408293018d01b62d5812880d70ddc27382f28067096c01981ab04c202fa033c43101b50186271817880bb011415f401b8036122c3354043801e00f61088b2c8073001425540218b1a1ad200dc6d50e9d004e1ca8642800b041c0028bc3000a143c021400580c2001411a84d50a2e14841ed83d3039600e404280130042006a01cc1a5032601b2002c05d000a05bc31c400580ba18e401c8043007a0014030820d057e249409380c10136093c102403d8072010c106806a800b018403c816f000900e6003805d007a00e402e80670c7100f601e863880d7) (ReplayFast.packedGroup 5 0xc43be802f075614a2017c041007a015430784e1037e00c43be842d0826162c5d581db0152110c5da83ed05e600bc2984055807a010427081bf085a17bc2c68bab01520194006877d06fa00ba020c03d085a06fc270824100aa14fc06585f504aa0f8c2d285ef06ea0eac02e80410781016602c803d037e01b4037853100c2031c216806a80df00f4036800f085a06fc270844f001a1df402d84610bba17bc1ba837d00ae01245a7406d807a12542498819091a238a00cc77d06fa0ddc298802f0032039c5a783ad15ad019e073802e80cb14c41bb8060807b125401e801d11f10186018877c807b007403081bf09c2019422b817700ce14fc0368ba106621b3c5d581630bea01bc1d5812f012e034401e856706f61122037c5f5075607743db800d0f5501b61208bc680cf090402a4065848206fc02a8b9680c3018400e880480c301940308041048206fc2708055172e14fc22b80cb0bea0f8c12a85a50bde0dd41e04065837e007412080370e0a01542dd4061803a209202ec48f0e8901660df824109c207cc02ac32d178d0146028801b00a7001c12d402583320092028c02501fe04f2024c12b0b3203ba022c3e507da1f2a003c22d000d010627880068077051c0034021868a008200cc00700ae00640d5827b001a051c02a8233002100de3638006806b006c00688d10275005e00b80068067027c0034031821a001a014cbc3000d008e0638248804305a40084015802a0084014803100da008c528403196760f2c570402980e601bc0754021804201cc0378a70804329f40368b40802b008402980790029009e01388710e59009e1f683e70e45006e1f0801a804b1444003401d804e001a00bc0270065004600c801080270ddc27182f0801b004c086800c802b2b945ad83cb16a9004e00e8559003a14e4064853b12420a5402b8017021a00940148445002601dc064801d0a76248414a853900ae005c08680250052036449080148053007c45882bf011e10d4033854502ae0162012c03b006100760868029004a00740c98031828200c45764025804a120c14180b3002a00a601480c900b900a604d8037090600960648017073e00940da8081097610d421880b9010e0122012c02501360e7c02080d4804b0324022839f088d008e53a83cb14f9005e5e180230b46005a011cbbd00190086542805114a500260048af515fa01c452d40098012020c0458a5e801329640398af8800300240a380008013002400b401180ae03ba004c28f00190006004800105120044011400180120004147801680130074004822d012a0db40148025006a00840328061004e1b1c24d406586da)) (q (ReplayFast.packedGroup 4 0x1342a7805f005600b41cd81de802b1cc438a80190bcd003e007800110be003400f801d006e1cc438a80190a4e183c2c6803e801f0004006801d10be003c008c5310016010a007c85f001a007c00e800f002200c449c401190be00340058061001f13a40df8377019a016c0c18046801b00a403d400b8032002a004c0310065001e00087b280071bb4000c03b000200dc001800507ba014412580168007018c000c025006e001c01a8015001a000c00f809300a2028c008800f00120004581804f004d00560068003003e024c003801b02fa04ac4688014803700dc0068003003e024c00380510022003c00480bb00022c0c57d83cb15b1003e0068003003e024c00e8007028a08f4085804500b6003c5a94011803e0074003800300a200340178039047a003c0854007800e003400d81ab04f6029403a82ea8007003401080110466000c174827b00960baa001c0210022015c003800300a606ac18a801d04cd000e00680028043003401e802100060034034403d801a007c204402f812600e40a2804516a62d1c0428a848033007401486210032001403f40198082016422c8453007a10b40df81ed09c2113c017852303e200642f785c50772018200cc06506ea00343be801906fa015c024806715a500be02081bf09c201542cb860f03ea) (q (ReplayFast.packedGroup 3 0x240018001000d00260078009001a217c005800f091e00dc2438706801702ac0df80228013003c006803710be0024001800b085a06fc00f803700221c5c009858b0da21bf2008c00b06ee10b40088377003e00dc1d3870a8023006445e88c2801700c400f80370e521df400c820f02ca1c02004c0010062003c006801f006e217c00880ab002e1df400581dd0b220bf40048847018607ac0a0843d154d0046000885f001a001e00f85310016001a007c001001a007c00e803710be003c01880150036005c008401b9272002c3be4017815613a40df8377019a060c2b785970b8a03d407985bb01be0ecc1da8089054a) (ReplayFast.packedGroup 0 0x3b016e0014006803710be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18226 : (runProg 6 (evenMask 217) (s18226,get4 s18226 0) p18226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h69 h78 h79 h84 h88 h108 h116 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1221 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s18226 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5237 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1388,(R (R Z6562 u28 28) u116 116),Z1388,Z1388⟩,Z2444,Z3863⟩,⟨⟨(R u71 Z329 71),(R Z5441 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1744,(R (R (R Z6879 u44 44) u108 108) u116 116),Z1744,Z1744⟩,(R u54 Z2726 54),Z4390⟩,⟨⟨(R Z594 u108 108),(R Z5652 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1902,(R (R (R Z7484 u44 44) u108 108) u116 116),Z1902,Z1902⟩,Z3071,(R Z4775 u86 86)⟩,⟨⟨(R Z942 u20 20),(R (R Z6154 u44 44) u108 108),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u121 Z2112 121),Z3501,(R (R (R Z4984 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5272 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6640 u44 44) u108 108),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2501 u108 108) u128 128),(R Z3998 u96 96)⟩,⟨⟨(R u65 Z422 65),Z5498,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1773,(R (R Z7049 u44 44) u108 108),Z1773,Z1773⟩,(R u120 Z2859 120),Z4490⟩,⟨⟨(R u7 Z710 7),(R Z5748 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1971 u118 118),(R (R Z7746 u28 28) u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),Z4867⟩,⟨⟨Z1044,Z6236,Z1044,Z1044⟩,(R Z2183 u108 108),Z3613,(R (R Z5007 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5343 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1560,Z6708,Z1560,Z1560⟩,Z2576,(R (R (R Z4070 u14 14) u78 78) u96 96)⟩,⟨⟨(R Z488 u78 78),Z5561,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1816,(R Z7248 u28 28),Z1816,Z1816⟩,(R u121 Z2958 121),Z4602⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5819 u117 117),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u71 Z2007 71),Z7809,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3326,(R (R (R Z4926 u14 14) u78 78) u86 86)⟩,⟨⟨(R u57 Z1242 57),(R (R Z6336 u44 44) u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2238 u108 108),Z3715,(R (R Z5035 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5403,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u1 Z1672 1),(R (R Z6802 u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2637,(R Z4262 u96 96)⟩,⟨⟨(R Z541 u79 79),(R Z5603 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1857,Z7372,Z1857,Z1857⟩,(R u57 Z3029 57),(R (R Z4735 u14 14) u78 78)⟩,⟨⟨Z869,Z6004,Z869,Z869⟩,(R Z2055 u56 56),Z3413,(R (R Z4950 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6448,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2391 126),Z3793,(R Z5201 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5246 u86 86) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1392,(R (R Z6588 u44 44) u108 108),Z1392,Z1392⟩,(R Z2452 u79 79),Z3875⟩,⟨⟨(R u7 Z339 7),(R Z5460 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1752,Z6925,Z1752,Z1752⟩,(R u62 (R u54 Z2780 54) 62),(R Z4430 u96 96)⟩,⟨⟨(R Z598 u108 108),Z5686,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7588 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z4782 u86 86)⟩,⟨⟨(R Z969 u87 87),Z6172,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u121 Z2121 121),Z3522,(R (R (R Z4989 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5294 u86 86) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1481,Z6656,Z1481,Z1481⟩,(R (R Z2506 u108 108) u128 128),Z4018⟩,⟨⟨Z440,Z5508,Z440,Z440⟩,⟨Z1788,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1788,Z1788⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z4510⟩,⟨⟨(R u7 Z719 7),Z5755,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1976 u118 118),(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z3234 u61 61) u64 64),Z4875⟩,⟨⟨(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R Z6256 u28 28),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1072 u69 69) u86 86) u87 87) u117 117)⟩,Z2189,Z3618,(R (R Z5014 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5354,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1592,(R (R Z6744 u44 44) u108 108),Z1592,Z1592⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4097 u14 14) u78 78)⟩,⟨⟨(R Z492 u78 78),(R Z5568 u117 117),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1821,(R Z7263 u116 116),Z1821,Z1821⟩,(R u121 Z2962 121),(R Z4634 u117 117)⟩,⟨⟨(R u1 Z814 1),Z5838,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),(R (R Z7819 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3341,(R (R (R Z4930 u14 14) u78 78) u86 86)⟩,⟨⟨(R u121 Z1265 121),Z6356,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2295,Z3722,(R (R Z5040 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5422,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2660 u116 116),Z4290⟩,⟨⟨Z546,(R Z5619 u96 96),Z546,Z546⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z7413 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u57 Z3033 57),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨(R u84 Z892 84),(R (R Z6016 u44 44) u108 108),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u120 Z2064 120),Z3425,(R (R Z4960 u14 14) u78 78)⟩,⟨⟨Z1338,Z6472,Z1338,Z1338⟩,Z2407,Z3824,(R (R Z5209 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5259 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1428 84),Z6602,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3883⟩,⟨⟨(R u1 Z389 1),Z5473,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1756,(R (R (R Z6997 u28 28) u44 44) u108 108),Z1756,Z1756⟩,(R u62 (R u54 Z2792 54) 62),(R Z4450 u96 96)⟩,⟨⟨(R Z621 u14 14),(R Z5713 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1928,(R (R Z7627 u44 44) u108 108),Z1928,Z1928⟩,(R (R (R Z3123 u108 108) u116 116) u128 128),Z4808⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z6200,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R u121 Z2128 121),Z3569,(R (R Z4993 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5303 u86 86) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1498,Z6672,Z1498,Z1498⟩,(R u121 Z2535 121),Z4030⟩,⟨⟨Z469,Z5524,Z469,Z469⟩,⟨Z1796,(R (R Z7163 u44 44) u108 108),Z1796,Z1796⟩,(R u57 Z2947 57),Z4562⟩,⟨⟨(R u7 Z725 7),Z5777,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1986 7),(R (R Z7778 u44 44) u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3260 u128 128),Z4893⟩,⟨⟨(R u7 Z1141 7),(R (R Z6280 u44 44) u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2210 u44 44),Z3644,(R (R Z5019 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5364,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6774,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,Z2619,(R (R (R Z4106 u14 14) u78 78) u117 117)⟩,⟨⟨Z515,(R Z5577 u117 117),Z515,Z515⟩,⟨Z1828,Z7275,Z1828,Z1828⟩,(R u126 (R u121 Z2996 121) 126),Z4666⟩,⟨⟨(R u1 Z827 1),(R Z5864 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2022 71),(R (R Z7829 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3359,(R (R (R Z4935 u14 14) u78 78) u86 86)⟩,⟨⟨(R u121 Z1276 121),Z6400,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2342,Z3758,(R (R Z5046 u14 14) u78 78)⟩⟩,⟨⟨⟨Z259,Z5429,Z259,Z259⟩,⟨(R u65 Z1701 65),Z6860,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2664 u116 116),(R Z4318 u96 96)⟩,⟨⟨Z557,(R Z5631 u96 96),Z557,Z557⟩,⟨Z1873,Z7461,Z1873,Z1873⟩,(R u121 Z3047 121),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨(R u84 Z906 84),Z6028,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u120 Z2073 120),Z3441,(R (R Z4973 u14 14) u78 78)⟩,⟨⟨Z1358,(R Z6488 u116 116),Z1358,Z1358⟩,Z2428,Z3837,(R Z5216 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5266 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1440 84),(R Z6624 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u1 Z405 1),Z5487,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1761,(R (R Z7018 u44 44) u108 108),Z1761,Z1761⟩,Z2842,Z4470⟩,⟨⟨(R (R (R Z647 u69 69) u78 78) u79 79),(R Z5739 u117 117),(R (R (R Z647 u69 69) u78 78) u79 79),(R (R (R Z647 u69 69) u78 78) u79 79)⟩,⟨Z1957,(R Z7734 u28 28),Z1957,Z1957⟩,(R u126 Z3198 126),Z4843⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),Z6216,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,(R (R Z2160 u44 44) u58 58),Z3575,(R (R Z5000 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5328,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1553,(R (R Z6692 u44 44) u108 108),Z1553,Z1553⟩,(R u121 Z2548 121),(R (R (R Z4054 u14 14) u78 78) u86 86)⟩,⟨⟨Z481,Z5551,Z481,Z481⟩,⟨Z1808,(R Z7192 u28 28),Z1808,Z1808⟩,(R u121 Z2954 121),Z4586⟩,⟨⟨(R Z780 u14 14),Z5806,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u7 Z1993 7),(R (R Z7799 u44 44) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319,(R (R (R Z4922 u14 14) u78 78) u86 86)⟩,⟨⟨(R u7 Z1148 7),Z6304,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2215,Z3663,(R (R (R Z5025 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨Z141,Z5384,Z141,Z141⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6786,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,Z2632,(R Z4190 u86 86)⟩,⟨⟨Z523,(R Z5589 u96 96),Z523,Z523⟩,⟨Z1837,(R Z7305 u116 116),Z1837,Z1837⟩,(R u57 Z3019 57),Z4702⟩,⟨⟨(R u65 Z849 65),Z5980,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2041,(R (R (R Z7844 u44 44) u108 108) u116 116),Z2041,Z2041⟩,Z3382,(R (R Z4945 u14 14) u78 78)⟩,⟨⟨Z1288,Z6428,Z1288,Z1288⟩,(R u126 Z2380 126),Z3763,(R (R (R Z5053 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z5435 u96 96),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨Z1726,(R Z6872 u116 116),Z1726,Z1726⟩,Z2674,Z4346⟩,⟨⟨Z574,(R (R Z5639 u96 96) u117 117),Z574,Z574⟩,⟨Z1894,(R Z7472 u116 116),Z1894,Z1894⟩,(R u121 Z3057 121),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z935,Z6076,Z935,Z935⟩,(R u57 Z2089 57),Z3471,(R (R (R Z4980 u14 14) u78 78) u96 96)⟩,⟨⟨Z1373,(R Z6552 u28 28),Z1373,Z1373⟩,Z2435,Z3859,(R (R Z5222 u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5238 u86 86) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1389,Z6576,Z1389,Z1389⟩,(R Z2449 u79 79),Z3864⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R Z5450 u117 117),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87)⟩,⟨Z1746,(R (R Z6880 u44 44) u108 108),Z1746,Z1746⟩,(R u54 Z2729 54),(R Z4406 u117 117)⟩,⟨⟨(R Z595 u108 108),Z5673,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1919 u69 69),(R Z7486 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4776 u86 86)⟩,⟨⟨Z943,(R Z6162 u116 116),Z943,Z943⟩,(R u121 Z2115 121),Z3503,(R (R (R Z4985 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5273 u86 86) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6644,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2503 u108 108) u128 128),Z4002⟩,⟨⟨(R u65 Z424 65),(R Z5499 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1779,(R Z7072 u28 28),Z1779,Z1779⟩,Z2868,Z4494⟩,⟨⟨(R u7 Z713 7),(R Z5749 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1973 u118 118),(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3231,Z4869⟩,⟨⟨Z1046,Z6240,Z1046,Z1046⟩,(R Z2185 u108 108),Z3614,(R (R (R Z5008 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5345 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1562,(R Z6712 u116 116),Z1562,Z1562⟩,(R u54 Z2579 54),(R (R Z4082 u14 14) u78 78)⟩,⟨⟨(R Z489 u78 78),(R Z5562 u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1817,(R (R (R Z7253 u28 28) u44 44) u108 108),Z1817,Z1817⟩,(R u121 Z2959 121),Z4614⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),(R Z5828 u117 117),(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R u71 Z2010 71),(R (R Z7812 u44 44) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3333,(R (R (R Z4927 u14 14) u78 78) u86 86)⟩,⟨⟨(R u57 Z1244 57),Z6340,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2239 u108 108),Z3716,(R (R Z5036 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5404 u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z1678 1),(R Z6808 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2651,Z4266⟩,⟨⟨Z543,(R (R Z5604 u96 96) u117 117),Z543,Z543⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z7375 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R u57 Z3030 57),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z881,Z6008,Z881,Z881⟩,(R u120 Z2059 120),Z3415,(R (R (R Z4953 u14 14) u78 78) u96 96)⟩,⟨⟨Z1326,(R Z6456 u28 28),Z1326,Z1326⟩,Z2401,Z3794,(R Z5203 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5248 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1393,Z6592,Z1393,Z1393⟩,(R Z2453 u79 79),Z3880⟩,⟨⟨(R u7 Z341 7),Z5463,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1753,Z6964,Z1753,Z1753⟩,(R u62 (R u54 Z2781 54) 62),(R Z4434 u96 96)⟩,⟨⟨Z599,(R Z5689 u117 117),Z599,Z599⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z4783 u86 86)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z6176,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R u121 Z2123 121),Z3563,(R (R (R Z4990 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5299 u86 86) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1495,(R (R Z6660 u44 44) u108 108),Z1495,Z1495⟩,Z2507,Z4022⟩,⟨⟨Z456,(R Z5513 u96 96),Z456,Z456⟩,⟨Z1790,(R (R Z7135 u28 28) u116 116),Z1790,Z1790⟩,(R u57 Z2940 57),Z4518⟩,⟨⟨(R u7 Z720 7),Z5760,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1977,(R (R (R Z7763 u28 28) u44 44) u108 108),Z1977,Z1977⟩,Z3257,Z4883⟩,⟨⟨(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),Z6260,(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117),(R (R (R (R Z1073 u69 69) u86 86) u87 87) u117 117)⟩,Z2202,Z3619,(R (R Z5015 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5356,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6754 u28 28),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R Z2611 u118 118),(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z493,Z5571,Z493,Z493⟩,⟨Z1822,Z7265,Z1822,Z1822⟩,(R u121 Z2963 121),Z4642⟩,⟨⟨(R u1 Z817 1),Z5856,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),(R (R Z7823 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351,(R (R (R Z4931 u14 14) u78 78) u86 86)⟩,⟨⟨(R u121 Z1268 121),Z6368,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z3735,(R (R Z5041 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5423,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1695 65),(R (R Z6852 u44 44) u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2661 u116 116),Z4294⟩,⟨⟨Z547,(R (R Z5621 u96 96) u117 117),Z547,Z547⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z7419 u44 44) u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R u57 Z3034 57),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨(R u84 Z894 84),Z6020,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2067,Z3427,(R (R (R Z4962 u14 14) u78 78) u117 117)⟩,⟨⟨Z1339,Z6476,Z1339,Z1339⟩,Z2409,Z3830,(R Z5210 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5261 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1429 84),Z6604,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3885⟩,⟨⟨(R u1 Z392 1),Z5475,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1757,(R (R Z6999 u28 28) u116 116),Z1757,Z1757⟩,Z2825,(R (R Z4454 u96 96) u117 117)⟩,⟨⟨Z625,Z5719,Z625,Z625⟩,⟨(R u54 Z1934 54),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4828 u96 96)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),Z6206,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,Z2136,Z3570,(R (R Z4994 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5305 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1499,Z6680,Z1499,Z1499⟩,(R u121 Z2541 121),Z4042⟩,⟨⟨Z470,Z5527,Z470,Z470⟩,⟨Z1797,(R (R Z7167 u44 44) u108 108),Z1797,Z1797⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4570⟩,⟨⟨Z758,Z5778,Z758,Z758⟩,⟨(R u7 Z1987 7),(R (R Z7787 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3261 u128 128),(R Z4899 u117 117)⟩,⟨⟨(R u7 Z1143 7),Z6284,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2212 u44 44),Z3645,(R (R Z5020 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5369 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z6777 u116 116),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,Z2620,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨Z518,Z5580,Z518,Z518⟩,⟨Z1830,(R Z7276 u116 116),Z1830,Z1830⟩,(R u126 (R u121 Z2997 121) 126),Z4670⟩,⟨⟨(R u65 Z843 65),Z5868,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),(R Z7830 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3372,(R (R (R Z4936 u14 14) u78 78) u86 86)⟩,⟨⟨(R u121 Z1277 121),Z6404,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2344,Z3759,(R (R (R Z5047 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5430,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z6865 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2665,Z4322⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5632 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1885,(R Z7466 u116 116),Z1885,Z1885⟩,(R u121 Z3048 121),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R Z915 u86 86),Z6044,(R Z915 u86 86),(R Z915 u86 86)⟩,(R Z2078 u72 72),Z3443,(R (R Z4974 u14 14) u78 78)⟩,⟨⟨(R Z1363 u28 28),Z6492,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2430,Z3840,(R Z5217 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5267 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1443 u96 96),Z6632,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2482,Z3986⟩,⟨⟨(R u65 Z415 65),Z5488,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1762,(R Z7020 u116 116),Z1762,Z1762⟩,(R Z2850 u56 56),Z4474⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u79 79),Z5741,(R (R (R Z649 u69 69) u78 78) u79 79),(R (R (R Z649 u69 69) u78 78) u79 79)⟩,⟨Z1961,(R (R (R Z7737 u28 28) u44 44) u108 108),Z1961,Z1961⟩,(R u126 Z3199 126),Z4849⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z6220 u44 44) u108 108),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z2161 u46 46) u58 58),Z3579,(R (R Z5001 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5334,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1554,(R (R (R Z6694 u44 44) u108 108) u116 116),Z1554,Z1554⟩,Z2560,(R (R (R Z4055 u14 14) u78 78) u86 86)⟩,⟨⟨Z482,Z5553,Z482,Z482⟩,⟨Z1813,(R (R Z7198 u44 44) u108 108),Z1813,Z1813⟩,(R u121 Z2955 121),Z4590⟩,⟨⟨Z783,(R Z5807 u117 117),Z783,Z783⟩,⟨(R u7 Z1995 7),Z7803,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321,(R (R (R Z4923 u14 14) u78 78) u86 86)⟩,⟨⟨(R u7 Z1149 7),Z6316,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2233,Z3689,(R (R Z5029 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5389,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1659,Z6788,Z1659,Z1659⟩,Z2633,(R Z4206 u86 86)⟩,⟨⟨Z529,(R Z5590 u96 96),Z529,Z529⟩,⟨(R Z1839 u44 44),(R Z7341 u116 116),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u57 Z3020 57),Z4706⟩,⟨⟨(R u65 Z854 65),Z5984,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2048,(R Z7846 u116 116),Z2048,Z2048⟩,Z3384,(R (R Z4946 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6432,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2382 126),Z3764,(R Z5196 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R Z5437 u96 96),(R (R (R Z298 u69 69) u78 78) u86 86),(R (R (R Z298 u69 69) u78 78) u86 86)⟩,⟨Z1740,(R (R Z6874 u44 44) u108 108),Z1740,Z1740⟩,Z2680,Z4366⟩,⟨⟨Z575,(R Z5642 u96 96),Z575,Z575⟩,⟨Z1895,(R Z7477 u116 116),Z1895,Z1895⟩,(R u121 Z3058 121),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R Z938 u20 20),Z6084,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u57 Z2091 57),Z3488,(R (R (R Z4981 u14 14) u78 78) u96 96)⟩,⟨⟨Z1379,(R (R (R Z6554 u28 28) u44 44) u108 108),Z1379,Z1379⟩,Z2438,Z3860,(R (R Z5231 u86 86) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5241 u86 86) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1390,Z6580,Z1390,Z1390⟩,(R Z2450 u79 79),Z3866⟩,⟨⟨(R u7 Z335 7),Z5455,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1749,(R Z6881 u116 116),Z1749,Z1749⟩,Z2735,Z4414⟩,⟨⟨(R Z596 u108 108),Z5674,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7548 u44 44) u108 108),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4778 u86 86)⟩,⟨⟨(R u84 Z952 84),(R Z6164 u116 116),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2117 121),Z3505,(R (R (R Z4986 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5279 u86 86),Z35,Z35⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6648 u116 116),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2504 u128 128),Z4010⟩,⟨⟨(R u65 Z427 65),Z5502,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1782,(R (R Z7078 u44 44) u108 108),Z1782,Z1782⟩,(R (R Z2877 u87 87) u117 117),(R Z4498 u117 117)⟩,⟨⟨(R u7 Z714 7),Z5753,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1974 u118 118),(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3232 u61 61) u64 64),Z4870⟩,⟨⟨Z1047,Z6244,Z1047,Z1047⟩,(R Z2186 u108 108),Z3615,(R (R Z5011 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5346 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1563,(R (R Z6727 u44 44) u108 108),Z1563,Z1563⟩,Z2596,(R (R Z4086 u14 14) u78 78)⟩,⟨⟨Z490,Z5564,Z490,Z490⟩,⟨Z1818,(R (R Z7255 u28 28) u116 116),Z1818,Z1818⟩,(R u121 Z2960 121),Z4618⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z5831,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u71 Z2012 71),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3337,(R (R (R Z4928 u14 14) u78 78) u86 86)⟩,⟨⟨(R u57 Z1245 57),(R Z6342 u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2240 u108 108),Z3718,(R (R Z5037 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5407,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z1689 65),(R (R Z6814 u44 44) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2652,Z4270⟩,⟨⟨(R Z544 u79 79),(R Z5611 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1866 u108 108),(R Z7390 u116 116),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z3031 57),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z882,Z6012,Z882,Z882⟩,Z2061,Z3422,(R (R Z4956 u14 14) u78 78)⟩,⟨⟨Z1336,Z6460,Z1336,Z1336⟩,Z2402,Z3800,(R (R Z5204 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5256 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1422 84),(R Z6596 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2454,Z3881⟩,⟨⟨(R u7 Z343 7),Z5464,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1754,Z6975,Z1754,Z1754⟩,(R u62 (R u54 Z2789 54) 62),(R Z4438 u96 96)⟩,⟨⟨Z615,(R Z5703 u117 117),Z615,Z615⟩,⟨Z1924,(R (R Z7601 u44 44) u108 108),Z1924,Z1924⟩,(R (R Z3119 u116 116) u128 128),Z4802⟩,⟨⟨(R u84 Z999 84),Z6188,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2125 121),Z3564,(R (R Z4991 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5301 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1496,Z6664,Z1496,Z1496⟩,(R u57 Z2509 57),Z4026⟩,⟨⟨Z460,(R (R Z5517 u96 96) u117 117),Z460,Z460⟩,⟨Z1791,(R (R Z7148 u44 44) u108 108),Z1791,Z1791⟩,(R u57 Z2941 57),Z4546⟩,⟨⟨(R u7 Z722 7),Z5761,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3258 u128 128),Z4888⟩,⟨⟨(R (R (R Z1074 u69 69) u86 86) u117 117),Z6272,(R (R (R Z1074 u69 69) u86 86) u117 117),(R (R (R Z1074 u69 69) u86 86) u117 117)⟩,Z2204,Z3620,(R (R Z5016 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5357,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z6760 u44 44) u108 108),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R (R Z2612 u116 116) u118 118),(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z503,(R Z5573 u117 117),Z503,Z503⟩,⟨Z1824,(R (R Z7268 u44 44) u108 108),Z1824,Z1824⟩,(R u121 Z2964 121),Z4646⟩,⟨⟨(R u1 Z823 1),(R Z5858 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),(R (R Z7827 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352,(R (R (R Z4932 u14 14) u78 78) u86 86)⟩,⟨⟨(R u121 Z1271 121),Z6380,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2316 u46 46) u61 61),Z3752,(R (R (R Z5043 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5426,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1698 65),Z6857,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2662 u116 116),Z4313⟩,⟨⟨Z548,(R Z5626 u96 96),Z548,Z548⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R u121 Z3045 121),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨(R u84 Z904 84),(R Z6022 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u120 Z2068 120),Z3428,(R (R Z4967 u14 14) u78 78)⟩,⟨⟨Z1341,(R (R Z6480 u44 44) u108 108),Z1341,Z1341⟩,Z2413,Z3833,(R Z5211 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5262 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1434 84),(R (R Z6614 u44 44) u108 108),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R Z2478 u46 46) u64 64),Z3886⟩,⟨⟨(R u1 Z398 1),Z5476,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1758,Z7009,Z1758,Z1758⟩,Z2836,(R Z4462 u96 96)⟩,⟨⟨Z644,Z5724,Z644,Z644⟩,⟨Z1951,(R (R (R Z7648 u28 28) u44 44) u108 108),Z1951,Z1951⟩,(R u126 (R u121 Z3156 121) 126),(R Z4832 u96 96)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),Z6208,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3572,(R (R Z4995 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5308 u86 86) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u126 Z1533 126),(R Z6684 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u121 Z2542 121),Z4046⟩,⟨⟨Z476,Z5537,Z476,Z476⟩,⟨Z1799,(R (R (R Z7168 u44 44) u108 108) u116 116),Z1799,Z1799⟩,(R u121 Z2950 121),(R Z4574 u117 117)⟩,⟨⟨Z777,Z5790,Z777,Z777⟩,⟨(R u7 Z1990 7),(R (R Z7791 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3317,(R Z4900 u117 117)⟩,⟨⟨(R u7 Z1145 7),Z6292,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2213 u44 44),Z3649,(R (R Z5022 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5378 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z6783 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,Z2623,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z519,(R Z5583 u117 117),Z519,Z519⟩,⟨Z1831,(R (R Z7287 u44 44) u108 108),Z1831,Z1831⟩,(R u126 (R u121 Z2998 121) 126),Z4674⟩,⟨⟨(R u65 Z845 65),Z5964,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2024,(R Z7835 u116 116),Z2024,Z2024⟩,Z3373,(R (R Z4940 u14 14) u78 78)⟩,⟨⟨(R u121 Z1279 121),Z6416,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2346,Z3760,(R (R Z5050 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R Z5432 u96 96),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86),(R (R (R (R Z294 u69 69) u72 72) u78 78) u86 86)⟩,⟨(R u65 Z1704 65),Z6869,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2668,Z4326⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5634 u96 96) u117 117),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1888,Z7469,Z1888,Z1888⟩,(R u121 Z3055 121),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z928,Z6068,Z928,Z928⟩,Z2083,Z3445,(R (R (R Z4975 u14 14) u78 78) u117 117)⟩,⟨⟨(R Z1364 u28 28),(R Z6536 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2432,Z3854,(R (R Z5218 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5268 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1447,Z6636,Z1447,Z1447⟩,Z2489,Z3990⟩,⟨⟨(R u65 Z418 65),Z5489,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1765,(R (R (R Z7032 u44 44) u108 108) u116 116),Z1765,Z1765⟩,(R u120 Z2856 120),Z4478⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5742,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1963,(R Z7738 u28 28),Z1963,Z1963⟩,(R u126 Z3205 126),Z4852⟩,⟨⟨Z1023,Z6224,Z1023,Z1023⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3589,(R (R Z5003 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5336 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1555,(R (R Z6700 u44 44) u108 108),Z1555,Z1555⟩,(R u54 Z2572 54),(R (R Z4058 u14 14) u78 78)⟩,⟨⟨Z486,Z5559,Z486,Z486⟩,⟨Z1814,Z7218,Z1814,Z1814⟩,(R u121 Z2956 121),Z4594⟩,⟨⟨(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),Z5810,(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z805 u72 72) u78 78) u79 79) u96 96)⟩,⟨(R u7 Z1996 7),(R Z7806 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322,(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96)⟩,⟨⟨Z1235,Z6324,Z1235,Z1235⟩,(R Z2236 u108 108),Z3708,(R (R Z5030 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,Z5397,Z163,Z163⟩,⟨(R u1 Z1663 1),(R (R Z6789 u44 44) u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2634,(R Z4210 u86 86)⟩,⟨⟨Z535,(R Z5591 u96 96),Z535,Z535⟩,⟨Z1845,(R (R (R Z7358 u28 28) u44 44) u108 108),Z1845,Z1845⟩,(R u57 Z3021 57),Z4730⟩,⟨⟨(R u65 Z856 65),(R Z5992 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2052,(R (R (R Z7849 u44 44) u108 108) u116 116),Z2052,Z2052⟩,Z3385,(R (R Z4947 u14 14) u78 78)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z6436 u44 44) u108 108),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2386 126),Z3786,(R Z5198 u86 86)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5438 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1741,Z6875,Z1741,Z1741⟩,(R (R Z2689 u20 20) u56 56),(R Z4370 u96 96)⟩,⟨⟨Z577,(R (R Z5643 u96 96) u117 117),Z577,Z577⟩,⟨Z1897,(R Z7481 u116 116),Z1897,Z1897⟩,(R u121 Z3059 121),(R (R Z4771 u86 86) u96 96)⟩,⟨⟨(R Z940 u20 20),Z6092,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2095 57),Z3498,(R (R (R Z4982 u14 14) u78 78) u96 96)⟩,⟨⟨Z1381,(R (R (R Z6556 u28 28) u44 44) u108 108),Z1381,Z1381⟩,Z2439,Z3861,(R Z5234 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5243 u86 86) u96 96) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1391,Z6584,Z1391,Z1391⟩,(R Z2451 u79 79),Z3868⟩,⟨⟨(R u7 Z336 7),Z5457,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1750,Z6910,Z1750,Z1750⟩,(R u62 (R u54 Z2777 54) 62),(R Z4422 u96 96)⟩,⟨⟨(R Z597 u108 108),Z5682,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R (R Z7562 u44 44) u108 108) u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4780 u86 86) u117 117)⟩,⟨⟨Z958,Z6168,Z958,Z958⟩,(R u121 Z2119 121),Z3519,(R (R (R (R Z4987 u14 14) u78 78) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5280 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1476,Z6652,Z1476,Z1476⟩,(R (R Z2505 u108 108) u128 128),Z4014⟩,⟨⟨Z436,(R Z5505 u117 117),Z436,Z436⟩,⟨Z1787,(R Z7080 u116 116),Z1787,Z1787⟩,(R u120 (R u88 Z2914 88) 120),Z4506⟩,⟨⟨(R u7 Z716 7),Z5754,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1975 u118 118),(R (R Z7757 u28 28) u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3233 u61 61) u64 64),(R Z4872 u117 117)⟩,⟨⟨Z1049,Z6248,Z1049,Z1049⟩,Z2187,Z3616,(R (R Z5012 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5348 u96 96) u117 117),Z88,Z88⟩,⟨Z1566,(R Z6738 u28 28),Z1566,Z1566⟩,(R (R Z2607 u116 116) u118 118),(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R Z491 u78 78),Z5565,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1819,Z7258,Z1819,Z1819⟩,(R u121 Z2961 121),Z4630⟩,⟨⟨Z811,(R Z5834 u117 117),Z811,Z811⟩,⟨(R u71 Z2013 71),(R Z7815 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3339,(R (R (R Z4929 u14 14) u78 78) u86 86)⟩,⟨⟨(R u57 Z1248 57),Z6348,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2241,Z3719,(R (R (R Z5038 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5414 u117 117),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u65 Z1692 65),(R Z6839 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2658,Z4278⟩,⟨⟨(R Z545 u79 79),(R (R Z5613 u96 96) u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1867 u116 116),(R (R Z7392 u44 44) u108 108),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3032 57),(R (R (R Z4738 u14 14) u78 78) u96 96)⟩,⟨⟨(R Z890 u20 20),(R (R Z6014 u44 44) u108 108),(R Z890 u20 20),(R Z890 u20 20)⟩,(R u120 Z2062 120),Z3424,(R (R Z4959 u14 14) u78 78)⟩,⟨⟨Z1337,Z6468,Z1337,Z1337⟩,Z2404,Z3823,(R Z5208 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5258 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1423,Z6600,Z1423,Z1423⟩,Z2463,Z3882⟩,⟨⟨Z387,Z5468,Z387,Z387⟩,⟨Z1755,(R Z6992 u28 28),Z1755,Z1755⟩,(R u62 (R u54 Z2790 54) 62),(R Z4446 u96 96)⟩,⟨⟨(R Z620 u14 14),(R Z5704 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1925,(R (R Z7614 u44 44) u108 108),Z1925,Z1925⟩,(R (R Z3120 u108 108) u128 128),Z4807⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6196 u28 28),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u121 Z2126 121),Z3566,(R (R Z4992 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5302 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1497,(R Z6668 u116 116),Z1497,Z1497⟩,(R u57 Z2518 57),Z4027⟩,⟨⟨(R Z462 u14 14),(R Z5519 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1794,(R (R Z7154 u44 44) u108 108),Z1794,Z1794⟩,(R u57 Z2945 57),Z4554⟩,⟨⟨(R u7 Z723 7),(R Z5775 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1984 7),Z7769,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3259 u128 128),Z4889⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6276,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2207,Z3642,(R (R (R Z5017 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5362,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6771,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,Z2613,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩,⟨⟨Z514,Z5576,Z514,Z514⟩,⟨Z1825,(R (R Z7274 u44 44) u108 108),Z1825,Z1825⟩,(R u126 (R u121 Z2992 121) 126),Z4654⟩,⟨⟨(R u1 Z825 1),(R Z5859 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2021 71),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353,(R (R (R (R Z4933 u14 14) u78 78) u86 86) u117 117)⟩,⟨⟨(R u121 Z1274 121),Z6392,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2318 u46 46) u61 61),Z3756,(R (R Z5045 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5427 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1700 65),(R (R Z6859 u44 44) u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2663 u116 116),Z4314⟩,⟨⟨Z551,(R Z5627 u96 96),Z551,Z551⟩,⟨Z1871,(R (R Z7451 u28 28) u116 116),Z1871,Z1871⟩,(R u121 Z3046 121),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨(R u84 Z905 84),(R Z6024 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u120 Z2070 120),Z3433,(R (R Z4970 u14 14) u78 78)⟩,⟨⟨Z1355,Z6484,Z1355,Z1355⟩,Z2423,Z3835,(R Z5213 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5263 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1435 84),Z6620,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2479 u44 44) u64 64),Z3967⟩,⟨⟨(R u1 Z402 1),(R Z5484 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1760,Z7016,Z1760,Z1760⟩,Z2839,(R Z4466 u96 96)⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u79 79),(R Z5734 u117 117),(R (R (R Z646 u69 69) u78 78) u79 79),(R (R (R Z646 u69 69) u78 78) u79 79)⟩,⟨Z1954,(R (R (R Z7683 u44 44) u108 108) u116 116),Z1954,Z1954⟩,(R u126 (R u121 Z3157 121) 126),(R Z4837 u96 96)⟩,⟨⟨(R u84 Z1010 84),Z6212,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3574,(R (R (R Z4998 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5309 u86 86) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z6688,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,(R u121 Z2547 121),(R (R (R Z4053 u14 14) u78 78) u86 86)⟩,⟨⟨Z480,(R Z5538 u117 117),Z480,Z480⟩,⟨Z1805,Z7181,Z1805,Z1805⟩,(R u121 Z2951 121),Z4582⟩,⟨⟨Z778,Z5796,Z778,Z778⟩,⟨(R u7 Z1992 7),(R (R (R Z7792 u44 44) u108 108) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318,(R (R (R Z4921 u14 14) u78 78) u86 86)⟩,⟨⟨(R u7 Z1146 7),Z6300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2214 u44 44),Z3656,(R (R Z5023 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5381,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6785,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2626,(R (R Z4118 u14 14) u78 78)⟩,⟨⟨Z522,Z5586,Z522,Z522⟩,⟨Z1834,(R (R (R Z7288 u44 44) u108 108) u116 116),Z1834,Z1834⟩,Z3018,Z4686⟩,⟨⟨(R u65 Z847 65),Z5968,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,(R (R (R Z7838 u44 44) u108 108) u116 116),Z2030,Z2030⟩,Z3375,(R (R Z4941 u14 14) u78 78)⟩,⟨⟨(R u121 Z1280 121),Z6424,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2377 126),Z3762,(R (R (R Z5052 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u78 78),(R Z5434 u96 96),(R (R (R Z295 u69 69) u72 72) u78 78),(R (R (R Z295 u69 69) u72 72) u78 78)⟩,⟨Z1712,(R (R Z6870 u44 44) u108 108),Z1712,Z1712⟩,Z2669,Z4334⟩,⟨⟨Z573,(R Z5638 u96 96),Z573,Z573⟩,⟨Z1893,(R (R Z7470 u44 44) u108 108),Z1893,Z1893⟩,(R u121 Z3056 121),(R (R (R Z4747 u14 14) u78 78) u117 117)⟩,⟨⟨Z932,Z6074,Z932,Z932⟩,(R u57 Z2086 57),Z3469,(R (R (R Z4979 u14 14) u78 78) u96 96)⟩,⟨⟨(R Z1365 u28 28),(R Z6548 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2433,Z3858,(R Z5221 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5271 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1461,(R (R Z6638 u44 44) u108 108),Z1461,Z1461⟩,Z2495,Z3994⟩,⟨⟨(R u65 Z421 65),(R Z5495 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1768,(R Z7043 u28 28),Z1768,Z1768⟩,(R u120 Z2857 120),Z4486⟩,⟨⟨(R u7 Z707 7),(R Z5743 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1965,(R (R (R Z7744 u28 28) u44 44) u108 108),Z1965,Z1965⟩,(R u126 Z3206 126),(R Z4864 u117 117)⟩,⟨⟨Z1032,Z6232,Z1032,Z1032⟩,Z2180,Z3591,(R (R Z5006 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5340 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1557,(R Z6704 u116 116),Z1557,Z1557⟩,(R u54 Z2573 54),(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R Z487 u78 78),Z5560,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1815,(R (R Z7223 u44 44) u108 108),Z1815,Z1815⟩,(R u121 Z2957 121),Z4598⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u79 79),(R Z5813 u117 117),(R (R (R Z806 u72 72) u78 78) u79 79),(R (R (R Z806 u72 72) u78 78) u79 79)⟩,⟨(R u7 Z1997 7),(R (R Z7808 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323,(R (R (R Z4925 u14 14) u78 78) u86 86)⟩,⟨⟨(R u57 Z1239 57),Z6328,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2237 u108 108),Z3713,(R (R (R Z5032 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5399 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u1 Z1666 1),(R Z6791 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2635,(R Z4234 u86 86)⟩,⟨⟨(R Z540 u79 79),(R Z5597 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1848,Z7370,Z1848,Z1848⟩,(R u57 Z3022 57),(R (R (R Z4734 u14 14) u78 78) u86 86)⟩,⟨⟨Z864,Z5996,Z864,Z864⟩,⟨(R Z2053 u56 56),(R (R (R Z7851 u44 44) u108 108) u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3388,(R (R (R Z4948 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),Z6440,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 Z2388 126),Z3789,(R Z5199 u86 86)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5439 u96 96) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1743,(R (R Z6878 u44 44) u108 108),Z1743,Z1743⟩,(R u54 Z2722 54),Z4386⟩,⟨⟨Z584,(R (R Z5649 u96 96) u117 117),Z584,Z584⟩,⟨Z1899,(R (R Z7483 u44 44) u108 108),Z1899,Z1899⟩,(R u121 Z3060 121),(R Z4774 u86 86)⟩,⟨⟨(R Z941 u20 20),Z6100,(R Z941 u20 20),(R Z941 u20 20)⟩,(R u57 Z2097 57),Z3500,(R (R (R Z4983 u14 14) u78 78) u96 96)⟩,⟨⟨Z1384,(R Z6560 u28 28),Z1384,Z1384⟩,Z2441,Z3862,(R (R Z5236 u86 86) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18226 ok18226)
