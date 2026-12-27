import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23960 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864776895462899740) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 15435874380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13826089154) (lf 909801897425715208) (lf 13826089154) (lf 13826089154)) (lf 3326223)) (node (node (lf 24740152582149) (lf 963864884297777196) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709976289488486564) (lf 16107044970) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348761) (lf 792723701350400036) (lf 53332287348761) (lf 53332287348761)) (lf 3514795)) (node (node (lf 12147925139) (lf 1035927976699068470) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 16845586458) (lf 169328347742228) (lf 169328347742228)) (lf 57731273252903) (lf 1105996)) (node (node (lf 2214830107) (lf 8412679173491640680512) (lf 2214830107) (lf 2214830107)) (node (lf 14161584323) (lf 1130514569895690302) (lf 14161584323) (lf 14161584323)) (lf 1859795) (lf 963853888912982040))) (node (node (node (lf 1335443) (lf 963856087936237596) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 123159664394326) (lf 125906229436549) (lf 125906229436549)) (node (lf 1958095) (lf 7231979437793722482700) (lf 1958095) (lf 1958095)) (lf 3244321)) (node (node (lf 81605370723245044590002182) (lf 1080962874132086836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 1130525561388253192) (lf 11879702699) (lf 11879702699)) (node (lf 794715) (lf 12751405118) (lf 794715) (lf 794715)) (lf 3252619)) (node (node (lf 84023517546404981246148614) (lf 8855473083357955145782) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 137999447425056) (lf 105015642742935) (lf 105015642742935)) (lf 66527500755017) (lf 1080990363466727526)) (node (node (lf 2214846487) (lf 1035937872303718472) (lf 2214846487) (lf 2214846487)) (node (lf 13490495621) (lf 138004682096728) (lf 13490495621) (lf 13490495621)) (lf 16577650871) (lf 83569997987864))) (node (node (node (lf 11074084997) (lf 1035913683048022044) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 1080989262411497562) (lf 11208532105) (lf 11208532105)) (node (lf 131956429406352) (lf 720658409657204758) (lf 131956429406352) (lf 131956429406352)) (lf 3244337)) (node (node (lf 10805715085) (lf 1080962874132234292) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 137998105378828) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843297) (lf 891820484265033796) (lf 1843297) (lf 1843297)) (lf 900803497418096664)) (node (node (lf 48929945346057) (lf 126450682921018) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 1130512369261789222) (lf 12685058221) (lf 12685058221)) (lf 13503521126143398363182) (lf 702645111867277336)) (node (node (lf 106113677893785) (lf 8855473093253559795784) (lf 106113677893785) (lf 106113677893785)) (node (lf 127008023109831) (lf 6051225685288554807304) (lf 127008023109831) (lf 127008023109831)) (lf 140754267504828) (lf 7895981168451274506268))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (node (lf 11678351531) (lf 8855473106447699329120) (lf 11678351531) (lf 11678351531)) (node (lf 52232775721031) (lf 891795195497594902) (lf 52232775721031) (lf 52232775721031)) (lf 3342661)) (node (node (lf 12013707411) (lf 12080463924) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 1130493676490096662) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1035953273856082082) (lf 100064618446902)) (node (node (lf 87971199090824) (lf 1080990361923141690) (lf 87971199090824) (lf 87971199090824)) (node (lf 106115691421873) (lf 16845766704) (lf 106115691421873) (lf 106115691421873)) (lf 16175194289) (lf 100065759117336)) (node (node (lf 2886000675) (lf 131948912263244) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 7305676339897124077576) (lf 57730333745161) (lf 57730333745161)) (lf 3326211) (lf 7896026204447548293148)))) (node (node (node (node (lf 286731) (lf 8412580074508629049372) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 1117024657037197388) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167996997) (lf 6272568601973985820684) (lf 5167996997) (lf 5167996997)) (lf 3277077)) (node (node (lf 81000834017446539126980612) (lf 8412724198492798189612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 1130484879457419272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769417) (lf 11140792358) (lf 66526963769417) (lf 66526963769417)) (lf 3539301)) (node (node (lf 99516071190661) (lf 8855401025763917086774) (lf 99516071190661) (lf 99516071190661)) (node (lf 103366241173668) (lf 1130514567479771162) (lf 103366241173668) (lf 103366241173668)) (lf 131407143297191) (lf 1035945568885194763)) (node (node (lf 2214830093) (lf 1080969471202115648) (lf 2214830093) (lf 2214830093)) (node (lf 15235342531) (lf 1130534361105285182) (lf 15235342531) (lf 15235342531)) (lf 2023543) (lf 1035911484024651800))) (node (node (node (lf 1089541) (lf 85769021128732) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 126458199326806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14966972615) (lf 675621313871790100) (lf 14966972615) (lf 14966972615)) (lf 3211559)) (node (node (lf 1433735) (lf 7896107282434980642868) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1130485979237498892) (lf 11745452199) (lf 11745452199)) (node (lf 794653) (lf 13288276038) (lf 794653) (lf 794653)) (lf 3449251)) (node (node (lf 118209782145171) (lf 131953610063926) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 1130496975964553252) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 66528037642313) (lf 1117024658043895920)) (node (node (lf 4228112411) (lf 8265105225299742343240) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 6272523563778688778248) (lf 1630279) (lf 1630279)) (lf 206716307161176) (lf 8412724187497681911832))) (node (node (node (lf 13221601413) (lf 10469720092) (lf 13221601413) (lf 13221601413)) (node (lf 11812520100) (lf 1080990361923141722) (lf 11812520100) (lf 11812520100)) (node (lf 12470404365078690807826) (lf 6494019608349008805910) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3473717)) (node (node (lf 11879456905) (lf 8265105214304626065460) (lf 11879456905) (lf 11879456905)) (node (lf 16174686383) (lf 1130491477332590612) (lf 16174686383) (lf 16174686383)) (node (lf 17248821409) (lf 111057654448202) (lf 17248821409) (lf 17248821409)) (lf 1026904284635267079)) (node (node (lf 48930482233353) (lf 1080981565829988410) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 137999850209318) (lf 1564735) (lf 1564735)) (lf 131957436235982) (lf 8855211858086892765208)) (node (node (lf 123708011454621) (lf 9150666034429723279432) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489772093574) (lf 693629115311538184) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17248952545) (lf 810733698726395932))) (node (node (node (lf 9740205143287027277830) (lf 8855256905078282829868) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 131956428636256) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609976631495) (lf 111061009776666) (lf 122609976631495) (lf 122609976631495)) (lf 3260743)) (node (node (lf 12013756563) (lf 100061598400566) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 16845553686) (lf 3557187603) (lf 3557187603)) (lf 1603338648727339044) (lf 1116992772206690358)) (node (node (lf 50031738740763) (lf 16643981370) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194305052832) (lf 1130525564072607792) (lf 869299194305052832) (lf 869299194305052832)) (lf 974947) (lf 10201022488)) (node (node (lf 12013838499) (lf 1035951066443415628) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 7453277314084833198088) (lf 13490512009) (lf 13490512009)) (lf 3547567) (lf 8486322014807327686684)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896107269240841109532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 1026938369496268886) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 738667310608580620) (lf 6375989323) (lf 6375989323)) (lf 3293463)) (node (node (lf 85771571798148) (lf 126455380754476) (lf 85771571798148) (lf 85771571798148)) (node (lf 4228259887) (lf 1130494775062216712) (lf 4228259887) (lf 4228259887)) (node (lf 12691900407449987498056) (lf 104465013653546) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244399)) (node (node (lf 10537312389) (lf 1035927976699183158) (lf 10537312389) (lf 10537312389)) (node (lf 103366241058964) (lf 1130534358689366042) (lf 103366241058964) (lf 103366241058964)) (lf 1108012517094375590) (lf 7114276871)) (node (node (lf 88521223348365) (lf 125357211287616) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505150531) (lf 138001997561926) (lf 55530505150531) (lf 55530505150531)) (lf 7986798679) (lf 10201169944))) (node (node (node (lf 4630585349) (lf 963856088204754972) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 131955757547606) (lf 12282290339) (lf 12282290339)) (node (lf 16175079631) (lf 720657310145576980) (lf 16175079631) (lf 16175079631)) (lf 3162411)) (node (node (lf 1187857) (lf 9150485879449511854132) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1130494775330652172) (lf 16040452263) (lf 16040452263)) (node (lf 12913153249393756454942) (lf 13556711498) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3187075)) (node (node (lf 963870386017198214) (lf 963875879145439290) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 1130512369127571492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1630361895557480490) (lf 702645108646051864)) (node (node (lf 6375858207) (lf 1008916274136957000) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 81372987424776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2040054) (lf 8855464059666025971736))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (node (lf 11812503688) (lf 136347495776346) (lf 11812503688) (lf 11812503688)) (node (lf 14430134467) (lf 792716003695263766) (lf 14430134467) (lf 14430134467)) (lf 3359035)) (node (node (lf 1450129) (lf 1080962874132348980) (lf 1450129) (lf 1450129)) (node (lf 16174686381) (lf 16845537300) (lf 16174686381) (lf 16174686381)) (lf 6778806339) (lf 1080947482513244184)) (node (node (lf 84122774184073) (lf 131948912263226) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886466734) (lf 1130507971483648042) (lf 12886466734) (lf 12886466734)) (lf 131407076245678) (lf 7379508360984463310872)) (node (node (lf 864779649611399312) (lf 1008923970718318668) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 57729259987013) (lf 6272631650169745866760) (lf 57729259987013) (lf 57729259987013)) (lf 3187075) (lf 8264952078723155656732))) (node (node (node (lf 13490069641) (lf 1080958476085575724) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510409228) (lf 126459138850916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1108007568553951430) (lf 91270202834976) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3490121)) (node (node (lf 29138736029715) (lf 12214288438) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 137998776336406) (lf 12148170899) (lf 12148170899)) (lf 129757741859012) (lf 105560230330375)) (node (node (lf 85232590957989897410068490) (lf 109964048269376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231053472) (lf 16845946950) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1666396739890462770) (lf 8855301930079440338968)) (node (node (lf 15235080355) (lf 15033172044) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 9127526408) (lf 50033081294923) (lf 50033081294923)) (lf 3178765) (lf 963856087936090140)))) (node (node (node (node (lf 1597573) (lf 8486403079600620503068) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 14362034262) (lf 15369281669) (lf 15369281669)) (node (lf 7449862223) (lf 792710506137124876) (lf 7449862223) (lf 7449862223)) (lf 3195163)) (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1130507969201946632) (lf 7449468971) (lf 7449468971)) (node (lf 6376087627) (lf 11812012080) (lf 6376087627) (lf 6376087627)) (lf 3482023)) (node (node (lf 1237015) (lf 8486529194683838267446) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578646) (lf 16845635616) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 66527500755045) (lf 15033491552)) (node (node (lf 846764701413228684) (lf 963880277192048712) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495683) (lf 138002265997386) (lf 13490495683) (lf 13490495683)) (lf 16712130775) (lf 9150548914451132366872))) (node (node (node (lf 4630683653) (lf 8855401011470265925660) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 1080987063388209242) (lf 15503646887) (lf 15503646887)) (node (lf 16175079569) (lf 9932963860) (lf 16175079569) (lf 16175079569)) (lf 3375405)) (node (node (lf 2214731785) (lf 1008905279020564532) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 1130507969470382092) (lf 62126769446957) (lf 62126769446957)) (node (lf 123160269340878) (lf 852056) (lf 123160269340878) (lf 123160269340878)) (lf 702645113813434392)) (node (node (lf 13745439023113) (lf 13422362682) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414162721943142426) (lf 1130496976098770982) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 131957302001836) (lf 702645110793535512)) (node (node (lf 87046200935750735069642768) (lf 8486529204579442917448) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393167559) (lf 6493929528659879837704) (lf 118211393167559) (lf 118211393167559)) (lf 2056381) (lf 1080947480969691160))) (node (node (node (lf 1122439) (lf 1035913683316555804) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8486529217773582450784) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1720468) (lf 122055857782806) (lf 1720468) (lf 1720468)) (lf 3408193)) (node (node (lf 5570207763) (lf 8486529193584326639668) (lf 5570207763) (lf 5570207763)) (node (lf 12953460881) (lf 1130525562193559572) (lf 12953460881) (lf 12953460881)) (lf 15369789635) (lf 1116978478555529244)) (node (node (lf 720660063086346376) (lf 1035953265466703930) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356162593) (lf 138000118513706) (lf 35738356162593) (lf 35738356162593)) (lf 1657386792662138928) (lf 98966247473176)) (node (node (lf 1008911880453030032) (lf 1117010363385823308) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259986953) (lf 8781388844198808289288) (lf 57729259986953) (lf 57729259986953)) (lf 3252619) (lf 9150395794262824747036))) (node (node (node (lf 221195) (lf 1026915279751970860) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 131956697071716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568553853078) (lf 10738270240) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227993)) (node (node (lf 10182728842672787832836) (lf 963870381587398710) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1482805) (lf 1130493676758532122) (lf 1482805) (lf 1482805)) (lf 129757741613220) (lf 963880280480464968)) (node (node (lf 1269906) (lf 1026926274868248640) (lf 1269906) (lf 1269906)) (node (lf 5570601027) (lf 2056296) (lf 5570601027) (lf 5570601027)) (lf 2023603) (lf 900803494398197784)) (node (node (lf 1351717) (lf 15301640268) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 882780299661443080) (lf 58829979607107) (lf 58829979607107)) (lf 3211535) (lf 1035913683047759900))))) (node (node (node (node (node (lf 286725) (lf 7896071240443822080028) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 131948912394316) (lf 11611185315) (lf 11611185315)) (node (lf 1687755) (lf 74773770731528) (lf 1687755) (lf 1687755)) (lf 3178773)) (node (node (lf 42334217805837) (lf 8855401020266358947884) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 16643981418) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426882121) (lf 7231979450987862016036) (lf 66526426882121) (lf 66526426882121)) (lf 3375461)) (node (node (lf 86321931657349) (lf 1080963973643862070) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996995733) (lf 1130507970409906202) (lf 103915996995733) (lf 103915996995733)) (lf 61029808136231) (lf 622603)) (node (node (lf 15944730714125) (lf 8855401031261475225664) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 138001460691006) (lf 15235326147) (lf 15235326147)) (lf 1859763) (lf 83568924131352))) (node (node (node (lf 1597587) (lf 1008892084881031196) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 8855464093750886432854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893198023) (lf 76972793987084) (lf 13893198023) (lf 13893198023)) (lf 3293473)) (node (node (lf 1187975) (lf 7896071253637961613364) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 137997836943368) (lf 11879702695) (lf 11879702695)) (node (lf 745549) (lf 12751536190) (lf 745549) (lf 745549)) (lf 3375481)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 1130525562998865952) (lf 135802505322663) (lf 135802505322663)) (lf 66528037642341) (lf 1117019160485757030)) (node (node (lf 4228128799) (lf 109958276939848) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 1130534363252768862) (lf 125907571875973) (lf 125907571875973)) (lf 2039929) (lf 1080947480969560088))) (node (node (node (lf 13221568645) (lf 85769021243420) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1117018059967332442) (lf 11879637129) (lf 11879637129)) (node (lf 131956429357200) (lf 6272631657866327261206) (lf 131956429357200) (lf 131956429357200)) (lf 3309873)) (node (node (lf 11879456909) (lf 1116991671688069172) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1130534357749841932) (lf 11879702701) (lf 11879702701)) (node (lf 53332690018337) (lf 891820485338775620) (lf 53332690018337) (lf 53332690018337)) (lf 83571944030232)) (node (node (lf 18143619751945) (lf 7114162234) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058205) (lf 1130514568285077542) (lf 12685058205) (lf 12685058205)) (lf 13503516619794991923246) (lf 8855139800492854706200)) (node (node (lf 123705863938201) (lf 9150620998433449492552) (lf 123705863938201) (lf 123705863938201)) (node (lf 7896134315035445444742) (lf 6272586614173472079880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 17249018097) (lf 8412490002516081475612))) (node (node (node (lf 9739988966106397196292) (lf 136349911810076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11544125602) (lf 126458870415456) (lf 11544125602) (lf 11544125602)) (node (lf 52232775720983) (lf 82470352125974) (lf 52232775720983) (lf 52232775720983)) (lf 3162439)) (node (node (lf 14161191059) (lf 9150666023434607001652) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1130494776001740822) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 963870384875814966)) (node (node (lf 1269787) (lf 15435874362) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 1130507971886301232) (lf 106115691323553) (lf 106115691323553)) (lf 16175177905) (lf 83567984459800)) (node (node (lf 3422871587) (lf 136347495645260) (lf 3422871587) (lf 3422871587)) (node (lf 12101532535098123534404) (lf 765686709349597192) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 3350935) (lf 819740900128636956)))) (node (node (node (node (lf 286739) (lf 8486367050803601473564) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 16107044940) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996941) (lf 6493929530858903093260) (lf 5167996941) (lf 5167996941)) (lf 3162391)) (node (node (lf 95118293082253) (lf 8486529189186280128556) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1130485978969063432) (lf 1433647) (lf 1433647)) (node (lf 53332287234073) (lf 11140923430) (lf 53332287234073) (lf 53332287234073)) (lf 3457383)) (node (node (lf 10268876933) (lf 117659958689846) (lf 10268876933) (lf 10268876933)) (node (lf 103366241173652) (lf 137999044771866) (lf 103366241173652) (lf 103366241173652)) (lf 1108016365720846534) (lf 1080981567373705302)) (node (node (lf 88521223397525) (lf 12885639232) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 138001863344196) (lf 15235375299) (lf 15235375299)) (lf 8121147495) (lf 83569997873176))) (node (node (node (lf 872488965) (lf 1080949679992700956) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 1080981565830152278) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040714439) (lf 7305604288900155785236) (lf 16040714439) (lf 16040714439)) (lf 3227943)) (node (node (lf 1695879) (lf 8265042163909842763828) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 1130488178260787212) (lf 12819226795) (lf 12819226795)) (node (lf 630813) (lf 122059079008326) (lf 630813) (lf 630813)) (lf 3473785)) (node (node (lf 819738705199775878) (lf 136351656640566) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107989974220161174) (lf 1130500274499485732) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 61030076604459) (lf 16644104312)) (node (node (lf 6375596059) (lf 8855401035659521736776) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 6493884492663606050824) (lf 56630687899719) (lf 56630687899719)) (lf 206716307046488) (lf 9150593950447406153752))) (node (node (node (lf 11074183301) (lf 8412724189696705167388) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 1117019159478976602) (lf 96768164659336) (lf 96768164659336)) (node (lf 1761491) (lf 93468555034646) (lf 1761491) (lf 1761491)) (lf 3522869)) (node (node (lf 1187977) (lf 8412679166894570913844) (lf 1187977) (lf 1187977)) (node (lf 132504104607919) (lf 1130494775867523092) (lf 132504104607919) (lf 132504104607919)) (lf 140752589668512) (lf 1026904286984699928)) (node (node (lf 10330573015638421454868) (lf 123151745499194) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738356244535) (lf 1130534359494672422) (lf 35738356244535) (lf 35738356244535)) (lf 131957436235950) (lf 9150359763266782461976)) (node (node (lf 106113677861009) (lf 131954818023496) (lf 106113677861009) (lf 106113677861009)) (node (lf 8486466157489704943750) (lf 87970057289736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17248952513) (lf 7084360458003596869660))) (node (node (node (lf 9731907717) (lf 100067101294636) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131661) (lf 1035953265735155812) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653068487) (lf 10335485978) (lf 135804653068487) (lf 135804653068487)) (lf 3293511)) (node (node (lf 14161240211) (lf 1035927976698921014) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1130507970141470742) (lf 3959873587) (lf 3959873587)) (lf 1603336999258325028) (lf 12214919222)) (node (node (lf 85231410240267290920763402) (lf 900825483691229248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231151792) (lf 138000521297968) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 974899) (lf 7379562404179991855128)) (node (node (lf 15235063971) (lf 123152416637004) (lf 15235063971) (lf 15235063971)) (node (lf 13490495625) (lf 104462731952136) (lf 13490495625) (lf 13490495625)) (lf 3178761) (lf 8855256896282189807644)))) (node (node (node (node (lf 1106053) (lf 900805693421453340) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 117654858448982) (lf 15369347237) (lf 15369347237)) (node (lf 7449731147) (lf 738667311682322444) (lf 7449731147) (lf 7449731147)) (lf 3326231)) (node (node (lf 94567664820356) (lf 11543593004) (lf 94567664820356) (lf 94567664820356)) (node (lf 7449485359) (lf 1130496974085505032) (lf 7449485359) (lf 7449485359)) (node (lf 12691792317210438467608) (lf 7231979454286396899370) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3285391)) (node (node (lf 12147990677) (lf 12214550582) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 1130494776672829472) (lf 1499191) (lf 1499191)) (lf 1108016365720617126) (lf 737287)) (node (node (lf 103914654638229) (lf 126456722931776) (lf 103914654638229) (lf 103914654638229)) (node (lf 55530505183301) (lf 1130525565549002822) (lf 55530505183301) (lf 55530505183301)) (lf 7986798647) (lf 8265105198911463276568))) (node (node (node (lf 1409392645) (lf 8412679153700431380508) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 1026943867054456922) (lf 15503515811) (lf 15503515811)) (node (lf 16175079625) (lf 720657311219318804) (lf 16175079625) (lf 16175079625)) (lf 3195179)) (node (node (lf 1140957193) (lf 109963242962996) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1130496974353940492) (lf 16040583343) (lf 16040583343)) (node (lf 12913153249393488019486) (lf 13556842570) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3219847)) (node (node (lf 963870385950048390) (lf 105559156588602) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576050203) (lf 1130514568150859812) (lf 34638576050203) (lf 34638576050203)) (lf 16175177957) (lf 7379400274593406222360)) (node (node (lf 1318945) (lf 13422510152) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768159698950) (lf 7305577260705321746440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2097401) (lf 9150611964845915668504))) (node (node (node (lf 188423) (lf 8486529180390187106332) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 868442) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 104463671476246) (lf 14430134419) (lf 14430134419)) (lf 3391803)) (node (node (lf 1204243) (lf 12080332852) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1130507970007253012) (lf 106114751766673) (lf 106114751766673)) (lf 7181492323) (lf 1116976279532273688)) (node (node (lf 88520954929289) (lf 737338) (lf 88520954929289) (lf 88520954929289)) (node (lf 105565935550638) (lf 1130511270018580522) (lf 105565935550638) (lf 105565935550638)) (lf 1974385) (lf 810731500911099928)) (node (node (lf 1008894837687255184) (lf 1026938369496236108) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (lf 3195139) (lf 8412526031313100505116))) (node (node (node (lf 13490135177) (lf 11543199788) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292645) (lf 1080989262411546724) (lf 97318390292645) (lf 97318390292645)) (node (lf 999917328870719638) (lf 104464342564896) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195211)) (node (node (lf 29139004465171) (lf 7379562420672666271798) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 1130525562327777302) (lf 12282388643) (lf 12282388643)) (lf 129757741858980) (lf 1080969471201902599)) (node (node (lf 10470252690) (lf 963875879145537600) (lf 10470252690) (lf 10470252690)) (node (lf 1153027620096835744) (lf 16845979722) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 2056439) (lf 105563317338136)) (node (node (lf 12013887651) (lf 1035953265466703948) (lf 12013887651) (lf 12013887651)) (node (lf 58829174317131) (lf 122054918258696) (lf 58829174317131) (lf 58829174317131)) (lf 3195149) (lf 85767947239452)))) (node (node (node (node (lf 1204359) (lf 900805694495195164) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 8412724221582542372950) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695947) (lf 792710507210866700) (lf 1695947) (lf 1695947)) (lf 3244315)) (node (node (lf 385055) (lf 864790088797077556) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1130512367248523272) (lf 4228243495) (lf 4228243495)) (node (lf 6376087579) (lf 96764003287088) (lf 6376087579) (lf 6376087579)) (lf 3359091)) (node (node (lf 47832447000599) (lf 8855464076158700388406) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 1130507970812559392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 57731273498697) (lf 1035953267681312868)) (node (node (lf 846763051944411276) (lf 109957203198024) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907571876035) (lf 1130525565817438282) (lf 125907571876035) (lf 125907571876035)) (lf 16712130743) (lf 117657945423896))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 1117015860944044122) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429406408) (lf 7453376399873705295892) (lf 131956429406408) (lf 131956429406408)) (lf 3522861)) (node (node (lf 3288473609) (lf 1026919677798481972) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 1130512367516958732) (lf 62125695672337) (lf 62125695672337)) (node (lf 15034212566) (lf 15972810840) (lf 15034212566) (lf 15034212566)) (lf 774702707851493400)) (node (node (lf 48929945346069) (lf 6040420410) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559221) (lf 1130500274633703462) (lf 12953559221) (lf 12953559221)) (lf 1957999) (lf 8264843990133075312664)) (node (node (lf 87046201075363972919820304) (lf 8855464086054305038408) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 82472499068936) (lf 127007486189767) (lf 127007486189767)) (lf 2105581) (lf 131951596797976))) (node (node (node (lf 1237127) (lf 8855473069064303984668) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 8855464099248444571744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14094467220) (lf 10067181590) (lf 14094467220) (lf 14094467220)) (lf 3440961)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 1130534358286712852) (lf 16174817457) (lf 16174817457)) (lf 15369789603) (lf 1116987274648551468)) (node (node (lf 87971199107220) (lf 1080989262411497530) (lf 87971199107220) (lf 87971199107220)) (node (lf 175926223028272) (lf 1130525563669954602) (lf 175926223028272) (lf 175926223028272)) (lf 202317723664432) (lf 819738700165857304)) (node (node (lf 1335331) (lf 14362001484) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 6494001586253917896712) (lf 57730333745221) (lf 57730333745221)) (lf 3260675) (lf 98966515908636))) (node (node (node (lf 352267) (lf 1035922479140929580) (lf 352267) (lf 352267)) (node (lf 103915460010125) (lf 15435907174) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798001593970114710) (lf 765702102512386084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178845)) (node (node (lf 10268876947) (lf 100061598548022) (lf 10268876947) (lf 10268876947)) (node (lf 169328347856932) (lf 1130494776270176282) (lf 169328347856932) (lf 169328347856932)) (lf 1892455) (lf 1008916276754251848)) (node (node (lf 1286173) (lf 1035933474257207360) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 16846274670) (lf 5033746499) (lf 5033746499)) (lf 2056419) (lf 8265042148516679974936)) (node (node (lf 55528894275619) (lf 126450951569484) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 882780300735184904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3244303) (lf 85769020981276))))) (node (node (node (node (node (lf 548869) (lf 864776896402423836) (lf 548869) (lf 548869)) (node (lf 12148056227) (lf 136347495776332) (lf 12148056227) (lf 12148056227)) (node (lf 1663170) (lf 81373255860236) (lf 1663170) (lf 1663170)) (lf 3195157)) (node (node (lf 80999653353768227677749252) (lf 117659287601196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 136355548954736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106505241) (lf 90166933520420) (lf 48934106505241) (lf 48934106505241)) (lf 3391845)) (node (node (lf 99516339658901) (lf 12214435894) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 1130511268944838682) (lf 99517816152213) (lf 99517816152213)) (lf 108203214782563847118798918) (lf 117653784674311)) (node (node (lf 1946378253) (lf 1008911876090445888) (lf 1946378253) (lf 1946378253)) (node (lf 13624729795) (lf 1130525565012131902) (lf 13624729795) (lf 13624729795)) (lf 1728691) (lf 1008889885857775640))) (node (node (node (lf 1597603) (lf 1026906483658948636) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 5682272796012252938260) (lf 14966972619) (lf 14966972619)) (lf 3260709)) (node (node (lf 1433745) (lf 864790090541957172) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1130534357481406472) (lf 12819243183) (lf 12819243183)) (node (lf 745501) (lf 130854635290686) (lf 745501) (lf 745501)) (lf 3408249)) (node (node (lf 100615582834835) (lf 1080963973644107830) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 1130534359092019232) (lf 135802505322647) (lf 135802505322647)) (lf 62129454227529) (lf 15436144742)) (node (node (lf 6375612447) (lf 1080973869248512072) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 138004682096744) (lf 15369543813) (lf 15369543813)) (lf 1693419988264484952) (lf 1116976278525394968))) (node (node (node (lf 10000375941) (lf 1080949679992815644) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 15301640282) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 6493992586751244533782) (lf 1728595) (lf 1728595)) (lf 3375413)) (node (node (lf 1187981) (lf 12080218164) (lf 1187981) (lf 1187981)) (node (lf 132503030849709) (lf 1130485979774369812) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101321377) (lf 107759119564868) (lf 15101321377) (lf 15101321377)) (lf 963853892201398296)) (node (node (lf 48930482233365) (lf 622650) (lf 48930482233365) (lf 48930482233365)) (node (lf 12684992669) (lf 137999850078246) (lf 12684992669) (lf 12684992669)) (lf 132507192058063) (lf 9150287705672744402968)) (node (node (lf 106113677893777) (lf 126457259802696) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 6493947543058389352456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17249018081) (lf 8486276978811053899804))) (node (node (node (lf 79791760533807327459983364) (lf 8855247897879028072492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11678343330) (lf 1080987063388291168) (lf 11678343330) (lf 11678343330)) (node (lf 48934106488855) (lf 720660608680460314) (lf 48934106488855) (lf 48934106488855)) (lf 3211591)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1130496975025029142) (lf 3691421747) (lf 3691421747)) (lf 57731139264549) (lf 1026920779659116598)) (node (node (lf 50029859676187) (lf 868410) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115557105825) (lf 1130512369932877872) (lf 106115557105825) (lf 106115557105825)) (lf 17248952497) (lf 83568923983896)) (node (node (lf 11208532131) (lf 737356) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 765686710423339016) (lf 13490512069) (lf 13490512069)) (lf 3482023) (lf 8264961085922410414108)))) (node (node (node (node (lf 548883) (lf 105563585773596) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 16643981388) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 82472767504396) (lf 1695823) (lf 1695823)) (lf 3227927)) (node (node (lf 95118293049477) (lf 8855464070661142249516) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1130488177992351752) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769369) (lf 792726998811541546) (lf 66526963769369) (lf 66526963769369)) (lf 3391851)) (node (node (lf 12147957909) (lf 1008906378532306998) (lf 12147957909) (lf 12147957909)) (node (lf 99517749035156) (lf 1130525562596212762) (lf 99517749035156) (lf 99517749035156)) (lf 1108016365720846502) (lf 1117010364392734806)) (node (node (lf 88521223397517) (lf 8486529200181396406336) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (lf 8121147479) (lf 1080947480969445400))) (node (node (node (lf 1409359877) (lf 1116978477548535836) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1117010363385987158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 693635712381304852) (lf 16040845519) (lf 16040845519)) (lf 3260711)) (node (node (lf 1695919) (lf 8486403092794760036404) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1130491476795719692) (lf 16040452267) (lf 16040452267)) (node (lf 1567305452923486236) (lf 13288407110) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3506553)) (node (node (lf 963853893275631750) (lf 900825483422728250) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107986125593821334) (lf 16845668388) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 58830516477995) (lf 6346382606463792283672)) (node (node (lf 4228112407) (lf 9150548940839411433544) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 5534689829625983565832) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17181909238) (lf 123155503644696))) (node (node (node (lf 13221666949) (lf 8486511165991677591580) (lf 13221666949) (lf 13221666949)) (node (lf 11141415048) (lf 15435874394) (lf 11141415048) (lf 11141415048)) (node (lf 1728707) (lf 96767089967126) (lf 1728707) (lf 1728707)) (lf 3359031)) (node (node (lf 11879587985) (lf 1008905279020679220) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 1130496974890811412) (lf 12953460909) (lf 12953460909)) (lf 6913040483) (lf 1035911486239457304)) (node (node (lf 10330573015638421438472) (lf 126450683035706) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691372719) (lf 1130500274902138922) (lf 106115691372719) (lf 106115691372719)) (lf 131957436039342) (lf 94568200896536)) (node (node (lf 123708011454617) (lf 136352864600136) (lf 123708011454617) (lf 123708011454617)) (node (lf 1646665) (lf 720650713075810312) (lf 1646665) (lf 1646665)) (lf 17248821441) (lf 810733699934355484))) (node (node (node (lf 10268778629) (lf 864785690750566444) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 8855473108646722584676) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976533143) (lf 10335617050) (lf 122609976533143) (lf 122609976533143)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 100062672142390) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1130512368188047382) (lf 12282405043) (lf 12282405043)) (lf 1603338648727093284) (lf 9060433978)) (node (node (lf 85232590831888008332066826) (lf 7896107289032050409536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231151776) (lf 1130534360165761072) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 811059) (lf 7896071238244798824472)) (node (node (lf 11476983971) (lf 1080987063388209228) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 108860778528776) (lf 110514207752328) (lf 110514207752328)) (lf 3227913) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 8265042150715703230492) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1080981565830021206) (lf 12148056197) (lf 12148056197)) (node (lf 6375989319) (lf 765688908372852748) (lf 6375989319) (lf 6375989319)) (lf 3490073)) (node (node (lf 94568470151309) (lf 136350985551916) (lf 94568470151309) (lf 94568470151309)) (node (lf 3154468903) (lf 1130500272620437512) (lf 3154468903) (lf 3154468903)) (node (lf 12691900407449987498008) (lf 108863462883376) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3309935)) (node (node (lf 12147925125) (lf 8855446061760190873654) (lf 12147925125) (lf 12147925125)) (node (lf 34638307581975) (lf 1130496975696117792) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 1106010)) (node (node (lf 720662262378037388) (lf 12885770304) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55530236715013) (lf 138001997692998) (lf 55530236715013) (lf 55530236715013)) (lf 7986667575) (lf 8412679151501408124952))) (node (node (node (lf 2483134469) (lf 8486466129995403804700) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 1035951066443415642) (lf 12282355879) (lf 12282355879)) (node (lf 15101141137) (lf 104463537258516) (lf 15101141137) (lf 15101141137)) (lf 3244331)) (node (node (lf 2214731789) (lf 963869282075770932) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 1130500272888872972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12913148743045081579550) (lf 130855440597066) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3416479)) (node (node (lf 1253401) (lf 105560230330426) (lf 1253401) (lf 1253401)) (node (lf 1414164371814629418) (lf 1130525563267301412) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16175177901) (lf 702645109854011416)) (node (node (lf 35736342732825) (lf 9150593976835685220424) (lf 35736342732825) (lf 35736342732825)) (node (lf 118210990497987) (lf 666607517547266056) (lf 118210990497987) (lf 118210990497987)) (lf 2105595) (lf 125354526933016))) (node (node (node (lf 319495) (lf 8855464061865049227292) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 16107044954) (lf 58827831877675) (lf 58827831877675)) (node (lf 14161584277) (lf 108861718052886) (lf 14161584277) (lf 14161584277)) (lf 3350935)) (node (node (lf 1543675923) (lf 8855446060660679245876) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1130512368053829652) (lf 132504104607917) (lf 132504104607917)) (lf 7181459523) (lf 10201653272)) (node (node (lf 88520954912905) (lf 1026943867054456890) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819284142) (lf 1130512369530224682) (lf 12819284142) (lf 12819284142)) (lf 62129856913457) (lf 810731501850624024)) (node (node (lf 1008911880453062808) (lf 1035945568885194828) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 57730333745223) (lf 7305649318299359805448) (lf 57730333745223) (lf 57730333745223)) (lf 3219847) (lf 8486313007608072929308))) (node (node (node (lf 7379382255801213173892) (lf 7896107278036934131756) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 15301689444) (lf 97318390292621) (lf 97318390292621)) (node (lf 1108007568553951382) (lf 108862389141536) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277139)) (node (node (lf 29139004497941) (lf 900819986133090358) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 1130534358420930582) (lf 12282388627) (lf 12282388627)) (lf 125909249589412) (lf 12886007872)) (node (node (lf 1278107) (lf 105559156686912) (lf 1278107) (lf 1278107)) (node (lf 1597507) (lf 2056280) (lf 1597507) (lf 1597507)) (lf 2023651) (lf 900803493458673688)) (node (node (lf 15235113123) (lf 1080989262411497548) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 9127657480) (lf 58829979623499) (lf 58829979623499)) (lf 3244301) (lf 1008892084880883740)))) (node (node (node (node (lf 1335431) (lf 8855337961075482624028) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 8855446079352376918102) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695943) (lf 9395961868) (lf 1695943) (lf 1695943)) (lf 3178785)) (node (node (lf 647199) (lf 900818886352912436) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 1130514566271811592) (lf 7449468967) (lf 7449468967)) (node (lf 6107521051) (lf 108864402407486) (lf 6107521051) (lf 6107521051)) (lf 3391859)) (node (node (lf 84022336846697872777953286) (lf 125356540198966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 1130512368859136032) (lf 105015642841239) (lf 105015642841239)) (lf 66528037642343) (lf 1080989263955099748)) (node (node (lf 846764701413179532) (lf 1008916274136842312) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15369543875) (lf 138002266128458) (lf 15369543875) (lf 15369543875)) (lf 16577781975) (lf 1008889885857890328))) (node (node (node (lf 9463472261) (lf 1008892084881145884) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 15033172058) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159128375440) (lf 84672461881366) (lf 123159128375440) (lf 123159128375440)) (lf 3178801)) (node (node (lf 3288604689) (lf 1035926877187440692) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 1130514566540247052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034212558) (lf 14899019870) (lf 15034212558) (lf 15034212558)) (lf 810731504870522904)) (node (node (lf 18143619768329) (lf 123151745384506) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559213) (lf 16845684774) (lf 12953559213) (lf 12953559213)) (lf 62129856929895) (lf 8412417942723020161048)) (node (node (lf 87046201075363972919787536) (lf 9150611991234194735176) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023060679) (lf 675614716802023432) (lf 127008023060679) (lf 127008023060679)) (lf 2105533) (lf 136349643374616))) (node (node (node (lf 1368199) (lf 126454307012636) (lf 1368199) (lf 1368199)) (node (lf 95669055742114) (lf 9150612004428334268512) (lf 95669055742114) (lf 95669055742114)) (node (lf 1605780) (lf 7305766419586253045782) (lf 1605780) (lf 1605780)) (lf 3522881)) (node (node (lf 10134659219) (lf 8855473082258443518004) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1130488178931875862) (lf 16174686353) (lf 16174686353)) (lf 15504007363) (lf 1116991672695062580)) (node (node (lf 84122707067016) (lf 15301640250) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028256) (lf 138000118644778) (lf 175926223028256) (lf 175926223028256)) (lf 16175194349) (lf 819738701105381400)) (node (node (lf 2617548835) (lf 126450683035724) (lf 2617548835) (lf 2617548835)) (node (lf 48933166948361) (lf 91268592222216) (lf 48933166948361) (lf 48933166948361)) (lf 3293443) (lf 7379517370382741323804))) (node (node (node (lf 614411) (lf 1116987273641558060) (lf 614411) (lf 614411)) (node (lf 130303739076749) (lf 9150666050922397696102) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348809) (lf 765702103586127908) (lf 53332287348809) (lf 53332287348809)) (lf 3277151)) (node (node (lf 99516339626131) (lf 1008906378532192310) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856916) (lf 1130496975293464602) (lf 169328347856916) (lf 169328347856916)) (lf 61029942616135) (lf 13422878792)) (node (node (lf 18143888236565) (lf 12885524544) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1130511271360757822) (lf 13356277955) (lf 13356277955)) (lf 2056403) (lf 9150485864056349065240)) (node (node (lf 55528894341157) (lf 1080990361923141708) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 891787498916200456) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3260687) (lf 10469457948))))) (node (node (node (node (node (lf 286727) (lf 8265006121918684200988) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 868428) (lf 15369281699) (lf 15369281699)) (node (lf 13826089154) (lf 6051207673089068548108) (lf 13826089154) (lf 13826089154)) (lf 3227925)) (node (node (lf 81000833945388945089052676) (lf 11543461932) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 1130480481410842632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882073) (lf 108862791794726) (lf 66526426882073) (lf 66526426882073)) (lf 3457381)) (node (node (lf 10537345173) (lf 963870381855916086) (lf 10537345173) (lf 10537345173)) (node (lf 103915996881045) (lf 1130512368456482842) (lf 103915996881045) (lf 103915996881045)) (lf 108203214755541699262988326) (lf 1026938371845161046)) (node (node (lf 18143888187405) (lf 1026926274868363328) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 138001460822078) (lf 14161600707) (lf 14161600707)) (lf 1126035161941164210) (lf 1026904284635693080))) (node (node (node (lf 873787397950718084) (lf 1035913683047907356) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846928735012479320070) (lf 8855473100950141190230) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714443) (lf 82473304375316) (lf 16040714443) (lf 16040714443)) (lf 3162407)) (node (node (lf 1695889) (lf 8855301945472603127860) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1130484879725854732) (lf 16040468655) (lf 16040468655)) (node (lf 794701) (lf 13154189380) (lf 794701) (lf 794701)) (lf 3424633)) (node (node (lf 118209782161559) (lf 12214681654) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 1130494776941264932) (lf 855784546461073558) (lf 855784546461073558)) (lf 66527500738633) (lf 131948912394247)) (node (node (lf 2080595991) (lf 13422395464) (lf 2080595991) (lf 2080595991)) (node (lf 1026930679425286276) (lf 6051162634893771505672) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 206716307161192) (lf 10201284632))) (node (node (node (lf 11074117765) (lf 1116978477548650524) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 126450951569498) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107619411) (lf 91269531746326) (lf 6107619411) (lf 6107619411)) (lf 3391797)) (node (node (lf 10805715081) (lf 963869282344288308) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 1130488178797658132) (lf 12953460911) (lf 12953460911)) (node (lf 141302345490593) (lf 108858631192646) (lf 141302345490593) (lf 141302345490593)) (lf 83568923705351)) (node (node (lf 48929945329673) (lf 117653784674362) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044384964764) (lf 1130525563401519142) (lf 864795044384964764) (lf 864795044384964764)) (lf 132507192058031) (lf 6641602569237720039448)) (node (node (lf 123705863938193) (lf 13422641224) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466154191170060422) (lf 84671522357256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17249018049) (lf 94568469331996))) (node (node (node (lf 9740205138888510980100) (lf 98967589650476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 15033253984) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 720660609754202138) (lf 52232641372183) (lf 52232641372183)) (lf 3227975)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 1130500273559961622) (lf 3959857203) (lf 3959857203)) (lf 1603338648727339076) (lf 1035927978913873974)) (node (node (lf 50031738724379) (lf 16107044922) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 1130514568956166192) (lf 141300197630113) (lf 141300197630113)) (lf 1153054011731837104) (lf 1080947480969297944)) (node (node (lf 11476967587) (lf 1026943867054456908) (lf 11476967587) (lf 11476967587)) (node (lf 110514274869385) (lf 7305703361494888349704) (lf 110514274869385) (lf 110514274869385)) (lf 3514795) (lf 8412535038512355262492)))) (node (node (node (node (lf 548899) (lf 900805692481929244) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 1008923970718351446) (lf 12148121765) (lf 12148121765)) (node (lf 5302214727) (lf 693631314334793740) (lf 5302214727) (lf 5302214727)) (lf 3277079)) (node (node (lf 774704907479523460) (lf 125355869110316) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288719399) (lf 1130491476527284232) (lf 3288719399) (lf 3288719399)) (node (lf 66526426767385) (lf 792726999885283370) (lf 66526426767385) (lf 66526426767385)) (lf 3441003)) (node (node (lf 99516339626117) (lf 1026920777310224438) (lf 99516339626117) (lf 99516339626117)) (node (lf 846776247694688404) (lf 137999044902938) (lf 846776247694688404) (lf 846776247694688404)) (lf 1071983720075411622) (lf 14362402902)) (node (node (lf 86322065875085) (lf 8855464081656258527296) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 1130514570432561222) (lf 55530236715075) (lf 55530236715075)) (lf 8121147447) (lf 1116976278525280280))) (node (node (node (lf 2483101701) (lf 10469605404) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 14362165334) (lf 11745419427) (lf 11745419427)) (node (lf 15101190345) (lf 87970862596116) (lf 15101190345) (lf 15101190345)) (lf 3309863)) (node (node (lf 113261375783046) (lf 8855337974269622157364) (lf 113261375783046) (lf 113261375783046)) (node (lf 12819226791) (lf 1130493675819008012) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 130855172161606) (lf 1826911) (lf 1826911)) (lf 3539321)) (node (node (lf 7896026202252887867526) (lf 105558217064506) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220062870) (lf 1130507971080994852) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1630363545429098570) (lf 6641530511643681980440)) (node (node (lf 6375596055) (lf 117661166649416) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 5682263782215928414216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 17181909238) (lf 8486529178191163850776))) (node (node (node (lf 13221798021) (lf 9150593952646429409308) (lf 13221798021) (lf 13221798021)) (node (lf 11812520072) (lf 131948912394330) (lf 11812520072) (lf 11812520072)) (node (lf 1728659) (lf 7305703369191469744150) (lf 1728659) (lf 1728659)) (lf 3522871)) (node (node (lf 1319057) (lf 98963160776756) (lf 1319057) (lf 1319057)) (node (lf 11879686289) (lf 1130500273425743892) (lf 11879686289) (lf 11879686289)) (lf 7181475939) (lf 1080947480969019399)) (node (node (lf 88520954929301) (lf 7114276922) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466742) (lf 16845717546) (lf 12886466742) (lf 12886466742)) (lf 1080995317645164718) (lf 7084360455804573614104)) (node (node (lf 123708011454609) (lf 117653784674380) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (lf 3162371) (lf 7896017197248293535772))) (node (node (node (lf 10268844169) (lf 94564040261676) (lf 10268844169) (lf 10268844169)) (node (lf 26941055082509) (lf 9150621013826612281444) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804653068439) (lf 130852219371546) (lf 135804653068439) (lf 135804653068439)) (lf 3457353)) (node (node (lf 1220629) (lf 1080963973643714614) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1130514567211335702) (lf 12148170915) (lf 12148170915)) (lf 125909316706469) (lf 1105978)) (node (node (lf 85232590957989897477251082) (lf 8412616123096857378880) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602264933595480224) (lf 16845881406) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 679987) (lf 864774697379168280)) (node (node (lf 12013854883) (lf 1117015860944044108) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 111059801817096) (lf 1663051) (lf 1663051)) (lf 3293449) (lf 85767007715356)))) (node (node (node (node (lf 1335429) (lf 8412616103305648078876) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 1117010363385856086) (lf 15369412773) (lf 15369412773)) (node (lf 7449731143) (lf 765688909446594572) (lf 7449731143) (lf 7449731143)) (lf 3162395)) (node (node (lf 94568470126724) (lf 8855256909476329340980) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228243499) (lf 16845438984) (lf 4228243499) (lf 4228243499)) (node (lf 12691900407449987383320) (lf 11811881008) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3457393)) (node (node (lf 6641530511650192507012) (lf 123157516910646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11437512784544503578662) (lf 1130500274231050272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 62129454243941) (lf 737291)) (node (node (lf 846764701413228692) (lf 136352327729216) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953832472922519257092) (lf 1130534361642156102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16712130791) (lf 8855401009271242670104))) (node (node (node (lf 2483200005) (lf 963856089278496796) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 123152416637018) (lf 15503581351) (lf 15503581351)) (node (lf 16174882961) (lf 9932832788) (lf 16174882961) (lf 16174882961)) (lf 3260715)) (node (node (lf 3288473613) (lf 98962086920244) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 16845471756) (lf 1450033) (lf 1450033)) (node (lf 123710025162959) (lf 14898937944) (lf 123710025162959) (lf 123710025162959)) (lf 3383707)) (node (node (lf 18143619768341) (lf 1080973869248479290) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 1130534359360454692) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15906676909) (lf 7895909108658213191704)) (node (node (lf 87045020344130017658339344) (lf 123158724870216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007083520195) (lf 5682272789415183171592) (lf 127007083520195) (lf 127007083520195)) (lf 2056429) (lf 8855473066865280729112))) (node (node (node (lf 581639) (lf 125354795368476) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 16643981402) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1720516) (lf 10067050518) (lf 1720516) (lf 1720516)) (lf 3375425)) (node (node (lf 1812111379) (lf 123157382692916) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1130514567077117972) (lf 132503030833297) (lf 132503030833297)) (lf 15504023779) (lf 819740903148535836)) (node (node (lf 720660063086346376) (lf 15033172026) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 1130514568553513002) (lf 1581121) (lf 1581121)) (lf 202317723713640) (lf 8855247886883911794712)) (node (node (lf 1008911880453062800) (lf 1080981565829988428) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964745) (lf 7453223270889304653832) (lf 48933166964745) (lf 48933166964745)) (lf 3227907) (lf 8855247889082935050268))) (node (node (node (lf 106507) (lf 109962706092076) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 9150666049822886068324) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108003719927611542) (lf 10738139168) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178841)) (node (node (lf 29138736029701) (lf 109963377180726) (lf 29138736029701) (lf 29138736029701)) (node (lf 819754100241744018) (lf 1130491477735243802) (lf 819754100241744018) (lf 819754100241744018)) (lf 1062975421309026468) (lf 109960223096904)) (node (node (lf 10470252690) (lf 1008911876090331200) (lf 10470252690) (lf 10470252690)) (node (lf 5033730115) (lf 16846143582) (lf 5033730115) (lf 5033730115)) (lf 2023635) (lf 7896107267041817853976)) (node (node (lf 8338730055520019054755) (lf 1117018059967332428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 7305793433487435923464) (lf 58829979639883) (lf 58829979639883)) (lf 3162383) (lf 1026906483658801180)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 9150593984532266614870) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827023) (lf 9396092940) (lf 1827023) (lf 1827023)) (lf 3211553)) (node (node (lf 647215) (lf 98962086772788) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 137997836812296) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 111063425695806) (lf 52232909840411) (lf 52232909840411)) (lf 3424627)) (node (node (lf 84023517438318590189256710) (lf 1035927976967716918) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 100617327796375) (lf 1130514567882424352) (lf 100617327796375) (lf 100617327796375)) (lf 62129454243913) (lf 1117018060974129252)) (node (node (lf 2214846491) (lf 1026930672914759752) (lf 2214846491) (lf 2214846491)) (node (lf 15369576645) (lf 1130534361910591562) (lf 15369576645) (lf 15369576645)) (lf 16577781943) (lf 1026904284635807768))) (node (node (node (lf 10000343173) (lf 1026906483659063324) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 1035953265466703962) (lf 11879637157) (lf 11879637157)) (node (lf 131955221397648) (lf 87970996813846) (lf 131955221397648) (lf 131955221397648)) (lf 3211569)) (node (node (lf 9731940489) (lf 98963160662068) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1130525561656688652) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967029966) (lf 15972810856) (lf 14967029966) (lf 14967029966)) (lf 819738704125280280)) (node (node (lf 48930482233367) (lf 125351037075514) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953559197) (lf 1130507971215212582) (lf 12953559197) (lf 12953559197)) (lf 110620845065368920025317422) (lf 8486204919017992585240)) (node (node (lf 87046201075363972785569808) (lf 125357748158536) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 127008023044291) (lf 675614717875765256) (lf 127008023044291) (lf 127008023044291)) (lf 1941693) (lf 774704902915325980))) (node (node (node (lf 1630343) (lf 10469851164) (lf 1630343) (lf 1630343)) (node (lf 95669055742114) (lf 125359358771296) (lf 95669055742114) (lf 95669055742114)) (node (lf 1761367) (lf 855766399552307222) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 1130491477466808342) (lf 132504104607889) (lf 132504104607889)) (lf 15504007331) (lf 100059450884103)) (node (node (lf 87971199107208) (lf 126450951569466) (lf 87971199107208) (lf 87971199107208)) (node (lf 175926222913568) (lf 1130534359763107882) (lf 175926222913568) (lf 175926222913568)) (lf 17248952559) (lf 8855256894083166552088)) (node (node (lf 2885984291) (lf 7114276940) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 6494019600652427411464) (lf 57729259970569) (lf 57729259970569)) (lf 3318163) (lf 819740899189112860))) (node (node (node (lf 1155085) (lf 11543347244) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 136354877866086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769431) (lf 792723700276658212) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 10537312403) (lf 1026920777310109750) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 1130500273828397082) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 61029942616103) (lf 136348502523980)) (node (node (lf 18143888236557) (lf 963875879414054976) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1130512370872401982) (lf 13624713411) (lf 13624713411)) (lf 2056371) (lf 109961363914776)) (node (node (lf 55528894275589) (lf 1117019159478976588) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 891787499989942280) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3293455) (lf 7379562406379015110684))))))
set_option maxRecDepth 524288 in
private def p23960 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d546b78dc51b930f5c5ac4dbf855609846df8d6e9b0711e402d85b90b6a360c155826104ca0d446b78017017e01d40a983729b0711e431885730af614546aa8b7b16c216dc2da8afd019636dc6c185671b81371e01e808e9b8329244b0816710b536de02d85b90c0201d40a98151032d18062dc803d007e066a23cc6311b662dec5b08293079a18046b78d5908f22acc59c8b55016e105c6d68db7152536b60158d9100ce08a42f5800f0ba2198c1d744799aaa18046b78d591b1a0f3431885730af614545bd8b611b6e11e2300c3cd0c6215cc2bd85151aaa2d845bd8db71b7e36346e2847988f2177e20d840288f30a4c2f185df017a02ec5478a8d153a11e42958a468bc7104c20b8b8e8bbf36cc2ef8b41160e2e3c6d7852b0c56257c52385d902d237022efc5e31b5e18bc6c885df153a19ac6d645e395f62d0c295837b12be291c1d781690cda02842f186009b23189c31785d10bbe17ac3358d909b8b18c46df8db316f62d841498b3916aa2a4c20b80bb018a3714056840316ae0dec1d786630cd617442ef85eb0c5e019c00182289b8b355457e8d8d00b60d540578313083e08ac5ad8dc38c5606ac2ec8dc18bf602826dfc2ab04c209dc1234dbd814217dc2fd85d10bb217ac3338d919b22019a6ddc6a10ccd36e613b82609b6f15f41f584569b6b190c15f4db380aa015c5a04db18452076c1324daf83c208a26d6c37b075d36ae2dc85b50afe15cc1968373069d36a614080929b4f0dec23383b29b4b00841324da3855609926d0cd75162d36760e484bc9ae311b425f4b6b89fe2daa69ec413082e18fe5b38d1916c918c65bd82af1a7a36746b8835106aa0c845b085b50b720dcc1ab8099053201ec02e8ab704d60af431e863f0ba2175431885f319da033c6c980af02ea062c20d817b010a000c01982590a562b5a6b8cb7b1b3a34f46b78d59055e01746b8835106aa0c845b08ab706ae001c20680cf015d35c61578d70800f01ec13580b7000d367e68c8b929b3b34f46b78d59169d366e06980db02f22bf26cccb071a322c226cbc063000204726cac085057a17cc359863e9b1f1a843064d8b8b6e16d42b34d898c1a360635085fa9a7b0abc69e8d891b0201745bd85b90b6a0d441aa80af06ae0dcc1908d751b16099c6c746438bbe190a6c7cd8f19da364e6c98b0d035e2b726c9c1a703562bca6c7cd8f16c1364600283ae9b1f36342068007083a02ec2db85b5048208e45468a9b0ace2a8c20d84790aaa13f4524400785260af46a9863d000e014c02b85d115ca2bb43188d1904b214ac5774d8d80f201ec57e4d8b808e024a6c4c2af1b0201745bd85b90b6e16d4140835106aa0d5c1908d3d06e602bc6ba8d89169e2ba45b08b010532069c03c840d00a6354c05d8d5f152d36265b08d879b0e2cb26a3c1911a8d361e1348b4e9a9b018c0508d4d0bd5361623381229b0715545ae4d3d8b7216d40608d3c9b0307b41324d7f87ca0e9a6b9c31306ae35ca6bec2a51af70b341a84d7988e204b26bbc28f00aa02846a985fb06ae17641a7862b0626089a6bac18d02e935ce15e8d0f044d35c62dc85b51a7935be2dc85b7050a0a2415581e704c935b635886629ad70a941b183509a7f16e42da8d3e9ad30d440578357081a06dc0508d4d0c3935062bf857300b601741968d409acf17442f580629acb03740954d638c1e1a4c3164d61823a018c30586b10bd5181630f86b30c09357e01e80929abb18440f082270bbe18ba346c6b50d19356e31780a10bbe17fa6acc2ab04c1355e0f082269aab03940bc4d53857a35460508d4f8c7a353635885f69a970dfc2784d4982f605f40bf8adb1586351e022808e9a8b10542088d43972e34645cf4d4181520d5234bc0a506a917962f286969a7f02940648d3d86e60d4269dc39f08ad34e610b8d169a6f0acc1a8464f8b6e16d41a682db0ace10842a845e98bd2193a0f7c1ef03e2161a69ac06f02bd34ce093832c9a3b34743284d3185ce34be2d48d2d85fa34ae35286478d6a191a694c2ed0615349e07782fc9a4b07a40134d238896044c22c465786ba0c6432b864d8d6e1932690c44b1a3f041c22c487985ca0bf23e1c889094e21e234fc4a90f85185634f85708bcf179c30a4d1d8d6e1a8a16fcd1b0b0d0b2e16f82cb015d346e010802309c10976155825c88870aa412f443b8876029c2214d1988460e142034d1786760c2268ac14f01ba045a4fac9f51413282428b852313fd2826504851913f927d64fb89f50a3a27ca689c5c50b65344615f8d0f8c4e1ac431e4d0d867a1702685c0a703a5342602f83c50b3a0f0a683c059018e055403a46698cd21a4c3074d058156009a0f4c1e903d6161a681c425080d3406063815303a133fe21680ae8973107c25c4cfd8b8e16ca67dc5970b6111e66768cf688e711e42bb847299f313242e04cf7953a127c5504cf5842e13e2679c47508e616746774cf186fe1002677c41d00be0f941be83c499db131420f84bc99d7016406583eb00e9100620d840099d30884106802699cf0d142e04ce5867e1702671c2ad04c133862d384e919bf1a94342c6b50d0933762c2857704720cb266dc42f086a02ba66cc58d090e16a266bc5c50b5d05ce075817299ab163c2d44cd3889a113c0134cd18572156a667c2eb06960cd2666c1ed055208f2665c3ab07c5) (q (ReplayFast.packedGroup 6 0x29ec28b8a74932b249c1a589949bdf35546f782cd112537be4ca857f0ae60cac4b28b6f0696249a6f6c50d0a2210ac2a646398c722592470c41f16ed194669582fa8c9f2c046cd8b608c7316e42bf85731bda194435b86391bde37a45808d551bea3774196830b06a208e4470864f000d23860ba8d9b1bba16e42bd85b71ad608fc0ce84f300fe238453a81fd04e137be6f78b6e9bf70b9c17d4df988062e026fbcb8108262e226facde906a937ce131802102f137b66f78dec9be30f7c01880669bdf2c041a48def0696265452985b90b6a0db40ba81c90942299a6f7cd55069215fc2b9832b124d37b62dc857f066e0b9c470830b1bba2c026f5c02b005a2ae4569818f81be063c0bb4de985660a940034d9b9aaa15fc2b982b7000e0acc1aa83511b360cb26a3c0c11a8d2a9e09e8139159235d45534ddf95fa14ac5844d3f818e34fa67bccf7151914fe15b800705660d546ef82b7000e0acc6a085b90afe15cc2da832d06a20dcc6f4824f0492031c0a980410a7d37a62108de78af615cc6f2c5110aa1378e21080ae9bc30a341478b389bbf0adc00382b31a6e0d546cdc2390c9f193c2a54d8580a62d6c5aa8d9b035e36126dfc415082236fa6eec0df02f105f66ee8ddf154e05f45554ddf830e05fc5634ddd95922bdc0c18aac9bb72c7c0d08aee85770aec56e819f15bd372e58a819f03422bf46aa8ae4955f372c5578ab29bb32d5c68c8b549aef0aac130826504ce076c6bb4dd78d4218aa6eacae5159a2a4c6e9c1390239374605d80b7150d372e137826b1651370e31085ed8d4217b26c1c0551b05370620984171b7f2d0c68c8b409b67014c0508d89024536b622f8467097e2d1a003c5df000e2dca6d5c6b70ca136760a08b989a5b0f5c5cc4b759a56169a15dc1a1034e2bda003c2bb15d218c415d8dab09fe02b42b9857f065a0d3c00381a7035e2c046968b76800f18c415d8dab09fe0aac2b9857f065a0d3c1ab8b7b08262d842be8b4f0a56001c55b8d75160233b45bb849f16ea11d42318a12955f09a45574d07807e341a6c1c02d00c534b66ce8174966734b42d344ff8afe15cc1968354857718c459982ba88f32d0c2818b8e85770aec318847909fe360c5a14d8b8d6617ca6a8cd51057d360e3188b7b1a322e565a084fd169113fe5bd82bb08f213fc5ca8d1917392e565bd87118a0613fc5ca45d98626355a2eacafb1612140c68c8b0688f3355415d863116f611e457d84ff161d11e65bd84790a56127452945d1871a115a23ccd551b1a0aec5bd8b61052618c459c8afd00aa140c5aa8d191a221c445ab8b5b082606ac24f80a10bee17e42fd85d10baa176431e86190ce618ac23c8d83044e0c4c1a78357058214f45294d8384ce140c5aa8d1916ae104c005800f03ba05b41fd8b2902f6020c5598d81818a35e6023808e88f301542098293014217e42ea86730bee174431e8d77057e003c29e83fe857735545bd8b61052618c423c8d191a220aec5998b3916b62bf45ab841916a701f438880551a222d6c0d58b530142354c2fd83570bb20d3c315831304551c4602d80b1017a02ec05b8b1515261c445594b539a222d6c24f81ab00fa01546aa826716a6028405880bb016e2a4c5598dc71ae30fa46db4b5384ce01f402a85f90bf617542ec86190ce618ac11582290626002c007869702da0fec0bd8083012a2aca599c2ab04c209941018248857711e46888d5516f62d84149863105762ccc2958d7115f62d4c5a34d7180f601540f08daf04b218a4359863296a72dec3188b6108f20aec599852b0af615cc24f850d148d2cce03d8d111a32355402d8b0916862e6c0d581e1083235dc05880bd017602dc58f8a9d157a1c460a9803d0a7f0fa403a42bb80f6344468c8d550526099c134826b0a7e155415d871116122d0c5cd81ab00aa36bc20c8d5a957f360431547118a562afc599805516a61c42599c4130a562ccc2ec862b1b5e2d2259ac1c906e52cce3488542957f2afc59a80470e4f0314049453f9a2235541498b33082614ac29f86910bb218ac3938b47149f01546d747278b6e16d42b38727149e36bc5a9c49f15f52cce135826904ce01ec6888d1905262af45a18b33173601546d78047083218a431585d50bb218642fd86910a7e09545a94d11885235c25a9cd191aaa2c2414980c5083a023c6b8817b173610640d580a102d602f406b8b1f1a8e2b5a23cc6310af615cc28a8b5308f2258c12a8a7a88f32d4c03d86311b6635545bd8b61052611e457d81e11b5e18a42ea863304b214ac2ef8b0888f32d4c6bc84790c6236cc2b9857b0a2a35545bd8b61052603142ef8d8b1b0636b46e08db71a2136b62aa8b9c9b0714ac24e8a469a232d0c54e8daf017634426bccb530c6236cc2b9857b0a2a35545bd8b61052635bc6bc8d831b5a01ec5588aab155a36bc05e819f1ab5360e20684030bc535e623c8b6116f635e46c18419082e33b45c94d7980b615f42b980b1017602dc5438ced02a601d400a8d789b0735bc5a986310ae615ec28a8b6116f636cc6aa829319da360c6d6c26b1121360e03d8ab115562afc6e18dae96a718c46d98b7b16c20a4c6c18dbf16722d54549841701762d4c5598dc91b5937162fb86b10be12d4e6e58d830c6236fc5498b551b8a0f4c5a98dcf818a373602480929b97360c3188dbf1526) (ReplayFast.packedGroup 6 0x107c02884bf08be37241d64e71932a0a7c03c81a900a202842fd86a10c1a126c74e8e8b1d5a12745c78d11085239c45774ead80a22d04688842915c612fc06d845f023e05045a24e8b853e01e40d48051014217ec350862b0cce17dc35885eb07523ab45a18479045208ac0ed800f00060c4c18a82650766018c57780a908be3a2a756c07900a202842fd86a10cce0dec756802f015a12fc22f8eaf075900be2fb86b10bd6014413281e7164e00bc0338eaf87ae2d12756c37b00a202842fd86a10cce140c1d9845f097e02b413281db1ab53aae2148ea181a202ba74ac0511d293a7614f80790352014405085fb0d42199c5ab8b391d3a2d5468884291ce22b9274ec05106f6140c1d9845f166f107c25f4995893636c41a4857f0ae62d7c5cf82a916962cdc2f183f71a220cc457a8ced132a036c18a8b2511da059c7024b3796be0aa45a583491c8206a403c8051014217dc2fd86b10d4217ac3338b37172e34442148af51ce312fc06d831508be36ca59bc37b166e36e61eb8ba0966f01441d6806708be00ac01784bf15862cdc0568db89c5317ec350862b0bee1ac42f58b5f05522d2c1a48e4100a238a415081dd1c5e09941138135003a0084189831502562bd26d8c1a900f201442168db105520ac4710854d16aa3a9475086670d4217ec05082911ce136c621681a91d3a38ac6d88ea51a223a8c59c8b5915ca3aa60a08ea7862a3512752ce9f1cee2d5274fc3a9081e3a7a715c29105362cea6d8ce9d085a06a403c8051014217ec35086670c563a847528b551b620ab47154ea5885a12fc22f81a900f234447518b391d2e2b92751c2ad1cf936c60288b4116aa0ab46d84ea1885a12fc22f80511d420dec1d983ad09f60f5c2a882ad16b13a861d48e9f9cee2d5a74ec42d1d370a9c7014e99819a02ba74bc0db062a36ca24dc49b16ed3a562818d5a9d1704d40984b93968e2e8c2bd857317261454741c50312bd09d61508274973b106c0688e83080d1a562808ba48bff02e405d8e8b163d15062ff867f0d2a2e7c14c8419066610745c78b9f1d2a154c2a084fd17393a564b2857b0ae6259c29e850b12c53a4e5cf857b0ae6145423c89629d2302ec2078dbc9a1f0b046878d569d1f02ec0598ab49d1b02ec20a85011b793a2e6b58b669d1310842a685611cfa3a24057805d00be379a73ec265003a39f2744cb6716ae0d242dc85b50b6e033c0628b1f06de3a1e55e828504d621b273ec5b90b6e098413280af03ce39f2742c3ad00ca117c09a812c9d07007c0574e81884215ec2b982b306aa154473fc3210a2139f606282889cf70ab41328025084e101a73cc4fb1ab539de210857b0ae60aa41568de49ceb109c2014e739746119c57a4e2796b6127c7134e3d8ac22da42ef8e3c9ce315845a643f387e624ea737c4030bc535261548b4e97132c945c48d490666099c0b8800b04ad39b6579849f15dd39ae5d1849f1a8539a657a841315dd399e6ec841316bd39866cb8e609ccb2dfc5c28d19093e2e02731cdd9093e2d6a730cb5105322e2272fc139023d3976028813d023d396e1ec8b789cb318e46ef8b1087ff14ac1ff4d97852e365a728c52b1ca1395e14b8333001a003c0b883f904b536f61ec80511b793956252816a9ca734645cd4e51893a253a702c13d1c09384609e8e108bc7178c5cb840f173d393e2fb80a090db0d64199886c9c9b388c1488b509ac302846a885f70d6218f46b08b5104d22cba6a7cd4f0141392e0f08d5a9b33104420a8d989c9302841ac8d4f9a9e0b02723c411082a2e04722cd1916fd390e16882609c83390414e829f167d39065a5829b1711367e6cf8b9a9c7f0d644c54e3d893e2d9a71dcb57093e293271cc5031b5d38de199849b12a538d623a83ca9ab7356c1144e1f8826105c70f46b58a76001a34ec6b50d3a15c2719c9131c630d2c4a94e2f80a238ba320c5ed0c8138be01780629c5b04f405c828f1a8938ae27d85509c532d7c1398b369c4f177c5ab4e2580a23532711c297051a2d8a6b3c0511acd38862848550831f00ac0168ab1031e2b2a6cbc29f16bd35861ac82c09a8b01442f7867f0c5e089c00580031ac117be02885ef0c22365a20cc4191a892afe55f822a9c3f2c7c68c8b1c9acf359c2fb4e1d96c60c545734e1b854a0d52139c1e704e538661508b388cdb1954336427584ea09826e2cdc50141385e32d835e84e709cc1314e159b8606da578cb2115e137b62bd85731bd9384e09c8ad08beb17b42fa4e1181b60472707c2a506a1383603d82569c1315142bd85731c11382e0bc80df0339382620e850a9c0f0a8413246538d6a194a702c051017206840db811d1b1e1882553c5b902ea05e406f819d00fe35545538ac502862b7a6bcc0c304f235e2353cd6b15fd196e353865a855307b415482648bbb19fc2ee4b2196422b7c0a48a8a9643050409f8a8e95e32bc4590813d153d380e2b0854c8d4f1aa43534e01960635545754dff95d22a066aa8b008c9f0b9c17e46398c72193c5808b6f1aaa16e42da8dff150215fc2b9832a9bff15fc2b9832b132b0d5c4ca896495030dac5404dfd8256037422c4def85fa03bc22c4a81932a24d2327c64f0c7318e45404d7b9bd20d42540ca811bd235ec4494a8192ca15fc2bd85730b6e37bc581889305a20b344ca8a81065208fc11c8b0f09e6))) (q (ReplayFast.packedGroup 6 0x1ac475d4b91881a39ba598c40d075239ba2a0c40d096a10645d184170826394c16b44b5881a3a6a0c2c1a900f201440c2841f1d36390405085fb0d42199c30683b11a5a3ab40c2841f035201e402880051d36390405085fb0d42199c30683b11a5a17dc358861d0bd612f426084bf08be01842bf85731d2e33b425a8d1106622b7c5788e33037912d658e8b91029206e4717817b02fe2cc46bc8aba876312fc22f80511d3a36e41d84185800a15040c280d112a61c5405783331c3106160d4807900a2150474d8e41014217f4349867d000a061425a8d478666254a25ac05f096a2d6c5c4c0d11b3912d602f81a9000a12d425880d1015e0a8400285730b6a2d642d6847f14ad061672080050af615cc28a82d71c8617e435986330c3206a400280791c52034419981e102de05c412b8b8901ae099c56d81851a8e2b0a2a0c4211c82150420e8b128a8306a403c8051014217f4349867d000a15ec2b983a90a2a150412dcb4704b612d22a0c0050a82390e2818a4c8a8306a403c8051014217e435986730c6618640028ba31c52106c2a083331cae05bc25583fa9c5b1acc3394d9d854202ba16bc57b0ae62e5c28a8a4d12a6294c38a853d066629545aa82a105ad2e0e02880a10bee1ac42f580670006356a16bc26105ae02ba5a2c04901212c4e05680050af615cc5cb851512a6294c52683330a7a2d547218a548d6b2ce413a8ab087630ea41d683b106ea0dec2038479173d126e55c827516a10a7e011840484b711845a2400589360a7c00280b1017202ec7018d9d054a107c6a04005893616e42da825b0d6a00141578b8306a1001635a825b05520014738829f16fe2d8c68c8ea71c9a37dc58946b584b639c40688eaa84b7096c7168eb10d693aee30e81bc9d73036c72e4eb19c5a39c4740c2a51d6138b612d853b000a0a7c5bf8e2d1a3237da12dc49b1ce22dec74d825b1ccf2dec15983510b7216d45c1cced06e5096e24d829f1ce212fc25e8e9b000a130422f807900c22cfc5bf8b631706380c68c8d111d4633b46f08b21033e2e045758b5116260fdc06d81e11cba182c30786b10d26187431b81b902ce096a716ce411627001424d8e71097e117c14f807900a22dfc6888aeb1706036c0d3814102cb02846c4811e800b126c73884bf08be0a7c03c805102ca2c4c7168b7b0c62105c5b18b831c060a4c1eb819f029202842fb85fb0d621a842f5866700ca00141d64e2d8752126c25f829f00f215cc2be82b10aa23abc27d8ced1cea3adc23b8e8116c6388c5c38e9117012c4e0b28e71053e126c03c80511c5a2dec20b8d2d1626199c35085fb0142067c0038e029c5b39c41d48de51c5a103c14f8e5b056637e272dc3a91bcd37962bd857305163792716c3a91ce20a7c2bd85731c5a0f5c5c182b31bc938b61d4849b1ce212fc22f807900a238b405085f70bf61ac435085eb0cce399c1d64e2d853e126c0cf8de70566380e6768b1a82cb0ea424d8e71097e0a7c03c80510ae615f40b28403054633b47018b7b0bc63abc14c8eb70142396c7168b809d6f058c0cf82bb16363ad619083549cb70dec22f80510bf61a843338e5a9d5f0aa425f85730afa2d44716c355064211da701c2a31c0505961d48e71053e126c03c805112862dec20b8eb51a5a199c35085fb0142067c0b28ced163e2c6c1528b9c82cb0ea4738894316f6105c03c8eb500a2126c69686670d4217ec050816502d2067c33186b10be2058c2dc83ef1c5a2e6403f802b010e0fd43fd8ced033134b620b83a9097e117c0288eaf06ea0dec20384791a5a0ec275ac28b1c823ac60688d419a8202ba757c417097e117c02883ad07660f5c2818b4496270a4c14e8b3a853f126c2bf857306920a7c05880b9017602cc6ce8b9906663ac420f8eab080633b458f8b1d1626017c6888eaf06622b7c5928eb3862a14ac4764eb189360a7c05c80b3017636745cc8333016239c475584031c593aae02e82a3015d38b61d4857b0ae6250c28a8ced163e2c94589852b1d0536766768b16973333b458a827515592e2e5af82751585250e2bd85731c590a7e24d8995053d0fc61eb83d317150a7e14f81a9093601446ce840d097e12f422f84c11caa0fc45c7805f1a222bbc5cc80db0282047c30586b10c3a250c6768b1f037a0d645b382a31d553a9e1588e2092872bbc14b8ea716850fc614f8d9d06660fc41fb894296cb0d242dc85b516ca33b458e836f06b224d2757c57b0ae60a9c2a88eab0a21395620684bd098206a402883a9081e178c6968ced1d122c7c5cc82a702922d9c1ac80691b8606f26cec29f052e06a424d807900a202842fd86a10c1a395424e8b8f1a2210a457784bf01b6117c6ce811e9d3b3a2c25f845f00a23a7406d811f02822e8273cc0511cf13a765cb8d1115e93a5e0d480791d2d3a2e214842d172d395614f829700f206a402880a10bf61a8433385f90d660ccc24d849d1ce212fc22f8d2d075a186403c800d1ca939c620f849a9ccf00140334e4b88f2392a72dce5b075938b61538de4853f126c14f8995884a100a14fc1a9093636c44ca829f082e178c2098e6700be34441548e6919da370418a8b1f1c5a2d9c1508eaa853f265414f81a9093601e402880a10bf61a84333860d1ce20aa45ab8e8b16aa34442148ae5097e036c22f811f02822d62745c2a906f6) (q (ReplayFast.packedGroup 6 0x1034751400d9d462d32005c1850016001c00582b306aa10842a8823900160acc0c28e11001a0a340b784210a9a154c1a883570a7601e40288e67168e06ac6a7416f9c220034146800b005f0acc1aa831306a20d5c0288d570c4e1ac431e82c10aa610842a6400d80160acc1aa83130692061402884211cea38645ae800d1c420c847578b5507b20fea006ce11030a002c15984211c32154427d8e7516ae0d54189853b00f2058c028857b0ae62ce473385111bc215045a98d92801738440c2800500f20144558802f0552393405085f90d6618643198673001605bc0b88d4716f62dfc68c8b810a560ffc006800f02da09640bd826704d62ae404ac0c5012905c60b7800b156201e40288e11030a00bc1548e4d014217e43598673000a05c45bd84b50bbe2e020b8cb2702df3524017400b956201e40288e11030a00bc1548e4d014217e435986330c320ac40b7800b0842154475384fb16fe36f45c3400b856201740028079066605c4005825704d6108473a8551015e3a2427d80c515823a9c7488aba82df0ac415484210aa23a9c27d8b551b7a2d72017cab1000a01e4028816f1c8202842fc85fb0d661a84339862b005e098c5938b7f167e2dec68c8b811b5e0ffc27d8377057b33bc5be4263805e2ac403c805102de390405085f70d6217ac1318b7f16b20ad62bd85730a19098e0b78185000a16d42db82631b822d2a131c02f156201e4028816f1c8238440c280050b6a16dc15a826309f60af4529853d0ace295215ece1100f2014405085f70d6217ac5cb8d8519de019c5c683dd17410ad6017816f1c22061400285b90b6a0ad45aa88e100be02bc067836f1c7e2c52131c0a10bee1ac431e85411ab60c4c0ed8e3304c6099c15e402f956201e4028816f1c8202842fd86a10c5600bc1d88333167e38e45bd43b1800a254a017c57302de15ec1d48515000a00bc59f8e4316f5096e13182671aa100be002816f156201e40288e41014217f4349867d0bf61a8433383b116962ce40178d2d04b500be056802e876305bc5588e410cda15cc2bd83a90a2a0014721807900a202842fd86a10c1a199c70883b117463a345d2466d82de15cc2bd83a90a2a2ac403c80511c8202842fc86b30ce63844056841f083619b41328abf04c119b65af8b1d0a0638ea0b7cab1030a01e4028816f0cda388c05085f70d6217ac5938b7f167e078473c8b5999de2df46f88b86964f00146a3466d884206143368ea316a119b655884211c2206141488ea30cda2d741f08b58956306a40cf8e0307f905be6e481851c463844002807900a202842fc86b30c3218cc6f28b3f066605c40b7800b02f6095c133826b04d22ac46c08b269bcb17ec350862b0bee1ac431e842100a2355c6d7831309f614042a48553058238cc5c34dc9875238442108e771bca2d440d48dc90cd92afe0ed8267157d38661558e7c9c2306145b04dc18ace294c2bd85731b73295429e850d1499361603c8051014217e43598619000a00a40008003005605b455f8ac302f6099c04b4abf80f2014405085fb0d4218ac0028d531c62089a336c07900a202842fd86a10c5617e435986190bee1ac431e85eb000a2ce45a88b8300ce13ec00080030a9205c4113855306960b02309cb6908ce2b9a1fdc3a916b62d5c572837b1b0a119c309866d075906160c2805d05460fec2068ea087f7061415183fb03523adc6b58ced07f90fee0c282a3055201741fd8db91ad60d5418983211d4201e402884af09620a6405085fb0d42183420e8abe9b730fec0c282a3055201740028ea111c312bc6a3841d16fd12c6210841d172d12be20e8b5487f70614151800500f20ea41fd834906aa0c4c19084b11d362dec6dc80db095e2ddc25f8eaf08be0a646d944b187f606141518355064200142108b7b1b722384257c3a90ae615f4257847b096136e61fd818505460d5419082a9000a01e40288ae5173a0a6457780a1096a38b42fc44b188ce28621fdc18505460fec02e8ea087f70614154807900a20fec2108e61014217e4359867308420614154841f16390fee0c282a30552001403c80510842398405085f90d6619cc1fd8b5116f62e7425a8b8087f701e402880a1000a351c2fe86930cfa17e43598673030a0a8c154800500f22e742588b5706f6129c1fd4d9d88ee12fa58ec00500f22e8c5ad85df096a2e6a55fcaed1c222c7225ac37b07fd0ff60d481ab170906162bf8573030a0a941aa832d07fa12d41528b7b0832104c5ce85e31a222e6a1fec3fd1d0206121fec1851ad62afc20f83fc957f2afc20e8b709af335ac58c4abf88422dec59e8185054a0d54189807900a20a742818541957e02821fec1ab033e2c8a0c2c005030a0ff42068e9b1bee2cc472243fd830a001403c805107fa2e14701841f033e3a6c25f8e411662117c0508b7f0bf634443508aeb0c1a3ae21fec18501a2001403c80510356150474d8e4116f602842fc86b30c3219cc5988b7f00be34645c080af05422d4429583ff07fa0034255816c96632dec59f8b218af615cc1d485030a2a29322a0c185167e01e4028841b083a10845c08b7f1c822dec1bd8503014217ec3508667075e0f645c34185800a15fc2b981a9030a10342a084bd1d3613045988b911a3234441988e691c662c846e0831512252c860308e9d174233b43058b21164a) (ReplayFast.packedGroup 6 0x2af255dcacd0e4a2b9224cce2b000a2bfc5848b0715f602ec24c84bf08da2b7458581ad1d5112660028ea315fa078431c807d15fe02ec028800b161a366473c85490aa6354412a849912a501a621085b900d205d40bc801b01be2aec15880af157b033c062819c957710841d480691aaa19ac006860302f2037c7158e5b055a0484558cb4315572bbc56b8725862a04e46a2466b800a15cc2be8d9d0015180e05c80bb1b423a3a090c37b081e01f4715817901be034c6aa8051014217dc2fc85fb0d621acc35085eb0ba6183431581210c06198e5718acb1b5a397a301c17901be034c6aa805103c200440168ac5062a355a090c17901be35545668ae502422ce2034c421001a001457f8b09052201f403482b10aa213ec5878e91095f068c0058ced15ed01a61bd840f001a001457f80bb095e2c2c25f845f000a01441eb83ad0cc61ac42f58ced00d2052457b44af800a2bec03e829100162c347468b0e84eb388c7268b4c824304e46c1400d800a18e40b8812116062dec0bc8023001a14ac116c40117010036090800d05422d42090c17104ea048415482a304c6100c1bb412184ea001425781211a32101c583802302f1048625781711c8209d4002863900a215fc2b9866b1aaa05d40bc8263066205ec06980df054208b425f845f0dda1c942958b4315de2b5c18a802d0272048430586b10c0603e2392cd5516ae2b940d686b48ddb014457a8b5f169606b418a8d5d0d2908b6150817901be034c6aa80050c72014400584b10d6a37645a18aef15ae078418a813911e2047412a860f10d61a4c162862d125214f411646b582f2037c0698d55000a18e4028807d082614ac59c8acd15ca04e418a811d0c1e1a4c2fe80a1017202cc58a8d75156512c6002800b02f2037c0698d5500a22d7c5d1869500f6106430786930bfa12c4050466b800a2c1c1bb805f171112be0b88e4104ea001402884af097e117c35a83ef080e0094011837502f22c4457d85d5082e0ecc335867f0c5e381c00280511b5e2bf235ac275095e12fc22f83a902e239042b9857d0d6a355423b46b58752178c002805116222bec58483770a060dec13983b315f219ac0ee867f0c5e08a2257c5df0ae605c42bd83a90a2a390413a80050c7215fc2be85e3095e3554131833108f60a841ff807b096a14ac23c8b9b0d6a2bba25ac17901a63554002800b15ea39cc5a583151b6612c605c80b3096912be2b9857b075214540028b1115f60ddc068850305421c9405742638b72098a1bbc0051cb109d60028639015a09d41548377095e12c21bbc0ad015605c415486ed1aaa05e401083770af615cc1d4850a91c32b947028b148ddb001431c8b11173a377a13ac005083e02b431c827509621bb40bc802104ca12be257852b173a10745c746ed883a2c1a13ac0ad173a09d235ac467145109d6002800b02e2390405686390afe15cc13a8d5502f20cc401080d301be099433980b901660ffc25a852b163e35d455e43ff8ae615ec1d48515082a0ffa13ac40d015a001431c8b1115f62c246ef807d04ea099455581db01663a52339c40d000a18e4028867300f602842fd86a10c1a1a542958b4315de186456b469580a22bd456d8619169519ce20680ad00a201840588b3915ca01f418a80a11b123752336c1ad15ea2bbc319c52b15c9186618a8dd2896b2c946ba8ac2882b2d7c2818b3887ff2ce457283fb862a248a1f9c4671cbd0dde2bf8573065608f214dc29b16710b5e2808b0e84c705d40bc801b01be098c05742bd805a0ad609c806284c7030c066819c84b30eb40d8cd6d0bd505c62108e9a801b0014581800d16a102c60028b0916ae00366d28178801706b40d88af31aaa2c32002c00b016200140068007013f0acc2108d40801b001400580b91af1001604f8005001a05c45bd85df170214ac5294185967e2dec2bd85730a2a2dfc2818a4682e300146a3809e82df2d2c34a8b96813f001400580bb001a027c5b68b4d05522cec0b78b6b149905be00580bb013e00345a682a90569027e002800b0166003405c857b0ae62e2c5cc849b013e017415482a316b62e74750841d11c22d7428584fd1c75027e00580b30d6a00345c58005016215ec2b9809f16420b5c02f8a53015e0b246dc409f800a00342bd8573083a14547218b12801b002c05d80050b7216d42108e9b16c60ddc2108e9b001602ec0068b630666001405886ed015e0ac4131400b830a05c40038171001610340c2853b05660d441aa85510a9a0d5c189855302de39d411c809f1cce096415e8dbf168d0af60288d0e84b32d9c2088b6882df14ec0b78e7516ae10447338b5a82e300140b88d47001609646fb8d19172109660b8800b081a096475382b11cea0af45bf840f17010af673a800506663a241f9894e84b305c4005809d013e1034028806104b20fec7238b3f170a2dfc25f8e0319da11b422f8aeb15e2036c72e860b0c1e1ac434985eb0c5a018c6d7803109f60af21fdc005030a0ec62dc85b504c60dde1b581aa84c715fc2b9832884b3002c206840f1bf2002c20a840f04b2265472a42598bbe2e6a0d5ce33131505c60058185000a16e42da8171083206ac5bd84170826367c6768b9106de387c68c8e3f170106ae69e8b6c82e3002c0c2816f16a205c46ec83ef082236c45ad4171882a3a7c4ca8b5a82df)))) (q (q (ReplayFast.packedGroup 6 0x47600482af06aa0c4c02885fb0d4218340c78e130239063e0028dfe805b05e4069817502f600246ee82af06aa0c84189835106ae0aa402e80511ad6098c55388e1014e103403d8d6901422b240168d66806300242bf8573006204846aa860302cb0cb470d4121817602e400480050d4e2bda018c0090afe15cc018828b06aa02746aa832c813b00145804031801200c46f48d5509fe0022018c00d0012001457f8b0915f600c420884131cce2c32018c005161201f40048051014235dc2fd837715fa1a84159862b0bb20d52006c009000a15fc2b982a506aa2a041964009800a00245818179004608b400280091c022c0c0bc80df15a604e400686031bd618e403e8031167e0aa45a882750a562dec090809d1c490486206840f1d4e2dfa018c00500123804018809d835e0684030ce03170900c6006800916c600147008b0302f2037c56981390c06360c2f586b10c1617dc147807d01a60144050811f081a104422f84bf17090026006800500c2002402e82a904ea39d40188995001500c668c800500620484583403180620484002805115fe2b746c68b110176105c05085fb0d42199c20d840706ea0dfc58283d3075a117c23384bf161900c600280511aaa2bfc6c68b110176105c05085f70bf61ac435085eb0cce106c203802306ea0dfc582803107a63a12004c0611a3200140288009013202740058425097e101c335845f06ea0dfc6aa8b05160e0fc4018825900cd00260068e2b00c234641f78005001218fc5838b41017635540bc80df0e49002600680610012048614f8178801338ac03483ef000a01445888aff15f6175420b80bb0836101c1bf8b0507a62e0c6c88009045101a668c800500a2109c73d840700460dfc0bc8b0515fe2c1c57d8afd00620f4c05d80670bd61ac431382d71b5d0186002863900d2059415483771aaa19b4034816505520ddc0bc80df001a180c6aa80050c720ffc6cb812100a201842dc85b5031e350c5778ad716ae00b409c807b1ace028420c8b9b19da0dbc70f835902b21dca0c7c06902ca0aa41bb817901be00343018d55000a18e41ff8d9700a201842dc85b500fa12640c780a10822104c1fb8adb174604e4676836f164a05641ac876e831f001431c82a9093201442fb86b10bd6063c29582bd1599063e2fb86b10bd6014415e8ada82cb0484034800d000a39040b28d550cfe003403481211c8205940bc80df0c06355455880691c82003409081651aaa15fc2b9833104b6063c2098b7a831f37cc03e817901be034c3018d5500a202842fb85fb0d621a842f5860d0d2a0fcc115818f15c60ad4565422b80fa014405085fb0d4218ac2fb86b10c7a17c413380050c720afc6a9853d1c66356c11583f50006077418a808915c209dc55443f380a22b9c56786191675096e0bc80df01a6355435a86ec82cb0014588837715fe2c245838afb00fa104c0b281ad0016344456e41658176001431c8051014217dc2fd85fd0d621a8434985eb0c5619f40b28add062a1504113853d03b6096a0b2c0bb000a059406e8ac71b06051c585416580be001402881651c5e018c57c80290062079c013837d160905960028d11161a017c0288135025604b4189845f044e12cc58580030916019a090c069001a001431c812105520ddc6aa86030cda0ddc6cb81651aaa0ea42b9857d083e36720b2c37702f2037c0698d550752178c002863900a2059403e80a10bf61a84306849907e614ac7398e5f15b50fce0288acd07e62d6a24cc63315e905960288b5715de2b5c5cd807b0272119c0b243ff96ce2d342958b6c82430ea4034800d000a390424c8d550242002c20f866a824300340348e41093205e406f80d3004215cc6aa8603075215f42578d9d00d2390400684991aaa180c0bc802101a6037c25783a90bc6014425a80a10bf61a84306866300d2003472084991aaa12d40bc80d30afe15cc19886030752178c09083ff1be6099c25844b58afa15cc1d4847b0af6145403e8b9f15de2e6c23c84670e1112c61d485730af6145402884b51aa6140c4b1834b0a810ffe5b38e1d15ce184c03e8db2824312646aa860302f2008406980df095e0ea42f1805102420ffc258807b1c9512be05682650ce512661d485e3000a2c445848afb095e140c03e800515fe02ec6de8b0e80d300142108069093201741588ea7160e05d40bc80af01be2af224cc0690842003400284991aaa17bc33fc1ad0346002c6768ade8bdf00342108069093235540ba860302f2006c06f8abf055a034c71580510bde12fc22f867f16722b8c5658b4300f604e408f860f0d2617f455580a08cff10842f784bd001a01a424c8d550c0605e400d80df004638ac33f85490e4a10cc1e2467f884217bc25f845f001a01a424c8d5502ea180c0bc801b01be2afc15680d31c56014427d8abb1b5e01ec0f0862f1cf219fc3088aab15de0c540914aab8afe15cc198800d000a18e42dc85b507ee06ac676836e8bdf00342108069093235540ba860302f2006c06f8abf055a38ac02885ef1672063c5718acb168e01ec09c8dbf1a9917be006842100d212646aa81750c0605e400d80df157e0ab40118e2b15761c9456085ef15552b062b9857d1c6917be0f0807b00a213ec73c8daf082218bc5798ad90cfe0c5409c85ee957f2af4057472595da1c9456a4abd8b72) (q (ReplayFast.packedGroup 6 0x18600580b10b6a16e41b7806101020614199817d01960aa42db816f048236a2076c12501d905be19982a9048205bc2dc85b7050a2db45928aaf10d906160d485b50b720dbc15482751b1a16dc5a68b5f162a104c05e83590482159c5ae85550de635820b7c52b12c9020600580b10b6a16e41b7806103520aa413a8d8d0b6e0ac40b584210a9a15442a9808102de0ccc0be8239048206ac14081a5045200a40c2822b162e02dc556422b817a02d455a4229881e0fdc5b241a580ae2dc20c2c0a10bee1ac42f88185162e2cac55a817f006a09b40424185955e35420bec03f007a18040be87f30ff60fd43f7416f969a2c547528b55017a015c7244081856210842a685510b6a16e41b782a9047206ac24f8e271c7a2c8c199808080c30aa40028a93152a018454740b1801600140c2800b000a05bc0b8800b048602c20c7c3bd08ed02c61548005154a02c4549418584862a620b7c243153905ae2158ea68017002c5804169808633aa005cb6f16e6002c24e83b082a714f4526409d8a562e8a04cc055045102265ab8b670b7216dc743406186660d6449a8061126502061ac893500c30fd4497402d807a00a605f809280172c0400582a104ca0074040800b04a600b424d8273165e00d459f805502e237dc5bd8b8100f23904150826503b62dfc1bd850300522bac06d81a70022174c35985f90cca02846d380b500c100b600582a104ca0074040802c80d301a4493853d12510206068841d015d00b600582a104ca0074018802c80d3244448f83f5120100b62bf857300520cc40b8857b0a2a00b45a18aef173e11e41fd402d80160a8413081710ae600a42bf833100d2020401640698ae615ec28a806916962d045a38b49093e13f448840698afa15cc23d849d1222241c3888e73172d00a600582a104ca0074014803181a200be20f80ae8053002c150802904c900b616681aa8053008400e857f0ae615f41948471026500366e28088801715ec2b9800d001639640d481a707fa2e0459f8b5116f62bac688852b0a2a2dfc0c2850302d2257a005c02d160606b4005802915b900b60d481a707fa2bac014cd11023900366c6802d02e23964017806916de15fc2b98331066600345a18aef062a23c2006c333075215fc2b98331001a00c40648029093a253c24c852b062a2d2a040c49f1cda0c545a3402986661b7c47488ed07ee127c24c852b07f2036c5a58ba31d16078425f845f1d2e048c307860d0d261a842ed86370c36004412b816b00520204133817b011e2b0a034cb6f0ae605c42bd8515005e39642bf802d06620ccc0348b4315de2e7c23c831511d501a601781711cb215fc2b9802d06620ccc03485730af6145459e831515da2bd424c8e8280d315cc2bd851511da23ac295816e806300145488a8b1d662a92017c1711cb215fc2b9802d066200340028a9316a22d5c59c8ae500aa036c18a802f075200c421484bf08be048c30786930c5a091459481dd044d00c67318912805f15ec2b98b550a2a105424e8910805b2d3c0b88e59006201a4064802f005a02646b88d00805b2d3c0b88e5900d200bc68883a90062032402d809d17022c6c7328b7b0a5602bc1f48db7005a210c0bf8ab8813b34441d48e59013a02c471b8d9e81630ccc728409d866634441d480c900b62c9473580af07d236dc01687f302fe2b0a017c03100b615fc2b9857d005e054c1948dfc8133032402d82c7015d00be2b9857b0a2a00c4064805b0b7202645c08b3f16fe2dec59885030a56257c057816710b218040178198813315cc2bd8515066602645a18b8f173e140c4b1409b859202ba04cc3330ae615ec28a80990a56257c3888b94813315cc2bd851516962e5c5d28501129a257c1fa894080d32d3c0b8841f083a01a45c083331d2501a60348b8517460ccc2958b9280d3127c6a380b1030900c6002857b0ae62a4454c8a9d154a0ccc295894f19ee344428a8e83153500be1618092805b03246db82c31b8d00360068297052a2cfa006c29b16a100266f6854a800b0024016800d055e0d441aa835706260c84002802f1ad60aec04c842504c500be002800d00d20022002c009013a366c0068009000a18c404e82af00ba05d41a885b50b720d541b981c5015e10b4190802d15ce06bc5b44005813a002400682af06aa0c84189835106ae0aa46b58263000a02642168b7a801b0024006802f1aaa05e40118407015a13fa017c031001b00bc00680090136001a090c6930c11001601680050c72372c2958dda813700246aa82b309fd02660bc80d302ea05ec6aa802d013238140d78b2281332b7c0d28af2805f0034016809901360024002805115f62bfc0178d5905560994133835106aa076c6b9402f800a00b404c809b00120ddc0178afc823b10b44a140699cea18c2016c5df005900c60068009000a2bec57f828f00d2001a016c009000a18e401882a9055e0d441aa835706260c8401685ff024205d40bc860302f6034c6b5817111c202c62958b7a805b002401882af06aa0c841a882a90b7216d401680b102ea04743188373038a027a08ec0b102f2034c0ba817b00120d54189835106ae35ac470829902e22dea058c00506ee2bf4146817115fd00b60048031055e0d4402e80510b7216d404e817502f23774069802d06e60714057840d023a028403d807d0161) (ReplayFast.packedGroup 6 0x133c27446658bca155a2f4c58f063216a42f486ae87df163c17582fd07de0c62331c58f05d60d2c32b4617867a185a330c39f0a01197e60e817f18ed07d62da81f383e607d42c3465d8e4e0d14048441381a2110214bc05503ba0a5a1d9c41306f6140c1d9465b99a618b232ac04100e9192e2938523138118fe28e85210a3226ea31ec4cf19c118ee66f85a68c63016c31844eb899e13aa31cc5590c6f17943554633889611da318c05f08e518be1be84568beb17d40424039807203e2155c2ab015d18b626e862b8b3e161a211c0e502650e1621183848c4f0bb41a1830a8c37166c2d7461989320dca306c1cd0c19185e16683728c2b083c1844613821a0c2a0bbc0df02ed183e2c084f0870b0e1413a460d89960dcc24c836c8c1716b42ba84f28c130ea417d4607843a0c3a301c5cb05b6159a300c44b08b517fe1cf845c8bfb0cec10b83108bf717242e045f9889611622fbc33b0b8117ce19d830a8be31684093832a8bdf07241b645eb8b42049c23a45e38b960b6c1b945e18d4a16a22eec11108b5176e26d84d9004d176632d835c838f071c05745d782260c3a2eac2170611174e173833880fb01f403d85308b9f0b341b54531899e14c22b8c07d08260f0a2b2c0c1015d158e0628b44893b033c24e41b1875e06c40284123819e00ba033c05308ce019c33481228aab03940bb4541814e02942a640e981d205da295c58703d2009c26c8222884f0df42368426871313842c3438787120e1c2c3451586860c221b3c36706ca1702280c44b08ad13f61768308896b016c05744b38aca158c2e044b1899a13aa257c02b00c512b6066843d087e158c67c449d898a075a24dc0c3008e09e40494499854a00c223dc0dd026505f6015817f02f90c76192831d0b0d11e61598cfe8893370c0dc44278852096a212c2e70669106e0c180f88833107412d44158566153213ec0a506a109ee13e827b0b81104601283a6881b03f4102802687ff048415a43fd86fa09d21fdc2d70c89020620e808085071334670427f850616fc13f43f98182024a1fbc2b3015d0fce2f6806287e30df41d3438187060e042c343ef8c9a19120b6c5c30b6502de05b803504de05b21e5c0cf08790cbe2d08328864f0c9c2bc832e82db01dc6ca405780ae3642033c4111b4d0146028806680c70144031406580a2019203cc07902d90ebe02b83ae810b01dc04243ad80ae0eb21d9c0570765048e0298122823f014c08f408780ee021a1e4c6a90c290a7e350829e878f1a8433c43c58d42181a1e1c6b11c9d0a5e35882968763197c32e43a98cbe192a1bbc65f0c750dd6340867086e31a6434543698d3219ba199c6990d0d0b5e35b82d68663195433042bb8d260aea14dc6b305350b5e34d8570857b19ec25642bb8cea1122008c5e100210ad62ed8010853f175c008429b8ba6004214bc5cf002105f605c805102f909de2cb85ac847b017411e427580be0f12098c05b026104ce02d813280eb016403a412f80b604ba096c05b025909ce02f83c684c7017c1e4425b80be0f0a004c3ef0011096602e8ccc800b00145504257800a2a7a121c005153908b60028a9a8457001454a4229800a2a3a113c005151506b60028a868357001454641a5800a2a620d1c005154506161598de282fb3854031414f80b6053c6b2417181ba04ae02d812a82cb01140484153867a0a0208ec0dd01ce1162050c5c5013b16642d64089807a02fc048408180be0f2a034c0cf087d00a61b885bd06d10026005857f0ae600246aa81648013002c152835500160a941a88009059a3562004c061001635ac2dc80290332002431c8a5312ca059c42f40298192357c6be800a8013002c2b9857f065a35ac2dc857b03320024688811d0a2a2dec72c852b16722c545598b5502fe140c42083f5104d002600481711cb1002600582a50ae60d442bd802905b600242868b7b02a62952014c49f02e201a2006c6b10c2d002e5b98b6f0112002c0ba818b1aea01f40b1857f0ae6355419586390b6a00a42dc836b013a06ac1fb83f501020aa413a8ae900a606b40508241155e2cb45688ab7006e02dc00640a180522d82044cb6f001600a4030807d02c615fc2b98d55065618e42da85b906d606ac1fb80810552090413a808904ea2d8458c81ad00a602f41ac8d871aa5022603e8d5515be2b9c05083590111020600581630afe15cc6aa832b0c7216d401485b906d602020b7c077016e09bc01a808482d7089c00885dd0c5d02866aa8adf15ce2b840d180bd06b2354c13382691be62b9204ec07d02ea062c0bd8d751aaa001454a8a8b1ba22a1c544829100a606b4019809d010a17cc35985f9014210446768aa0813b0014133826b1be62a4a044c2a900ae1bc4576816b093100a6002802904862a5a034c09d16b500a60058d550afe15cc1988b6f02f2008470381630c7235540148171011100a66aa8029058e0b6c0048ded16e601a45bd402980522ba2040c081035502c62be816908ad02265b981ab09320fd44828315167214ac5a5408187ea2ba44828029862a2cf2005cb0116de00a400582a90b7216dc040808900c209041408b7319da0ccc5b08b77093e21bc1348b2c8113352400540818016090c030c005152d00a65b785b50b7202c41b7800b055200140308a9d163e022401e82a90b7216dc01482410501))) (q (ReplayFast.packedGroup 6 0x2aae2e58aaa960b0e3422e4b03840a085401343b78b3e08e426e83b70a212c062d08d3293ef128c4fb45e18b1e178257fc5a519be199a2cac4a313a10f26172859507912bf62508a5486ef0ddc3444afb83fa1a0257cc381074d2bde23a8477085212f2571c58d15c5088606781d8821f043c110830e87f30fe40cdc04903350ae615c855895eb08cc288463583be0a7c31a8e0c95e7135c27a4aed8b3e2bb2578c53311e12bbe29984f895db0ef428843f9832e0fe40cd4aeb8086092a315c4d70c552ba610c84f895cf0b942c7831695cb053c6794ae389a614f42824ae187be1b02491c25b0a1d1bee2c7858b12451bde1ef86f7094e1bea56fc47f11512b7607f845a95b7129c4604ad982261172307c4570b76183a45ccad9117122b629488ac95b3129c25088b69353123423f84890eed1dee3bd8487091e26a23bdc77b09061e4a56bc197033603040ec4ad5894e128447d4ad3843213d23cec79d09461e121c5c38b080d2b460e2836e910b041c4424acd8b3e08e426b850c8adf11142b78acc8ccb1aac294866494b303bc52c4acf8a221434215825a959b349c22d4a99820e17fa486c90d094623f24dec5291379217e50384ab10bd28de54c830083633384352856d036118262b5860893d727ac25384a113bd27ae51b84a313d528ee083845c93df28ec25184a113dd28ee51d84a713c529762cf84df0b0d233652184a114b922e645c84a311992b2e4c284a11593129c4f249f185ca34ba4c2c9f1094628f24bbcac912ee128c4c24ac98942129c4ba4a3393ce128c5194ac799a6115a50dc48314351f663ec84ab11852b161c6863a9587337c2d24ac1809a0e9a55fc4db040e13ca55ec5330d152aee2ce858689d719b4275484f957620b4253884e957712ac25489ee9573212c25384a91049201e55c89770956201a55cc4a709522002425c9e70956212a55bcab313e22ad625588509567129c254882e9177297c3e8c4a713f11f363e688b909561f423e6c4a709521f323e9c8bb09561f4a558c04f155f012c22d438b8a660e2a31dc63b0d2922160e0819c8e9b0e2c20245e185ca1a742f0459390d6221408d874c8a0b0eac29084830b521aac1b8850487f7164c1fd4aad85ca164c16b4aab85b60daa336c66d06012aa62cf832c8ca3194466a409b85ba026a54ec58b15392a9e0e684ca954b0b9417d4aa3808e0242550c2b7050103160628090953f34ac2d24a9d8a32169a54dc59d0a15194617286508a27144c2d44a999a5616aa485c58d0b1e242a54bc5230a4e22ba54ac5230a4e207237ec3df0df92a4e2e285c0952311440134a8f9c2e16a2546c2d105112a2e11c850e9223134c2c5891087170e2c6a543fb85ca0fec43c4a898a521692289c5130d49015e02b815e85a70b4c1444a8787561412540c0a9004d29be1d482fc923f247c66a421f843e13da52cc1f90601293e2908a589387084c27c494d8d4a1692353c213051105660398158881b085420641af8a321a9a033c1af00cd106e06b841a80f7015403d43dd929a0f72325c5190c9519761528e988c270cec30944ff818a197200fc0a900b6007c055840700ba13fc0054503820a189a001c503000527062c18510937b156c31b85aa80af04c423d81608007000c02b49bb8b22163453f49b98a4a147c2948a6e932b271429e89c692cb167c26b850a92c7145c2928523138518fe4de863f137117d601585f492bf161c1c0844389be009a20cc37d083107b60f684428beb02cc2fa806281d703ac0bc4933868a152e2e4893283cb079411e45498a9202b42a546a78b16133435385a6922324442d346298c5202621f9c0ef08b90d7e15c835e87c702e41f1429b87e6188203dc07b03c20a6a20dc0330835253e2bb84588893160422d43e3827a1124031418d831a02421bac37507c523ae2c685a887b70f541ed8bf687bf017c475805f00b22fb45f883d517e90f761ee8cc107c2330a1eec3dd07be331a4a6c3d307b20f5c662494383fa0c0433684ec926b0a5452743cf97fe0f3c5fd49338a6a1702497c26d17bd249e0048242923f1a94323887892230b5c35148f189ae13ca1bac3750d59144e32383008a1f144c2ba850e91d723ac1f088ed87ae32b2475cca907b232e2474c13d1851238635385aa8363191c17d400f899a139a001c00f000606c23fdc53309e1190602d80590ff50afe32082be90df017c02d863290db2fc409f8bba8ff71fec4368bb100b6016409b8bba90db016c3fd805917951fee3fd813d0286309a3fdcc2f027230fa3b7c05f00b6016462a8bed027a31d2392c05d00b60bb4196471180be017432bc4d70a21015e02b80988353069c0d486568e1320cc23f884a807b00f405f80748de7006400f80250de3334c22d46ed9a0a09d236fc2af1d691ade05380a50aa11ad6070801705de045a359c63119b51ac61a286a99c160662353c6a50d0a139a350c44b0b42161a34dc5cd1a19020604083ec8d33117422683a68d2b133c27346938726149c273468b89ae13c2343c5a108e10e8e1788101061d0e6e1cd83a3004d1a0626784e90c131824344467f841e09fa33ec20f062119ee1cf83ec8cf301cc128417d833e05f233ac1cd06e519ce039815e8ce314cc2e0466f888a1742336c3330c9119ae17280f505f9063e2ce818e8cd31a943238dfa8ccf) (q (ReplayFast.packedGroup 6 0xa5403d41378b26020c48287910236276a06ac0d5026d04660128023023104de0d08137030e00cc29f81bc82330bdc1c040538fc6128c3ef402f80b206cc0b4802f0c1a0cfc2aa817702b500be2e681b302d204d41ab84c10232067c0de86230c86132c02985f902a200bc1f5841f00b20d5c21f855305b600a41558c4d18960a34160411982d2014c2fc8151026a00bc61e40538b9a06cc59b84ca805f06cc0d08357098206f4310861d1b1e17340b4811902b6041c265841f00b231040148177005e11e41458cf100a612fc22f811f01b631a42b88c6e9883107c1f58c3785b610fa618cc87062a32722cdc59b0b6118a6299860280ab014c02a831a80f701ec31445078a32141a0a9c53502a5182606e812e857f043418841b1836215a430441b18362169a05dc329065a093c1a682d90969014605d82bf00a130be0e0833f0bc530660278222982b03bc2fc4c118a8a14325fdc5990b612fe628783e9049d2fde10b84d7061216fc2794bcd89ba0efc2884ba58226189a1bac3750b492e8e19d84fc974308e4124483d85b6172c57885670842154415882489047208c251883c973f114c23b412382461074238446988d611a40f9402f8196016401743ad881e0dec1d6442787ca109a5c9cc89062a3282380c53b172506de38c84a70e0102e605c81b71b86019231bc6370b4d2e7617382d69737191c173856f05ad2e66175834b062d2e5e29a85cb05aa159a5cac09105111c962cf87249727017c02e850e889314dc22484f68d1714cc1cf868a972307cc1324b4386862d0a5c7c33b0bc5043e1a1810e96e314dc5b8465b804a196a0d4c19f035118362e6860c971b00fc03a4615868218525c5c4f1157e0e6a5c3c0cb00e610fa5c2c0cf1bc52b4e29984f28bb317642d3471181ea34ba2ebc2f505e6167c38884d7076e0e6c5698b5485a730dc5f8813918ad022e04582d2871714cc1c58343042e13cc2c185d687a30f745fc83d118052e06094847704ea11d25afc2dd04912d3e65b846719512a06092832c942f0904196438b8a662afc1c5834504260b4427c84f3051215ec26c8049011617ec5af801b16911bf626b86f78b3e08e456746b789b20e74278442584aa1092295c33f03921aa21c5c53307162af41ce8997157e1bf45a4438b932e0e2c2998abf0a5617242b384310d6e13c42c084d908b6154407f8a808d6f14ac1c585330b9210c42b38997157e0e742a880a9169114ae2998abf0a660e2c37b86b70b6a265c6698a1709f213c422d85830aea03fc2954a178dee2e144cbc5330ddb0e94574438b8a660e2c55e88f109ae0e741d28207047e1bb4567857708b203fc682856112451bb62b08b2c8717285c5c0838b09b6081c11882f303ed0e2e16e853305b60b245c089971b9a2e1c2e483a5073a2d3c07f84551a0a1bb41c58b8b0326132c013805b097e168423b4b8b8bf61aa45c4cd6b00152d3e29982db05922e0422c85770b021614279823f169d265e27c84f1047e265a5c3cb81142e0b7421e83a5073a02ac5aa8b8701560e741d28b48970f136c103823103ed2e0e2c0845697032e0410382190a661bf45c184f10b02136422d80ff004d2e161ce8b4897070e745c086fd040e08645a44b8185920b7429984f909e60e942c084db047a347c03a824c96ff0cb4195823506a12df619f81c903392dee2d0812708ed2dde2cf851096a30e945a84b7189b6082c27949978b0615d45a7492b9256265a514c265014a02b421e44038806002a4ddc9bb14510b161438289058a0992302c1070386065407584588a7f181407c422b8a7e08aa5b6c39d0de524f65b6894b094624f25b6c4a1094e24ea5b5cb6b191a30641368c7e96d72dac134826f18292dae608826b18f528b6115853f0015285e150826092472cb449146b796ae1adc2b3412b82be049c1aa40e581ca04aa4ecca1713b228b25b4c37f004d2d9620284d906fe13da474cb65186223a45da4b6785aa0a225b2cb65177a050c6204b65826e04e45e64b63880e002a5b0c12d06590e161c28d0308e125a6159855084eb10a413a492b92d20d2c4954b5f9a0a10f21e8c3d117f92d5e5ab856696bb167c5aa858693530df45ac477b93521dea5adc32d01ce161a07ec4f30b06136426d830f01fa009a5acc2ef05e2009a5a8c343073a2d425aac2f316a92cee02e80a916752d5e210843c96ab0bd40134b538b9217ec2b38d3700152d460898b4c969f0d441944b4d87460c3c17780269697168422982f50b0d2d26669802701fe11625a3c127064d17d65f885f518392d0e08283109683328464b835918ed1da61a58768967f03840718586967b0bd41944b3b80b60d441934a298b1628a259cca310906272a339c1270ce52cc6562845c965f161422b4b2d8b3a1432595c12b08ed2ca62678692964f282c592c4a314a92c8e2c68a309643163c4944b1f8a32148c46e4b1d91a2128c46048cf98f232641ac8ca2917f22fc25188ce9637234c25188c49633373c0ce4b178b8a186a528c7a509461e3a502ca5109462812471c8e30a4a22c258ac4cf0a5d2c4e1278655049129f628d8a7c93b30fd44ec4b118236315a543cb0306110dde29e8a8684e30ddc13845978b2e335a587c0a7097d182630484e8961b1604585c44d159d2c262ce8587088713742214af589be2bd2583c4870f59) (ReplayFast.packedGroup 6 0x1a3e153856105c1192e19d8d288c7f18fc32589631391190e1be86f28c6f116468f817685bb0b7406582508c4b215c311c4a514890ece29a82d10765187e48e89910696257230ec7610ed21dca2f6cc771796050461f45d9805631ca283c4cd0a0d174e2e9826d04d2302a2e9cc0704d631122e7c79f09461e1a090c1210c49164e0658b8c8ae323e425587e08aab2c0c186452f91ea12ac3ee44ff88962aea257c239049d125e66a8d1d199d125610b8af08927161422c446f871a1402212cdab084904e609c8c3488d314cc41e4419883211a45d38269175511a6135826d17a5111e2bc89c0837305fc0dc4427867a173a20dc2390a22160c194441997522f441378bde882308e4168824887eb083c5a143c9888e0fd41e4868f0a5d103e34a863b0d1215ac537440b8a4e16341f1cac30d290f1e1e3894b09521fca1e3c4a509421fd21e2c849095228f210fc537074a087a1e1c287018602421d9c341041e0a02079c2e901e60bf21bdc0c70ca9078e1dc847683bb07740f182fa86ef163c5ba8aa486c315b417d43398392132a19bc1cd0bc50c962c785d885ff12dc35942c9859208d412742c18a8e2e12156c5470acd0a6e173825506710a5e6458c5b062a328a129c34b199e0d6c1298aa084c7133c2d386a50d4618ec1c68b9a84bb07f40d841db802e10420dfc78509561cea0ddc53709e5068628f8376830f112c5bd4183894620820becb6306fe002a0b9c44b0bd505be2fc8143809a115a06ac42d082902660ca84ff032d02162ce8af5179a009a001c417000501de156826480cb107413140358726139a019c0cf099500c60c3818318cd00be31b855a800302d40178031000200ae4368149027a315a000c1b3016a00bc678806500ee28b40d980b5005e0624019803106ae13040df86210c3e362c678806501aa000401580990b9a132c20f861d0bda05dc01a80ef0bee1a6c042815f0e621cb439782e705fe19143a08dab04aa174c0be8be317c20f545f2408581321a6c2e685f7036602d40178033006201940158077009a057c01481170042097203bc5cd01a2132c031c41f186d00d601a80d1186d00d601a808504ce05bc03b814300c606ec5e28be917ce07b406d837b052e2f6a04cc065036602620a1cc5117720f5c62740998b9a132c2df841f0b6e14fc1b9402b836601fc04c4001800202d40c48357098206fc015829a800317340d980330996019420c845f19de0df420f8d0901aa0d5c2608189016a06fc30f8d8b0c420f1c6c7803108aa00bc03f8ddd010e050c24a800101a603ec07081730342047a0b9c2270b0e135c5df85270e7900060d9807f010e10641be841f1a12017c02680b5004e05cc0d0800082e70df402f804d004e33bc20f8d09044e257c0af86b48003117c08f800101b602140d5846903d22f0c1368bc082872ef45e481a10257036c08f40d5816a06240328031036600bc03f815f0e66026619f86a880cb33c41ab84c1031202d40df86210bda00c40d98033009a00bc03b83cd07320e7c1f2806502be13041ab81bf0c420f1c1e680d50866188c3218dd71b76187409581430da21b3c3d88b4919b6076c1458173092e146404c87b7058208dc1638bda82870cfc26083cd01aa06cc2e684350996050c36586c91692336c1458173092e14743d782c70466143c23c836e82e72ef45fe8c010342103c1e141438a46145c24b8bfd066e3002095c73d0e86148c67e874481ab2efc601849317fd02e659f811680c700d40314031836600cc0c480b5005e0d5c26080b9037e188430f8dbb0bda362c67885cd09960354014805b058e00c206ac5cd01aa132c06e842700b611540268143067e0cec19e8361022e0c94237812b069a0acc157847b0232117c01381e9095e06ec0b98bd6837700d40b7892f010905ce5e78bd907662f52095c5cd0996016c20f80af02562c3a0a1c5cd0c32132a06ac5b919e2002c36f892706e502e62e681b30996130409a80d50292018467880dd025a117c213841f009a02d403f81b306ae3554043811706762f1c5f68bef06e6067c05c81ba81ab06cc2e684cb01ba04d40968cf108be109c20f804d016a01fc1ab84c104ae35540438117067632a41b98cb1017231ac0cf81ba817318846dd853f079a0eb2043c33f033100ce05a802f036605840438033028a15c44744033816a00bc0c4807f16fa021c260835701aa00cc0d98161037e18841e2841b02e615c45db403389820d5c05a8087006606240a1829b037d021e0d980b5005e058403f8b7d0312021c1f1802b06ae102c2b88173185230940a4819f0171102e0d0813d01710f8e2fc8571176a164c5d6813f17660f94399408780fe2df40b985f9079a106405a802f03120d5c2608555033e06ec30f8d8b07c62ecc015808719e2102c61d43e3816a062401785f90366058403f8b7d07c615c42c943e3816a00bc2fc8555033e02d40c484c100560f5c01781b302c215c41f18c288b272ed45d6813f08ca1cda2b8c5f908b2113c0964555879a10645d78c2b07ae30b2237c1f304b90c96192846f00ad05ce0b98458835705d40d5453f8966034421f449388ca124a1d7c3e508310cde1bd840f075d0196015806481cf039c09942f785d60cda14ac8650c9e21c2146c6410d7106f60278027073a30620adc321005100be065802e80f7))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc17e8b330c8a191c3268dab0cb22b9c17b835d06b60a3c0d480db027e02f408f83350c2214746da47a5868a18aa108c211068a05da3a2c7a5094a1d12397c72f094a1d522c4c5890fb518ae4a984a50ff9084610885a1068a0d0419e8b3b02de17e4135811716aa03745bf4211868a0d0419e85b9024e16840b785f90a0221bc54a8b4b0d42045c1088b548c430cf41a285f58bea201425188008beb1294255897484230df40c34177922612943f6412b8406084401340e195a2203205ac0e1026a0d142de82670bf2258c2808177098a158c05a815118d631dc60e817f0be902d62fc817718d614042b18c1d0b7a258c26281350982117c62b812b1b1e188405a8c7681c30d141a080e102de17e4280811701ba037c31585630cbe303c0c48c648c570d141a080e10bf218ac0b7811701ba197e6768ae48c5714042b1865e8b13129446940e1868a0d043ed8345068216e42de87fd05ce112c0b785f901de045c17e80dd01c20ea435785890c6602744318cd50b5634bc3f6858b10ba0ef4315881f0a4e215a2c4c5890b3216a44314ae5889633cc22b4ac395860d144274a9786960bda471ca9711c52b461a587ec958716f404e4a958b062dfa49ac5790afe16145c84855952a215219ac2f7066a04ac6b189349577163450c43758a520dd20cfc0fb0216009a05ac19f016906160678184954f0cfc56845078b16141a550c1cd02c1022e19f808a953b173455343398b9a0ce2347c4c105f512d62ce84b485ab0344347415385aa054a541c59d179926ee2d189ba945314d4541416f889605ba288c5730af61524288842b1a321054005409f819e027a07ec34301f9079e0f38a2895230bd45ad42c58a6a0b12282c58d0a092a362dc86a895070cf45b34a5d85e629720dcc0c116890636060818c834f012c69240b5816a06e2095c1a7025529fe08880ff088529f61be8d7e94ef04342fc4a6f8a6a339a536c33f139b0b640e283728bc7178c5cb49c982160e8422d411d823a04b2073c0e708f6116230cc5cd067e18642f749c18732115a4dcc10702c118e631c85a69353121c588496382e623d62fc844b11ea115a4afc431097d252e019843e925f162c0d7838d153a1a945cd86a282cf295c0b388628bef29fc542853d150501de03b827e8bc7108419e8aab0bc6033c1fb45d38b9a17da03fc07f0ba6302247acae5099523a626b8aba91c303340ec487188ee0374595413d98e2311c09e8bdc83c30abc11e407b83c201ea2d7c3090af216ba0abc02d02ad13a6175869c86c307f4342864706c213a2436c6c90a1906560758194907b0b2c2e586b29047149429189cc8feb0b641b9442d885a25a23bcc77909461dd21cdc58305ea0bcc1cd87fa8fc709ac2708d1b002e045a137c05f135101fe03f85d3188609bc62447e1870e096a3eec34b12e11e160cc8045032d1da61188b0081c7038c54841cb839634d2036c1270b4208e42128cdd065a11dc2bf8583077e2bdc5ae81cd00da057a2aac10d08b21614226844f0aa91d062ed821d0de51c561a0821d1699031602280c4884b167411c8d33168e049c2c2857f0b0611d423b827d08520efc0578b5d054a01b421282468c7f18fc4dc87150a4e14845364715937229dc27189b914f909c613884e88d0314d41088a8c8cbb112c22686f68c0f2e2c55f85db07362ba22f8c341169917ae27a84f90b0616fc187455986762e8c0258d2882130bb4084830c88230d140cb42fb85f616342c5858f0b121c5451e8a191226293420887a7024e08e466e85eb08ee2c0419384b7077e2d54036842502be197412344118be2162c526858f1226163450c841108df0ef45454411882229142c68a190ad226cc293846f11c112d626e83bf0a151096025804102b910462c789130b162b34526432b85da2c0217dc58d0b16163c2b585890e2a28f450c8913149a12d4469855914a610445788abd03f2013c11c86b5040e2f34443802716aa04a417d832b0c8a0d2421289528823234c52284110a4e10cc4d944118b1629342c789130ad62bec443868103f210422f8c58b149a163c48982390b1a286438a8589091e26cc1de844b02de18cc09480848ab329542c58a4d0b1e244c11c858d143216242ac85110836160406a86868ab3162c526858f122608e42c4858d14322f342ac87150be216140b78b548be3163450c858b149a0ef44d9858f12262c043d3848f197115662c58a4d0b1a28642c485230a5229144d98509877a195a25ac58b149a163c48982ed0a1212d452a852317ee291225ac58b096a2932284c58b149a142452a84b58a8a151c2c789130b1a286438a858905da08e41968bcd025212d45818b5e8a830d0430345098aa6163c48982ed0b1629342c68a190e2a150428485591366163450c858b149a163c48987150b120ef411c83290a2211e42c084708ab31e9c247858b149a163c489853b0b561aac2f28559056e0f3411c8b128a130bb40938b010be2142423c84728e77112c238426b8046006408b426984d6306c6098269182d1cb62dd85bf06d50b4e252882282770b4c09d8c27028e2eea09dc14102762ec22f7c5cd067e17ba2f6c02b0bd91c4617287108de714dc27b46df873a115a367c5771a751b262c1857506511ad629b821311e11ace19f836e84d709ac647826d190109ae137826b18f9) (q (ReplayFast.packedGroup 6 0x1bc2147c003051d069e00181a6866b000c19a412b800604aa0cfc003033d10360018a7e830b000c0c243f7800618621f7c0030bc5026e001809a87db000c2aa43df80061c521cdc00307350c5600185f085ef000c3a040e38006038a165c00308850b060018b08857b000c21242ab800620f214bc00307ed0a360018b5c8507000c2ed41bd800606f2138c003158d02160018084838f000c16041238006048a0dbc0030c0d03f600180fc8367000c5b441a980062d220d0c00316b106260018b508303000c5a6415f80062d520a5c003160504f6001865a8277000c15540e980061832057c0030ac902ae00181c68153000c20640a3800611e2041c003093101e600182ca80bf000c674405d800602ba02dc00319b5009e001802680b3000c669403183f2199a006c2eb152e0d2c2f481a906ba036c0c08079001a0af2017c4ab094a266a00fc003150d00761f782f6803719945444003862a33f4001401389a60682001c00307da006a001c01b073e1be418a82cd00ba0164009801d036e1be418a82cd0026028c049800305b602ac0898b7d0825006e18a8003067e1be400f80ab0a7d000e0af84650006057c051805b00b218c42f684c503a5000e009801b02be000c08b813b005e057c00186f9062a0b3416d86d10d761af457086130d96148c12e402f8026006c0af8003022e028c37c8315059a023c36986db0db21b7407a80831809000e37c831505b6057c02f805d00b6000c32585fd0be6111c01786d30e521c34374871f0c82046c23183630f2e317a017c6f9062a0cec001831100ba017c2f9844701d207e42fe864b0ece11cc017836319461e5c37282830dcd00be37c8315059a057c15b8641051a1aec36586cd099a09c401881891865000e18a86f905b602ac054802f17461c942a7872b08e632fc017831500ba016c19386f917460d8c39284730026028c37c8315059a023c0af86d500b204f41ef876f183e000c5fa413d80ba016c02c813c80070a74001402f82be004c18a80a30df20b34047805b005e1b4c36d86d90e1a1ba408d8c0d0107020c37f402f82be0c5437c82db056e1d9c0a586c103661b4430986cb005e148c36687010c7106ce0af86c10df20c5416d805d00b6016424385ed0dc61c2c1b186130e0e148c14b414b8ece16a435685e70cc6057c009831501461be4166808f02961ae4362831500b6315c60e87ad06c6062463b414b81de1be402d80590bda0c5402e81b306c62e4c0a541b7844609320afc15f036d11ce10b831505b61c6c38784730e37146429187208e1f0c5416d82170e391be602e8059049d1bd655686ef81de111422c46c18d82123c24186c48d831b0424386f88dd7124c18546c38b9a0cfc59a430f8d860c3a36bc1130dad1afe08984930a2918e636986bf0c721b4220cc493061d057e18a805b00b207340af407f88322dac0a0807e8ce3172433846e1929e335a15cc53d05711b5e28a86c38b0a116a1f6c05f00b20fb233dc53b0571184e02f80590cf5127629b839f138511ce28e871a88c7148c28b8722805f14740174315862a118c36a44658d8612ac35c446388c6028c02d80590c26057c08381d688c7118c02c805b02be1c3c0e1805f00b61274239446380b2016c0af81c300be12742328463169d119602f805b18aa315c2308c5888c7017c2328463093a32aa331c6d709561b8218ac7a50e56016c02c85ed0152017402d86eb06260d4c18a8b9318ad0c5605486eb06260d4c02c81b30dea0174331814117d60c545ee46eb96761baa09dc05b00b204ea331c6630ddd1eb63d6805f00ba30c418a846519111eb602d87ad18a6119465047ad80be017402d8c3118b91e9668981b68c73163c31c47978692017402d82968aaf14f42ab477d899a145c273419b809a066a3b3c58d0b1e1b8a309c05900b60572211c10d0926184a0abc42302ad183e1cf860f0b591c6659f8455034d19f6011801b0c4e103427e466985520a0232cc4a71569191624784830f2d188649b848f0ecd04e609c8bea81670d0433e40038166000a070c0e10ff9169633485a48c23267c2558816890318fc65c43ef88be1dec4da84810ef90cd62c2844d089e2c0c28a42f78ef61e644d6848b143d0b4e2bc85830a1900d628d84cd00690846251884680ef16f42df82d100ee159a05ac4a511a101de1a285bf042601dc4e1406d80da02d4561406d816a0cf41a2806d100d02f622580bc823f2a7c32740bd88ae061c17b817280db084408f82e7182a0cd4254806d07de2cca036cc150422047c169833509520f7c133845f017a02d42908611091e245c3d6806d14c5184660a8211023e0cd42548d3107df129417d4335816a0d1442880b5068a12841e242d3868a2acc16940bd8c9e0ea435780bd19a90b4e16980b5068a0cd4252866110290cd616980b50cc226c2169c0b5068a212c108811f05ce305405a8345066a2ccc16982fa866b146419a835b909a129451a4335866a205425289b0866b112c2ce87190a0217e41cc83a1077a2bd423b80dd004d0bde1be8274851f112c2fc81870c5e067a108c0b5068a0d043e64167894e209a08fc345078e02d660a82110c421e941a582eb01420d141a080b50fb20bf43228dab02ce0bda05ac2110c421e9405a845f068a0d0413380bd0b1101de5b8856300ed02f62c7834b05d6) (ReplayFast.packedGroup 6 0x13c26b859f09f614cc18980790d6e2b3c11d8241081a009c25d8cf11c1205f412180d3000a096c190822d00ce089a03ccabd15e2013c26b859f0a6611bc35b844b051a05f403c82ad019608aa081c7d5095622f2028c6c100a210cc08145df85a214d41a285df16a5040e08187070c251c3e42984ab13e51c1e02886c10a4e1464081843313891bc62518a4c8dcf206425589a08dc72634290896e8dbb149c52746c18d8222ea368c4a7127d1b0628c81030d8227a42518a348d83040c28c86c08d93298c360c4a71401059e25481668d7b16fc301842102851ae600a80928d5b0b6c26e80290cba1084067843300ba0ac4589467d867e2212309c9bf0a4229c22f3c7850126021a26ec5cb0e5a159a21ec43d07961b72237c5450782142a156c5cb00f20ab402e4437894e235a206c059051904f600c813c87772ae4293821a864f116417cc1150dcd0b4e26f858109ba0a460cf8458828710e402e410982861162019c5c90065040e08181090de104760b4824a8217013c575410980a2040c11c846f064e151c028843700b901be11c8b01168e01bc08482d28207014408e81030776042c20d82390b3e0a42081c2f90776040c085842508b2115c1358ac082170eec11c859f0da2042a081c239084a116422b840d0205176e24789ae88f31ddc2938794877701441dbc43315950c9e2a283bb0a1d047611c859f05b60fbc5d084af00820edc037832706f62e3c111406f85b612bc5d080410472167c368811d00de0b2c1a68c1100b90ede02082390b3e0edc03986b9064e088a148c2ed0521106e459852711b50fa61f48a21091a1e6a1f4c47f160d0d76244852714350c9e01082f316c10a46194827d1c1e2c4a0a6c41d0fc1047611c859f0652106c169842b0a8e017404d806f095d04262a3835080a313f402885190a46168c50480a989462922028c05104722a0c36486e880a313f428c852300a2168c05486e310b502a602884fd01522e9458f40a989fa148c02885191646289c08487b7090e02a44b0410989fa148c02885190b4618fc38380730212216c2d184ab141104260e189b8815302a447540b5890e3364054c6a50d46191c23c40518212014405482390b3e13f429180b505da0474196410980a21c1c27e85a302121af41f688e2821308e42cf86d107d2238c176810906520b2c3604051815213f42918291015213f42918b2300a2121c07a85231a6212944a8405180a213f4291814d015101460288707015213f429185270d7a176a028c0a909fa148c0288291894a2852028c4fd0a461c1c054832700a2121c0a6405189fa148c38380a9064e0144252898880a302a427e85231646149c47586ad0d5e179c1d8814d01ea06d4028414d894a1e8a028c513151e0d740a681ff03fa0a4402843278472167c36883e90217109422c845702160b2c081c6f706fa2dda054c0a909fa148c383886109fa149c2d1867d0c2502a627e80a90a4628c2054c4fd0a46040c054832710a902a627e85230152239427e85230e1e121c3dd470f8b1a148c47586a50d46191c4b384799a621bbc387410382061c1c27e852307d22152081c707020611e2387cdfb09ca2e72386cd7b16c517761d085dc8e17160420684588e0f13f4291870195fa29a237fcadb11a91be625389d68de308e454186e982de0e9c28046cb8b461b2c51f46e78202009a372c4a514811b8e25589f48dbb0b6401446db907e128c41246bd8b3e08e436881cd076e1af403985810af609340d381608db3202425289868dab1cf4369c4a50f3d0fa61db82390b3e01cc36884af049a04ac1f4843505c10fa62cf86d2864f0c9c7078351095e0acc1f48a8a8da70a94153886c8da30bd454046cb894627d233ec33f039217341b6834d00b5189e24385039422128c4e944fd948a04b625189f88207070c11c859f076e01cc0b0810302be1b2c19440a98b3e140c1a182ed0c4e19f427e823901520cb4541812c8d9308e435d846f0d92108420a46bd80e612bc16382390d791b3625389f4864f08e4193859f167a106c1de812c8d9701cc70784ae8d8b128451f46b985da192c35c80dd06591af62cf850d0d7a2dda360cd7b16ee0e1c37b46bd8776153235dc23915d9042610a81088d73052c5d146b3839e1fd233ac9a30956206a16bc66f05ad19960fc85148cc70cec555465d839a00a232dc5c9099517be3618e1b0bdd19064d384a3136518e62e681c90d6518c62e686748c3300b40b043f783920fdc19c4613937e208c4e5460d8c1a23cc30687dd1259183649c834b11ed047e07a811e8bd312ac4cc402f805e17a2303c4cd125d17ce2ed881c815f02bc13f42c188960b022f8c05908b117a640984a3101d086e10d84ab0952267210dc815094e203a104c34108b60c3c227844d0436082401342cf85860b3c02e45e3814a0ac403a824a8bb712ac4d2456f8ffe12ac4b54565814e07420cdc45908ba113c2268179033515563938179010d153e4588751090e22a229fc38d0ade1782269c487133112661f9864e8887044c22c86bf08ba11342214479884a347a0cdc19b074d057656f88aa826704cc0ae447384662b3a231c24d08c60922232c24d0492010c231c0c900e9110e02783a6884b160432e433582260cd422c40998c0a347c08381c308ba012407580988007000c38c44138006))) (q (ReplayFast.packedGroup 6 0x14a400185270aaa014415681bd04762c842d486a50c8e24a414a80ef0bf2012c11288bf0bc62192112c5a90d461934172865103f22bcc232822506360c5c08d861c8477125468f86b7089e08ea028c4d7042e014447883a5073a16fc0c081a105f208cc0fb8ce30bd609820dec003037a001429385290006058c2aa84d716420fb41ad83a5073a11cc07785a90d4a17f4323829488e711642fc8472852b247c14a88bf0bc7229c27d88a088e715dc23980588097012c4a4888309f628aa2aaca73123622344ad84fb131d058e0b182ad000614a42f180990aaa19122f1c0030a52058c1ea83e1091e0ab400285e30c271e3425587428bc72a740e6841f087e032c0e5805708da2fb224ac1070c2611720dec529000a178a0b1c5290006149c53c849500060ab40de85270a5229e4002862302c515560e485f902de03fc2aa462391ca072419f891f0ca203bc0fc819d15e6030e6e680a5018615161aa863882c714a400182ad037a0cfc0e4800516422494434889711de34c42d480ef0d4a065c3298162837b151424a80030a5215141568005037a178e2fe85e310c2163c25587110f1917f648184ab0fd506f60028a9d083e025421f80a501a2032c1308aa101de03ec0de891f0bc7230425587d6837b21a45b5835b040e06f22a2c5290006149c53c41898312014224ac0510bfa34e423cc39d05de0be2156c0030a520ab4534446f894e240a0a1c33f1a42041c0e08053833a055c0cb40038006014c2e4853505a2159c2a285470285014e00186b500a50fbe65483d917e108fe01e825080a7149c029823f0912297a11fc0050bc5066e0cf85f882eb0a04154824880a70fbc001c19b15e22b2c00182170a661adc55e8005071617245788479047e15141a781748007066c55e83a50a661adc1c58005092a000c0298483091e2afc02c82910f0212ac39b405395e20e2c0fc80530ca22c6a029c00500a6001425584a511f5000e2998abd0d6e2bc426b859d0bf218a423780030a8e0d540be434989520d222ebc6510f9911e61a78abd09ae2bc429986b70b3a11bc5b180030bf106fe2478489037d0d2625588fc866f03ec12b419b866e0d2404c819b000a120c24784790b3a112c2fc841b8dd20efc438419b8336149c00283bb8bae0d7647f84a3121d0d2619b819b0692001429385e2866f149c36d85270c45066e0cd8423000a0b6c27a86628337066c19b83f706931224247852706ba34843d443378336123c24183490a4e00141dd84ab10660cdc39e43bb93a61e1c19bc59d0a021ba419b85b902310d2624485271095066e0cd841a805b0b6c2c785a90d46193431c834915ce089432889f103f203bc125802d16f9066e1dd868b0b1e0cfc4f880ef03351a9e36889548d17149c002891c8777149c34583bb0fa619440fc82db0d5a16fc353888e8d5b03a436d858f0e221b4a353c5cb0ace02546718b6a8d17149c002861f8fce12ac47f46138b7e070c58c45eb815a248a11fc567047e0ebc28745e3869e187c65045d7932229d4447895d09f7095424b44f586aa029411b8b1289b70e740d4404b92da14a44c14047808e012c0ce44bb89ae195c1be8ace881b057c350844b01a60a0a156c4a70942266c29489e081db0e74076416782ce14744564167915e148446e4051842e059a002c05106da0012116c9d5095620d2002c005055a14a428e8051045a0e7437e89c4845b0ab4294851d045a2712203c185089a095a200c4ab0f1108b62128456800b0ab4294851d000a014411686610a020e941ce89a102be10040d484db157e16dc3504401895620621efc9d70946285214dc9d7095620e20b1c16305350e6e25589fc855b0144156836d873e0d6e22b8185089a113c12b42ad800a0ab429089ca855b0ab400280a9815227f2156c00500a2135c11682ad084a1b7c37b42ad959a167c11c8657085610542eb832884871734672422d8b42135c11c8acd0d76195c541851107822d2c11682570486153212bc219040e009a121c2a715e6042c2f1423b91e22afc10c8026845b168411c865707822b3420a8b46844f016414841d780162e24115408386da020c2654185970613d20b3c4f50bd6136426d82f881db135c1d2840c80df10742108964800b001421980510a660014376806f071610e404882d100ee1a9a040c2f907bd01be0288005071610c429980ed02ce1adc0378997157e0164040818508b106de25284ab13b906162e484310802067c2c9817512d2159c1a3823f124e17ea0bacb630249059e299806f09e615ec092c3470bf5020626b870d051901be2e482db0c521ab415981850d7a0dca002c0510a66001455f81b7002a0e7c02c8add000a0144299839f19ea06dc00a8abf00b20204092806f08b502060028051073614cc0db80230d160e7c280853309e22bbc0408575142d00260048b7281db2afc176821709e60c3426c82f881a716845c0400580a20e2c10d800500a20e2c290816706b501be06e8117009601ba03ccaa3050901be27c84f3074a0a0a002c051071614cc2cf8abd15e2135c027800500de1dec35b8acf0476090412b840c80df013c26b859f0d6e2b3c0af823b004e01640cf817501d9019e05381d6800b01440028abd15e2013c26b859f0a6611bc03786b70896101c14685b502fa09f45ab80750472249a002cabd15e2) (q (ReplayFast.packedGroup 6 0x7e4077845d071a1a542e7853704a60c963b184a30ec904fe2c785a70d461934175834b063204fc192420b8802123c2c780030a32169c351864d0d4a191c281820b0c1a0c940a2813f10f20c64175889c84170e7c2ff845702221604138820b0de5140e20084870b1e000c2d386a50c8e1a1428185f90a0203bc1c688790d2a236a281c0030a06164645a84a3118d140e2c782e50a7e140a28cc7730802123c28c849d12e1158e219838a8a3314642c780030a7e264228cc2e50a3115562fc854581de2cca29fc5a70d4a133c31d866f0d3914ee56285008a53044407f82828a432b54486451d8a9232ea28cc2eb11351436280838d0d2a1892284c007001513e62e8869487a7164c151c3d317e908f6151823c89eb14cc67a44e5900612ac4b944dd89ba12ac252878289bb1ce4251873489a31f3c25288c68953125425584a5139d12560c188308747232c419866b0f290c3e37a8878824b14cc09240818426020217bc34107460bdc08a830e810314dc35b8b7109f20e940404123815a048a239c58f0e2103ae07586368817120c20540138b22004a237c38f09a2139a226c4a314a5106e25187a0882716ac35286470d0a133c29f86948803000c65c42a9871a0fe211fc0b3022a0b3420082a9047d0f2624783c8858708dc1618246857f0d0410782be850f0a2414382c304c9100630a820f048e00f403a867f014a24d21fcc9eb0d2a22ea150c2a110510f7e1618248847f083c11f867e82971614227844d02960c32087caab05b6043c27a43c989061db21d9c4830f350e6e2ce844b0bf203f420d435d85f2052c1884349867616142278317889a007a150c4a50956277a10bc3a107320be42f841f7859601c206fc0a506aa2a9a043c1c916fa037c04340718466092412681f7054201c417040b5820e1042001c39b000602d4002852306b9000e1cd80b50a46000c45d41138fee12a44aa4003800600140898401020e3484073c1c301cd056631385ce8227000c1cd80b50a46001408980fd02621ed44d48a2482270e6c05a851d0a46085c36540b5842e00140ac83b3022611bc1a48159016a085c00183f9020e348422e8d1f0e160e84222857700b21bfc119850d0a7611cc18b83df082611fc26789ed079228e2239c6510bc213943e88a5a87f3168c36683f888df000c05a8a990691056605a84011a42000c05a80050802070c08380e781ce0562209ca65094e280a1efc6f91439044e001811306910ece2378914816b0d2410b8003000a2c8419a839b07be1d7c1d988971236071448480b511dd0f7e00182170736168c00283df01fa2c944fa43df842e0f7c3c684a30f450f7e0028131042e26a41ef440180060db41a485230c490fe652d851914c10ece002891b0a3224821cdc36d00050d6e19e82cd0c610d2610b8050864f03bc48f431794b611fc51142098aee2bd402c414198a605045f5418184120e841cc820f03010ac615681a8855701641558117004e0e6420942ab85561162156c39904e10aae4e0819e8537163c2c58918852b0d14046868084c319a41254259802e080c5ca425581d60fe211dc7c7094a221a054c5d70151079616d8251049e079415882af09b9085e1db8002838b348407e411382260d0c56c830b03130e841cc81a082cf34840838d1f0267113c09940fd8b3a0ef422580fc821f0b6c55583550a8e08dc5fc4103814a029c0e28355055502a61a480a881fb21c42fc40a98fbe129c3f2402d8b3a1422001c00301fa00b42d1863f037a03f4054800301fa00b42d1863f042e062429480fd0a4208ea07ec02d01fa0e2c22140fd805a03f42998abf042e2b4c2c084d9064d03f607e80030dce146430840fd800600b40b3810304aa14cc10b80fd15a6160c0874255805a000c0b384430205059e00283b3041e0b4412c824882071484293802d0006001438785330d6e1bb414d81a11a72040c25587e910b21f1440584fb0ff1040e4fd8317120102a600182550be612ac28e89a0805b190400185270a4200b40b388d9132e14cc35b8abf03521484081402d8a4214a4001802d015108ee001839b10b500b6001800504c200b411d85ef0bbd08ee290852707160a52016c2610716098415680990a42149c001800512321ebc247823b0a42149c04c87af091e00140168918855b0984156831b8a661adc3768abf03510c5e43d897b09f62502156c5210a4e000c14ac6c50db901de29a82d100ee270c10985630511098600182610a660a5414dc6ed0d6e14842478abf00b20a44200873e852b000c13082950a42000c14d88270946210214dc5330dda2afc02c86b70522000c2c7871108010a5629080050fd212ac48042618006149c290870e80f301e414042559032147440e423b8a42149c001888b14d6256427d86e2818303041424225814a15120dec11316da1afc22c844f00bd000e0018640809717e413586e88007149c294800300961ad453c416388ca2bca028c0511056128c42240518956282a025c163055a000c2948527000a012c241848f00a206f411d86210c8a1dc43a487b90ebe09542ce844b0bf205bc280834b069e03fc1ce8c9116de07cc01341bd8006149c294804b0906123c028829b0c260d6c1ce83a509ae11cc07d819f04ae08cc0428b2d07821534153824880a3288c3d88d210dca2152025c00502c6) (ReplayFast.packedGroup 6 0x163c00185a70d4a191c2fc80ef10f22c6a006c011006e00e4006807b00a601f408685ff005e120c254407b80fa00440068039021a06f403d407d802200342c78039010201f2029c1c3020a0d0c029408180060434598808080fb163c001810d043a2cc415d40378072003401b810d036900de00683410b1e00e401b8003021a106404081f90c7900de006858f0072000c01b8ab90c760434582405580fa2c5429882990c690046006813f00720044001858f021a11741c6863b08b211146788081036a026402a858f0b4e1a9424b84e90a5a332202ac0550956129449d405581f20152040c625021a070c1a18443033a065c0c0815680ab1fbc27d87be8023003400881bd156d0046001813f001a00e4086801100aa0afc08984fb0d3e222202ac58f0b4e1a9426783e3071a116c1e3844509d10046001858f027e003400882a9006f00e41fa800c80230f8c02a8afe801b00dc00680110072036c040815d15321f32040c4890906232201bc003027e004400680370b1e169c352864710f203bc1bb81f905ca116407385ff088a2444028802f01ae120c040820a81af17fc01784830d6a08b203dc6590bfe01ec244848313a101ee4cc847f133900de09f80390132000c2c785a70d4a191c43c8377006e0b94351864d0ca6347c222893d12221a7454b8ccf1732135406b807a8103163c2d386ab0bca3342006c039001a020406dc0990b11020645c800d8022138c2c7813f0006169c35783b10d4a194c01c813501b6130404c808109561294006893a8103020441780f989461fca073c4590b022b4a06dcab7002204fc0018039026a138c0bd893d01030ddc2c785a70d4a191c43c803705ca1a8c326865309f60d2c54b84970632036c0ef8201024203e2008c0030072020412980e70c4a000c01c808104a6039c2c785a70d4a1a14351813500220ad4175833081cf163c08380e708ba19041c684830c762892129c003026a0b5c10ec58f0439020617b83bb05ee094c01c8625020e039c04042f78b1e000c2d386a50c8e133c17b8b1a84a7000c12988ba86631f24252889e85ef21e437785e085af0aec00887cc85771c2425589e708fe274a154c6a709f61f0a129c4131171087600185a70d4a1a141548a3a827f04fc2728039027e087412980030ade120c65c4253873e17fc22b80fb080d087610e813f0072043422e858f071a000c12941338266116210ec13f04390ad626782d709cd0876001858f043a03bc22e838d04a718ec36c421d8b1e169c352864710f21f2c25288a4836b087417b854116da0e940d0413f92ee036604c80388103070c1a2819d011a1a6468f405583f20e3436b40398072015420d878a80ab0154200848f0072271c280838d01fa198453d81af14e901562008487145e00e602a80390eb6128c3ae405580aa1004247803901b20204330852e81b30154200848f0072000c04088f70a020e3407e86fb0c76187a040c4870ae101562008039090e123c04080550cc223da040c401066a000c01c80810bf203bc280838d123a103c44c4081890e015647c84a3120d00e602a84dd0102015401c858f0802000c0de80d90b4e1a9435586470bca04fc0a285f901de0e2c43c875719a21d1a0a2c3b30ef104fe0de85ff01de21e42e840d9837a163c3a782e501b21dac2aa83c881b315142ff408180aa137402a8401066a000c2e780110ba101562c784010006123c02a8081027e169c352864701b217e433080ef10f200bc3308335113903662008039090e123c02a80810006163c2d386af07621a9432380d910ea05142f48810828b0cd4454838b10f226ac0a2835e81b3100401c848700aa0204001858f0b4e1abc1d886a50c8e17fc1cf80ef08ae21e42c087fb01b2082c24a81b509560d7c4eb420b910212943e040d9866a1642040c0550802123c2438003010219844b840818b1e25b42ff80ef12fe169c352864710f2228c19a84a5100501562c780030b4e1a943428503066a14342008503066a121c25440398072020402a80d909561e1c02a858f000614fc17584a50ec9036602a80d90b1e000c39e853f05d61cc202ac401091e00e4001820b027e094c02a893884a7163c00185a70d4a1a1412984ab056a14041c6869513f10ad6129820b0006100409f8487094a251a129c58f0006082c2d386a50d0a100409f848701b214343f8420b8802123c01c80d9041601542b7420b8006163c06c8401090e082c2d386a50d0a12ac1298501071a1a544bc42538802121c2c78003130214fc17589308417200c29d880880ab08741cf82f680730364200820b04a500462c785a70d4a191c43c8377006e1a8c32682e500aa1a34267807d0c7607ec01c869d01e612ac2528379056a004415d833109060e5a129c72f0b1e000c2d386a50d0a0b9459980ef0bf211741c686950daa17fc12984ab07471e04241877484a71cdc241873284171004247848701b2163c00185a30b4e1a94323820b04a619840174253893a153c33588108417163c00185a70d4a191c342820b0a0217e41c680ef0d2a21e43e9420b8b1e169c3528647074618ec1c6845d01de21e426840d9866a14641058252807300dc2d386a50d1a133c03e863b03f61a7406c837907fe00e2129c58f0006169c35783b10d4a194c323868504a617463aa84a30ea5094e1a28aa510f2)))) (q (q (ReplayFast.packedGroup 6 0x2882089c3a3091e134a03ecacb00fa14dc006869b0af606ea03ec07d001a0ce420f81890b6e07242e6833f030a04cc0898225087d06861668006833b1134503418580fa061419f800c832f1bcc294844883130724121857b16ca13dc0058a8d0d2e37320c2c5330bf615ec569417f81920a22074c2cd0d6a14dc34d8b650a92142203ec00d08d2000403e8133000603a42c481770102163c172855481d316240bb84ab0946163c172855501d102060408483005d03a64098483106101f655b8051001a00040c288f10b7e01f441784a501d205fa0c2c13300021bec03d85f902ee0c9c2c4407b805e0614150807b15c602020c2c4ab0946006c420853d108506060df821a82ff23ec45b84730f0505960598165014a09920b8c87f12fa280415c8a06829f0e040a5c1e9071105161c88054827332b41e98ca6822b090408a807482670e7c0c240c7818e12ac10840e3804e038c06e8474822b09f419440d99af6002a000c001174a0362080c02f091e051204bc45702120fc2048c2cf0495023e4fb8a4280e308cc125402588b217e42bb8b0c80030fb400081aa803f003449540018002007c1a18025033a01c42198180804b04e400f85bf00e2023c1838025009a024455f82dd00ea025a048c1db012d009600f830700e2023c08a81970866140432082dd00ea025c012827301cd0076280801c811f023c0388433034a007a047c001003e16f413b800d12560d3c047809102d217e42de8277000204c401f81a0811f000400f85bd04ee01c4006892b069e052c00085bd04ee13d43208501068200341a18307022a182416e846300ea023c0f6803f0e961ecc3c7839302e10246000801f0b7a09dc2dc8303060e01340808465046606cc160814e80e301c400081971a260242038c13302fe007c1a083990312085c26f820500020c3403882f882ff007c0bf819d8b7a16ca0bfc17f0296007c1a0813306060c1c0008115020207dc08a82708267065c689813302ff0004048c34f012104ce099801f060e06aa099c01f032e165c00081ad19e204cc0ce8139821a164a099c00d12560d3c0bf85f9061a04cc178812f027105fe0bf810d029d06b60cb80010b2e0034495834f07da06b42c9814b8296116a0d6c5010f7a04c401f41ab829611620d2c001001a0d0c2de8277109d065e00f85bd0b66065a0cec4930619065e000801f068606020bfc3030b7213fc08a8101059505c66498c8304da30820a0c0ad06a5007e19a801e827f0a9c17040e185aa093a059c3c30501025e128823d0499007e00f810d0dd500fe0a08ca0803f007c01f8205042a025c18582ad05f1025e2c2830508b100fe00f803f0611007e09f801e81231524006892b0bee329200fc00102fe025c30a820f016616142bf857905de045422b8171012203841618565037212b400f41718b8a16ba070c001012e02cc30a85850af2045422b826f10e204c42f681a0812f1bac0bf8001069e040408a819708ae06741d3837f012e002c070814f152605b429c414f801a0d3c3208a511256328424289d9193d03860a7865e812f05fc080819708ae04540ce800102e204c42f6809702da068204bc09701c2068429c8a9283430034528419d88f217520cbc585062d05c60bf8001014205c42f6800d0e8904e609c8a5082ff000421d816d030103861a781a5035608a40d6817f01c10606006884e827f032c09f40918122118a0a4c14918f1031e41684a513c50006000833b0dd50006063820500020cec1a4810113820d720bdc269047504f6243848d13a1031e68b8001007f0624597401f972209fa000c001003e00fc5d1864b04820cac2c9403f807e108c000824500820cec063813c82af1a5c014413d80521a5c03a403f80020cec1888d07007e092401482af06a900fe000833b062200fc064842300e900060008d23003d04e609c8c52824315240c08cbe8227132c06884b3021f107c21f40e787a20f741ed817a818f0dec0ce401f866a007a048c23d04a101ae678800b1ade1a5c551401f86760d2422c810100d60094177801e80d7108c19d8001027e0b64063802900d6029408983550676108c000813f05b2031c1b98349026a06d422b839d003a16d45c782ed027a120202fc1571971000619d81a10242000468b83110afe174c02f8479032e14e202fc0e70003108c000805f05b6093c33182050676043c0f0405f8002192c2ac82ed0202074c22a805f074e198c16d83830456161c191824e80030cec0e9804f036e068409081d3009e0cec10281350226024429c837f0ba606b4005800104560d8c114405f873a017a090c423087604845c741d38692115a090cd0b07950076090801c836f08341ce81128343108c11f41138342044a090c77b024106d619d85c706e506766838310832f0b6c1284183814a074a0c0c995139505ee1ee83ce82bb107c265415791da2fd209fc65500ea045418841358b9a1aca090c121091611f43cc41218f56121450f411385f20c2a082c0ad06a9033e067844081f317dc28e40e7965e345a06dc28302be1a8206cc07d01af2794252882e8103273c252882080fb128c255884880f706dc41340538b1a1a3c2528182807316342ca82fa802318b4165828c801b003401c8011013205da01bc1f903610046290800d801a217c06c89eb001b003401c8a77001a) (q (ReplayFast.packedGroup 6 0x65616d818995de05a4128417b8a661724218815a82e3000c31d4165873a095a091c1db0be1025e26484c50896048c238894b0ce2025a0b1c15f065d056e20185c082b3292c25189fe82a7107c02e414d879a019209fc13706ed04ee1098012826f07e4009413588c2119c631413388b2095422e4125824a115c08f83b70849049608f82390e162ddc092844b075d0496271811f0e1608e45bb810906fa0e9c14683e70345047e039800c823b2fcc24f8bc6821f0d3c005410383fa12c2080c3bd0b3a21c2075c4c30f25039e0a680e681830bd416f4079818201e2074c187076a067a06cc22700b21b7a06bc2ff00b9035626b8acd04722ddc21580d5058e153206ac23909ae167c566851115222ddc2158ba104ae0df427884150e59034e1118c19155d03262c282f305ea042422c82b1022d030e1358642816f042415840b585ea037405a40b383e602ca05ac239155102c61798768815f11440134095846a0f7a039c001000601ca03dc5cb14dd01ce03988c5120a25142c78263140d01ce2538073086e255c48b858f04c6299a039c073006e17340e4807b059a0d6c31c809509960354003842f00b60abc35884bf04f60474280409580f60b3403980370c7202260828355014a10fa03dc0370392173403984e30a7233942be845701862a32039c0370b9630bc0398a6f0162068a039c08900e6163c45c807b04ba098c439407380e62262044c037185e0b6c2e586390866022453782950d2e01d40d14089806e040c0da407d899a141203dc25d112501ce12e886a80c70b3433c40378002000c01b88c50956000c3ed8037806e012e02580130c4901560368346808b0114143404b81ae0004025405385d20152025c5890096001425384a30c56014c42f82fb0c75014e1c6865905ce1404029854508b9012e006804b156d014611c80730499012e028804b00c606b40e686730376056a031c0130c4a01442e6807b067a0b342138063026a0dcc1a6842f015d01ee0288005016e097411d40638b9a0cf41668427026a0944166808900ea09fc00b8da2809701445d18095009610cc54e808d12bd012e0288ba3012a0014009804b1376018c3e988570f6a056408f895c80c7004c0288ba30096025403d843313760014031807d1299025616d8ba0809710cc025407b85b6173429a8153067a109c09a82591b45014603d8013012a18942918050812b01ec0098095039a2a7420f8b871542015c0778501071a18941ad80b7128608ea04ac0b5002602dc1cd890b012902de0008588815f04ec05740b58002004c37d8589012b169c35286a30d0a18940bb885f05ca0ad203dc00305b601ec29a833d145210cc1ad803d04c101ee16d809500f635640bd40838d9e183a040cd191712002c21484bd0b6a16e4152808306a101f6342808106c201f2040c8c511be00d4459407d912221dc01a887e80f70b6c03d865d156d01ee55b807d19da01f404a85cb11ea04c40e782db08660d5c218805d0516018c6118c8500f6318a03ec4330002004c218807d009612fa03ec5cb099501ee64d8137016d0076159836e8027004c35a807d002600745788ba104722b3412680c9027d004e565813300fa004c03d8081003a000c06c8197071a02d44dd85a70d560da41b885e5164e018c06980e901d5034e51789c7199629ea05ac39d074a112c2d0838501a602d206cc07b003a000c06c89bb0b4e1aac2f28b27033a05c4074c5570de1036603e8013003a14042fc816f19e203fc05ac39d01b2036a040c1c3020e347c227845d074a06543938179016901ee2b18012808b01140b24013803a03a403e80010006043c4dd85a70d56179408080e900f6000403e810f000602044dd85a70d560dc409284ab167200bc41d801310b9049633a84ab090620da087c661011901ee00e80e9000616ac35585e500f604061cf84570b021bcc11d805119a217d2075c9db1402004c4d3407b800201f404689bb01d201ea03bc077068d03a603b8001003a2b4c55b857b0249023605e81a480c7018c24384830efd018e2ed879a803b04cc00e402d847200b200ec08d059a058c04680630b460e2c074807d03661dec00e85f9074a03fc07582830b6e13ca074c10f0671018e0b1806301d20602075c3a5073a036a074c16300c6023403e82db037206242258173030e1b7c13a4063811a058c03e800100c60b6c0dc81a5020102360b1807d03560cfc1c581b70a6e0a04144808d032e0e740d480eb01d21dec22585a10bf207d40c8837281d7041c0e080eb082106de19f816300fa168c0d986c30ef600742fc83a5073a03fc06d85b70b6a2d9451689cd00e906ce08381c10c3219f20d5c00102c606ac03e8101174206920d5c16300fa06cc0d58188830b061423f8489135d06160c289b6836718c40d985bf11e1056e2e681cd0996107c21f80cb0396056c12341639596058c1c581b701d20b640dac1b502f21ae429541b98b3e08e457981b9097506d60e4833f0bcd058e55b807d036a06dc578816303772a74087c0d1021d06e62cf8239159a0b1c32b83c10a99058e11c816280c72a740688062836f01f45d081b50d862b2a0dac1b500fa00040d289bb08d201ee03d8050836b01f455b81b3817a06b659b8a9c8357112c2d0812715ed06962fc816f089609ac06981168313196404041858906) (ReplayFast.packedGroup 6 0x1145fd8501073e2334280839f000e0a6c0018045071a02942d340458a020e7c312803d807617e428083990022016c07f82cd0256026c0b4822f049500ee036803b007a152c5fd80070a0213041e6845f001a03e42fb8549092219dc6b68cf1196a0eb41f28cae807b2fec4f7800700190046280803d0732112c4e48011021a0c52008cd21156e012401e8d210022012c2fc8d21007a112c4e48d1502a200ec036804503de16ec0ae809080233484024803d0076112c02581e308ee07bc008404b8096166406340498732066a01ec5f9073203ec095403b800e1404678800b069e00ec690806319e2002c70d806a8077001c2808cf100160d3c082844b08b204044b481a0800f112c00380090076140402784590002080c04d802080770024003809d013200f42d0844b0076020402e80790296053c1c3845b00f6012203cc5b50c2e0dec030405d800e02742258ab10b4200f4004805d03d200ec0a782708093012403c408180760004046405d822a018201dc09d089600f405680070012112c558803b00ba008c0308241010901762bd85a100ba2d8c73f863280bb029c32a80608077112c1df84570896001c558809d074d002604e8187001202f41df86e8801305cc0c384291a42049c003809d007a1684225818f076a052c0408b6308b203146b74007800e140400485f9016203a2004c007013a076c1474007807600242808399089617742fc80ff004e08c4003401187ce0242003c03b0012140422585dd0732001c0b1809506a100262fc844b08ae042404b40078bf2001c01d803d002202743508ba30fc6026c0f882cd0491001e0088ba30076168422585b708b2115c0848cf10042002c045834d00ba035c1dc8af708e20c842168009000d004601d80110af61aea008c03b0896063c094803d02120042052c6a50d0a0fe201dc5f9013a00f42d0844b007616dc35080a503de02bc27083810a01029605280af80760274225803d0b6e02b631686e8814b027401e803b0b6e1a8400087e30222118a01dc06d013a00f42d08501009a00ec0308af8812f00040104045812e011204ec49d02de00f4225809d11d21a8426c840c813b19842bd821f0896115c67886b5001602f40308d3f00e9026601e85a108960264093809d065a16d40f7828e8133168404c85b50b59026601e85a10a020e0435085f9089604240368001004203fc67e809d004e16ec0f581f303e2058c70782808043008408b4097802e02ca024c63f019900f6280816f05e60bd4024802707320df40c3803d0b42112c23b831f049e09e4232404982de012417a82ed012e17e4358811706b619cc15e808c812f05bc17982f5004e025c1cc843a812f0bcc03682c50a6a0bd409582d10732079c142404982de0bcc176857f0b4201b4024828f0192025a03cc63f0241012602482f3051e0882024c2cd0afe01b402485830b42112c1b5831d15ed012622580490a02131c343837d02bd01260af85bb05e615fc036828f00920d9c04c8183126a01e204cc44b08b216ec2bf804906ce1684036844b03220a145c880ad013212f439d4099889618ba024c2f3051e16ec03681d501320644024409985e60a3c0ea85bb00da2b5c0c6804983b223840528048807700f40bf80748043026409485a1173e02bc1f38015004200ec05a82f500b608d405d40b58252168404c8453002a008401d818f0b420db422980230e1a0302057c099025216845cf83e708a6063c057839f0b420bd4229802300c2052a057c04b0b36213a04cc099000202d40d240998042008c0cf4051992a32741ac8c74809324d4142403b87722e7c05784768073030c12d402f807200bc04c80490076128c0178051090e276a028c0030f161e042c685a70c761a941c6864708ba2b6407787590c9e0c92024c03b094600bc01c80490132044a024c03b094600bc0018049002606f454c85ff03f203bc028830107521abc2d3858d13b5014609e88b4809300ec2518039005e274c24380990f0d00ee01c802f00760fdc006403b826600e401780030d1e169c35286850d46012402882b502e2199c17186650b4e1a94342866700760e3435182b5099e1a340918487118e273c382825d020d048e342866700760e34267868d02b617443638783020f2e6c17484090289014650984870f41012627180030d1e169c352868514761814083838d0092048c0d7863b09da01445234133807200bc04c81331422121c3cf413d890e1742099c013040e086426d8270805f00bc00184a90b1a169c35286850266217a017c4a9090600bc1b6862480a307e40284039956e06140b280390f3a121c50784a3027900e654c8a3b13d600e41c681711465059625384a108fe273a0adc667000207f42e84139800a169a099c0550ccd040e3368102822b010408a40cd879a04e2051c1371bf5026e22580b680ef112c00985f908ae03ec0b2405583f2012a019c33f026500a601480330cb500a62198b370a66000401985c9096e0e2c03b85670872028c0ad802900a901de25b809a80671314299874d006614cc2e48cf902f6027c5c48566806700cc0e181cd000201da019c5330b9210cc2188033019a19540c483650ace06540e381e4832b0b242578550831303341098433071600041a340cd8a66172430580cd0026070c06340cd83120654066856303a1))) (q (q (ReplayFast.packedGroup 6 0xa62a9800d087600341cf88bb0a2e1b22006c00d08660e7c689805513e90036689804b001a00d40148036801b012c006800280c303b4098402182d201840108d1300a6018c5f8806b195210741be83af07fa34242fc816f089601b42f6846d01ba038c0d381ef08c9018e0b480610042344c029806300d22fb420e837d075e0ff468485f902de112c03685ed08da038c6788a5d00122fbc072811c80db112c0b785f9098a132447a8a5d01c50086689805302d22fd465c806d0292051c65684c5099230e41d788f5197a00040108cf1031632cc004849f18d901b61eb864080d70f64320406987aa1902031c3e10c81017e1d5864080bb11f4320405b8a4a1902022c933008d010602081fd0089000e001808e80a7000c528404b80060562024c003018d011e00189ee808b000c43e40418006230a01cc003112900de0018a848063000c506402d8006239a006c51b0c8100165028003801200b4001800d000a1a9432384a30062028c4a24003800600b600480370259000e3308003005900de02a8037023e00e429180050d4a1a14020858505c60bb402284f9117d011600286a50c8e37ba020ca07000a1a9434280390a46199c0fc8515118a00e429180050d4a1a1434a838d128a00143528647093100e64a28003006200dc50581250c0e2802018c001118900be01785b7067e0b340ba402f8b6a0cfc030824506d629b40d08421052d004e0fe8102801f01544b9400d8026012410380490026003c02080d90026003c122865506f6055c006400f8096011c00981f90002003c0c080a8801f000c0258047000200bc2808641001e107401c402f8026012c0018b79001a17340248219008e000432084ef005e17e447a80b908d60112017c013008e00040fc802f0061012e029804b0875014e00680490026014c1ce83371541014e320850108ae15dc2be858501cd011e024813b001a050c32080010006003402980470ba2123c2d586ab0bca156c15b86c31171011e0248003027e1904009800d000607e402d80ef008e148202dca37091e1d82023c33f0392011c2e68b7d0126126c06f405380960004009800303f22c7459085a70d4a191c6fd805311dd0156251800880a7012c0008b1d000604fc024401380260122025c00d009214cc301842105b6172c0148b570d2e10f2024c00d00e613f2022c05f07de0f541f08bec807b32b409a8cbc806b147c32040318b1219440bb401d884201a200dc2a7003900160188501071a17e40778007000a04e42b58569006a006c44784e70d120ea4000800705fa219a00dc005006a006c0008b1b04ba04b201ac661003600d425189a6806b00142d5848f094a128c4178d210f2100c6002802f0b5500b60178cb8804305bc010400f994e0a8c65640099596003c52b80091366020c522800111a6006c4898597149a335c370857701de115c43c838d0c920ccc3be843314a9006e035800f8092003c00d80371489006e00489b3073e0fcc09b800306ee244c00489b306020ea435785a70b162aec0168a4c801f000c00489b3001e291400d868f0b4e1a94323801314b217fa00dc00f148a00244d98a99002619841f481f915760152007c00f110e000c12e400f800600f400489b30362004455d85a70d4a1a3434286a303fe099c38989e514a600bc1f182b5072210241738052801300240078cb88013002452b816d14aa147c02540098006003c2d586a50d0a01740318a550036221c1688009149a08e435a8a53049200c4522401b80c6295400088d3079a0974522838b00520f12004c04500ba0c4c00088d3001e16ac35583710d4a191c00d8713006a212407980090276286452283ab00fa016c283829d072a0e3c0ee816a806b018c52a800f0b561a9434283cd0716291401a89e480c7003c2d586ab0bca294c03185571499018e02e800f0b561aac2f28063131601b452286b5159a19ec443406d801e16ac3528a530d0a2ca44f2405d8002234c2d1891300ba0ddc09b8a4480c7006c00780030002234c2d586a50c8e018c0fc8013148a07f4443835b1595018e000806d11a501562d28952807b04ec522401b80c60004469803d14ae1e9c007868f0036212407a80550a25006e01e8a570002003c34785a90d4a191c469801b148a004c0fc806d9bf6254a00dc0450002234c3d3806d01e203dc01e8a57001e1a3c2d486a50d0a1c4c29389e5036200d41c98b2908de07ec526829f024a1a4452a801b137a0dd414984170a8501b601e8a570002003c34785a90d4a1a1446985131a5e07e42b68013148a1a4c4f2403d80c601b42cb8b17143229341d587a7001e244c08d803c80db0284031cac91479003e031800f14ae2fec6898a1908fa28f2007c00f148a120c03b8a18801f003c031c7a7091e122c2428a57147a028450c400f80c60174031891319f605b45268a550a2e003a031c06300d7166c52b406389062864058828e801f0c4c02e800111a633ec52684cd00c6003c1c6845708ba111407783fa80c72934341868907520c3a02ec11f14ad016e489805b14ae149c12e8887000e28642058a5280b70f3430d8b170b8610ea025ccfb1499012600088d2808b1c0c2518716807b04c40a68c608077341c03a80bf03310046003801101fa00f40038bfb0076011403980c6807b2fec003803b008a01cc01e89ee808b) (ReplayFast.packedGroup 5 0x8400280030002004400a8001001e017c00e8001001e0044032800713090006010808900320084000843a803300440328009003201445a08069119d0066004802101a210ec21f801902b9002600e800900260074010802302ce007c0674023802e15dc0aa84588037006c2dd80170aea13c400e802100690016002843a801300241104005962e0012010c16d0009007e0048066803b344c002401b8b66001200cc5c50009003e004800e802f16c400240158012264a009c59b0009004667d8004801333f4002400780ba32a2002c0150011000e5fd804700032fec00085010092348401040018cc200145fd80110002000c025844b0a0211641c680ef005a004c01c4005889600142fc810101f6071453b816f077a167457a82aa800b166c003800502220122002c007000a0e9430040078896116400380ff0091001e0038005002e006400081170a020e7406d85b902f21c9c354803b080a075a00ccd210091005e33080058002166c2fc8501000e0e3400180ef000a01540204005800a13ac0164015894600c2005c00b19f60032005c00d002a002c00b80190742010c026816f075e007c14882d30aee058400e850a8017005400d839f001a135c1ce800b0b3e057c06a842500de1c342c3400b803600341cf839d001603440658023044e007a011c20700e1007e01080468017005400d839f0016003435a8dcf09ae0e74023843f083a10842878a9b0466009c113806102d200940118053003e00fa012c0471b9e0504011c0870091002e6788df50015006e0118003004a016c02483e50732011c21a83eb001a06a4119850f01c2072419f85cd0672006c0a9402380060094011805a804b005401b4023801a0f9410483eb009202dc1198203049900560248029001a008c00a8425047200940b783ae802b008c006816f075e00542878561021500560118043001a00bc0b783af009e005411b806d0aee1604285856104a100be14a81110065008e18d8029000200340318237047208cc02c802f0ae616740358023008a373c069825f00da0b6c617813100a605a403f803880db007c1a7806d1a3e014c0b4812f0bb101b60238431015500be006806304720c6c014800100da0e9c01784b480db00340318239005200041d7806b005e0e0c285402f884233c408c810f02fa027c0178dcf151901ae18d83a680c700a400680630aee16042258b0a80c70c6c53e80258052003428784210a8e157c2ae8de70b820034223870b004a347c5bb84ff01fe064c0298169025e17b2014c00d07d60e841f28049056208cc2878561049d0036014800d008d00a60b6800d00521c0201ac39f0875)) (q (ReplayFast.packedGroup 1 0x7400180090022001422c8457001a12e423d83eb18f232f4015805701d5001600b857700260074001801b08b2115c08484b914fa11ec005803c8003) (ReplayFast.packedGroup 0 0x5c2bb8011000232e400684568003000400b85770026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23960 : (runProg 6 (evenMask 217) (s23960,get4 s23960 0) p23960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h69 h79 h84 h92 h93 h102 h104 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s23960 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4980 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5746 u63 63) u102 102) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u109 109),(R Z6870 u108 108),(R (R (R Z1919 u69 69) u102 102) u109 109),(R (R (R Z1919 u69 69) u102 102) u109 109)⟩,Z3390⟩,⟨⟨Z259,(R Z5277 u109 109),Z259,Z259⟩,⟨Z1124,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1124,Z1124⟩,⟨Z2249,(R Z7520 u116 116),Z2249,Z2249⟩,Z3763⟩,⟨⟨(R u106 Z476 106),(R Z5459 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z6256 u28 28) u92 92),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2623,(R (R (R Z4550 u63 63) u102 102) u127 127)⟩,⟨⟨(R u46 Z656 46),Z5619,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1694 65),Z6580,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2961 121),(R Z4850 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5003 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,(R (R Z5801 u63 63) u127 127),Z910,Z910⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7001,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3471⟩,⟨⟨(R u7 Z317 7),(R Z5337 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6020,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3854⟩,⟨⟨Z517,Z5500,Z517,Z517⟩,⟨Z1384,(R Z6336 u108 108),Z1384,Z1384⟩,Z2674,Z4698⟩,⟨⟨(R u7 Z710 7),(R Z5658 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1753 106),(R Z6700 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u121 Z3060 121),(R (R Z4879 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5031 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R Z5825 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z7198 u108 108),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3547⟩,⟨⟨(R u71 Z362 71),(R Z5370 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R Z6096 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2454,(R Z7799 u108 108),Z2454,Z2454⟩,Z4002⟩,⟨⟨Z555,(R (R Z5537 u93 93) u102 102),Z555,Z555⟩,⟨(R u126 Z1544 126),Z6424,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2850 u63 63),(R Z4747 u117 117)⟩,⟨⟨Z796,Z5699,Z796,Z796⟩,⟨Z1808,Z6765,Z1808,Z1808⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),Z4928⟩⟩,⟨⟨⟨Z141,(R (R Z5055 u63 63) u127 127),Z141,Z141⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5844,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨Z2194,(R Z7274 u108 108),Z2194,Z2194⟩,Z3641⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,Z6180,Z1232,Z1232⟩,(R Z2556 u117 117),(R Z4326 u102 102)⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5578 u93 93),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1634,(R (R Z6496 u28 28) u92 92),Z1634,Z1634⟩,(R u104 Z2914 104),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R Z5729 u102 102) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6822,Z1838,Z1838⟩,Z3327,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4985,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,(R Z5750 u102 102),Z895,Z895⟩,⟨(R u46 Z1929 46),Z6905,(R u46 Z1929 46),(R u46 Z1929 46)⟩,Z3417⟩,⟨⟨Z270,Z5292,Z270,Z270⟩,⟨Z1128,Z5960,Z1128,Z1128⟩,⟨Z2259,(R (R (R Z7593 u28 28) u92 92) u108 108),Z2259,Z2259⟩,Z3783⟩,⟨⟨Z480,Z5478,Z480,Z480⟩,⟨(R (R Z1336 u92 92) u122 122),Z6272,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,Z2658,Z4603⟩,⟨⟨(R u46 Z667 46),(R Z5629 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1701 65),Z6600,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3018,(R Z4854 u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z5008 u102 102) u117 117),Z35,Z35⟩,⟨(R Z940 u20 20),(R (R Z5810 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2021 71),(R Z7049 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3500⟩,⟨⟨(R u71 Z328 71),Z5354,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z6036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R (R Z7750 u28 28) u92 92) u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3861⟩,⟨⟨Z535,(R (R Z5507 u63 63) u127 127),Z535,Z535⟩,⟨(R Z1389 u92 92),Z6356,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2683,Z4722⟩,⟨⟨(R u7 Z719 7),Z5673,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,Z6719,Z1765,Z1765⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5829 u109 109),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R Z2105 u42 42),Z7227,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3568⟩,⟨⟨(R u71 Z366 71),Z5383,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1215 84),Z6112,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2500 104),(R (R Z7838 u108 108) u116 116),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4025⟩,⟨⟨Z564,(R Z5556 u93 93),Z564,Z564⟩,⟨Z1553,(R Z6444 u116 116),Z1553,Z1553⟩,(R (R Z2872 u117 117) u127 127),Z4781⟩,⟨⟨Z800,Z5705,Z800,Z800⟩,⟨Z1816,(R Z6775 u108 108),Z1816,Z1816⟩,(R u126 Z3304 126),(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5219,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,(R (R Z5851 u63 63) u127 127),Z1077,Z1077⟩,⟨Z2226,(R (R Z7356 u28 28) u92 92),Z2226,Z2226⟩,Z3647⟩,⟨⟨(R u65 Z430 65),(R (R Z5423 u93 93) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R (R Z6196 u28 28) u92 92),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2582 u54 54) u58 58),Z4362⟩,⟨⟨Z615,(R (R (R Z5586 u63 63) u93 93) u127 127),Z615,Z615⟩,⟨(R Z1653 u92 92),Z6524,(R Z1653 u92 92),(R Z1653 u92 92)⟩,(R u57 Z2939 57),(R (R (R Z4825 u63 63) u93 93) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5733 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1851 104),Z6833,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3339,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4993,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R Z5790 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1992 7),(R Z6955 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3428⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5306 u63 63) u127 127),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u7 Z1137 7),Z5980,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2263 u42 42),(R (R Z7643 u28 28) u92 92),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3821⟩,⟨⟨(R u106 Z484 106),(R Z5483 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1340 u92 92) u122 122),Z6292,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R Z2663 u116 116),(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z689,(R (R Z5642 u63 63) u127 127),Z689,Z689⟩,⟨Z1718,(R Z6640 u108 108),Z1718,Z1718⟩,(R u57 Z3032 57),(R (R (R Z4858 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5021 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R (R Z5815 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z2064 104),(R Z7078 u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3517⟩,⟨⟨Z334,Z5361,Z334,Z334⟩,⟨(R u71 Z1174 71),Z6052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2425 u63 63),(R (R (R Z7755 u28 28) u92 92) u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3866⟩,⟨⟨(R Z544 u79 79),(R Z5512 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1393,Z6376,Z1393,Z1393⟩,(R (R Z2744 u54 54) u61 61),(R Z4737 u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5680 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,(R (R Z6738 u28 28) u92 92),Z1790,Z1790⟩,(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),Z4891⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5041 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5833 u109 109) u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R Z7244 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3589⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5394 u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1221 84),(R (R Z6132 u28 28) u92 92),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u57 Z2515 57),Z4038⟩,⟨⟨Z574,(R (R Z5563 u93 93) u109 109),Z574,Z574⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6460,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R (R Z2877 u117 117) u127 127),Z4787⟩,⟨⟨(R Z805 u79 79),(R Z5718 u102 102),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1821,Z6794,Z1821,Z1821⟩,Z3318,Z4945⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5232 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5856 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2236 u108 108),(R (R Z7413 u28 28) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3658⟩,⟨⟨Z443,(R (R (R Z5430 u63 63) u93 93) u127 127),Z443,Z443⟩,⟨(R u121 Z1271 121),(R Z6220 u108 108),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2607 u116 116) u122 122),(R Z4453 u117 117)⟩,⟨⟨Z625,(R (R Z5597 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1657 u92 92),(R (R Z6544 u28 28) u92 92),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4835⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5737 u63 63) u102 102) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,(R (R (R Z6844 u28 28) u92 92) u108 108),Z1873,Z1873⟩,Z3372,(R Z4970 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4997,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1997 7),(R Z6988 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3443⟩,⟨⟨(R u7 Z304 7),(R (R Z5326 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5996,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2297 46),(R (R (R Z7695 u28 28) u92 92) u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3830⟩,⟨⟨Z493,Z5494,Z493,Z493⟩,⟨(R Z1364 u28 28),(R (R Z6312 u28 28) u92 92),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2668,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R Z702 u110 110),(R Z5654 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1740 106),(R Z6660 u108 108),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u121 Z3047 121),Z4874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5026,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z5820 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2076 104),(R (R (R Z7135 u28 28) u92 92) u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3527⟩,⟨⟨(R u7 Z339 7),(R Z5366 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,Z6068,Z1197,Z1197⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3974⟩,⟨⟨Z548,(R (R (R Z5531 u63 63) u93 93) u127 127),Z548,Z548⟩,⟨(R (R Z1472 u30 30) u61 61),Z6404,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2821 u102 102) u117 117),(R Z4743 u109 109)⟩,⟨⟨Z780,Z5693,Z780,Z780⟩,⟨Z1796,Z6753,Z1796,Z1796⟩,(R u126 Z3199 126),(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5047 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5838,Z1046,Z1046⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z7254 u28 28) u92 92),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3615⟩,⟨⟨(R u1 Z396 1),Z5403,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1225 84),Z6160,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 Z2541 121),Z4114⟩,⟨⟨(R Z594 u108 108),(R Z5572 u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1614,(R Z6480 u108 108),Z1614,Z1614⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R Z809 u79 79),(R Z5723 u102 102),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1828,Z6805,Z1828,Z1828⟩,Z3322,Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5262 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R Z5861 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z2240 u108 108),(R (R (R Z7451 u28 28) u92 92) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3727⟩,⟨⟨(R Z462 u42 42),(R Z5455 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1288,Z6240,Z1288,Z1288⟩,(R (R Z2612 u116 116) u122 122),Z4478⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R Z5602 u102 102),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1668 1),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2957 121),(R Z4841 u109 109)⟩,⟨⟨Z864,(R (R (R Z5742 u63 63) u102 102) u127 127),Z864,Z864⟩,⟨Z1888,(R Z6859 u108 108),Z1888,Z1888⟩,Z3384,(R Z4974 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4982,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R (R Z5747 u102 102) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R Z6879 u108 108) u116 116),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117)⟩,Z3412⟩,⟨⟨Z267,Z5282,Z267,Z267⟩,⟨Z1125,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1125,Z1125⟩,⟨Z2250,Z7531,Z2250,Z2250⟩,Z3775⟩,⟨⟨Z477,(R Z5461 u102 102),Z477,Z477⟩,⟨Z1320,Z6260,Z1320,Z1320⟩,Z2632,(R (R (R Z4551 u63 63) u102 102) u127 127)⟩,⟨⟨Z657,Z5622,Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z6588 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2962 121),(R (R Z4851 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5005 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,Z5804,Z915,Z915⟩,⟨(R u71 Z2016 71),(R (R Z7032 u108 108) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3473⟩,⟨⟨(R u71 Z319 71),Z5343,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R Z6024 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z7739 u28 28) u92 92) u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3858⟩,⟨⟨Z519,(R (R Z5502 u63 63) u127 127),Z519,Z519⟩,⟨Z1385,Z6340,Z1385,Z1385⟩,Z2677,Z4702⟩,⟨⟨(R u7 Z713 7),(R (R Z5659 u102 102) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,Z6708,Z1754,Z1754⟩,Z3071,(R Z4880 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5032 u109 109) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R Z5826 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z7203,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,Z3550⟩,⟨⟨(R u71 Z363 71),(R Z5371 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z6100,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2461,(R Z7801 u116 116),Z2461,Z2461⟩,(R Z4006 u102 102)⟩,⟨⟨Z557,(R (R (R Z5538 u93 93) u102 102) u117 117),Z557,Z557⟩,⟨(R u126 Z1545 126),Z6428,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2851 u63 63),Z4748⟩,⟨⟨Z797,Z5700,Z797,Z797⟩,⟨Z1813,Z6767,Z1813,Z1813⟩,(R u126 Z3301 126),Z4931⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5056 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5846 u63 63) u127 127),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2196,(R (R Z7288 u108 108) u116 116),Z2196,Z2196⟩,Z3642⟩,⟨⟨(R u65 Z422 65),Z5415,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,Z6184,Z1235,Z1235⟩,Z2560,Z4334⟩,⟨⟨Z599,(R (R (R Z5580 u63 63) u93 93) u127 127),Z599,Z599⟩,⟨Z1640,Z6500,Z1640,Z1640⟩,(R u104 Z2920 104),(R (R Z4815 u93 93) u102 102)⟩,⟨⟨(R u1 Z825 1),(R (R Z5730 u102 102) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1839 u40 40),(R Z6825 u108 108),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z3328,(R Z4958 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4986,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z5751 u63 63) u102 102) u127 127),Z897,Z897⟩,⟨(R u46 Z1933 46),Z6906,(R u46 Z1933 46),(R u46 Z1933 46)⟩,Z3422⟩,⟨⟨Z287,Z5298,Z287,Z287⟩,⟨Z1129,Z5964,Z1129,Z1129⟩,⟨Z2260,(R (R (R Z7595 u28 28) u92 92) u116 116),Z2260,Z2260⟩,Z3789⟩,⟨⟨(R u106 Z481 106),(R (R Z5480 u63 63) u127 127),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z6280 u108 108),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,(R Z2660 u116 116),Z4610⟩,⟨⟨Z679,(R (R (R Z5631 u63 63) u109 109) u127 127),Z679,Z679⟩,⟨(R u65 Z1704 65),(R Z6616 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3020 57),(R (R Z4855 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5009 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z5811 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2022 71),Z7061,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3501⟩,⟨⟨(R u71 Z329 71),Z5356,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),Z6040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z7751 u28 28) u92 92),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3862⟩,⟨⟨(R Z540 u79 79),(R (R Z5508 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1390 u92 92),Z6360,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2735,(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),Z5677,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,Z6720,Z1773,Z1773⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4887⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5036,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5830 u109 109),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z7228 u28 28) u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3570⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5384,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1217,Z6120,Z1217,Z1217⟩,(R (R Z2503 u108 108) u110 110),Z4026⟩,⟨⟨(R Z569 u28 28),(R (R Z5559 u93 93) u109 109),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1554,Z6448,Z1554,Z1554⟩,(R (R Z2873 u117 117) u127 127),Z4782⟩,⟨⟨Z801,(R (R Z5706 u63 63) u127 127),Z801,Z801⟩,⟨Z1817,(R (R Z6783 u28 28) u92 92),Z1817,Z1817⟩,(R u126 Z3305 126),Z4939⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5221 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1079,(R Z5853 u117 117),Z1079,Z1079⟩,⟨Z2232,(R (R (R Z7358 u28 28) u92 92) u108 108),Z2232,Z2232⟩,Z3649⟩,⟨⟨(R u65 Z431 65),(R Z5426 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z6200,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z620,(R Z5587 u102 102),Z620,Z620⟩,⟨(R Z1654 u92 92),(R Z6528 u116 116),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u57 Z2941 57),Z4826⟩,⟨⟨(R u65 Z847 65),(R (R Z5734 u102 102) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1857 104),(R (R Z6839 u28 28) u92 92),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z3351,Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4994 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z903 84),(R (R Z5792 u109 109) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1993 7),(R Z6957 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3430⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u7 Z1139 7),Z5984,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2264 u42 42),Z7652,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3823⟩,⟨⟨(R u106 Z485 106),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1341,Z6300,Z1341,Z1341⟩,(R Z2664 u116 116),(R (R (R Z4645 u63 63) u109 109) u127 127)⟩,⟨⟨Z690,(R (R Z5646 u63 63) u127 127),Z690,Z690⟩,⟨Z1724,Z6644,Z1724,Z1724⟩,(R u57 Z3033 57),Z4869⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5023,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),(R Z5817 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z2073 104),(R Z7080 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3519⟩,⟨⟨(R u7 Z335 7),(R (R Z5362 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z6056,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2426 u63 63),(R (R (R Z7757 u28 28) u92 92) u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3868⟩,⟨⟨(R Z545 u79 79),(R (R Z5513 u93 93) u109 109),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1461,Z6380,Z1461,Z1461⟩,(R u126 Z2809 126),Z4739⟩,⟨⟨Z758,(R (R (R Z5686 u63 63) u109 109) u127 127),Z758,Z758⟩,⟨Z1791,Z6741,Z1791,Z1791⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),Z4892⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3591⟩,⟨⟨Z387,(R (R (R Z5396 u63 63) u109 109) u127 127),Z387,Z387⟩,⟨Z1222,Z6136,Z1222,Z1222⟩,(R u57 Z2518 57),Z4042⟩,⟨⟨Z577,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z577,Z577⟩,⟨(R (R Z1604 u79 79) u127 127),Z6464,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2878,(R Z4788 u102 102)⟩,⟨⟨(R Z806 u79 79),(R Z5719 u102 102),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,Z3319,Z4946⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1103,(R Z5857 u117 117),Z1103,Z1103⟩,⟨(R Z2237 u108 108),(R (R Z7444 u28 28) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3663⟩,⟨⟨Z446,Z5431,Z446,Z446⟩,⟨(R u121 Z1276 121),Z6224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2608 u116 116) u122 122),Z4457⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5599 u102 102),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1658 u92 92),(R (R Z6548 u28 28) u92 92),(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R u121 Z2954 121),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z5738 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1874,(R (R Z6845 u28 28) u92 92),Z1874,Z1874⟩,Z3373,(R (R Z4971 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4998 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z5796,Z907,Z907⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6990 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3445⟩,⟨⟨(R u7 Z314 7),(R Z5327 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z6004,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2299 46),(R (R Z7728 u108 108) u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3833⟩,⟨⟨Z503,Z5496,Z503,Z503⟩,⟨(R Z1365 u28 28),Z6316,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2669,Z4674⟩,⟨⟨(R Z703 u110 110),(R (R Z5655 u102 102) u109 109),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1741,Z6664,Z1741,Z1741⟩,(R u121 Z3048 121),(R (R Z4875 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5028 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R Z5821 u109 109),Z958,Z958⟩,⟨(R u104 (R Z2077 u102 102) 104),Z7152,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,Z3534⟩,⟨⟨(R u7 Z340 7),(R Z5367 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,Z6076,Z1198,Z1198⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z7765 u28 28) u92 92) u108 108),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3982⟩,⟨⟨Z550,(R (R (R Z5534 u93 93) u102 102) u109 109),Z550,Z550⟩,⟨(R u126 Z1539 126),Z6408,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2825,Z4744⟩,⟨⟨Z782,Z5695,Z782,Z782⟩,⟨Z1797,(R (R Z6754 u28 28) u92 92),Z1797,Z1797⟩,(R u126 Z3201 126),(R (R Z4902 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5048,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5840,Z1049,Z1049⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R Z7255 u28 28) u92 92) u116 116),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3616⟩,⟨⟨(R u1 Z398 1),(R (R Z5407 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),Z6168,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2542 121),Z4246⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5574 u93 93),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6484,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z4802 u102 102)⟩,⟨⟨Z811,(R (R (R Z5724 u63 63) u102 102) u127 127),Z811,Z811⟩,⟨Z1832,Z6807,Z1832,Z1832⟩,Z3323,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5263 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1119,Z1119⟩,⟨Z2241,(R Z7508 u108 108),Z2241,Z2241⟩,Z3742⟩,⟨⟨(R u106 Z470 106),(R (R Z5456 u102 102) u109 109),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6244,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2613,Z4486⟩,⟨⟨Z652,(R Z5603 u102 102),Z652,Z652⟩,⟨(R u1 Z1672 1),(R (R Z6568 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2958 121),Z4842⟩,⟨⟨Z873,(R (R Z5743 u102 102) u117 117),Z873,Z873⟩,⟨Z1893,(R Z6861 u116 116),Z1893,Z1893⟩,Z3385,(R (R Z4975 u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4983 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),(R (R Z5748 u102 102) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R Z6891 u28 28) u92 92),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117)⟩,Z3413⟩,⟨⟨Z268,(R (R Z5284 u63 63) u127 127),Z268,Z268⟩,⟨Z1126,(R (R Z5872 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2251,(R (R Z7562 u108 108) u116 116),Z2251,Z2251⟩,Z3776⟩,⟨⟨Z478,(R (R (R Z5463 u63 63) u102 102) u127 127),Z478,Z478⟩,⟨Z1322,Z6264,Z1322,Z1322⟩,Z2634,(R Z4589 u109 109)⟩,⟨⟨(R u46 Z661 46),(R Z5625 u109 109),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1698 65),Z6592,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2963 121),(R Z4852 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5006 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5806 u63 63) u127 127),Z917,Z917⟩,⟨(R u71 Z2018 71),Z7037,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3493⟩,⟨⟨(R u71 Z321 71),(R Z5344 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z6028,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z7740 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3859⟩,⟨⟨Z522,(R Z5503 u117 117),Z522,Z522⟩,⟨Z1386,Z6348,Z1386,Z1386⟩,Z2678,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),(R Z5660 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1758 106),(R Z6712 u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z3092 u58 58) u64 64),(R Z4881 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5033 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,Z7204,Z2083,Z2083⟩,Z3563⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5372 u63 63) u102 102) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1212,Z6104,Z1212,Z1212⟩,⟨(R u104 Z2489 104),(R (R Z7813 u108 108) u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4014⟩,⟨⟨Z559,(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),Z559,Z559⟩,⟨(R u126 Z1546 126),(R Z6436 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2857,Z4749⟩,⟨⟨Z798,(R (R Z5701 u63 63) u127 127),Z798,Z798⟩,⟨Z1814,Z6768,Z1814,Z1814⟩,(R u126 Z3302 126),Z4932⟩⟩,⟨⟨⟨Z163,Z5205,Z163,Z163⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5847 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2198,(R Z7303 u108 108),Z2198,Z2198⟩,Z3644⟩,⟨⟨(R u65 Z424 65),(R (R Z5416 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),Z6188,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2564,Z4346⟩,⟨⟨Z603,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z603,Z603⟩,⟨Z1646,Z6508,Z1646,Z1646⟩,(R u104 Z2924 104),(R (R Z4818 u93 93) u109 109)⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5731 u63 63) u102 102) u109 109) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1845 104),(R Z6827 u116 116),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z3335,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4990 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,(R (R (R Z5752 u63 63) u102 102) u127 127),Z899,Z899⟩,⟨Z1977,(R (R Z6907 u28 28) u92 92),Z1977,Z1977⟩,Z3425⟩,⟨⟨Z290,Z5300,Z290,Z290⟩,⟨(R u7 Z1132 7),Z5968,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2261,(R Z7639 u108 108),Z2261,Z2261⟩,Z3803⟩,⟨⟨(R u106 Z482 106),(R Z5481 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6284,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R Z2661 u116 116),Z4614⟩,⟨⟨Z680,Z5638,Z680,Z680⟩,⟨Z1712,Z6628,Z1712,Z1712⟩,(R u57 Z3021 57),(R Z4856 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5010 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R Z5812 u117 117),Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z7064 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3503⟩,⟨⟨(R u71 Z332 71),Z5358,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z6044,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R (R Z7752 u28 28) u92 92) u116 116),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3863⟩,⟨⟨(R Z541 u79 79),(R Z5509 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1391 u92 92),(R (R Z6364 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2738,Z4734⟩,⟨⟨(R u7 Z722 7),Z5678,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,Z6731,Z1787,Z1787⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z4888 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5037,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7238 u28 28) u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3572⟩,⟨⟨(R u71 Z368 71),(R Z5390 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1219 84),Z6124,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u57 Z2509 57),Z4030⟩,⟨⟨(R Z572 u28 28),(R (R Z5561 u93 93) u109 109),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1584,Z6452,Z1584,Z1584⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z803,(R (R Z5707 u63 63) u127 127),Z803,Z803⟩,⟨Z1818,(R Z6789 u108 108),Z1818,Z1818⟩,(R u126 Z3306 126),(R Z4941 u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5222 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1082,Z5854,Z1082,Z1082⟩,⟨Z2233,(R (R (R Z7360 u28 28) u92 92) u116 116),Z2233,Z2233⟩,Z3651⟩,⟨⟨Z436,(R (R Z5427 u93 93) u117 117),Z436,Z436⟩,⟨(R u121 Z1265 121),Z6208,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4390 u93 93) u109 109)⟩,⟨⟨Z621,Z5589,Z621,Z621⟩,⟨(R Z1655 u92 92),Z6532,(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u57 Z2946 57),Z4829⟩,⟨⟨(R u65 Z849 65),(R Z5735 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6841 u28 28) u92 92),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,Z3353,(R (R Z4965 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4995,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5793 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1995 7),(R Z6978 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3437⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5312 u63 63) u127 127),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u7 Z1141 7),Z5988,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2265 u42 42),(R (R Z7690 u28 28) u92 92),(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3824⟩,⟨⟨(R u106 Z486 106),Z5491,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1358,Z6304,Z1358,Z1358⟩,Z2665,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1728,(R Z6648 u116 116),Z1728,Z1728⟩,(R u57 Z3034 57),Z4870⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5024,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),(R Z5818 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2074 104),(R (R Z7128 u28 28) u92 92),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3521⟩,⟨⟨(R u7 Z336 7),(R Z5364 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,Z6060,Z1177,Z1177⟩,⟨(R Z2427 u63 63),(R (R Z7758 u28 28) u92 92),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3875⟩,⟨⟨Z546,(R (R Z5517 u93 93) u117 117),Z546,Z546⟩,⟨(R (R Z1469 u30 30) u61 61),Z6392,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2813 126),(R Z4740 u102 102)⟩,⟨⟨Z770,Z5691,Z770,Z770⟩,⟨Z1793,(R Z6744 u108 108),Z1793,Z1793⟩,(R u126 Z3195 126),(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1032,Z1032⟩,⟨(R u106 Z2171 106),(R (R Z7250 u28 28) u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3613⟩,⟨⟨(R u1 Z389 1),Z5400,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,Z6144,Z1223,Z1223⟩,(R u57 Z2524 57),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z583,(R Z5566 u93 93),Z583,Z583⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6468,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2885,(R Z4791 u109 109)⟩,⟨⟨(R Z807 u79 79),(R Z5720 u102 102),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1826,Z6799,Z1826,Z1826⟩,Z3320,Z4947⟩⟩,⟨⟨⟨Z189,Z5249,Z189,Z189⟩,⟨Z1105,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1105,Z1105⟩,⟨(R Z2238 u108 108),(R (R Z7446 u28 28) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3703⟩,⟨⟨Z452,(R Z5443 u102 102),Z452,Z452⟩,⟨(R u121 Z1277 121),Z6232,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R Z5600 u102 102) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1659,(R (R (R Z6556 u28 28) u92 92) u108 108),Z1659,Z1659⟩,(R u121 Z2955 121),(R Z4838 u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z5740 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R (R (R Z6846 u28 28) u92 92) u116 116),Z1879,Z1879⟩,Z3375,(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4999,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z5799,Z908,Z908⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3469⟩,⟨⟨(R u7 Z315 7),(R Z5328 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z6008,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2304 46),(R (R Z7734 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3835⟩,⟨⟨Z514,(R (R Z5498 u63 63) u127 127),Z514,Z514⟩,⟨Z1379,Z6324,Z1379,Z1379⟩,Z2671,Z4682⟩,⟨⟨(R Z704 u110 110),(R Z5656 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u106 Z1746 106),(R Z6668 u116 116),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u121 Z3058 121),(R Z4876 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5029 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R (R Z5822 u63 63) u109 109) u127 127),Z969,Z969⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z7178 u28 28) u92 92),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,Z3545⟩,⟨⟨(R u7 Z342 7),(R Z5368 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z6080,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z7766 u28 28) u92 92) u116 116),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3986⟩,⟨⟨Z551,(R (R Z5535 u93 93) u102 102),Z551,Z551⟩,⟨(R u126 Z1541 126),(R (R Z6412 u28 28) u92 92),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2826,Z4745⟩,⟨⟨Z783,Z5696,Z783,Z783⟩,⟨Z1799,(R Z6760 u108 108),Z1799,Z1799⟩,(R u126 Z3203 126),(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5050 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5841,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z7258,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3619⟩,⟨⟨(R u65 Z415 65),Z5409,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),Z6172,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 Z2547 121),Z4306⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R (R Z5576 u63 63) u93 93) u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6488 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u104 Z2907 104),(R Z4805 u109 109)⟩,⟨⟨(R u1 Z814 1),(R (R Z5727 u102 102) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1833,(R (R Z6808 u28 28) u92 92),Z1833,Z1833⟩,Z3325,Z4954⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5266 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,Z5866,Z1121,Z1121⟩,⟨Z2247,(R Z7510 u116 116),Z2247,Z2247⟩,Z3754⟩,⟨⟨Z472,(R Z5457 u102 102),Z472,Z472⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6248,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2619,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z653,(R (R (R Z5607 u63 63) u102 102) u127 127),Z653,Z653⟩,⟨(R u65 Z1689 65),Z6572,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2959 121),Z4847⟩,⟨⟨Z882,(R Z5744 u102 102),Z882,Z882⟩,⟨Z1895,(R Z6865 u108 108),Z1895,Z1895⟩,Z3386,(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4984,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z894 84),(R (R (R (R Z5749 u63 63) u102 102) u117 117) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6903,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,Z3415⟩,⟨⟨Z269,(R (R (R Z5291 u63 63) u109 109) u127 127),Z269,Z269⟩,⟨Z1127,Z5956,Z1127,Z1127⟩,⟨Z2252,(R (R Z7590 u28 28) u92 92),Z2252,Z2252⟩,Z3780⟩,⟨⟨(R u106 Z479 106),(R Z5473 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1331,Z6268,Z1331,Z1331⟩,Z2637,Z4598⟩,⟨⟨Z663,(R Z5626 u109 109),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z6596 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u121 Z2964 121) u122 122),(R Z4853 u102 102)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5007 u102 102),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z938 u20 20),Z5808,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z7043 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3498⟩,⟨⟨(R u71 Z322 71),Z5349,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z6032,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R (R Z7746 u28 28) u92 92) u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3860⟩,⟨⟨Z529,(R (R (R Z5505 u63 63) u117 117) u127 127),Z529,Z529⟩,⟨(R Z1388 u92 92),Z6352,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2680,(R Z4709 u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5662 u63 63) u102 102) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u102 102),Z6717,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z4882 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5034 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5828 u109 109) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u57 Z2095 57),(R (R Z7217 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3564⟩,⟨⟨(R u71 Z365 71),(R Z5382 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1213 84),Z6108,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2490,(R (R Z7828 u108 108) u116 116),Z2490,Z2490⟩,(R Z4017 u109 109)⟩,⟨⟨Z561,(R (R Z5551 u93 93) u109 109),Z561,Z561⟩,⟨(R Z1547 u93 93),Z6440,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2858,Z4768⟩,⟨⟨Z799,(R (R (R Z5704 u63 63) u117 117) u127 127),Z799,Z799⟩,⟨Z1815,(R (R Z6769 u28 28) u92 92),Z1815,Z1815⟩,(R u126 Z3303 126),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5207 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1076,Z1076⟩,⟨Z2207,(R Z7305 u116 116),Z2207,Z2207⟩,Z3645⟩,⟨⟨(R u65 Z428 65),(R (R Z5417 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z6192,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2581 u54 54) u58 58),Z4350⟩,⟨⟨Z609,(R (R (R Z5585 u63 63) u93 93) u127 127),Z609,Z609⟩,⟨Z1652,Z6512,Z1652,Z1652⟩,(R Z2926 u116 116),(R Z4823 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5732 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1848,Z6832,Z1848,Z1848⟩,Z3337,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4991 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z5789 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1990 7),(R Z6928 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3427⟩,⟨⟨(R Z294 u69 69),(R (R Z5302 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1135 7),Z5972,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2262,(R Z7641 u116 116),Z2262,Z2262⟩,Z3805⟩,⟨⟨Z483,(R Z5482 u109 109),Z483,Z483⟩,⟨(R Z1339 u122 122),(R Z6288 u116 116),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R Z2662 u116 116),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z683,Z5640,Z683,Z683⟩,⟨Z1715,Z6632,Z1715,Z1715⟩,(R u57 Z3022 57),(R Z4857 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5011 u63 63) u102 102) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z944 84),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u104 Z2061 104),(R (R Z7072 u28 28) u92 92),(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3505⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z5360,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u71 Z1172 71),Z6048,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R (R Z7753 u28 28) u92 92),Z2401,Z2401⟩,Z3864⟩,⟨⟨Z543,(R (R Z5510 u93 93) u102 102),Z543,Z543⟩,⟨(R Z1392 u92 92),Z6368,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2740 u54 54) u61 61),Z4735⟩,⟨⟨(R u7 Z723 7),(R (R Z5679 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,Z6732,Z1788,Z1788⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),Z4889⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5040,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5832 u109 109) u117 117),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7241,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3579⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5393 u109 109) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u84 Z1220 84),Z6128,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u57 Z2512 57),Z4037⟩,⟨⟨Z573,(R (R (R Z5562 u93 93) u109 109) u117 117),Z573,Z573⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z6456 u28 28) u92 92),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R Z2876 u127 127),Z4786⟩,⟨⟨Z804,(R (R Z5717 u102 102) u109 109),Z804,Z804⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,Z3317,Z4943⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5227 u93 93) u109 109),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1088,Z5855,Z1088,Z1088⟩,⟨Z2234,(R (R Z7361 u28 28) u92 92),Z2234,Z2234⟩,Z3656⟩,⟨⟨Z440,(R Z5428 u93 93),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6212,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2596,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨Z623,Z5592,Z623,Z623⟩,⟨Z1656,(R (R Z6536 u28 28) u92 92),Z1656,Z1656⟩,(R u57 Z2947 57),(R Z4830 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z5736 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R (R Z6842 u28 28) u92 92),Z1871,Z1871⟩,Z3357,(R (R Z4968 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4996,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z5794 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1996 7),(R Z6980 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3441⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5324,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u7 Z1143 7),(R (R Z5992 u28 28) u92 92),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2268 u42 42),(R (R (R Z7693 u28 28) u92 92) u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3829⟩,⟨⟨Z487,(R (R Z5493 u63 63) u127 127),Z487,Z487⟩,⟨(R Z1363 u28 28),Z6308,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2667,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R Z701 u110 110),(R (R Z5652 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1734 u42 42),Z6652,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u121 Z3046 121),Z4873⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5025 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z5819 u109 109) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2075 104),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3522⟩,⟨⟨(R u7 Z337 7),(R (R Z5365 u102 102) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R Z6064 u28 28) u92 92),Z1182,Z1182⟩,⟨Z2432,(R (R (R Z7763 u28 28) u92 92) u108 108),Z2432,Z2432⟩,Z3881⟩,⟨⟨Z547,(R Z5529 u93 93),Z547,Z547⟩,⟨(R (R Z1470 u30 30) u61 61),Z6400,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 Z2816 126),Z4742⟩,⟨⟨Z779,(R (R Z5692 u63 63) u127 127),Z779,Z779⟩,⟨Z1794,Z6748,Z1794,Z1794⟩,(R u126 Z3197 126),Z4895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5046 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1044,Z1044⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R Z7253 u28 28) u92 92) u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3614⟩,⟨⟨(R u1 Z392 1),(R (R Z5402 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z6148,Z1224,Z1224⟩,(R u121 Z2535 121),Z4062⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1606,Z6472,Z1606,Z1606⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4796⟩,⟨⟨(R Z808 u79 79),(R Z5722 u102 102),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1827,Z6800,Z1827,Z1827⟩,Z3321,Z4949⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5257 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5860,Z1108,Z1108⟩,⟨(R Z2239 u108 108),(R (R (R Z7449 u28 28) u92 92) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3725⟩,⟨⟨Z454,(R (R Z5453 u63 63) u127 127),Z454,Z454⟩,⟨(R Z1282 u93 93),Z6236,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R Z2611 u122 122),(R Z4470 u102 102)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5601 u102 102),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z6560 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2956 121),Z4840⟩,⟨⟨Z859,(R Z5741 u102 102),Z859,Z859⟩,⟨Z1885,Z6856,Z1885,Z1885⟩,Z3382,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5001 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,Z5800,Z909,Z909⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3470⟩,⟨⟨(R u7 Z316 7),(R (R Z5332 u93 93) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z6016 u108 108),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R (R Z7735 u28 28) u92 92),Z2310,Z2310⟩,Z3837⟩,⟨⟨Z515,(R Z5499 u117 117),Z515,Z515⟩,⟨Z1381,Z6328,Z1381,Z1381⟩,Z2672,Z4686⟩,⟨⟨(R u7 Z707 7),(R Z5657 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1752 106),Z6672,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u121 Z3059 121),(R Z4877 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5030 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z997 84),(R Z5823 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z7192 u28 28) u92 92),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,Z3546⟩,⟨⟨(R u71 Z361 71),(R (R Z5369 u102 102) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z6092,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z7768 u28 28) u92 92) u116 116),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3990⟩,⟨⟨Z553,(R (R Z5536 u93 93) u102 102),Z553,Z553⟩,⟨(R u126 Z1542 126),Z6416,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2848,Z4746⟩,⟨⟨Z784,(R (R Z5697 u63 63) u127 127),Z784,Z784⟩,⟨Z1805,(R Z6762 u116 116),Z1805,Z1805⟩,(R u126 Z3208 126),(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5842 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2189,(R Z7263 u116 116),Z2189,Z2189⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R (R Z5411 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,Z6176,Z1228,Z1228⟩,(R u121 Z2548 121),(R Z4313 u93 93)⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5577 u93 93) u117 117),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u104 Z2912 104),Z4810⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z6818,Z1834,Z1834⟩,Z3326,(R Z4955 u102 102)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5267 u63 63) u102 102) u127 127),Z247,Z247⟩,⟨Z1123,(R (R Z5868 u63 63) u127 127),Z1123,Z1123⟩,⟨Z2248,(R Z7518 u108 108),Z2248,Z2248⟩,Z3756⟩,⟨⟨(R u106 Z473 106),(R Z5458 u102 102),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6252,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2620,(R Z4546 u102 102)⟩,⟨⟨Z654,(R Z5617 u109 109),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6576,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2960 121),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z884,(R Z5745 u102 102),Z884,Z884⟩,⟨Z1897,(R Z6867 u116 116),Z1897,Z1897⟩,Z3388,Z4979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23960 ok23960)
