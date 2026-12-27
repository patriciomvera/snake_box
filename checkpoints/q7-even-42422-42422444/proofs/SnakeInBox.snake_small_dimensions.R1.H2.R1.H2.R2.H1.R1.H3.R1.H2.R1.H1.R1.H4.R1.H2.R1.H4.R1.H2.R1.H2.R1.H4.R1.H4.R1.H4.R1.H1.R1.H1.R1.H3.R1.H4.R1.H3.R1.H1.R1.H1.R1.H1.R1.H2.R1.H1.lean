import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116976279800709144) (lf 999910174259609674) (lf 57349)) (node (lf 12013854883) (lf 981870487788011548) (lf 12013854883) (lf 12013854883)) (node (lf 1613957) (lf 136352864600136) (lf 1613957) (lf 1613957)) (node (lf 1941733) (lf 7453160222693544607756) (lf 1941733) (lf 1941733))) (node (node (lf 13490069641) (lf 1008916274136809483) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 8486529189186280128556) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1130500272620437512) (lf 5436465227) (lf 5436465227)) (node (lf 1117028512710705334) (lf 127553415872534) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1466515) (lf 8264952076524132401176) (lf 1466515) (lf 1466515)) (node (lf 11879702701) (lf 1008906378532044854) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 137999715794980) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408153) (lf 792723700276658212) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 8043555121041219354652) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1008923970718318650) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 16845045840) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 111063425695806) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335429) (lf 819749693805658119) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 126454307012636) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 131955757547606) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436235982) (lf 7305703363693911605260) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 9887652997286160605194) (lf 119853881704455) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390292621) (lf 8855256909476329340980) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 16845471756) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105533) (lf 122056126218266) (lf 2105533) (lf 2105533))) (node (node (lf 1482909) (lf 1035911484024504344) (lf 1482909) (lf 1482909)) (node (lf 1466419) (lf 7896107283534492270646) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 16845717546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 104464745218086) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 8486313007608072929308) (lf 6375612447) (lf 6375612447)) (node (lf 12886466742) (lf 15435874362) (lf 12886466742) (lf 12886466742)) (node (lf 61029808136231) (lf 7453160220494521352200) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178845) (lf 130855172161606) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483134469) (lf 963870381587218443) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 8264961094718503436332) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 136354072559706) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153054011731837104) (lf 1044946173620207628) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187975) (lf 1138794) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 7896107282434980642868) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1130514567211335702) (lf 14430134467) (lf 14430134467)) (node (lf 3285391) (lf 104464342564896) (lf 3285391) (lf 3285391))) (node (node (lf 963870386017198214) (lf 8855337958876459368472) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 169328347856932) (lf 8486484158687564480566) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195735) (lf 1130525564072607792) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375413) (lf 7010555475006696325162) (lf 3375413) (lf 3375413))) (node (node (lf 35736342700049) (lf 900805692213379100) (lf 35736342700049) (lf 35736342700049)) (node (lf 1153027620231151776) (lf 8855419045659984740416) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 135805189808295) (lf 104462731952136) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457387) (lf 882809985938522174) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 131950724382778) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 8043681230626878980140) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 1080989262411546724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 104463671476246) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 9150287705672744402968) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 9150566944242804670516) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215052822) (lf 1130494776672829472) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195149) (lf 909815091565248544) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 9150593950447406153752) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 12214681654) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287299617) (lf 138004280098878) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 1071984266072408106) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454609) (lf 864776897476165660) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 8412679177889687191624) (lf 15235375299) (lf 15235375299)) (node (lf 16175145189) (lf 882780299661443080) (lf 16175145189) (lf 16175145189)) (node (lf 3473785) (lf 1071961172301512766) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548869) (lf 819740903416971292) (lf 127558247759952) (lf 548869)) (node (lf 8338730055520019054755) (lf 8412724189696705167388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 119861129461846) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929895) (lf 7305649320498383061004) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 1117002667811340360) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 126455380754476) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1130512367248523272) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 91269800181786) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 98966247473176) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 1080963973643714614) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287234073) (lf 1130500274633703462) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244315) (lf 111061680865316) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305635340) (lf 774704904928591900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 1008926169741606970) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 138003608223832) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342667) (lf 15570812990) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 94567328989228) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 136349911810076) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 1008926170412744794) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080995317645164718) (lf 108861046964236) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537246853) (lf 14630469639) (lf 10537246853) (lf 10537246853)) (node (lf 103915460010125) (lf 1026919677798334516) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716465226540187664) (lf 1130525561656688652) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018081) (lf 909811792493494298) (lf 17249018081) (lf 17249018081))) (node (node (lf 47830433718291) (lf 8265006119719660945432) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187603) (lf 900819988146356278) (lf 3557187603) (lf 3557187603)) (node (lf 1126020317460381850) (lf 1130514568553513002) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 11140726822) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 819740897981153308) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 16643981370) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 7010456377123196321800) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342687) (lf 130855440597066) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122437) (lf 100064887128118) (lf 1122437) (lf 1122437)) (node (lf 12282355879) (lf 8855256905078282829868) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 125359358771296) (lf 110514274869385) (lf 110514274869385)) (node (lf 974899) (lf 84672461881366) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 6346382606463792283672) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 8486403092794760036404) (lf 4228243495) (lf 4228243495)) (node (lf 1728709) (lf 1130534358420930582) (lf 1728709) (lf 1728709)) (node (lf 3350935) (lf 10738139168) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 8265105198911463276568) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685058227) (lf 8486511180285328752694) (lf 12685058227) (lf 12685058227)) (node (lf 1008928926708973774) (lf 16845946950) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3506485) (lf 1044931881982099498) (lf 3506485) (lf 3506485))) (node (node (lf 87046200935750735069642768) (lf 1026906483658801180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 1008911876761583680) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 9127460872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 891817185730150462) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 1138746) (lf 1630343) (lf 1630343)) (node (lf 96768164659336) (lf 8412679162496524402732) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698537163) (lf 1080990361923174502) (lf 14698537163) (lf 14698537163)) (node (lf 8121147495) (lf 10067050518) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 7084324427007554584600) (lf 9731940489) (lf 9731940489)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653068487) (lf 1130514567882424352) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326221) (lf 999887084515360800) (lf 3326221) (lf 3326221))) (node (node (lf 50031738740763) (lf 8855464059666025971736) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161190) (lf 963875879145439290) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140752589668512) (lf 1130534361507938372) (lf 140752589668512) (lf 140752589668512)) (node (lf 3547567) (lf 111062486171696) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 8265042150715703230492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1459205866317692932) (lf 8265123239698251857992) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 136905372803273) (lf 909801896888844296) (lf 136905372803273) (lf 136905372803273)) (node (lf 3219847) (lf 1071984267817238596) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 1026906483658555403) (lf 1071978764487606360) (lf 548875)) (node (lf 55528894341157) (lf 9150593952646429409308) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 123159664394326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856897071) (lf 91268860657676) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 13422362635) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 136350985551916) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1130525561388253192) (lf 7449731143) (lf 7449731143)) (node (lf 17181909238) (lf 7453250302382673575962) (lf 17181909238) (lf 17181909238))) (node (node (lf 12147990675) (lf 8412535036313332006936) (lf 12147990675) (lf 12147990675)) (node (lf 106114751766673) (lf 7896071254737473241142) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1130512369261789222) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 7453340379872779288612) (lf 3211553) (lf 3211553))) (node (node (lf 10805813389) (lf 6715425576528734748700) (lf 10805813389) (lf 10805813389)) (node (lf 35738356211743) (lf 14630469690) (lf 35738356211743) (lf 35738356211743)) (node (lf 125909316706469) (lf 1130534363252768862) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260753) (lf 13154058308) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 981883684142137396) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 7896017206044386557996) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 9150612001129799385178) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713616) (lf 122055186694156) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 139271) (lf 15033491552) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 7379562419573154644020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 1130493676490096662) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 127553684307994) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517438318590189256710) (lf 8855301930079440338968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840787) (lf 8265105215404137693238) (lf 3959840787) (lf 3959840787)) (node (lf 191321466421276) (lf 138004279935018) (lf 191321466421276) (lf 191321466421276)) (node (lf 3260715) (lf 130853024677926) (lf 3260715) (lf 3260715))) (node (node (lf 18144022470681) (lf 8264961085922410414108) (lf 18144022470681) (lf 18144022470681)) (node (lf 175926222913568) (lf 8043744292016778559552) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777063) (lf 7453205256490795139080) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457381) (lf 15972810832) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 105562444922938) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 1035922479140782124) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514207752328) (lf 1117015860944126048) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056439) (lf 6493992586751244533782) (lf 2056439) (lf 2056439))) (node (node (lf 927837190414745734) (lf 7084252369413516525592) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879702695) (lf 8043744285419708792884) (lf 11879702695) (lf 11879702695)) (node (lf 52232775721031) (lf 1130500273828397082) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 7453340377673756033056) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853262856) (lf 117657945423896) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 122610177982670) (lf 2056424) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359035) (lf 15570649130) (lf 3359035) (lf 3359035))) (node (node (lf 106113677893785) (lf 1116978477548388380) (lf 106113677893785) (lf 106113677893785)) (node (lf 13356277955) (lf 8855464081656258527296) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 7231979435594699227144) (lf 15638257893) (lf 15638257893)) (node (lf 3539313) (lf 909831583702794302) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740205138888510980100) (lf 1080969471201902599) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555161342088) (lf 981879283881033772) (lf 127555161342088) (lf 127555161342088)) (node (lf 13624713357) (lf 16643981418) (lf 13624713357) (lf 13624713357)) (node (lf 7986798647) (lf 7453340372176197894166) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 9150359763266782461976) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 126455917625396) (lf 62125695672337) (lf 62125695672337)) (node (lf 999917328870719638) (lf 1130534359092019232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260687) (lf 1044957170078826528) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 10201415704) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 1080969471201902650) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 1130525565549002822) (lf 6913040483) (lf 6913040483)) (node (lf 3162439) (lf 130853695766576) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 8265105201110486532124) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 9150593976835685220424) (lf 15369543875) (lf 15369543875)) (node (lf 9150666052579048063176) (lf 74772696924168) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 774702708119928856) (lf 999907975236354118) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235967004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 8855464061865049227292) (lf 11611185315) (lf 11611185315)) (node (lf 118210990497987) (lf 1035945569153761366) (lf 118210990497987) (lf 118210990497987)) (node (lf 13503521126143398363182) (lf 7453250294686092181516) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 24740152582149) (lf 14362402902) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055082509) (lf 8043600170231632674868) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1130491476795719692) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 104463939911706) (lf 2105595) (lf 2105595))) (node (node (lf 1253509) (lf 100065759117336) (lf 1253509) (lf 1253509)) (node (lf 16174817457) (lf 8486367065097252634678) (lf 16174817457) (lf 16174817457)) (node (lf 6107521051) (lf 1130525563401519142) (lf 6107521051) (lf 6107521051)) (node (lf 3178789) (lf 93469628776486) (lf 3178789) (lf 3178789))) (node (node (lf 846764701413228684) (lf 7896017197248293535772) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732417495893667069982) (lf 1080989262411497530) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1044961022799544484) (lf 6493884492663606050824) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178841) (lf 13288210502) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 12080021515) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 819749694074175532) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 126458467762266) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192074417) (lf 7453367388276404027404) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8412580087702768582708) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 16845553686) (lf 1794259) (lf 1794259)) (node (lf 3219847) (lf 7453232291282698944544) (lf 3219847) (lf 3219847))) (node (node (lf 118209782145171) (lf 8043681219631762702360) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 8855401025763917086774) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 1130512369932877872) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 127554489548838) (lf 3178801) (lf 3178801))) (node (node (lf 18143888220177) (lf 8855256896282189807644) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197744801) (lf 8855401031261475225664) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526567) (lf 7453232278088559411208) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 15571075166) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 123154631229498) (lf 13221798021) (lf 13221798021)) (node (lf 15637733541) (lf 7379562415175108132908) (lf 15637733541) (lf 15637733541)) (node (lf 127556839309448) (lf 136354475212896) (lf 127556839309448) (lf 127556839309448)) (node (lf 2056419) (lf 91269531746326) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 8412417942723020161048) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 8855401024664405458996) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1130514567479771162) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 1044939577892519968) (lf 3260681) (lf 3260681))) (node (node (lf 10268893321) (lf 8412724187497681911832) (lf 10268893321) (lf 10268893321)) (node (lf 11437512780695877238806) (lf 125356540198966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 1130514569895690302) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211583) (lf 909820589123387434) (lf 3211583) (lf 3211583))) (node (node (lf 123708011454621) (lf 8043645193033766928412) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 12885770304) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 855758701897170952) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375481) (lf 999903577189777470) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10268778629) (lf 963880280480464968) (lf 10268778629) (lf 10268778629)) (node (lf 58827831894059) (lf 1008900881645305900) (lf 58827831894059) (lf 58827831894059)) (node (lf 15839346828) (lf 1130488177992351752) (lf 15839346828) (lf 15839346828)) (node (lf 16712130743) (lf 891795195497594902) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 7084360455804573614104) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 136351522422836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798001593970114710) (lf 16845668388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227927) (lf 765702102512386084) (lf 3227927) (lf 3227927))) (node (node (lf 981870491076804746) (lf 6715389547731715719196) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414162721943142426) (lf 1008916274136809530) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459523) (lf 138002265997386) (lf 7181459523) (lf 7181459523)) (node (lf 3293511) (lf 127555160703024) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 9150548916650155622428) (lf 11476967587) (lf 11476967587)) (node (lf 13490495621) (lf 8855473093253559795784) (lf 13490495621) (lf 13490495621)) (node (lf 1630361895557480490) (lf 127552476348424) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 963853892469833752) (lf 111056580640842) (lf 963853892469833752) (lf 963853892469833752)))))) (node (node (node (node (node (lf 90117) (lf 10201653272) (lf 1071967769371279434) (lf 90117)) (node (lf 15235080355) (lf 8855419025868775440412) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 8265123247394833252438) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 7453178237092054122508) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490135177) (lf 1008916277022687304) (lf 13490135177) (lf 13490135177)) (node (lf 90068884532267569981440010) (lf 8855464070661142249516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 16845438984) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7453205266386399789082) (lf 2039929) (lf 2039929))) (node (node (lf 1728659) (lf 8412526029114077249560) (lf 1728659) (lf 1728659)) (node (lf 106114751783085) (lf 1026920777309962294) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106505241) (lf 1130525563267301412) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 1044931881579446308) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 8264916049926136627228) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 1026938369496236090) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 138003608223824) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 12751339582) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597573) (lf 819749699509993516) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 1080949679992946716) (lf 12148121765) (lf 12148121765)) (node (lf 127008023109831) (lf 136353804124246) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957436235950) (lf 792710506137124876) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293082253) (lf 119856096428122) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 100067638165556) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 1130507969470382092) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941693) (lf 15570518042) (lf 1941693) (lf 1941693))) (node (node (lf 1482885) (lf 83569997725720) (lf 1482885) (lf 1482885)) (node (lf 3691421747) (lf 8265042165009354391606) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331868874) (lf 1130507971483648042) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227943) (lf 107763280150566) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 8855247889082935050268) (lf 2080595991) (lf 2080595991)) (node (lf 12886466734) (lf 131948912394298) (lf 12886466734) (lf 12886466734)) (node (lf 13208400242012121219142) (lf 675614716802023432) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162463) (lf 13556645962) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630618117) (lf 981884783653765174) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8412535047308448284716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852041) (lf 8486529217773582450784) (lf 48933703852041) (lf 48933703852041)) (node (lf 1153054011731804336) (lf 8781559983183671934988) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1433745) (lf 1117024658312331376) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8043681235024925491252) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 137998776270870) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 108862389141536) (lf 3293443) (lf 3293443))) (node (node (lf 963870385950048390) (lf 9150485864056349065240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 20669964338) (lf 8855419040162426601526) (lf 20669964338) (lf 20669964338)) (node (lf 123710025195727) (lf 138004279984176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 7305703380186586021930) (lf 3391797) (lf 3391797))) (node (node (lf 53328528744465) (lf 963856087936090140) (lf 53328528744465) (lf 53328528744465)) (node (lf 9445602264933595480224) (lf 9150566950839874437184) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 107761266884616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244399) (lf 882809986475393086) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122439) (lf 136348770959418) (lf 1122439) (lf 1122439)) (node (lf 15637815461) (lf 109962706092076) (lf 15637815461) (lf 15637815461)) (node (lf 12175328513094792527882) (lf 15301689444) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1728691) (lf 108861718052886) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 85772107743256) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 1130496975696117792) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 8191264183819008819232) (lf 3244301) (lf 3244301))) (node (node (lf 32437673631771) (lf 123155503644696) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 131953610063926) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490593) (lf 1130534361105285182) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 104465416306736) (lf 3408193) (lf 3408193))) (node (node (lf 864779649611399312) (lf 8855301932278463594524) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1613893) (lf 963880278534307912) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 7453376393276635529224) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506553) (lf 1071984267414585406) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286727) (lf 85771235573788) (lf 1071978764487606352) (lf 286727)) (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8412724221582542372950) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929871) (lf 7453223273088327909388) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 1117002668079775816) (lf 352267) (lf 352267)) (node (lf 95669055742090) (lf 11543593004) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 1130514566271811592) (lf 6375989323) (lf 6375989323)) (node (lf 25233924184) (lf 7453232287984164061210) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013756563) (lf 819738698957897752) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 1116992771199549494) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769369) (lf 16845684774) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 11006509092) (lf 3277083) (lf 3277083))) (node (node (lf 10805813403) (lf 8855211860285916020764) (lf 10805813403) (lf 10805813403)) (node (lf 35738356244535) (lf 1035947767908483130) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 16846225496) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178833) (lf 130854635290686) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 11543863340) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 6715425585324827770924) (lf 15369412773) (lf 15369412773)) (node (lf 8486466157489772093574) (lf 8855446081551400173658) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407076245678) (lf 111060070252556) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11610988677) (lf 14630838362) (lf 11610988677) (lf 11610988677)) (node (lf 130303739076749) (lf 1035926877187293236) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771728) (lf 1130534357749841932) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17249018049) (lf 84668301574170) (lf 17249018049) (lf 17249018049))) (node (node (lf 47830836387863) (lf 8412580072309605793816) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959873587) (lf 8855337975369133785142) (lf 3959873587) (lf 3959873587)) (node (lf 794715) (lf 138000118448170) (lf 794715) (lf 794715)) (node (lf 3162411) (lf 11140792358) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 7084369465202851627036) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7896107289032050409536) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643271) (lf 7453178234893030866952) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375461) (lf 720976) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 1080963973643681803) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 100067101294636) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 1035951066711900256) (lf 128106595147913) (lf 128106595147913)) (node (lf 811059) (lf 87970996813846) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 6641530511643681980440) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8855337974269622157364) (lf 7449468967) (lf 7449468967)) (node (lf 1720516) (lf 1130491477735243802) (lf 1720516) (lf 1720516)) (node (lf 3449251) (lf 122056528871456) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 8412679151501408124952) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170917) (lf 1008906379203444790) (lf 12148170917) (lf 12148170917)) (node (lf 123160269373654) (lf 16845979722) (lf 123160269373654) (lf 123160269373654)) (node (lf 3522869) (lf 111062083518506) (lf 3522869) (lf 3522869))) (node (node (lf 87046201075363972919820304) (lf 1035913683047759900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 9150593972437638709312) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 9127526408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 8191246185913173721150) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122313) (lf 900825483422728199) (lf 1122313) (lf 1122313)) (node (lf 127555161342116) (lf 8486466138791496826924) (lf 127555161342116) (lf 127555161342116)) (node (lf 14698504387) (lf 15435907174) (lf 14698504387) (lf 14698504387)) (node (lf 8121147479) (lf 122055857782806) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 7379472332187444281368) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446959) (lf 8486529193584326639668) (lf 62126769446959) (lf 62126769446959)) (node (lf 122609976533143) (lf 137999447359520) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 127554086895648) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 125354526933016) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974220161174) (lf 981890277923356730) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140752589668512) (lf 1130514570432561222) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178821) (lf 11811815472) (lf 3178821) (lf 3178821))) (node (node (lf 1008911880453030032) (lf 9150485866255372320796) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495683) (lf 9150566955237920948296) (lf 13490495683) (lf 13490495683)) (node (lf 16712081641) (lf 909801897425715208) (lf 16712081641) (lf 16712081641)) (node (lf 3416479) (lf 1044946177512521798) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 1026906486276390940) (lf 130857453863000) (lf 286739)) (node (lf 55528357404677) (lf 123155772080156) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217785703672605851654) (lf 8486529212276024311894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833871) (lf 7453232280287582666764) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 13422911560) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 819754092120686644) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 138004279656456) (lf 7449862223) (lf 7449862223)) (node (lf 16712122600) (lf 765696604417376282) (lf 16712122600) (lf 16712122600))) (node (node (lf 1286291) (lf 8486322012608304431128) (lf 1286291) (lf 1286291)) (node (lf 132504104607917) (lf 8043645207327418089526) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087635) (lf 1130514568285077542) (lf 6376087635) (lf 6376087635)) (node (lf 3244321) (lf 7453367401470543560740) (lf 3244321) (lf 3244321))) (node (node (lf 12684894365) (lf 810733698726395932) (lf 12684894365) (lf 12684894365)) (node (lf 34638576148511) (lf 15033172026) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108474179749) (lf 138004683096174) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293521) (lf 122058944790596) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597587) (lf 1008905281906409524) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 8486313016404165951532) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 125358956118106) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 130851279847436) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 385041) (lf 15033524320) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 7896071253637961613364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151171) (lf 1130494776001740822) (lf 5839151171) (lf 5839151171)) (node (lf 1157561459784024256) (lf 1071984264998666266) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84023517546408279848181766) (lf 9150449835259330035736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 8412679167994082541622) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 1044939578295173158) (lf 3309867) (lf 3309867))) (node (node (lf 35736342749209) (lf 8412535038512355262492) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421857) (lf 8265105220901695832128) (lf 106115691421857) (lf 106115691421857)) (node (lf 135805324288199) (lf 6272631650169745866760) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539301) (lf 14898937944) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 117653516009479) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 94565114003500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 15033253984) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023651) (lf 90170020102166) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 7379400274593406222360) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8265105214304626065460) (lf 12819243183) (lf 12819243183)) (node (lf 52232775720983) (lf 16845586458) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 855771895499833376) (lf 3178761) (lf 3178761))) (node (node (lf 10330573015638421454856) (lf 8265123213309972791320) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638307581975) (lf 8486529194683838267446) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 16846274670) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 130853293113386) (lf 3391803) (lf 3391803))) (node (node (lf 123705863938201) (lf 10469457948) (lf 123705863938201) (lf 123705863938201)) (node (lf 13624713411) (lf 125357211287616) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803303) (lf 7305766411889671651336) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359091) (lf 909831584239665214) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205143286557491204) (lf 1080969473014235200) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 127555161325704) (lf 8855419034664868462636) (lf 127555161325704) (lf 127555161325704)) (node (lf 15906414733) (lf 136355548954736) (lf 15906414733) (lf 15906414733)) (node (lf 7986667575) (lf 855766398478565398) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 94568200896536) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 12080463924) (lf 62126769446929) (lf 62126769446929)) (node (lf 1108007568553951382) (lf 1130494776941264932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293455) (lf 91270471270436) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 131951596797976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 12885426234) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 138004280164422) (lf 7181475939) (lf 7181475939)) (node (lf 3211591) (lf 7453340386469849055280) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 8412679153700431380508) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 123158724870216) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 999873890375827464) (lf 61030076604459) (lf 61030076604459)) (node (lf 83572212318232) (lf 127556637098054) (lf 83572212318232) (lf 83572212318232))))) (node (node (node (node (lf 1106053) (lf 1080949681804935196) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 125354795368476) (lf 12148056227) (lf 12148056227)) (node (lf 127007083520195) (lf 8855473100950141190230) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503516619794991923246) (lf 765688908372852748) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 14362435670) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 8264961099116549947444) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 1130493675819008012) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 108861986488346) (lf 2056429) (lf 2056429))) (node (node (lf 1482905) (lf 963853888912834584) (lf 1482905) (lf 1482905)) (node (lf 16174686353) (lf 864791191127326774) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 138004279902246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 7453250308979743342630) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 8043591149838238384156) (lf 2214846491) (lf 2214846491)) (node (lf 11732412989545260630046) (lf 15301640250) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1062975421309026468) (lf 7010393326728413020168) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227993) (lf 13288276038) (lf 3227993) (lf 3227993)))) (node (node (node (lf 872488965) (lf 12080734260) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 7084369473998944649260) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1080983764853407834) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153054011731837160) (lf 7453376395475658784780) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 647215) (lf 15436177510) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8486367063997741006900) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 1130507970141470742) (lf 1728707) (lf 1728707)) (node (lf 3227907) (lf 747685504442744864) (lf 3227907) (lf 3227907))) (node (node (lf 819738705199775878) (lf 8265042148516679974936) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 12913153249393756454942) (lf 1130514568956166192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211569) (lf 999890383050309670) (lf 3211569) (lf 3211569))) (node (node (lf 35736342732825) (lf 9150404801462079504412) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557105825) (lf 117660629778496) (lf 106115557105825) (lf 106115557105825)) (node (lf 127008828350631) (lf 6494019600652427411464) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 130856782774366) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 126452897726522) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 8855301941074556616748) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1035953265735155812) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 6494019608349008805910) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 8486204919017992585240) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 117659824472116) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 137999044706330) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 7453376406470775062560) (lf 3293449) (lf 3293449))) (node (node (lf 88520954929289) (lf 8486511163792654336024) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 1035927976967716918) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288977) (lf 138001460625470) (lf 6510288977) (lf 6510288977)) (node (lf 3277119) (lf 999892582073499690) (lf 3277119) (lf 3277119))) (node (node (lf 106113677861009) (lf 8265006121918684200988) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161600707) (lf 136352327729216) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 1044939576281907208) (lf 16712016103) (lf 16712016103)) (node (lf 3408249) (lf 1071961172301447230) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490004101) (lf 963880280748900424) (lf 13490004101) (lf 13490004101)) (node (lf 58827831861283) (lf 8855446056262632734764) (lf 58827831861283) (lf 58827831861283)) (node (lf 129755929673868) (lf 1130493675550572552) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577781975) (lf 1044943975268007958) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570256915) (lf 7379508360984463310872) (lf 5570256915) (lf 5570256915)) (node (lf 91882494649641645491191824) (lf 864791188308705334) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348809) (lf 1130507971080994852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 1044928583044513828) (lf 3277079) (lf 3277079))) (node (node (lf 119857237680266) (lf 7084324429206577840156) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953559221) (lf 1035937872303685690) (lf 12953559221) (lf 12953559221)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 1071984266475061296) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 117658213859356) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 126457259802696) (lf 15369576645) (lf 15369576645)) (node (lf 16175177957) (lf 6051207673089068548108) (lf 16175177957) (lf 16175177957)) (node (lf 981868290979348504) (lf 999910174259544138) (lf 981868290979348504) (lf 981868290979348504)))))) (node (node (node (node (node (lf 155653) (lf 10201686040) (lf 122052099637328) (lf 155653)) (node (lf 12013887651) (lf 9150566931048665137180) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 981902373625217110) (lf 15369543813) (lf 15369543813)) (node (lf 1941677) (lf 7453205258689818394636) (lf 1941677) (lf 1941677))) (node (node (lf 7379382255801213173892) (lf 1026930675263766600) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218878664867) (lf 125355869110316) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 1130507969201946632) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 720660608143589402) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 8486313005409049673752) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 1035927976698921014) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 1130534359360454692) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162395) (lf 104464611000356) (lf 3162395) (lf 3162395))) (node (node (lf 2214830107) (lf 8412490002516081475612) (lf 2214830107) (lf 2214830107)) (node (lf 12684992669) (lf 117654858416186) (lf 12684992669) (lf 12684992669)) (node (lf 1035953273856082082) (lf 16846225488) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260747) (lf 12751405118) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204359) (lf 981879286095626284) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 10469851164) (lf 11611185285) (lf 11611185285)) (node (lf 7896134315035445444742) (lf 8412724223781565628506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080995317645164718) (lf 1044931879968833548) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537279629) (lf 1080983766665396314) (lf 10537279629) (lf 10537279629)) (node (lf 103915728511141) (lf 963869282075623476) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192777) (lf 1130512367516958732) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754267504828) (lf 855768597501820954) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 810733705035399300) (lf 10201022488) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3959857203) (lf 8412616117599299239990) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868826) (lf 1130511270018580522) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260711) (lf 108862791794726) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 9150395794262824747036) (lf 4228112411) (lf 4228112411)) (node (lf 105565935550638) (lf 868410) (lf 105565935550638) (lf 105565935550638)) (node (lf 13208400242012121219110) (lf 5903651732698609958920) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277151) (lf 13556711498) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 1008906381418037302) (lf 4630814725) (lf 4630814725)) (node (lf 12282290339) (lf 8486322023603420708908) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039095364) (lf 8855464099248444571744) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1153054011597586608) (lf 999876089399148556) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8265042163909842763828) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 137998776336406) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 111061412429856) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 109961363914776) (lf 1253401) (lf 1253401)) (node (lf 169328347856932) (lf 119858981978166) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025162959) (lf 1130534360165761072) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424565) (lf 7453277332776530870314) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 981870486714007580) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231053472) (lf 119859653066816) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8781695141208057757862) (lf 108860778528776) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3285391) (lf 1044942878440718398) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 1105978) (lf 1237127) (lf 1237127)) (node (lf 15637717129) (lf 8043744281021662281772) (lf 15637717129) (lf 15637717129)) (node (lf 12175328519692063694858) (lf 131956697071716) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1126035161941164210) (lf 111060741341206) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5436088337) (lf 6641602569237720039448) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 8412724202890844700724) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 16845635616) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 1044946174962384928) (lf 3260685) (lf 3260685))) (node (node (lf 50029725442067) (lf 8486529178191163850776) (lf 50029725442067) (lf 50029725442067)) (node (lf 135801968320663) (lf 136351656640566) (lf 135801968320663) (lf 135801968320663)) (node (lf 17181712606) (lf 1130512371275055172) (lf 17181712606) (lf 17181712606)) (node (lf 3440961) (lf 107763951239216) (lf 3440961) (lf 3440961))) (node (node (lf 1008894837687255184) (lf 9150449837458353291292) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55530236715075) (lf 9150548940839411433544) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712016101) (lf 8191246156226359771144) (lf 16712016101) (lf 16712016101)) (node (lf 3539321) (lf 1044946177378304068) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548871) (lf 963856091493089308) (lf 130857453862992) (lf 548871)) (node (lf 55528357404707) (lf 1008892085552283676) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687883331) (lf 1008923971389489238) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929839) (lf 738667310608580620) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 13422362631) (lf 614411) (lf 614411)) (node (lf 94569476931722) (lf 9150666019036560490540) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 137997836746760) (lf 7449731147) (lf 7449731147)) (node (lf 140754200477928) (lf 747682205907861530) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161240211) (lf 7896026202248525037592) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 12214288438) (lf 11879686289) (lf 11879686289)) (node (lf 66526426767385) (lf 1130507971215212582) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440925) (lf 11006574628) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244527) (lf 119853881704506) (lf 35738356244527) (lf 35738356244527)) (node (lf 1603336999258325028) (lf 138004682096728) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211601) (lf 108864805060676) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 819754091852234759) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 810742494819418156) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489704943750) (lf 9150593986731289870426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 9395896332) (lf 1974385) (lf 1974385))) (node (node (lf 11611119757) (lf 14630871130) (lf 11611119757) (lf 11611119757)) (node (lf 6936768500368374268044) (lf 1080962874132086836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298454544) (lf 1130488178931875862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952545) (lf 1071941381092147226) (lf 17248952545) (lf 17248952545))) (node (node (lf 47832447000599) (lf 8486367048604578218008) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 109963377180726) (lf 3691405347) (lf 3691405347)) (node (lf 745501) (lf 138000118513706) (lf 745501) (lf 745501)) (node (lf 3195179) (lf 122056931524646) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 7379517370382741323804) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 900825485704495168) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726957799) (lf 693629114774667272) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391845) (lf 14898937936) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 1080963975456096310) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 963864884029112364) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 126458870415456) (lf 128106595131529) (lf 128106595131529)) (node (lf 679987) (lf 7453205264187376533526) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 6715317487938654404632) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 9150485879449511854132) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 1130494776270176282) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 15570567200) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233353) (lf 8855401009271242670104) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685058213) (lf 8855446061760190873654) (lf 12685058213) (lf 12685058213)) (node (lf 123160269373646) (lf 2056272) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359031) (lf 11409162282) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919787536) (lf 85769020981276) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 123158187999296) (lf 5033730115) (lf 5033730115)) (node (lf 132506789404901) (lf 122054918258696) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457393) (lf 1044943977952362558) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9739988966106397196292) (lf 1008911876090232839) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044931881714614408) (lf 117659287601196) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 981897982089117834) (lf 136354877866086) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 15570485270) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 8412490000317058220056) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 125356405981236) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804653068439) (lf 1130525562998865952) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211535) (lf 999887084515426336) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 1035911484293300248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986125593821334) (lf 1026926274868150330) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17181712544) (lf 138001997496390) (lf 17181712544) (lf 17181712544)) (node (lf 3195205) (lf 11811881008) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 109961632350236) (lf 1335331) (lf 1335331)) (node (lf 13490495683) (lf 119860189937736) (lf 13490495683) (lf 13490495683)) (node (lf 16175145161) (lf 8191264170624869285896) (lf 16175145161) (lf 16175145161)) (node (lf 3383707) (lf 999907975236288582) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 85769020735495) (lf 1071984269562069086) (lf 548883)) (node (lf 55528894275589) (lf 8486529180390187106332) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768226848774) (lf 8855464093750886432854) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833839) (lf 7010528436916257636364) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1663115) (lf 981902375839809622) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 7084369478396991160372) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1130534357481406472) (lf 13893198023) (lf 13893198023)) (node (lf 17181909224) (lf 7453277323980437848090) (lf 17181909224) (lf 17181909224))) (node (node (lf 1482899) (lf 819738702179123224) (lf 1482899) (lf 1482899)) (node (lf 132503030833297) (lf 8265006136212335362102) (lf 132503030833297) (lf 132503030833297)) (node (lf 6376087627) (lf 137999850012710) (lf 6376087627) (lf 6376087627)) (node (lf 3277089) (lf 7453376408669798318116) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 7084360458003596869660) (lf 103914654638221) (lf 103914654638221)) (node (lf 96111964126363120197550110) (lf 1035953265466703930) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1062977070778040516) (lf 6051162634893771505672) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342673) (lf 15570862148) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 12080021511) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 8855247897879028072492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1035947768177016922) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723467824) (lf 7453340366678639755276) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 647185) (lf 15301927012) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 8043645206227906461748) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151123) (lf 1130496975025029142) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 7453223284083444187168) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 105563317338136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 8486466144289054965814) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 16845766704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 1044942876830105638) (lf 3391789) (lf 3391789))) (node (node (lf 53328528793625) (lf 8486322014807327686684) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691323553) (lf 8412679173491640680512) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 6493992579054663139336) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359079) (lf 1900632) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1351813) (lf 117657073008698) (lf 1351813) (lf 1351813)) (node (lf 11879637157) (lf 1080958476085575724) (lf 11879637157) (lf 11879637157)) (node (lf 1044945627757707400) (lf 9150666047623862812768) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2023635) (lf 7453223278585886048278) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 7895909108658213191704) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 8412679166894570913844) (lf 16040468655) (lf 16040468655)) (node (lf 48934106488855) (lf 1130507970409906202) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 855771896036704288) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323049480) (lf 8412697165899917639704) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 11437512784544503578662) (lf 1026920777712959542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018385) (lf 1130511271360757822) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 1044939578563608618) (lf 3440955) (lf 3440955))) (node (node (lf 106113677893777) (lf 7379562406379015110684) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 1035933474525855808) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 7453340364479616499720) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391859) (lf 1044946176975650878) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205143287027277830) (lf 12885426183) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 119858310889516) (lf 1400875) (lf 1400875)) (node (lf 15839346884) (lf 1130480481410842632) (lf 15839346884) (lf 15839346884)) (node (lf 16712130791) (lf 8191210135125922136086) (lf 16712130791) (lf 16712130791))) (node (node (lf 792721505079361672) (lf 6715425574329711493144) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11215908654132681342992) (lf 9150666023434607001652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108003719927611542) (lf 1130496975964553252) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326223) (lf 7010528450110397169700) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 136349643374616) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 963880277192015930) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6778806339) (lf 1130534361642156102) (lf 6778806339) (lf 6778806339)) (node (lf 3227975) (lf 1044939578966261808) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 8486466129995403804700) (lf 3422871587) (lf 3422871587)) (node (lf 1646789) (lf 9150611991234194735176) (lf 1646789) (lf 1646789)) (node (lf 1630363545429098570) (lf 127552476282888) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 864774695634010119) (lf 1044957172628963398) (lf 864774695634010119) (lf 864774695634010119))))) (node (node (node (node (lf 1138821) (lf 1116978478823964700) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 1035913683316555804) (lf 15369281699) (lf 15369281699)) (node (lf 127007486189767) (lf 126458199326806) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192058063) (lf 1044928581433901068) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9887580933094851559428) (lf 1008926172627337306) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351106279510458380) (lf 8412535051706494795828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 1130494775330652172) (lf 16040714439) (lf 16040714439)) (node (lf 2056381) (lf 111061009776666) (lf 2056381) (lf 2056381))) (node (node (lf 12147990661) (lf 981868287690752024) (lf 12147990661) (lf 12147990661)) (node (lf 132504104607889) (lf 8855301946572114755638) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066955) (lf 1130534359494672422) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 96768163708966) (lf 3227941) (lf 3227941))) (node (node (lf 2214846487) (lf 8264952078723155656732) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 126450951569466) (lf 106115691372719) (lf 106115691372719)) (node (lf 1062977070777794724) (lf 7453115184498247565320) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3277145) (lf 122059079008326) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483101701) (lf 100059450884103) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 7379517379178834346028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 14630600794) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445818464107210014896) (lf 1044943974596919308) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 81605370723245044590002182) (lf 131948912394247) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8855301945472603127860) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 1130511268676403222) (lf 1728659) (lf 1728659)) (node (lf 3252619) (lf 7453250305681208459296) (lf 3252619) (lf 3252619))) (node (node (lf 963853893275631750) (lf 8412616101106624823320) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 819754100241744018) (lf 8265123229802647207990) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12913153249393488019486) (lf 138000521101360) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244337) (lf 1044957170481479718) (lf 3244337) (lf 3244337))) (node (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194305052832) (lf 8265123235300205346880) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805726941351) (lf 7453250292487068925960) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391851) (lf 15973810286) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 9060565050) (lf 188423) (lf 188423)) (node (lf 15637815463) (lf 105564659515436) (lf 15637815463) (lf 15637815463)) (node (lf 58829979639883) (lf 8855473108646722584676) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 8191120063133374562326) (lf 2056371) (lf 2056371))) (node (node (lf 2214731785) (lf 702645111867277336) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 8265123228703135580212) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 1130525562596212762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 891800693055733792) (lf 3326217) (lf 3326217))) (node (node (lf 10805780617) (lf 1008889886529028120) (lf 10805780617) (lf 10805780617)) (node (lf 105015642841239) (lf 8855473083357955145782) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288929) (lf 138001460691006) (lf 6510288929) (lf 6510288929)) (node (lf 3309887) (lf 999892582073565226) (lf 3309887) (lf 3309887))) (node (node (lf 123705863905425) (lf 8412580074508629049372) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235342531) (lf 8043744296414825070664) (lf 15235342531) (lf 15235342531)) (node (lf 15638257865) (lf 7453367386077380771848) (lf 15638257865) (lf 15638257865)) (node (lf 3424633) (lf 999903577189843006) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10268844169) (lf 981894679258415176) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 9150593961442522431532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15839297676) (lf 1130494775062216712) (lf 15839297676) (lf 15839297676)) (node (lf 16577781943) (lf 82469278318614) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237139) (lf 7896017195049270280216) (lf 1237139) (lf 1237139)) (node (lf 11216124835161333678096) (lf 963870381587251254) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769431) (lf 1130512369127571492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 7010555471708161441828) (lf 3293463) (lf 3293463))) (node (node (lf 981870491076804746) (lf 7379472334386467536924) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559213) (lf 13422362682) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 138004280197194) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 107764890763326) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 8412697168098940895260) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 13422641224) (lf 13490495621) (lf 13490495621)) (node (lf 1974509) (lf 6272568601973985820684) (lf 1974509) (lf 1974509)) (node (lf 1008889888743620632) (lf 127556905467978) (lf 1008889888743620632) (lf 1008889888743620632)))))) (node (node (node (node (node (lf 286725) (lf 774704907143184412) (lf 15569977424) (lf 286725)) (node (lf 15235113123) (lf 119857237147676) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7010501415318493364236) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 1035937874518523976) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 1035922479409578028) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 1130511267736879112) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 720660608680460314) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 8855247886883911794712) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 100062672142390) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 1130496976098770982) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 108862657576996) (lf 3195163) (lf 3195163))) (node (node (lf 1946378253) (lf 8486276978811053899804) (lf 1946378253) (lf 1946378253)) (node (lf 864795044384964764) (lf 14362001466) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1876069) (lf 138004682096720) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 122058542137406) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335431) (lf 1008900883859898412) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 131951865233436) (lf 15369347237) (lf 15369347237)) (node (lf 8486430125394151096454) (lf 8486511200076538052698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436039342) (lf 104463000387596) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11611021453) (lf 1117012563684425818) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 981883680853540916) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 137998105182220) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018097) (lf 8191210137324945391642) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237015) (lf 8043645190834743672856) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 8486403093894271664182) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331803290) (lf 1130512369530224682) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309863) (lf 111061815083046) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 98966515908636) (lf 6375596059) (lf 6375596059)) (node (lf 12819284142) (lf 16107044922) (lf 12819284142) (lf 12819284142)) (node (lf 13208400238163494748198) (lf 84671522357256) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3318163) (lf 15570911306) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 1026920777309929483) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 819749697295401004) (lf 15503515811) (lf 15503515811)) (node (lf 128106595147973) (lf 9150612004428334268512) (lf 128106595147973) (lf 128106595147973)) (node (lf 974947) (lf 1071984264059142156) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 16644137080) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8412616116499787612212) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1130525562327777302) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 10738073632) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768329) (lf 8043744270026546003992) (lf 18143619768329) (lf 18143619768329)) (node (lf 20669964324) (lf 8412724203990356328502) (lf 20669964324) (lf 20669964324)) (node (lf 122610245099727) (lf 16845881406) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473717) (lf 792726998811541546) (lf 3473717) (lf 3473717))) (node (node (lf 87045020344130017658339344) (lf 1008892084880883740) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620096835744) (lf 8412724209487914467392) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9076843046387410583718) (lf 111059801817096) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309935) (lf 891817185193279550) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 475147) (lf 1368199) (lf 1368199)) (node (lf 15637815433) (lf 8265105209906579554348) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385788735498) (lf 136354743648356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 10066984982) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 6715389545532692463640) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622125) (lf 8855446060660679245876) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 1130507970812559392) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 8781559994178788212768) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1026904285038542872) (lf 50031738724379) (lf 50031738724379)) (node (lf 855784546461073558) (lf 900825483422728250) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101313184) (lf 138001863344196) (lf 15101313184) (lf 15101313184)) (node (lf 3522881) (lf 108863462883376) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453062808) (lf 105563585773596) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 55530236715013) (lf 117661166649416) (lf 55530236715013) (lf 55530236715013)) (node (lf 15638241481) (lf 1044943974328483848) (lf 15638241481) (lf 15638241481)) (node (lf 3187075) (lf 107758045757508) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 981870490002604060) (lf 127558247759960) (lf 155659)) (node (lf 55528894275619) (lf 8855446047466539712540) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 9150593984532266614870) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897103) (lf 1044925282898968588) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155211) (lf 13422878792) (lf 1155211) (lf 1155211)) (node (lf 95668988559498) (lf 131952938975276) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 137997836812296) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477928) (lf 93468823470106) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1253523) (lf 8264961083723387158552) (lf 1253523) (lf 1253523)) (node (lf 16174686381) (lf 7379562420672666271798) (lf 16174686381) (lf 16174686381)) (node (lf 12691792317210438467608) (lf 1130511269750145062) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178785) (lf 15570599972) (lf 3178785) (lf 3178785))) (node (node (lf 10537361549) (lf 94568469331996) (lf 10537361549) (lf 10537361549)) (node (lf 35738356211759) (lf 1080983764853276730) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848296484) (lf 138004280361054) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244369) (lf 13153992772) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 819754091852234763) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 7379508371979579588652) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 123159932829786) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 9395961868) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 1117015862219309152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488486564) (lf 12080070708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1130491477466808342) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 999883785980543002) (lf 17248952513) (lf 17248952513))) (node (node (lf 84022336846697872777953286) (lf 864774698452910104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 8043744286519220420662) (lf 3691405331) (lf 3691405331)) (node (lf 794653) (lf 1130525563669954602) (lf 794653) (lf 794653)) (node (lf 3244331) (lf 15570616358) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 7896026204447548293148) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 109964048269376) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 87970057289736) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424613) (lf 1900624) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155205) (lf 12214951990) (lf 1155205) (lf 1155205)) (node (lf 127005875298467) (lf 981879282807029804) (lf 127005875298467) (lf 127005875298467)) (node (lf 127556839325892) (lf 1080987063388291168) (lf 127556839325892) (lf 127556839325892)) (node (lf 1666396739890462770) (lf 6272631657866327261206) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 702645108646051864) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 109963242962996) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721043) (lf 1130496975293464602) (lf 52232775721043) (lf 52232775721043)) (node (lf 3514795) (lf 130852622024736) (lf 3514795) (lf 3514795))) (node (node (lf 1261056276323049494) (lf 9150548914451132366872) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 103366241173668) (lf 9150593966940080570422) (lf 103366241173668) (lf 103366241173668)) (node (lf 123160269340878) (lf 16846143582) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522871) (lf 11409227818) (lf 3522871) (lf 3522871))) (node (node (lf 88521223381137) (lf 1080949679992553500) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033746499) (lf 1026926275271098432) (lf 5033746499) (lf 5033746499)) (node (lf 128108608659657) (lf 15570370568) (lf 128108608659657) (lf 128108608659657)) (node (lf 3482023) (lf 8781541996272953114686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760533807327459983364) (lf 1008911876090232843) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127554490237064) (lf 8265123224305089069100) (lf 127554490237064) (lf 127554490237064)) (node (lf 15906463941) (lf 16107044970) (lf 15906463941) (lf 15906463941)) (node (lf 7986798679) (lf 7305766419586253045782) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 774702705905336344) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446957) (lf 8855473082258443518004) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108007568553951430) (lf 138004279853088) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244303) (lf 127554086961184) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 126454038577176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974220062870) (lf 105560230330426) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1859683) (lf 138001997561926) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 122057602613296) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 8043744272225569259548) (lf 2617548835) (lf 2617548835)) (node (lf 1614019) (lf 1008916274808094792) (lf 1614019) (lf 1614019)) (node (lf 16712016073) (lf 8781559980984648679432) (lf 16712016073) (lf 16712016073)) (node (lf 702645114081869848) (lf 127556637032518) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 548899) (lf 85769020735499) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 1026906484061798428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 125358687682646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 7305676342096147333132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1155085) (lf 1117010364661170262) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7896026217641687826484) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 1044931880908357658) (lf 2056411) (lf 2056411))) (node (node (lf 1286297) (lf 8855256894083166552088) (lf 1286297) (lf 1286297)) (node (lf 12953460881) (lf 8412580088802280210486) (lf 12953460881) (lf 12953460881)) (node (lf 6376087579) (lf 137999850078246) (lf 6376087579) (lf 6376087579)) (node (lf 3326241) (lf 1044946175230820388) (lf 3326241) (lf 3326241))) (node (node (lf 12684861581) (lf 7379508363183486566428) (lf 12684861581) (lf 12684861581)) (node (lf 11732417495893935505438) (lf 125351439925306) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1062977070778040484) (lf 6272523563778688778248) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359063) (lf 111063962566726) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 12080701492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 8855473103149164445786) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107241) (lf 1044939576550342668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 385055) (lf 126450951569415) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 8265006135112823734324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761491) (lf 1130500273559961622) (lf 1761491) (lf 1761491)) (node (lf 3195139) (lf 91270202834976) (lf 3195139) (lf 3195139))) (node (node (lf 118209782161559) (lf 7896107267041817853976) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 963870382929657910) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034767) (lf 1130507971886301232) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440941) (lf 1044943976341749798) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293663) (lf 819740901202378780) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744817) (lf 963875880487796800) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 91268592222216) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408231) (lf 15972810840) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1613957) (lf 119856096297018) (lf 1613957) (lf 1613957)) (node (lf 11208532105) (lf 11543199788) (lf 11208532105) (lf 11208532105)) (node (lf 127556839325832) (lf 131956428636256) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023603) (lf 738672808166719510) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 8264843990133075312664) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 8486466143189543338036) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907527) (lf 1130512368456482842) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227913) (lf 8191210140623480274976) (lf 3227913) (lf 3227913))) (node (node (lf 10805780631) (lf 119856968712216) (lf 10805780631) (lf 10805780631)) (node (lf 11437512784544503578646) (lf 8855464076158700388406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690018337) (lf 1130512370872401982) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162431) (lf 1044943976610185258) (lf 3162431) (lf 3162431))) (node (node (lf 123705863938193) (lf 7896071240443822080028) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 126456722931776) (lf 15235326147) (lf 15235326147)) (node (lf 16175145191) (lf 855758701360300040) (lf 16175145191) (lf 16175145191)) (node (lf 3252619) (lf 104459510874174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9731907717) (lf 12886040640) (lf 9731907717) (lf 9731907717)) (node (lf 58827831877675) (lf 8486511174787770613804) (lf 58827831877675) (lf 58827831877675)) (node (lf 13557596300) (lf 1130485978969063432) (lf 13557596300) (lf 13557596300)) (node (lf 16712130775) (lf 882787996242837526) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 810731499703140376) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678124) (lf 131953475846196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553853078) (lf 1130500274499485732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162391) (lf 7305676355290286866468) (lf 3162391) (lf 3162391))) (node (node (lf 85772310036618) (lf 6641602571436743295004) (lf 85772310036618) (lf 85772310036618)) (node (lf 1414164371814629402) (lf 981894675969933370) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181492323) (lf 138002265931850) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 1044943977012838448) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 963856089278496796) (lf 11208532131) (lf 11208532131)) (node (lf 15369576645) (lf 125357748158536) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098538) (lf 999873890375893000) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 900803497686532120) (lf 1071984267951456326) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 8855473069064303984668) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 14362165334) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058031) (lf 7010555458514021908492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652990688889487364) (lf 1026940571136852058) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 8486322028001467220020) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1130496974353940492) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 10335485978) (lf 2105581) (lf 2105581))) (node (node (lf 1286277) (lf 1026904284635545624) (lf 1286277) (lf 1286277)) (node (lf 8855301943827497320592) (lf 105565330604086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066907) (lf 1130500274902138922) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 7453277330577507614758) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 8412526031313100505116) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 1080990361923141690) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 82472499068936) (lf 1892455) (lf 1892455)) (node (lf 3342681) (lf 15570878534) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630585349) (lf 100064886734902) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 7896026213243641315372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 131956025983066) (lf 44535120437257) (lf 44535120437257)) (node (lf 1085498367919587504) (lf 909804095912099852) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 105565196386356) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1130512368188047382) (lf 14698602707) (lf 14698602707)) (node (lf 3260675) (lf 1044931881311010848) (lf 3260675) (lf 3260675))) (node (node (lf 7896026202252887867526) (lf 8486403077401597247512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482805) (lf 8412697182392592056374) (lf 1482805) (lf 1482805)) (node (lf 12913148743045081579550) (lf 138000521166896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309873) (lf 1071984265803972646) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293661) (lf 864776894657544220) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231151792) (lf 8412697187890150195264) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143297191) (lf 96766150443016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441003) (lf 7305793463174249873470) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 9329000506) (lf 319495) (lf 319495)) (node (lf 15637733513) (lf 7896107278036934131756) (lf 15637733513) (lf 15637733513)) (node (lf 58829979607107) (lf 126459138850916) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 7453277321781414592534) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 8855139800492854706200) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 8412697181293080428596) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 138004279803930) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 909815091028377632) (lf 3178765) (lf 3178765))) (node (node (lf 87971199107208) (lf 8855446045267516456984) (lf 87971199107208) (lf 87971199107208)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223393) (lf 1130525565012131902) (lf 6510223393) (lf 6510223393)) (node (lf 3350935) (lf 127554758049834) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454617) (lf 8486367050803601473564) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 8265105225299742343240) (lf 14161633475) (lf 14161633475)) (node (lf 132506789388489) (lf 882780299124572168) (lf 132506789388489) (lf 132506789388489)) (node (lf 3449251) (lf 127556100227134) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110511187435657) (lf 1008916274136809479) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1130496974085505032) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 999881586957287446) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 8043591147639215128600) (lf 1269907) (lf 1269907)) (node (lf 11216124835161333661712) (lf 981884780365168694) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53332287348761) (lf 1130514568150859812) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 7305703376888051138596) (lf 3326231) (lf 3326231))) (node (node (lf 119857170497674) (lf 7895981168451274506268) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953559197) (lf 981902372551442490) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 108864402407486) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 8486484144393913319452) (lf 11476983971) (lf 11476983971)) (node (lf 1876165) (lf 131954818023496) (lf 1876165) (lf 1876165)) (node (lf 16175177901) (lf 6493929530858903093260) (lf 16175177901) (lf 16175177901)) (node (lf 1080947482781679640) (lf 1071967769371213898) (lf 1080947482781679640) (lf 1080947482781679640)))))))
set_option maxRecDepth 524288 in
private def p33062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2058ccd102fe354c69a80b1228a45248a651518fae1dd28a7c2d91a4144fe0bf83a3074e0ea41a882fd0e721ad4375871f017a090489f514d811e09ac69082d922970a8c14551498cb6451e22684caa28b10bc89c51438e4e1e9c3bc51398116450432886590b960b0434d86990c8244e48a191370e3e1c8c35a86bd0e721bbc634862f1ada336c6c18491034e02f2634cc69173e09dc17c514381160b0468a8ccd1a32121c31781a718d22e7c05e82770de6337c17c514180be0184688513981160b0434b9139090e18bc6348c37173e09dc17c87390d6a1bac38f80bd226e44fe0b48ccca2731a5c68a8d6d226e12448a040b181d2023c2178cd11aa634d41608697016202d40739139227e34546b6913722831c9c3628779082610541e784cd1aee125c2a8513f80ca34ac68a8d6d05b20e9c0688351092e09046bb8727079e1b143bc8412a27b08fc89dc1ed051d44e604180650cb6194427780fd027944de0f9823ea26b134469f51338d3a1a6432e865106da0f1c1d051318d2e4492897c05f047a43540f68d1f05b20a3a895c1d90a994496275855082ff02440bf4cd19aa60b7466890f3225644bc1d183a706be34d41d482c70116328414a869b0d321904547862f198636140d1825919b634048738181224944be6a9912b19a243cc86b82dd00ce44bc1d183a706be34d465083a90d2e0a54005847f090e124c41580d103c215346c1512f85ba1a7434c90c28017022c14a80d9001544b68398d70a257334487990d71a4144a607b80f92172333a893c06d000a04ba17dc2fb0179449606c80412247026c17a91218dc244663f4873aa2231f5c37c510f89b232e2883c6f9220b1f5c3774cd185ba441c888808f220a019c6a9869d0d320e8c1d380d107520f1c1af90fb219a0a4466842fb8de60bec66fc6c50e7d334634d86990d2e44648878cd1223e125c3208cdf0346330c660862f0be62e8c0b48c3a99bf096466f511fa23a33740d58caca23b068c0d38cc6a233446469a511b8012104a88cd11508fe002c06f8257222f0964649400b85821a5c17a90d30e72002c02e80610d6a32d465f872b20e609fc2f98cc0a22b02240458ccea227039c06f8c8c87e30fc42ca511185ba023c882869d0d361a6415783a3220e43341e34cd199a2068c65b510f999e068c65a50cd811e064486646f78fce1bda886c06d219f02f486786d2a217136409a51098f8a1c2a883c69d0d3203ac861510583fe0a3a881d06b05e9440615e805f017a434c37783a90d7a0e843918351047943fe0d1812ea1fb0b741b650fb831a439a87cc2f520d608f287bc7e70e3d43d63f48706a1e71a7434d82b3056e024c16c90f183f20a3a877c7e70ee11e163f486ec8d8305bc383870b0d721b043768785017a003423050ed85a60ed41d150c58d3a1a6486250eb838e02f4874d0cf0e1d439e34b817b812205ea863c65d0ca20194033836d218d439607e813aa1c71bec3e28724a1c304bc03690df8dee1f9c36950dd8fda1f4a86bc09321ad414604a9050a1b71b1439347bd8fd61ef286cc727017a1b14379417f8d2e05fa86bc2d9051543560f9823c82ff04140bf50d385ea434605e8739219f1f9c37550cd809e02ba865c697091e122c864cd7520e635fa863c0cb074d1f3606183a68d9b1b343e650c5818603c4861c3c7074543061ff8594a17f196c85ec3fb099542ee1159070a1731a5c85bc09102fd42d624d8550a1670b841d150b18d361a643a7c3190c891b46368874ea11342243a842018402080c33250af8bb21a32856c13706d942ae1f1847ca15319a43425081a1021d42853c325214b1a24851c34321431f6c3a1c7eb0e85427e25c909a8d971f74365876507594276337840b09b5422e84583a2a1370fd426550998cf21c0a84bc6a7212b17ac34750938bde1a4a848d057006d423e0e283aea11b0ebc1ab87618ec21d363f6874ca117033c2a750898fda1d02843c323068542160418456a10704b41ab47038d561a42367c6cf0e0542063f687d8a0ff17a434647978fda1e5a3a2d07d0cc91c36386831d8fbe1d12184c31d0612034283ec0310066161226ec67309fe04b426e428785b20a1a83dc2f303820ec283cc2d7051141de354868ca0eb0d2c0808124a0e7025424a83d908d941c61bd834ea0df055c07e8124a0db1aa434a506b8e3e41a63f38738a0cf126c27585488eaf1f9c3ab506586fa1a92831c0c503c9379e21b8de6a0c301a4213867b0849417e03180ef02ba021282ec7c50df5416e03484950b67109c2d585b30cc9416606480cd006d415e0fd81fd0cc913c633d84f100d21254213505580d212542125053812a3244828c49708d9413e077815b03c5413624f80d0a097194c32f84f2a0931aac34a50478cea1a4a3d1c7e70f45411606081e887770eec821c0f3063d410620884a7207f1dc481ec7e70f1540ee16a862889ef13dc32a84f0a073322c28d8c90846713042618663069e08861198221006d40de336850b0d1140d61c286a4a0670dfc352503185b60a2a817c6870b1640b63ed87ad8fd61eb2815c65b2053181435250278cc61954126836ca04b19ac2828688a0471aa43484179821a05e2810c66d0d11407e25d84bd006d40761778634a0370cac1c58374a03307fc16b8252a02f405c59085071661405e27e85011645) (ReplayFast.packedGroup 6 0x41cc68884911966017486e82c10cba19441b6913307421ae41d480cf05b2455c683808b017a1bac68a86b50c5e1ce417e46bd8162354c69a82c119a21a5c02f86b9018e033c16c916320e611b401983c907a642e435e8cbf197a32d424885a1226e1c9c3628779082610cc66246bda22a1a5c839805f058234846a48cd303e612442d081a3047e1c8c35e86ef1a9a039c05e51638016352a3a8c7ed0ea145860a58d78a2bf10ec6bc515d87a611f2895c0870532027a882c69720e635b287dd0a10d0d32860ce81a319952286396911905f1002e0588cb919a202c489986b9019e194432e836d0742002c0d181ab0d2e334c8958d4e8017334405891330d720b64328865d06da0e841d48d53091a34d4690800b194243ec6698d5319a202c435c82d91a4217cc450848d011a34d4160869b0d3219046a680e70c5e441282fc04920bd455e34b81a30356333468c912ba256439a851c3250f87428c34346b98cba19441b683a6816333446a980b10d721f0c6a4914f8b42342a89ccd130b4235aa35cc6b9114144c63f486e0a1a3434417c50dd81ce3452450ccd11a151ae66a98cd102fe02c486e91311142445434b86b920e6352a35ccd530b4207cc02f8d35058244e48a7827f0e561cb435a86b90e721c8486a835107420ea417b91538c5e35b28a7cd530b42184c3048d350d361a6434b86411ada30fc5d380e702d2440289ccd530b4235cc69a82c10d361a641498cfd04ca19046b69113090e18bc8828277174d44160f9805f0d2e30ec5d1910502d21ad405e87390dde0bf435e83a90e460e841a890d4a2631a5c6668cd90b4241cc66b50dd914205fc69a8d530d361a642f990dd2262190463751318c5e336a86ecd53114217cc28c90dca20b1bac39580bd02d20a0a86ec6971879430e6b68a1f1b0532a632790dd0f55325e1f184ca914305fc88a80b11aa634d41608cd10d2e341c667805f0b42349c8398a1f192e34a4697848d034e146c05e86eb0dda1bbc35a86b90d7a1ce43c08723114208f41a883a107520bf461bc6091879228634b85a11a4e41cc694848d1141185e02880ae816305fc6a98d350582334434b80b120e6287c30b87c31a0e34bc6678d290926287c697851b034e023402f8c37017a325e0738d2a986f023402f86ed0dde1ae435e87810e4608fc450c01708c11f0e04982d905160a3c61b821904d6112c87980650d3a1a6c34c804701d2099404282af02b60b6486146178162287c0bf8d531a6a0b0466886170f8617cc5fc8ccd114234625fcc08b00be07cc89b827f0e4229c63f4872c9143354c6688d350162185c3e185f3091a09d404582c10d3a1a6c34b86590ca2069c28d88a1186a29c42e182af04ca444c05e86ef0d7a342c39191368f87022c50f869720e605fc66c8d131af6069c0f9849317f2440230bc08b143e1a5c839817f0582185c31782f10f8633646898d7b034e017c89b849321b131a688287228f871a5c2f98d830f86017c64b88a08f8712342f987c30d7a1c8c89b8d14916f07641e347c38f86186a30bca1f02fe0b04634848d0be6185c3e186bd0e4622dc68c88bd80be44da45bc69b0d321a5c45e863d0bae22dc6548c34917b1a5c45e8c3b195344dc64bc51b199931a60458a1f0d2e41cc0bf82c119b2344c6bd805f226e124c0d387230d7a1bbc05e8bf981ce35da50fc49b226102c666886590ca2172c5fc80b1174209dc63540b197f233448a086510cb2172c0bf8d531a6a0b0434d86990162333489b871f0d6a1ce43208cdb01ce18bc63440b18d3a1a6c5fc8275192e0abc058808b19a2194432c85cb1aa634d434c86970c82287c3178ba11a2a35b46c281f309220994889910102d230e250fc0ad143d325e66886510cb2172c54440b197f233448a086510cb2172c0bf8d531a6a0b0487980b1195245840458c9d192e326489b80e303364362654c49122c23292058cd351aa645740588487092235b2058d0f317f233448a086510cb2172c0bf8d531a6a0b0434b80b1018603141d18a8903c20a542a68ca8816343cc5fc80b119a2194432c85cb02fe34d46a9913915120a546528ca7087244fc63a4ca98116327464b8ca922ae44da5fcccd12282354c69a82c117f230dc6838d2718fe124406f914f193e45348b1514f97f2334461b8c7f1a4e454c8a6c4391a5530de04982d9051645348794bf98162019434e869917f2024c16c828b051e0e8c879802101d202140ad83c6973f023c02380ae943f1a5c61b8b9f02ce287a89fc065009205640424bf99aa6349c0588cd10ca219642e58d350d361a643208d2b0c5e2fe421b8d2c816333448a086510cb2172c0bf8d531a6a0b0434d86990d2e02c487990d7222a457c64f8d2701b212443208d2b0c5e30dc5cf914f227d458e01d911b00e208fc36980170d6a1dc4209515f82fe02c42178cd11aa6457c69a5161852a2a228afd13922bb039c06c8ca6816310bc668817f1a6a354c0589153222644e28adc48d092235aa8acc77b0d9302f436486f4a2371c7c39386b50d8a1b4c3bc911aa2a733448a691410ca219642e5817f1aa6454c69a51578e46069c35e91558dde02f28a9c69b0d3219048a4514d811e0b6414582a304d1452688982c10d2e44546678d271a5631fc248862f186e2e7c0b49145817a1bac37786b50d7a1b4c3ba911ba236)) (q (ReplayFast.packedGroup 6 0x16c32c86511a32172c0f985a10486216c209841506a20d4c00484cd198e01bc925c1450281492634b90731ae210e46c152478b9649162d08b9ca34b0b3c8d252438506004c0b6416582ca0062920d0ed19d548fe1a883a6a44303b423e51eba44211b26b4c05b1aea47ac6b4523d8076027a8a2c5a1228948ee89c8ba0a393016c04982d7051e344c013803503da07e41658cff017a00f437590d90fce167c8e49138a473016c86a523784ba35f291ac6bd0e5d48ce28b85191af548c617e906b21a948ae240805b079e48aa917c62b0b3e1204070808900b60b1405e86ed0dde1fa43eb87070e5a1dd439191e5245a35c487091371a3148b602d922b8872104a38fd0d50e3e446c911c7e70b3e1ce491186229a07016c16b828f1a3207e416491f91a0548a62ac8858a44f431c1845225899a051409e52238c5a0bf2910c02901a1487e04982db051e00d434b849908d94876315921b8b3e436290cc05b1a5235dc04982d705b6038414784391a2607e41648cff23f302f401e91f8a42f43846b6521586e62e42909cd9109b23322908c37302e5483e65d8cc123ca47c2906d1991a41482e2309100a41341cc6ac92078be61192902c6f50179480e663851b1981432e664848d1981358e86582c5058e355c8708d62a19746646918d2721c2432a8f6d0cb23d9432634b90c8a4031a5c6ab8d5f20e6146c6ac51ffa202146c69751ed9a460b1c6b14d5588da47b41e98d54a3fb1a5c5c88373196a34bc26c853ea3f702f48fcc6eb0fce1b4c03851f780b6051c09851f584ba35428f9c4d9198147c62f98466a3df1a5c28d8a06a1970b1486551ed8dd61f9c369805b23d700fc21a8070a3d31a5c3c787950fae1d7c3ba86f5082602f41e483cf058a11b4694519f8ab2467a8f3c6bd0f1d47961628373002a005c0b9845f0505451602d9144a3c741cc6bd5189828e46228add15b1aea12246bf51e18dd602f28efd127057e348a8eec1f321b1476e6a185af1a7147661b98b88a3af0c3c14551d5a3aa0b2c1668d0ca3ab34741648d62a25b44b46bd51c98da647228e9c5f31719436686c823ea3a31dc43f3876b07d147368e68240a39f17cc69151cda0d60bf28e5c60700154726213842f00e11f563f587d50c9d46ce34b91b307162e428e3c697178946f602d91bca38b1af439e50cfa19e01d28e1c0dd2383016c03a51bf899a154c2a551bd807a01b28ddc14701ba0af436d51b98b3e18aa8dbcd33053e34128dac14719c9449e16282bb1a6d43862df862aa1970b3469946fd8ab212b236dc05b0db61e9c393823d0026001c87046db80b61b6c37e91268927124c8654c6998d20902677ccef0c7233c28d9c69716891d6e3e2875aa1d302f487481cca36334dc1a98cb6a35f0b4c1d351ad81f2068c045837306a605b48c891110e111e1600c80bd0f0a1ada878c7a70e6533de67b8d1f012643c28d5c2d50c550a7e0fc829e8edf1f5c3b751a983f20aca8d3c75f0ef5469604782a10515468e37680bca34302f481ed03d094d467e05e84ad207b40f4375519d85aa18ea8cdcd1f06e634da8ccc09305ad465e8be83b0853f024c14f828ca32b1b140e351938d7a1b8a8c8c0f9025d463e16983a2a31b022c13e518b859e0a3a3a9c7eb0ea5462602d80dd033a071c09791110e25461e3e28730a30b1d7c37451838136460639987a70dcd185e04780ed054e185a8bfc1df0ad945f63ee87648d931b243ca42d783fe0b5c147517b8f4e1b0a3eec7df0fb945e637980bca2ef43b48795173864a0d0a834c3a922e62e92395c72b20d20bd28bac62f174544ee02f90d5047a44ec667517396c20e2c5ec517184aa0da28b7d0a1068145b63168622a2d70c941a051699ab212346b15129806242e288fc571205d444e6578cd2a19b42c41e350c585c20b4c00550b181d6433281cc0ef21891e1e81c8c7885ef1a6434d849f0c8a189a05ac2e500160b841d390d705ee0b9400582e10cba194434c869b06a20db41d183a9016a127439fc62b0c4e16bc32240b582fe44543c991410e7e02d40738d2b1962126424f8d1519b6360c6bb8d6d21aa0f3c28d87270f4e1e1c2304cb18cb2194431586270bae171a3c9c2bb057a341a39fd14102fe0bd439e87d70e461cfc3c990d51a151e4e8a08d07047a07bc698826519e91cfe17a873d0fae1c8c36b9141222a1cfc86a823d18fe349c003914d00e11cfe17a873f0f4e1e4c8a08ccd1a2231f4658862d0c4e11fc24f90d3034e3462658cd150d2e120c21c90d1095a069c2a98d19093e153217bc2e500160b8485983a9074e0d44126835f0c4618ac31690b1093a127c12c825f22260bdc17f873d0fae1aec37c910b057632c2885c05d1a5e349c89481ab221532c602e82e10c56127c24e849901160bec88f81ab217235c46488d031af603dc0f8803d079e006217bd113196a0aec17b8cc3197e1cf46588c77087201843eb803d0dae01c28b3c0e9173d32be07f90b885f7188c315862d08fe0bea650cca1195a066c657516599c6066c0ce8ccf02fe32d28b1c27f22af02f43c2872ca2671f9c39551018d2e34a48398d26a1bb024c16c828b051e0a440f69100998b31a486a4cbd8fae1c8a362c7130d7b1f5c36b46b98d2e123424886b59a2641cc68840b180ba02f48838134801733446a98d350162002c35e8d130d2e) (ReplayFast.packedGroup 6 0x329c04780df1a7a43841b980d300d6196432884071af2456c8348b6f1b0e172c68a84710b4221742288b7aa2b7019c16880d09af3145c24b8d7896df101c8348d771b0e17cc5b750e1994e469469550698cb219449254d798786038428c8d7696df101c32c8651248e34521e1c3c316de35e26c0c6990d36121c93190c89af3025434b8517092e11b41e990731aca0f24882803f00b610fc03886d50fd21db41f44b6f96de120c6a64d6f887e129a64dc0950d2e11b41e980290d360b4491080d096df0f0c04a86970a2e125c23683d320e615341e48551099a326c1628089034a016c05e86eb0fce1e2c37787d70eea2dbc2a991051acf35bc22184a696df016c208885d887610d46b343c39936069428b916108fe495c1e18d6b143e33046bc814b10ba217c6bf84871aed217e16f90e090bb3304162925b1a250f0e28b8c9b22c2495c23f8373091a120422e83c31b0e0b7c90b43c390be217434b847f0a9a0e2432e8651078646fc8ad925d1a3a287c1a98371160d0f0e1c485330d3a197432886991ada287c1b8906916de0f0c0ef89231986052c6c051bf8cb2194416a86270c5649348df526d80ea477636281cca2c3326c16281a50a2e022402d8697017a1bbc3eb86f923ba14646b58a1f093633042a880f9099a4584098526b85be18ac6b985b18b620bda6c6c697246e1544266805b24ba03e4098814b1b1935ce16890e10c4e18e46b94cc3a186330a934c05b243549766ba8a1f1991493e0d28089249d487602d921ca46f126c24f8d74a3bb326c1628089034a016c05e925d0a32477437587e70f1635dc21c92371a76499e31784a8a4cb016c0048070a3bb49742038c9b058a02240d2805b0a32344c89c91dca4c70b7c313862b0b62191292ecd4b19360b1404481a500b602f437787d70eea1bb43f4872d0e0e1bac3f3878b0a2e1a5c8f28cfd229a1544266841124b310ec6c0524b85aa189c31591bf8c72171a8a6c49f1b0d33f602d8697087210448df84a69937069428b80891936116c67e8d0f243e453486484872209453624884831b0d343e22d9101090634aa67ec697092e1544266809508da0f4c1e48029006a41cc1c4805b229a0b5c90f828f23aa0b3c05e86eb0dde1f9c3eb86d30eea35a46878cfd1a21343e02d8411082e10d42d08d0ea29b1a5c24b854d0aa6025423683d30792116c8808d25229a10d43b887e70f16129c6954c9ba4ba326c243848d1aed326e92e82cd034a145c044805b0d2e02f437586ef0fce1f5c3c587750df2326c8cc8d292362349c50f849b196a154407c84cd0262052c69651b1a332016c34b83cf236234ac68f862f087212b48df8410a29b016c34b8551099a453420851b1a33209746984c9ba4ba0b3404481a500b602f437787d70df2145c34b92611936454c28c8d6b143e126c92c8cc0a2a7016c34b8d11143e126c659855101f21334098814b1a2d34fe02d91b11a7e32dc0a5813299fb024c37787d70e461bac3f387390da60b3402d8d3922a60a44146803103da07e411e8cfd06a20d4c8de8cbf028a04ea8a9c2cd22a60be264dc093059a02240d2805b017a1bbc3eb87230eea1bac3f386d3080e05946899139047e09040f68017000e0d441a9828f082e01b466080cb099a492a0b2c08900b602f437787d70eea1a5c1e7816524c6033c2a884cd19361042931c0930dd61f9c369805b051e07e4679803d00e2326e21d8d1682cb0f3c049805b017a1bbc3eb87750d2e168420b84cd0aa2033c14781ed21b1009e049808900b602f428b82cf053e4694145828f0522009c0f681651936493634b86990936153406880f30ad9326e37587e70dbe022491e8ca482cb022402d80bd0dda1fa435b86eb0fce1b7c64d803d19fe344c64e83cf02c933fe02d924c99371bb43f486b70dd61f9c36f808900b633fc64d83cf007605960b2809aa4c30b3404481a500b602f437787d70eea1a5c6948d0724be349c50f849b24b232d292fc5a1245634aa92ec51724a635fc92e84811b0d4976699809305ae34741c491d5034a022402d8697017a1bac37787e70fae1b4c3ba8d051aea287c24d8cc924b3154407c8353099a02c2682c3cf1a0a452e21d8d8c9a0b024c02d8697082201c4266803b007a15446558d05019e452a8dbc6ef0fae1c8c37587e70da634cc04982d71a3a0e248ea805b236e0b3c0f791bd051e08f40a2802700620d441a9813b1991494e24f925323320b7c31585b11a61494e24f81a524a249549299259143e1cfc6838d2d196a052c92dc3530db5496692b8d6b090235b292bc489090635da92ac2bf05923422929d251093e0694044805b017a1bbc3eb87750e46494c92a8d27227a0b6c8dc52558d2e127c2a884cd034a022450f873f1a0e493c65a473f8d321a6c16d873ea27b016c6888d2701260b6c89e52538d2e127c2a884cd00b648641e784170822167c21d862b05b634b2928c697093e1544266854d034a022432c86510d320b54313862b0c72171c0348a1f0ada03cc06880931a52341c6958cb505921204927c0f906a602c228bc5171a9d49362d090d890b7493404481a506e6216a926c0e11b05216e6c8885b1a82360c924c6990d3618bc3208ba690b71a5c83992491b2235c424882c700b602f437587e70da61bbc3eb87750e46216c12e8d8e90b736441638d710922))) (q (q (ReplayFast.packedGroup 6 0x69432886590b96009c34b8cf1184e025423683c9095230dc9164c278d3215ac21c8483080e009c0448c27245a44e42d084671a32338430486fc99e31a642b580270d2e364467891b70ab24762613c0270112016c34b8009002a0f3c206806f02de33a40de8c26a2d3101c208841507920f3c8b091391afd16c620380270d2e196432885b11a1a45a46a991898b9646162d08c38a2d3033c2418027011212646ac83cf196648ac2cf8623219f18e46b04cb38ee61dee3f4878108c116c621c84830112016c0d2877b23aa02f486784cd0b6232ca8afc553094d16c6066865d0ca216c2659c089034a016c05e86f10f8a1e9406780c9004e47f49098d03051e13640f68cff1965433e37787d70eea1bb43f487070dd61f9c3c586d3034a031421c8483004e022402d8411082a002400a806f02e605bc0a283730302129c8db8553037a16840f28ce08ef70694241808900b61dec86780bd059234642688d16a19f126406784390906101c013806b0d2e1bb437787e90fae1c1c3ba83c3245a167c311863908ae2fb264ec65d0ca20da40a0477b8932069406780c90872120c044805b1a7a02f416282c92432341c1e791a50516104464e82910ef6461491e4d3d80b61bb437787e90fae1c1c3ba83c308211bd68d284788b6303f428bc36902850f0e0d28027011200541e7817306e64862013c3c3004e037406f80e11ab6490469e40278a2e009c37a90cf23120b7466885b10c55433e86786970a2e009c2a683c322bd1bd68c586f523961bd428b8027237d1bd68c586070dea0f0c34b8d57239a41cc8b4518ba19e1bd434b8517004e15341e18d5322be462468a8d3d057a45928c4c3c3219e356a8afc69922be15b2867c6f5004e0f0c86791db1aa6121c8c58cd11a6e0b048c4518b804e145c34b854d219e1a64168918b004e1bd486791db1aa6121c6b19188a3b7217c6a450cf8a2e009c8678d53090e47348df800aa39b47548c451bf8d2e153434c918ba1da15b28c4c6f50a2e1a5c0138551099a0f0c044805b1abb355c50f8cbb1aba03e40d1814b220f02f48838130a19f1bd401385170d321a6c81f90cf0572189c31586450b5e476c15e8d10a19f145c1e18027207e1bd434b91651aae433c83984811ab1459602d86990d360b841d183a70c4e18ac1d483510c5a19142cf85af23b6473468850cf8dea145c1e1808900b6355c50f8cbb1aba068c0a58443219d40fe34b869b20d20b540349073193f493464cc08f08f11bd601383c3193e1bd464c8cb119a2356a658c6990d36498a64cc6f5193e0f0c64c800b1ab5326637a8407004e0f0c65882e11ab51bd664f86970a2e009c2a685530aa213341e1808900b6120c21c8c99233240f46a98cd11a4634dc163862f095a1e543af86f5017a05a4924503d85be40fa64cc4390906327c34b8517004e15342a98551099a0f0c044805b0ef2354c5bd8c9902d240f405e4c998ca2101c32c85cb19311de621c848300b640fc15c82e105b6348c68681f30ef210441e483cf22c235623bcc7710ef21f9c3d3878b0e4e12b411f862d0b3e188264fd1f5193d32860b0819b1942339c8a4c35f074d40fe24186270c5618b42cf903e993f101c01383c30a2e022402d90691aa6124464f914920821dd43eb86ef017a066c8af924119cd457e8768d5aa083124420386970aa2133402d904107920f3c8b0913922be10528b0c697229f0254236514985963452820c4910d2e1544266805b0822105c21d85a11a2d327e1e18407004e41a46a984910d2e145c2a685530112016c21c9041207a327c2d091491a1a0b1c87680bd0336338264fc05b004e145c34b854d0aa6101c8348d53087240f424886510cb2172c0448c9f1741452620386972272168404a846d1a0e00d48c5503f882a40fc256503d892240f2820c439080e009c8348d5309221a5c28b854d0aa61544266805b079e4102653c78b094d327e0b480bd0596342a013c517093635246a683c30a2e127c24b8027193e334428c8d58804f145c24b8d4b194e145c24f8d53004e44162f98ba4994f327c28b8497019e0f0c0b3816b0a3235641d383a321da0d441af83a919d246246604c9f8a2e009c24b8c9f1a96145c24f8651093619642e58d530be6453c5ce4c9f8786145c24f8d53004e0b1c24b847f019e022402d8169017a1bbc3eb87750e46342c0f985a12456090c91f8d58804f145c24f83c3004e327c8cc8cd11a45327e28b849f0d321a6c01386410872354c24b849b08fe033c06481610cb219442e5885d05160a440b2816919332e842d092491a1105965bd808900b6059469d862f21a12dee16082cb1a11217602d806b1a3e341c2d09148804f48341e18517093e354c24b849b08fe022402d86590ca2172c42e923b16f6009c8d28d231a0e43b4165925f22ca4562013c3c31946009c876819b19312dee34d809708f1217628b847f011205a40b3885d0dc2009c8d28d20804f145c24f8d53092e11fc64f80271939217628b849f1aa6125c23f8d291a26009e16580268dc300ec1e7809d0dc61b843eb87e90eea1e3467e43c38a2e0f0c06980df01aa038469e90e106e6329c047885d16de456c8828b7a9af30d4c2f98b0696f72dbc1c485330cba19446b68d772186330c68a806906e20d4c8df8b070be6361a5b7c49b1ad921761e180d501c2) (ReplayFast.packedGroup 6 0x353235ccc6901790a7e01490ed093e1ae424e829f1a911ae60d3819b19d90a7e685849f053e353a245c2c321a90a7e014849901920b4c1d18089053e0b0c35c8d4b079e122c91546b98b3e188c31c8313051634c2245c027011232ca14fc43905a60e9c1a8805b017a1bac37787e70fae1e2c3ba8723053e48b400b8242853f181c87682d30b3e188c677862d0df900a6014829f1ab5103634b8093239e228a14fc029004e1a5c32e8651053e11fc2068b8b091635b48398a1f06e2432c6c386b906a62d12245c4911b0d103623f8697062a124c6c88491091a478c613431588fe1a5c83490731b06122c6bb429f834a00a4013808900b60a7c18a8b8b23aa02f437787d70eea1be4206904122a60a7c0148315034a022402d80271716475405e86ef0fae1dd437c840d20821a5c2a884cd0a66493c661440d8d2e1544266805b1b1a452c8b44315804e1a5c32c86510936127c8a68b6f2312345214fc0291a2a06940448029053e0c548ea80270d2e10342038719242a1a5c8398407034a02246c18ceb22020b3c8e44ceb80d2009c34b88ad19d603441678d2a99d7058434e80ed01e643846758199030647ba38cc1a50112016c05e86ed0fd21e043968707004e46dc67890c8881b00a401386970cb219442e58cfd184d0c5683482d50c4e01a418a8d151a560b240f9921c853f069401480270112016c34b80c9019e10348ea80bd0dd61f9c36f86d30e322e441b98d2b21c20a7c147828b00763404010803103da0a448de82170136051419f8181024933f68c28d8699e34794230440d819e0694014808900b6126424e8d771a2a35b41e782c9017a1bbc3eb8775081a4964209440d8b3e188c31c8d84805300a4206847f0906121c240903f219110362068d0d0052009c044805b0d2e33c42a8903f099a47546a98d5d0d2e19643288407231133c601380890936127c24b8d571aa635642d083cf196648aa670c7e90f0110360148027081a11fc241848709022e2c864440d834a00a4013808900b61a5c34c840d0aa215342668b8b23aa02f437686ef0fd21f5c383872d0f021dd437c8ca519c236348a9806920e6287c927920f0ada49840798093059e0342670c6970aa213340138b8b0112069402d80bd0dde1f5c3ba8ca50dd61f9c3c5854d0aa6359a652c05b087245a25c5c69720d20b540349073249a494428bc37310ad10360d280290112016c24d849f092e475405e86eb0dde1f9c3eb878b0eea10346888d13079e33f2206c089034a016c05e86ed0fd21e0437587e70dbe125c24d80cf0192009c2068439246e35ac23284610be6002428b440d8112069402d80bd0dda1fa43c086eb0fce1b4c328849f0cb2126c2e58497019a009c2068d6b083b4994230440d8112069402d80bd0dde1f5c3ba86ed0fd21c1c37587e70da6009c34b840d06e605cc5c580f7002a001407c85a1082201bc9128cc8881b02240d2805b017a45148db4029804e022402d86970052103429f841d1abe34346ab81a700d241cc6ac8ce123aa02f437586ed0fce1fa4369878108c20f2400b9265085e3292670c2d5219e189a29fc697090a1204896441d834a103401480270112016c34b841d23aa02f437887c50f4a309c034853f1a322e44456853b06e615646838ce1059e30de07980d08a7f1a5c8398089034a016c05e8027186e33c490a86ed0fd21e0401380890a7d33c621780690112069402d83c9002e329690d8426986f1a5c0138c37242a1a5c83986ed0fd21e040d28027011246dc90582cf08c24722613c6970cb219446ba85cb18722e4461e88ab0c120dcc61f8d27059e0c5220ec69720d20b54313862b20e618e42cf841d1a360694013808900b60b2405e86ed0fd21e042308d7c8deb016c05e86eb0fce1b4c038800721b1107620e8d1a862b024c145831501a116c607981e4883b005c0d2808900b60b2486c440d8052009c044805b0d2e0324067847f083a357c6ab81a720e612746ac91d51aa602f437586ed0fce1fa436f878108c2002420692071a4510368d2828b081a328a20ec47f0052009c044805b0d2e06942d891d5017a1bb43f48781184e41cc20e92150a7f1a6c23086f522011076014805b004e16c423f8089034a475405e8c270de21f143d28ca5083a110c21786ef0fae1c8c06683c9002e14fc26684290b3e08fa29fc1a508fe14fc6c44ca5834a11fc68c853b0aaa345a20ec697004e1a6434d8c37194a30f45f6841d1872182461f85ed0c75329637687e90f0211fc013808908c2432261bc6eb0fce1b4c9324c27819e032401386970cb219446ba85cb172230f461c83730c12349c8eb8c3e8b63069423f80cf0192022424c849d1ad6344416480bd0dd61bb43f387e90dbe1c1c396878108c200248f285179a4e46941458ca5081b0a4404f4029804e1a5c32c8651080e16c483485cb005234348c28d528053101c2d8906923aa10e424180270112016c34b865d0ca2069405e86ef0de21f5c3e287750f4a45a42668c2701e6103404a846d005200cc06882cf0a2e47f2206c6ef0fae1dd437687e90f02194420386590b96120c0138089081a48b461b8461227130de24180270ca2101c32c85cb081a1bb43f48781011211846bf440d8d2e103461c4c2780b6120c21c840720d21bbc3eb877522d21bb43f487810e0e1bac3f3878b0da6)) (q (ReplayFast.packedGroup 6 0x119e02d8d090ef6168488d4165805202dc0058029016e0bfc0b2843900520bfc013846709263432233c0890dea16846a942ff96f6354a0b2c69b0d3a00a406780c902c210e405b846705160a3c0fc82b70522101c044805b017a1bac37787e70fae1b4c3c5877505fe17a425081651a0a35fa2f4c439080e11c4254862f1ad1119e20386510cb2172c34c869b0c82217469942ff9a1233dc6a281ef19fd02de06784390052016c24f82ff016e069c5b78d191a820e8c1d383a906a2119c38f8d2e88cf033c064828f051607b414890f885ff127c06780290112016c2f483a706a20bfc68c8d41057a02f4662885a85ff00a417f827508ce1e4c36bc2c31a11119e17f80cf0bd20e9c1a883a307521264014808900b602f437787d70e4634d417d92391a250bee044805b017a1bbc3eb87750dda1fa43c08027079e48ac233859f05f609dc67542ff819e17a41d183a90932032421c80290112016c38c828f051607e4148885b11460af46898cf3007a01c436986d70fce1f5c3b8873d24560bfc2cf916c9147033c014805b1a7633dc1e7803d00e21b4c3f38771226a104242dc0cf019210e41d183a90e320a2c148805b017a1bbc3eb872321a61dee06783a706a203248978d088e33016c68f8d07057a02f437a92230dd517a624f80cf019210e401380890d2e17a468c8d5f0592340c37a8d2f0b3e0dcc3118d8f0d7317b45bb45e98932033c06484390052022402d87190d720a3c0fc84d71a1a34dc67d82bd23f1135e30384390052009c044805b0d2e1a6434d9255243202f41e786ed053e34f43f4859f09ae13443c0862308ce19142bb85f70f762fb43f685e90fb21a1462047198932033c21c80290112016c370d127017a1bac14f87e70b3e1e2c311862d09511ae624c80290112016c68f8d23057e02f469e831589a234b2014c02905a20c5423f86b90e32485c6a9848d0dc11c6635c847f09121b8664d8d768d7311fc24184870902432442f8c9b1ad50c5618a8d4c881b127c6c143c3817a1dec376431580520b44033802701121a5c35c8315034a068c65090ed01e62dbc65d80d10aa213ac047809510ae355c6518d5902c61b8218ac3150e3200a416883a706be0d441d190ed0d72466401386971972354c6758627244e0c4c451827710490c5635c802905a2019c013808900b61a5c18a8d63017a1bbc3eb86f90786216c6138d531abe355c839924d081a3562613c2d12332019c0138697184e15446c68c9b19660dcc5c688570be649346b54cb3899a016c69384eb196a34b407c814b0261309e34b8d711a5e3644839837323a635ea42dc85f24d635c21e1c08900b61ae401482d1062a358c05e86ed0fd21e048cc80270d2e216c1e18cc290b71ae46b98028862b1ae40149199004e022402d8439062a32cc8f680bd0dda1fa43c0885b1a46354c6788c9b1ab1216e37787d70eea1bb43f487810e0e00a48cc80270112016c34b885b0aa2133464d8411184e0054908485b804e02246c88d2f10b633c46bd4cb38872101c01482d12332189c31c8cfd1966357a67ec43900b61a5c2a8854d099a154c81e4cb3804e01ac34b8d2f245e0dcc67e8d7a862b1ae40149199004e022402d8697062a47b405e86ed0fd21e041e18d231aa633c46ac80951aa90f0e35c802905a2019c013869719661bc43e287a5005246640138697172214ec1b9855919c50c5635c802905a2019c013869b07860c5467380f301a23406047809508f10c562998314878700a416886b90c56167c31386390c5a466403380270d2e0f0c659c0f3115a03421e1c5330872101c013808900b601ac34b86990ad632cc1e18ce3017a0dcc14f8cfd90ae2ddc23683eb08a532ce34b85590dfa22748f446b980520b448cc86b9071243b41d38ca106a20d7c6598ce51aa632e6044805b1a420b1c05e86ef0fae1be465c91b52321339624e8d4899671ae401482d1074e0d7c1a883a307520e248768ca1004e022402d8697087232cc6a98ce51a9e125c38c82c7017a1bac37686ef0fce1fa43eb870f0f021dd437c8cef099a152c2a98cf119d233040a381cc99e30f3c8f84cef882200541e781351981339620380270ca2196c29984f9221e1a5c6044cb3893e353c35c802905a20e9c1af849f21da0e246509199004e022402d869719ca32cc05e8ceb04f230f2675c697172132ce24c86b900520b441d3835f071243b4650805b0dde1f5c37c8cb319d233040a380f909b204c2659c6ed0fd21e0401380891965339632d8651080e13e434c856b0d2e338c65a855909b2300a661cd231aae48246a94cb3879e1182634c173000a01c2613c6ef0fae1dd437587e70f1646648db91b11a512e2e05e86ed0fd21c1c396878119e12dbe0d281a71abd1c669068028862b1a640d785590ad60c5235cc029233234846a3802709271a5c90a43c399ce0b1467143158d2e30ba14fc6ef0fae1dd437687e90e0e48ac91683c31ab100a632e865100520b4c1d3836d053e11fc35c849320d2287c18a44939aa6124c24890c28d7311fc24191bf0a7d0a7e6a6829f005246fc35c429f9a9a0a7c01480c905a6431c35c924d1a911ae638c90ed0d3215ac35c8d4e8e3343b467246b9804e1a5c2ac8c2e853f00a4876829f0336339214fc29f1aa6342c01482d3074e0d44044805b0596168435c429f853e) (q (ReplayFast.packedGroup 6 0x35ec6768d8300be07cc24080e521b1103634c8a1f0ad6101c16a8065004e10343c392010a3603c41b98d7719d248a4068440d8d32287c2b582d500ca009c34b840d06e632146ad8ce701e2156444e80d0881b0b5403280270d2e215c5c480d101e2323c2aa8c8c862b348417f849f00ea0c5429f84d719da0394206453f9aee039467444d786e6146c67543159ab6039467342ff85fe0b141618d0c85ff0bfc6914075893a450424f847f222a02f418a84d70a7e334c24f802700ea17a664285d584ce358203ac351246601d229fc47f093a450405e86ef0fae1c8c06482d50a7e44ec666453f88fe12748a080bd0dde1f5c391849f0cba19441b490d51a1a344c68c851b00e9135e34c869d07810c5637887c50f4a11fc6948ccf1a4e34ac6978ce30a36156418a85388943127c6584493893e41a2236ccc90be632d2233cd330b42341a013c0272225107634d8d0085ff0b2468342fba1de1b4a0bfc1a9035a331c0bf8cdc85af016c046915924550a7e6868d530d2e196432885cb1aae168461a41738fa21da43b383b0804f009c0708d4c8177016c91840b78d3a1a6405b83bf00e902de32e865106d1009e0138d4c80eb46cc8e34029a0e6172a013c029004e1a5c32e86510d321a6c03a847f0176120c24384810a7e43246c09165016e191414f9073143e3564689817324a50a7e05b848709061204864847f004e1a5c6ab8d6b012a11b490f8d0f07a60dcc6b2843f0d7102de24384830902432429f847f004e1a5c32e86510c4e0b6c88080b720e6287c6ac8d1302e70dc4660816586e60d4c57f40b78902120c24390c908fe189c16d91010c42009c34b86590ca2355c2e38373171e128c2ee8b7680eb00a40b2800b02ca01d401486990d36190401380b680eb00a434c869b02ca190403a80270112016c34b8d371a72351417f81a520e60b3404982d71a7602f468486ef0fae1be414f841d1a8205cc17d441d8d2e154427584cd1a7d0bee0d2808900b60b3405e86f30f4e1f1c37887c50f4a1bb43f487810dd61f9c36980270a761864252841c853f00a404982d71a120b340d280270112016c34b80cf051e07b486c8173987a182461f416580ea00a40b2817319ca32c20b9c02902e60a7c8b28793057a1cfc688429f85c20e9c1a8808900b6127c24e8d111ae20af40d390dd017a331469341739a72127439f885f22ca1b5c68f416580ea00a4013808900b605940b991991962477c24f8499093a2dbc6b58d571716349a0b9c07502ca1a5c14f8173034a068c5b78d57224a32ea0b9c07502ca0a7c01480270112016c34b81731aae3434839873f057a356469180bd03e61bb493487e90c5618843838781018e030c31690d105220a541498ca319f60144057818108ca09dc0b84173804e1a5c90a80290d321a6c0b986450112016c03a8165057e02f437787d70e460a7c17d8d27094201a42d7842f087e109c1e88d2485f70b6c39f862b0b3e44f20b9c08900b601d40b282bf017a1bb43f487810e0e0a7c01386970c420bec1b98173002a004c93484610d690bee03a8165053e18842cf862705b6022402d80bd0dde1f5c391913d0b5e34c214fc0270112016c06480cf093e12745b78d111aae0b2405e86eb0dde1f9c3eb87390e460a7c2cf86230c5a434417e829123660a2c1a890d51a4d0a7e688805b226e44f20b2c029004e1a5c69c849d0e7e0bea03ac029004e1a5c32c86510d321a6c20381650c8201d46688d530b96119c8c28d0880eb00a434c869b02ca1904013807523320bfc05bc4671aa501d601486990d36059432080b7004e022402d91d500ea02f40d28d5308ce34da03ad1d50d321a6c32084390d2e1bac37787e70fae1b4c3ba8723194a13342a8829f08ce484c032807488cf18bc2494075899a016c68e921300e201d40038145047a0d440a0429f880e194432c85cb0d2e34248c28d4482cb02dc21c8029004e1a5c34c869b02ca0b84313862b0c8a17545f64165805202dc658869702ca06945b785510a9a13342a9877882cb02dc21c80290112016c0b29127017a1bac37686ef0fce1fa43eb86d30e0e1dd4391846706e6343437a90d500e201d42cf8351001205143158411019613340968141197505960148165053e495415e8d0c853f059405b84390112016c05e84a1243e0b6c8dc829e8943022402d80bd0dde1f5c39186ed0fd21c1c37587e70e721b4c0138d071a461bd4038859f000a001c3108173047a18b41c582fc82cb00a469b8d1f243e0b6c92984d71a8102de01480270d2e1a6434d80b723320594668864105fe12840d28b6f1aa6348c24b862f1ab217cc61d44a1804e00a405b919902ca334417f91ed0872022402d80bd0dd61f9c3c592671aa5119e013808900b631a217fc69705f7466c5c84165816e033c24f816516de452488e41658932127c05b9199019e10e42038029004e016c34b86510cb605941d183a707520d441af84f905fe0bec15d8467180a09e45bf42fb887200a4044805b017a1bbc3eb87750df233bc2338d4f05f647ca233cd4109b232da17fc4071a5e34a465a83cf2216136437f91a70821059624c80cf087200a4044805b0dc2126405b91990052009c044805b1a46347c69482bf079e0f0a05bc4390052009c34c869b016e190417f8165034a354c249862f08ce34da249c697187d) (ReplayFast.packedGroup 6 0x1aec00c46b78d6e00621cac373034a0b141ca448b80be122a391c0f900ba43fa38fc6770d211c660499078850f024c143470b8d4e41fa384c05520e9094e0338252851f024c147428981260a22145c09305150a36049828c8a4b1a5c29245278d2e149a294c6970a51148e34b8522884f01a4213413b80ca04ea0a0c0650281050e0328142810b018c04240af811e02ba09fc065027d04f6032813c82f302440bc4177812205da0bec09102f910a60348428885701a4215442580d21092383c3d920a91c1603390188df7009c64746f9804e323237ac02719111bce0138c868dc3009c64045e9804e31fa28bc02718ed11b60138c7485030a047c043978e5609fa140c46d0a2e0e5c1408f688a7f05340e44281857e1bc41408e8b1c063a447418087052a07cc29f4281834a0a0402f85e91b7a386475e80df00760eac0c186e1232a01b2140c089057e3c6c6dc8eb91c260dcc06f818300760a5414046f180ca055c87243979ed20e5c7a546ef8ac2110c93646e1829a3d621cbc6e11e4e3a740f9808b057e06941b982830e5a1fa43ac8ec507560e5a370c46d1e4e055c37046ed86e63a72370c1f3057e019409d801f01ee1b8474e46eb86fa0aba370c0eb011e117c0c080af03ca124c0f146d78d62419228bc5171ed11afe032815b0275145e2368f270a2e3d2a35cc3810c0a0aba35ac6a90bab19dc3464517857e022c0f985170baa17a47018e83052a14fe13f872d0fd21cec29f45e983e60afc7158ec501b20a540c1808b06e60a0c39987a70dce117c002809a8a7f0afc29f45d59d3a07cc04582bf06e60a0c2ea845f01ee01940ac813a8bab03a40c08b9f05221cb43f4873b057e3b1429fc0e307560bd228bc06502b6439228ac2950526382a22fc08b034a0dcc22f816c89f30df41df44d781161c5438887c50fd21cc43839242894344643964281a3060a02249c6b106fa40a2236cf8108da3a5478f8f451cbe02240d28373059207cc1a982830e5a1fa43ac839a88db3c9c7a58e9d03e6022c15f837305061cbc3eb872300be0afc20690d488cf069402f8353232110b6034842c88bf1074141445d8a9a153c25f8528883b461c38543c58f4e1d721dec3c50d420ef2206cf2706a6399217fc75f0f110bde3f38704853f435413b910282cb00648bd8726816f009c6414075995e334c6a3807523321a7434d829f05fe0dcc05b825f04ae0abc6a5816505ee350c6a992491a990bde16f82f682cb0dcc34b8d351a9e146c527829319f102de17f8373053e01d48cc802702ca103488b802719021a7434b869b18f60abc05b440d804e12843c34165804e320464586990d363254320816485ff483403a429fa3ea01d213ec027192508fe8ab828282ff024c818407599a6351c03a8d4a82cb009c63f8c8d06e617cc8ba40b78526293a03ac0750a3202da09ac05f047d02f637880bc8133017c8d6407580ea469434d847880eb196432880750132444c0d281a316de35646868d231aa632ec50f85f30b96355c14f85a102d22e7204cc13519aa06a40bf8099195904d60d281a316de32ec04cca1f092501d688a802700ea0594889840d08ce17a432e865106e20dcc04c8d1319820d4c586409986e6101c32e865106e20bfc34b841d01e2026428c8b8d08da17cc1a98d1c81330dcc34b883d107e2bfc583845d0a3611b42f9845f01f234746c8923703e61544266924f026a1bec37c87c50fae1afc3988709003209f40b6803901320a440c080af1955119e01385e90ca2059432c85cb081a444c32e807506e20dcc2338d13198235fc89c83531609119e206816522261974328807506e20dcc20e84670ca219642e58d0b06a632fc664846d2489119e58385f304ce364a20ec02718fa31dc6bc8c94881b0594889865d0ca201d41b882ff004e1a5c63f8d231a52341c65a805f01f20d4c2068407083a126c2a884cd026a1bec3e2872504c233d40f7823c883b1a5c8ff8b44881b1a5c32c86511a4e172c23385191681059632e865100ea0dc401382d502ca335466c8c7900c603c420e849d081910766668cad06a61a5c328865b0926335c27c8cdd09b21454597416585aa01d434d841d0a2e01a424e8c9f05aa1a6c0b280f109ad145e32e865106e2124c0b285d50cb6194424984f906e633ac90185171a2635ac6bd835309b22bf228bc65b0ca213e4901851b1a3235c41a98afd09aa36220b2c65d0ca20dc4013869718fa31dc642878702c9107616a865d0ca20dc4013869b18fe348c6948d07196a018c0788353083a127426bcc9901a1107665a86970ca2196c2498d2709f234bc26c851b165d01d603a9112862b0c14068407580ea348418a82671a9635841b991051aa50c5601386970cb2194463e8c85191632541b985f3171a1e1c50f85cb248a322203acd2100ca009c16a807501e60c54834862b01a2287c00e841d09ae31e220ec0f300ca056c20e841f0109135e01386970f0e145c642431580ea009c328865b093e127418a84d718f10c5624e849f00ea009c328865b0a7e0c5426b8c908a7f009c328865b09ae322a18ac49d093e01d469086510cb60c5426bc4ef083b056c0328c9c862b146c0138697242a321203ac2d500ca0bfc013831518f2336c66580f101ca01d4206c41d01a10c5616a8d2105fe445418a90690c56287c2cf840d1a32))))) (q (q (q (ReplayFast.packedGroup 6 0x368439881570eb606441ca81e298f731f479382c303e631ec71a837308be026414180f71c021cbc35f8c83997a309a63dcc7b0322320a63dcf27032231ea63ec2811e4e0b0c0f9808b00be31f46448c7f191637546ce8373190d322e1338fa6991331f40c08f27058607cc045805f190637546ce8373034a321e04782830e5e29c488891a308ce11fc6d08c8580ca0342641cf27058607cc045805f0502018c6418e3506e60694141872f14e244448d1846708fe38040ad87f301a1320e16181f322ce0a4413f872f22220c2c8278f8108ce3992640c1a5034639c263ecf270502371c16a82c303e6017c6408c7d1c7d32060c08c8298ff06940cd8ed098f70a0416181f300be31fc14082d50116320463e8c831baa31ec6f74c838602459a640cfd11bd20dcc8278367081a2c1a63fc3031c56459c6e34c7d811638d47218c7b86e60694243823e872b0ea41ca83510de210320b6c0130da601b4002800708bd004e1b982c505ee44cc0b68013050505b61b981a502d931e62fe86a498ef12dc84d4c758ac2129a634c3cb08210a061408f68986b03f40a14c2786a2122a602c09d22621c42140c2811e952fe624f87b497170b8482642b1893613ac21542819d3a3c9c0f982bd05020a5413f90f10dce0364158818301410a061408e9c961b479c25342819c560ac479382811716371c5868b41829a3e92586c19b01c60af45a081f300be3e8c02780e3161a0a4405781811f4a1b16221856123821b140e44b4181863e8c5a08fa4973f126c2124b8b811e0ac40cd80e31e4e0af414080e9173e05145fc80630116017c73280fd02760d4424590db171645e25fcc1491f492e7e1588f270502066c071808b057a017c7d28bf90522459c0c08b9e97f307cc04582bd00be09fc3f4878914e218b42cf91a308fe183c3da8fa8973f2e7c3bd870f0aba07225cfc0e900c6023c5c5c47f01a20b847d484871f451f4614b87d096f70c941ba4b7786821d0c3b183ac96df15840e442ab81860e8a154c2ab05521a925a0c6ef08860ea48e088a10da52c3615d808b04fe1fa43978a710d7a468c25191c0949f1a942398fe491e300c411a41c7838e0ea41d0439787a210b2158c39705623c9c06f81f3057638ac14a827f21e21b9c3c948a380da00ec71548a183e643dc3f5c23d06a20e7a1cbc3971d8910760b6841d05050e5e15880df1e4e07cc04580eb0fd6051485881910522078c1d4839690bf415c11a485d8d7a01c242dc49d107f0f4421347eb81be07cc15d90b1052209fc39786bd23821f7e7d284431f451f3e2c982708a2b193c3a042b19e4e0a041588ec50fd607cc02f82bb011614546ce82950f1209fc3f4859f0e5e29c43168cbd047a0d443788da10346468c23f860f1bde1ed617086288a2b1f7c15d85151c561ed478442b19d8a1f3c1588dc71e4e1f7c41f82931e1120fe075814503e6022c1cb83a90322078a41ec3cb08251fae06c8e2a85630ac43e7c0e71f450ac679387eb05623b12361c0fd02750ac60f9805f0576022c1588d9d052a1e2413f859f0e5e43c48888cbd047a0d443788da1034603e40989179099a103c23f8de3085a0f241e886c300863772158c7df02ba417c07781f305760ab4158851507521e2413f81e30e5e060465e823d0ce21f3c2f385ef1c5623b447887d1223d1f3e28a82bb1e2e1f4472042b181161f3c1cb82951c150ab615886a305591fae79387eb1d891fb6081909a8fd707cc04580eb2162064414883970752078c0ae8dc68fd30aec450827e8fcf014407582a9032b065405747df84ca3e9a391c48b21c61c8a3ebc6bd23811f4e0f8803d04fe48d403647d1808207c404d918104fd1f3e045829303e20e5a3dac04103e209fc87886e70f691f1e1eb83d50cc91f160d3877a8f8301b486f87228f771a9c34a47b9857a1ea606c804105321ea23dac18701351ec636a913101391d661418a710eb11ebe09e86ed8cfe0da2140cf2700ea0a041a886ed1ee63a547a2836f858a0dcc0f982830e5e32f411e436786ce195c1b746ed9e963c9c15e807505020d440f9848b0e4229c414186ed1f010a7e02f829e8d83023436046ef80b61bba1cbc2bb072d1ea604391228f4f017c86c45b380d216ca16bc48905ad02ee15e80ba8f4b018488d44f189e213ca3d0c3d920b5117e162845e8f3f03846b746fd890a1bf23cec19d23ed1e6e0ce91ba8f2b120c9164793810e48f23c4c2c317f11e1e2218de68f031a5c829407180b601c2036c05b00d901ce02d807280df016c037416d811205b211ec05f0479027e043809e84ff022c13f416f811205ba209c0610825026e043809a88c70234231441180c2104220bc061082d1056030841482e302240b8424380be090a120c05f048104c602e813082670174099412f80ba04ba230c08d08c111960468464813b021c04e40a1810e0282141c08b05051dfe3ef87ae8e6b1fac39a46bb8fae1aea3bec7d70f351c763eb871c8ef71f9c8f047698fce1dfa3b3c7690ecd1d2e3b4874a8ef31f3c3e047758f9e1ee23b8c7cf0ef91db63e787b08c9f1fb4327475f8fda1eea3aec7ed0f691cfe3af87a88e671d7c3cf472d8ebe1e52395c7a70f8d1c9e3e2879c8e2b1f1438a46b78fd21ada38dc7e90ed91b1e3f4871a8c9f1f4c32745318f4214c200cc6c700311b0e36180188d77) (ReplayFast.packedGroup 6 0x212684c58f1a0f40b43434ce380ca338a682c5730b19340e61385f699ff1b343f04cfd990e408267dc5710aee2d5267cc4b709e91d663ac841085ff0bfc00c4ce380d213da45ec443087e39da232c42708c70f44265439f8dca0272141c04119c505a6169839e801b12342f982c701b6027436f91330ed2118c232800d002e22f40b4828299ef00ec04e4cf581260b640684cf3821642da678c6b70da933be3b183ae99db1b54898879299d701748834ce9852a07cc8c64ce780b200da672c5810cfa1992250c2bb05ea12848c64ce38532027c89082f899bb18bc17e4cdb893610aa65fc495197d336633c869099af0c743b24cd5893e40ea669c5710b15333e3ae87aa999b0c2c1e34ccb84460d3a664c6ab0d49331e25f8524998b197c2ca4cc38972132a660c6a718f132fe1ec84268f7f132c32a86908eff16243bf87be997702b415b4cb98d4e1a9265bc74b068132d632585888bbf177c2ca4cb38cfe0daa658c6b10ac932b635686a499571ab42b64ca586f61a92651c3ff0b35328607f81768eab1d5418e9172993f19fc09b836a993b07641e04c9b8cfe04dc2794c998d461a8431d4c9581061162649c6af06320f1a648c71b0f19323e35786a49917322c1a14c8d8afe15f401b4c8b8c921a22644c4b90a45321e8be83ae99070bbc14e4c8187fe132a63fc32506f131f60fc828898f702340458b40984f1f743df4b9f86160efa5a0c5730bf1293e16c83a6917b0234246877a9147023c07580d091431a8c23a47eba2ba453a3efd1310ee51f4e20982fb00e11f4601f843508261d6617d806e8e63151c25f85228e4704140bb471d8c0a11ea0bcc51f02f11b6e06280c30c4d1afe085817688bf412483681e8881b12fc2a08522876f03fc0c5817686df0f442758b9e821b05dc0bd810d0a4509fe898809e80273d2c00983b704fe0dba1eec0ad03310dbe5a08ec4854f14442a84281897214a213fce9d05023c9c13f918f0502004c79383b704fe03cc0f9814503c606041538e650de20d441b78f80854f03e40a582a684ff0b0c0f983b504fd0e562c2866484ff09fc7c042a788be3f4a13fc3730eb20e5211fc3dd07b61992059c383069d01ce04582c506e608fa009cf4b00260edc06a8e2b00260edc06e80b31e4e0a0413f8ec505a60ed485888a1054e3c24369803d0fbe01ca13fc013076e037479380b31d8a07cc858829104fe1cbc65e848b06a21bc42068f808a6f12dc26544d7832231f21dbc2811916371a0b6c3f50109004e0098f4a82c7194c347409986660d3a009cf270502004c04c8e9d02c6066c16983b702da381401d806d0da643dc91f848a88cf126c216416d82da0ede0b190ed01da023c0d3819b01720b4c16184d71dc601946428b8b09363b9c76f8edb0b4210e43d288bc838f111c213416382c6071c1db441d890a1dea1dbc8a30daa44c47158ec5007614da0e3c16302db0b4c16183b511421b4c4514163a1da0b0c0b186d303e644cc13f82910db21c5487b848b06a23b14076804f015e06040e34163a37a01b401f82d31e12185c131819702c60edc1d14163804e293a04cce9d00263c9c16181f3050205b40d280991c6a00ec03686d30daa44cc898828302c6027204cc1a518fe0b0c04c90b082db0a047938013083a0b0c0f9816d08ce0a0c1b98e35007601b436986d521ee44c424583510de23b4429bc1830139119e161808b00be1cbc53886bd197a468c03691c1117a11fc01f803b085e10242cf8e39107e38ea0b6c2811e4e004c7c082c303e6022c02f837302da0a0c0c0872f14e2185c35e8cbd234646f403691c1117a11fc01f842f0812167c789883f1e29107616181f308ce39c41b9816d0506060439786bd237a01b472a803b0839119e1618c810db60d4c7c0441d8c2e380204cc291054e1f4c78840139e4e0a040098e9d013203c46e340999b8e026420e82c30d7e060c762441d85860ed420e904f03021afa20ec3b50586119c3e8841d0a6d119e0c0815d03c502662338e2b0132066c1338ee48133018c169808f058607cc02f809903023b14161808b00be034423f871d075243aa26bc19b03463932233c4671c560ed40ad81eb0aa6018c16982c3008e021421788a10f16135a38ec2c303e6022c02f9155197a1faa26bc2d3011e034423f84a71f45119e732841d876a0b4c1cf83510e450266031808b011e459c068829108fe458a009cf27058607cc140809901e203b40798dab1baa36c46ce8c7f06e6060c009841c81333a7479381f30502135c04c84670e3a375422f80138026001436f809c8e3b0b0c35fc7d104c23c2229bc2611ca9119e16181f30302060c6d88ed100920dcc141872f22221c742338e4d01fa056413081251d6a0cfc0208297042d026616181f30e6214dc6ea837301320a0c6d0872f19061bc229bcf81058607cc1b9845f050603dc3978cbd0a6e309c35f4731858607cc0c08c7b1baa0dcc141872f0e6244443ad8467072a368463ec15703c531ee7c082c303e60dcc141872f0e6232f43ad8537072a413a29bc40d0915135e79382c303e6022c02f828118fa31ec63f8c871baa36746d883730132023c26b82831b4207243988a7100ca154c88491a302e211fc28885371bda419c0688de305aa12446f74c8799160a0263dcc7d1e4e0b0c0f98c7b1baa36741b980990506)) (q (ReplayFast.packedGroup 6 0x34f23c9c6af1b091e0606a8792804f009c3c0481987022062788c6a90e3d3c260288234800f16840034efd8112022c63f4ee7893e0b6c0684ee58d3e1efa771c5ef20913b8642b86f09db71954346419581d60652613cc270d113b4633085c69d8b18d467f868a9d7b198c1b647a585b61892003c0070f49090e0f982429d733e9c7de85f31ea13ad6337866b18d9387e33f867d085137d65fd860917f91e1e6de8df50f0e37e26dece1f1b793a7633f84eb06d93a6627190b49d2b018c0748b8a9d23438c0994e8f83de0b2411e4e8b89721492741c6650f8e39de2c180369ce31abc3204d3d879a118238cc5af1a7907fe0ff871889af03ac26b4ded8d5a37b2732c3d30995188e0fb82528c43188406786229abb014c0574c91887a010c24183cb192247446ae4c91887a010c06d84ff07d232442534e5f809a11340424e5d83ca1b5c0f1489b8cd215c444d86869b6336c43434d4b8b42352a72ac525229d3936290817c9c8706ac26c81309c8345f43454e3f85de0ec271dc69f08f938e63f0868a84ff1b5414c827e9c6b1b242554e2b83de08f2705c2772035380e0348e031c1638147cd409fa326027a70fc43b0872401a70cc1f30f4d384e10883471aa6163a705c43b1c0f10e47d54e0588863e6268fc67f1a3d1f0601d87c09c0701a40318dc51b9610dc6e446c78d8e1cea700c29921a137b62ff86a49bcf19b487d90869bc70a5414c8db29bbb36646da82971b7537563ed8743210d36f67f784431fe536e63428db18c9e1f62007c77722a241748aa800f026136ae32f865309e917263a183468b8b172432985c49b430a3c7a74d9f9f2a10d47cf4d9d8a4605f226dc64d0c92136a6c9c89b0d15363e30280ad08f936361e784609a33068c68c438d871a0dd26c4c5710b11361e6ad868a8fa708442c740179b063712003c017000e1f4a6c2c37d06260f1a6c1c439087e3e326c0c6d321de10423efc7df013935fe33c882a96ef0c8c5bb47d187961f426bec515068135ee6a985889af3208c6694d77a38a0be26b9c0cd00d201942a78d730a9935d6034806519f135ce25f84f49ae3372c0a48d9e9adf051c7654d6d9e7a3fd42d090149ad71d0c1a14d698af6171a6b3c6d90eee10e4208800900dd359615e87a68f4b1e9409a4d638346069484647618ec20eba6afc65f0cc608226aec3cb086610426a6c1ef1a970b2c09a485d894e21743c74047808e03a4042478388c20fa43b787829a7f41642134d3d893a109a696c2dd229134ae06280c30c550e6e0d682cd0735342602e81ab22f132de2608cb587c21992060c0c1017e0f4c02b80368c87055c09e42438586090a31fc63f0d3e190a398c4690e61230620280550b3522ce643868a914f1fac23c489d88b617d244dc7db0f5a162244ac4b710fb19fc33248778ae6162242cc67f09e50d161a2876d0b16191c325916f0d0d0d163a387e1068a192434348578cfe13ba424ccb506851dfe2b9877f0be9210e30485770be920ce1c28605015a0aca418c67510571aac34748278ae6162c411ccb70f65201e40387029033023c0498603045e0ad2403c08f01260c2c402c22305591c0e381880710b234f4405852d1009201e29588058502215a381c703105634f440f880502ce201c13b88c0900f024c0488e8e900b0a044564703900e1c0c45782810a56229a381c8050e0619dc44d4805900a203e299880f101302540488526900b2064404837f099a1aac69780c9018e0e9c2a783c103a2024c0488ea11f0e0dcc402812d1cb9206626680c901220a042a4880f10ee3a82407c8ad0a6a22ca404cd4d101e34f440481671032208a407c2811085201e40388271066203c40482811086059c40cc09301223a3c13b8848901f34fc4038827106619b4140880f103214b444e86b10d4a0dec1408831012a023c23d83e307fe342444f4819900e209c419880f0a5a209c140889d1032077c3fd82811a5a34ac286850510fa31dc44a4d2d818e0e9a40cc6a30d3e031c1d383c0901f0a0440780950126024440c82771d1e14647a54d0984223422422c1df078d20ce69e88450cda34f409090a31065209e04780910a5e352c4138d2d0a5e0a046ae48278502209c6aec52b101d209e14081210a561fec4188d5b206d20961158596900f0a04412852d0a56201c69e88269ab71f6c6acc74322e5355e2fe8d009aab162c6a9c76d0e8d34f61bf808f012234f26a6c8451a970a0429588428c33123430c872b22f10c7618e916a9a930a5c1498e1e9a8b1f6c3a1916a9a87381c14a8efc9a8315cc2c54d3f818e02541d380749a7b07640cc4d3b8ce6420a140c09501220a0269cc81d0a5a229a2d4c5a90cc934de0b38e989a6b0e0469a4877903e059c456484f909e0e2c43b4d3584460ad2690cd211d311b4633683570d121b443f24d2f8056050c69988ad1a5e14b440f4d33812a0244698c4bf0a5133b601d8ced00dd34be0158117027534b61bf81d1033134ae04980911d3e3d3c1b98f849a53023c0488198999b0df46664d2787f614da692c52d10ad348e33b87029a43389c0c18ec09a3f04dc25b84cb09e613d424d81c69a3b1a64103c205040e19920e3c3d1038d346e24683cf0b42105a68cc0f919d5345e0a581329a2b344c80085591dc1344e2aa85611dc5344623786a49a1f12742154d0d8096) (ReplayFast.packedGroup 6 0x4f41b64d739ae6338a8a2d1450a514806170862aa3ff126c21351fd97520e2c5b2487d866621f28fcc46b08e91ebe3d783668f3739a46e58f6d1e561e6c76451f78cfa032c33251d787162e925efc3d1066d24de49b8bdea0030db4084c1090cc93d7e33f90008223044401b4337866a0cdc01b40cb86723d7a033c0670196475a7afc33b006d3ac67af8fdf06e63ac2765cf2d1b9a3dbc735879b1d951b160a686c4a3e73eac7d28f2b1f0a3e6c6e58fb71d3e0b2c2d081a505ad47c633f84c3067619928f7c113006d47b60568478a3d704dc1b351e99f0a3db41d58ec8a3cb0e2c49251e392ae14d44a851e18202040c33251df818a07aa8edc33b06d1476619283231601475e03283a306cd47562638524a3a719a460e4d55842235528e8c49b08ad1fae3f584788b1b19b42c651c5a13e47128e7c6630995473633d85c2a39704ec27a51c9963624bc0968bb6a38f19b45b151c587ea426c25d91c50d3e11f423a819120a2159a8e2c56d0aca06448288476a37b09d48de51bf8d5233628dec45b0bf146ee06183a4a37309141b651b787a210a22fac5730be9463624c918ca36b09c4686826aa36704b473451b1a32e0d3a8d6c3e311353e1e3048f8695eb2a341088af48fd7125c3f550af8cea1aa48574c0b818a15424acc9590a0a302a8d5c4fd0a16252a8d2c6af06120f1a8cec67b0cca39de2c08e76a24b17f41fa84748e5f160c39750e387c6449271cc50512c535f671c858a8e9f17f43a74d058d5e438a2c6c2111afa12bc108832306821d1c3b68c970b19208e4118d04a3370bbc80e855f0761465e10d8229006d106e33e824d0b02106c2e350ad8cfe42b28cac5fd08f913062608ce49c731db471c50d181ce18bc16090d09b7319b46dc51918d0a40b46a045d38cea174c4154d7d864635f28c6c09523d5454e8a98c56a2eb08448ba518b88b611da8c4c3e30a6d461e331909aa30b0fbc26551838ae617da8c0c323211f0844413417382e618d266bd08f19ae0d0a380c7430e0145f624b8548a2f7126465a914e80331cfc00c5175864635e28b7c23f085945b6062854ea2d3042409f516588b611d28aec4c10cc9456622d83e308e91376258853509b9455e17786328f931d743e451538c1231328a6c69f078d177e2fd85de8e5f091c2e346bb83e21aec397918c88ab095c22a508d8bf642328a5c5e1045a1672681cd030d0d452683984eea28b125c2a75141a00e3bbc2ac900ea27b10942e2513b8cda19a45af51398afe08742cd51378aee18242fb51358cda19ac54b4cc589961a7c6624ed795c614d456d4ad39dae24042828ad29daf142c27e88fc926f142c27e8507126d34a605f81eb1a512f7e76b85050a1a2f7a76bc93b0a022522769ced31fb2158476b4ed38aae15547694ed59daa3f5c2ac8fdca2670bbc1d6512f859e0a22896c66b0cda2cc2895c67d049a15ec2e885c2a24f19341a150cb8cfa432a892c4af0995448e2e385c3093a1092890c4b7190120c62ed8830a23f176c823511da2ce114a88dc89b150d2dde177821116ed415682a8346a23308441a24c29809e02ba500cc290a5e2802614cc290a5a2832523d087148d445e8438b5497c713f42838be2a22b0c1c134510f8a5e314a732c3df1cc9442e29789a6988f19f42c18664986330c42958c46985b013c56ec0ed015d28165028c2d0a5a2842502c52b0a5e28124cec0a9080211f24cdc99b133a14b456e499b8a5614bc4cd510993b214ac4ed5107a03e132a882c5011815440e8168684a20315fc10e8596a1ff17ec2bd85cd0b2943e633d86649aab35541a34e838cfa3a0a3a7c6af0e9d1b2e36586869a0f341c43b4a018a5628026dcc3231b7143c613a8b40a1d7102c28086890fc21dd42d146718ce21452817c5710cd240ba872c3230ce2193a81dc60720761902871c319077d43866a98346a1bb467432250d98bc2191286ad1ab0c89433e33e836ca12b1a9c84a4e71863239c284ac6792129432e1268368a19319a434350c78c0e1902861c211216b0c8c1a04cb587be32d2851c6550a49428617282ae87c30f842c2508d8af617342cb5089893218aa841c2e10c8141fe280893c9dc33b8427b5079818a453a83ad17306860c8c5815069837e06ec4ac50658cf6172a7b9c37d1ee5416e34587db0e8645cc1a18323160d4156850868a9e8b3d144ee5053837e2372664c37d199115a61db8568981b141c2808c0ca09f0e2c67e504d9c06223a444ce03111141060188033051e033c8a7503f8d521a9281ec4c1006d40ee17283b0a06f465c34450198d5a15926d8c6ad2031309e2bb86691b61210e3348c27108514561918515210d40c6082817ca0330c3c3204e419c820ec280ac5c90fb5400626186649feb335c1d84fd38d5a15aa7e8c4991ce13ea661a815e98ff31fc7d3d08922d53e1e20585a29f0319ac56d4f7386160ada7b4c5d10b2d0fe61fc847c9eb31d2c1a144039baa4082118c4030462166a7a5c2270b393d160de892a8e1b1c341a34f3d8bba171278fc44904d93c6e18682b69e2f0b6c3134d678cda2a8a42ec0e110b91b1607086c480e7069403946ef81c21bba6a4c0e11acd350e6a48d4299bb039c66e453f81ba14fa16bc0e105ad02ee06f80ba9d2b023c74a4f15808244aa789c0db013936161698c368dfb039437e4d3d8902))) (q (q (ReplayFast.packedGroup 6 0x3b42953c0c707454a968a1905ea547060c0e452a1a34e49626ddc08f01261c0c1be830b173e1a7c1594b9f86fa2e7a6d9c24d0b8e19841b44d979b2e36cc14c8dba90c70dcc431529f997e11e265cc5ff19713d6643b8d070f6619247ac529d8cd6271a94dc033098a2e260bb8528938f440c43b49c5938e2e2429789c4938f14b429589c6a213281c2978c2e977b4424297852d17794a661fa847c8e3b0fbc235871ca52f11a42a18522a52b15fc10f8ca2a5270ffc6c752918702088c157528f86520d0a946c45b0be94a2e0778d0ca51308dc1345287a05a334a942c1810fbd07d60f781f506814a0e33690fb21694a06325834085f70bec41b4ca99952162293fc267078d1dae877876a8fbf036c3ef8836a4fb094c134522381c2488a643c66d190d478e8f18962a4f70c9413b83789a0715dc3048d02a1430e2c80d83ad04ea428228ec57324ee1a1a1efc3df0a3a453a93cd1e1006d49de3ed922f0fb149d625c9273994214a2938c5d10af6430630090c08b2f089c3018596a1bb03bc0f24f5f9ebe00da363c49f21b9085e01d887883e3037c15d81f1007a0a4c17a86c7042d072e2ac81ca817b016c06f82bb017949be25b867f026e13d2936c6970d4949ae90383d300e949a625b8c9aa4cf015c26552658942460a931c49f249d22162438884a4c31c848988f148b3b18042ce51d581fe4752753c19b0342067c753525f8592090292ec67b0e5e380c01b40078922001a92dc0d500e149660cf80e52409495e16d828ea4ab0934135464d8c9a137a929c37b078d494601e806ea49f0b843134d719ae205340a38e68a49b00c4092409b8076026a925c0f9026149268f08124a48f1c5c922c72d094d490e14a82bb05e940962c99024a4831354287523f807601ba1bbc32b06ed48f651a917314a948ee02c803707e64092250c1f105261282869c08b05760a4c869523985760bf291bc679212548d650588db038a277a76ac6a90ad92dbe0728b6e9da73b4c76a42a18c2e0a84104522d820a04f28fdc0ef03d5452624a83d90859428e8518bcd126a06f44f350a3a146284c0dd8962a14707140df88e298eb10dc63a4f698af63da2824c04704d11bae2ff86ea9aef037c6bb8070a08b07441bf8c9289531204254502580b208d2347c6770d25058e115868f069e1a8c35081630b2d1a3e32b86610d1e1a7c2cb4e3d84960342701c5810842171a6b7c5e52091338e7e68f771c7a0a1c14a8f56918b0dec04c48b98456026227cc3190d5e13e245ac5eb20911de62b9876d0ef248b42c548b1a0a2452244cc0591c35223e28d8e88911316847cf488581ce499a0bec18f02f921e602d91fa8b6b16d40e3483789120f3c20848038aae068429f43b987720ecc35247c19e560d4c7c240cd8522026a032c66b214d009606a87c0803722c441b80cd0cee006c08b880309fe226200dc885208a019403180250036057c09240cd916220dc46284fd10f222c441b88c50a0e033433d8ce30a9a330c1f188b9111e0fec44d88b4906f20dc4628e03111e17bc7da488784761692432ce6b1ade373241bc6670d121f6c3a18865106d221645888850a5622aa442d0a3110a20dc4438899246a200c81288890fb548d60328063004a48d40bb50a3819a22142a790a290f3380c43c8655213522263a18865a2e62192443ce03118a3b8c4474885910a19dc63b8888910b19ec701888518ee221a442c655099631dc1f18e0307fe226c442523583a2057a67fc63319fe1a1a919c6610ca60db2918c3250c9d48be3a18325224e193a678ccf100e10d56195838b06a948b68c1820b04ea0aba914c207051d05960f781651d1d35262418d4899bb0b0466e463f8bae18fa913c0ad0e3948961bd8c928837177420d51438bda1d3a118c6050461328e3008ca29e2b036478a464381fa190a30cc08d0c31358e0cd8d62853f09e414f400f80ba003a68dc5a11a36450c1205223887e00fc0374759828e352421c905d0f3a005400287589a33022468c4ff580964242188cff522e50c0e188830301a14886024808499970e04665521d88163e6a8d2c3810d490c2618491a50d46190290dc3852051321e6438686a1bb0b5461b50d5a1aa18ea412c57b10491ee67b68f0d1c5e1ee4795508987fe17ec35690dd0c7643fc8448474a297452c2fd85e122020ffc1f8811308f6413401b447b811e025423d5219812202542944d9f9b3e37e290bc139242b13d48ff84f2a4270c6c135520b82720db27afc0cb1ebd2026048809508ba20228fec1371936198c659463f860e187c31f51238cfa093489143f18afa0fc25bdc27716f5452e2fd84052295220e44185070a161fda441c7fd0a1a220a43dc5050a1a21ea8e9c36d06d609241d145bd8b7a19928bbc67d0b8d45768bb80749e8f030c0f54f41a3fa2f6a75ac67f22b9331e75a91d28dc334ac320429b84ee0a6a236c541198d02d637080b508d93c062058c229df30a4c1d64ef5855607aa711cf4f1eda0a547174e159a5618fa6a1cd431e82385414c8ef49c3702549054e0d9c1a3d1c71182971e01383670682930532386a706ce0d052a3be2908c17523a94736167828aa27b473489e437584ee0dd205ad0d7016a0a542f44f1380863c4a907c1f905194836082813a995f32bc0cc520b87a600da904c313056d481e8b08074a407) (ReplayFast.packedGroup 6 0xfde1fb85e71e95393e2f38e4ea36709341b351638cea1a42886c12b02521e12823c50523653dc62b885a28bb317648234f538cd249dc8644d79842235e2719cc3f02ce289a6dacc4102ce28a220bcf531c660a547b8423b98da31cc3048c70826736d46e0406d81aa00ec03686d30dee43bc043805b0356123c72184d9221a0054099823b082d37f63d7813a994b1ac46524dfb8116458a6f1cde31bf637f2206c4b90a8211b420683d30e4613c287cc57b21f14bfe07981eaa39713d407e91ca8e0304b438052fd8cf24bee2f28692a5f33adc72c81471b6d4bde16e8252a5eb0dec1a786570d214bce19587d4a5e31b343a3528184221eb43a192810b154bbe02e805b02a5394e7798f0506a6394a976c317078d1d6624187589df706740e44e5b9c3a161483e80210249393e1fb859c892f125c77d4bdf80d22f7a6f1c0971bf6393c14c8e5a9bbb025c6f18ddca5d708fc21252e98186078a96dc38b175d360667584831b01484e12290aca26f09dc89b503d820640f2891c37d0bfe49b2846cca11a6108be646822f25b51c060a78701210d409e11f84289e7b428c0f38ec89b670cdc90386649b2714ac5714d858ca2124a6b4d1030b1d32b62fe8cac99370e2c0dd8c86971712dc25d912291571abc2ff83130c891b6e02a88c48b9b06ec45940798b9a19ac334866d0cce22ac6178c09168a30e445686db12ae04dc1269027193613d485683670a8a1084065807900aa057c6c282688db72e2c36d4c97883e093479e46db8db630cc3358c090c8e46246c94b7b8d16053c36787e28db719b45a28669225630e22fbc3332159173633586690cda192433388ab185e30245a28c39115a17dc57186db187a325c84685cd21fe082c02c824d1ae608747018a75006e032c09c834106d61d041c48b7b1721327e7c48f5106e63a8a64bcae3186619a461c85d70d5a19248478a75061e17fc3224b8b8cd230e43368b45049a22b43358c091156199c2868bed083e177425b926719f204e492e46db987e19a461c866d168a09342fb8ae30c8e2e2c61986db0b5e177464f86631722325c2c487b30e9645ca64fc6070c8e2fb42fb8ae30cda2d143358c09215a255c28691190d1629d43ed87e10c0a1eb436685890c620f8c218843f08fa011c6e246db8cd230e43368b45049a19ac60486670db6171c6d9865f24c6215a36dc669187219b45a2824d0cce19ac6048e03115a22ac36d866324ce032a5c5c669187219b45a2824d115a19ac60488ab0cce15ec2e88d691c061b6c065822d04de01342cc46db8cd630243348c39083e2fb43368b45215a255c2868fb48c3b107c6b445f78cd230e42fb8c3f0c3a187c3368b45115a19ac60488ab0cce0ccc12685d706da380c09c8c85232e484a2fbc62d0cda2d1419988ad0cd230e43358c0911561b6c61e8c9f0bee2fb43358c090cd230e4456866d168a22ac333841f049a17741b485c71716197c27745f792ae14343348c390cda2d1430386470d161f6c3f087ad0f7a1b342fb863305ca10bc12692e7236a29d42e882931a8230ca64fc333026e42b464f85bf171613da973c381044602628b8c37b066623148b883be9df70f4c8a748a78d46229a70ec03300460492707cefb1c4a383c1498e1ca5cb1a7c35183bea5c714ac2968a12a5c3418c2a74e198caa198c1b54c9d8d620dfc64e4daf858638626b8cd711b5d4b7e34b91a4a5bb182431850c5a18a0e8a96dc6030b3547b634f84749ed318148f64f498cc2194c1b44d738c06089c7b4401b803635ca781c485035a1dea647c37f191d05f607f817c8023038c0084efb9df63d2414b8f029df70a6414a8efa883b039420e453d8ab214f296cc3d108494b5e3c784a6a5ab00fc21f92bc99d710e495e401185824552007c483033a052421b84d5001e0044675400f829210dc0ce84d5001d20f6241843110790c263578308a5a7067c96952bb87a24aea969c3ab0399437e86f8130a5a30d4c11e45bd8b76170433245b98b7216f2967c6dd0e5a1e7a8cfc1a1233d4b3601f885c98eb120c63a52cb81ba0534037400f801e104292fc3531d22497a399c6ff0e66143a964c023010931a62188c68a1bf437c8e052c789b21052962c0e110f104260838108a33f12148cf52c38c5e0be2960c19f057e1dea95fc08b058a4552673c7c719cd4af6070807087bf125c1ef4e1981163862835d06b04811e2614987888fd30b841d345ad8c5e1fa2255c0e7090e18bc25545a98b5a16a295dc4470e313f9e08b8ca09be30c6c3224de19be2378421c8fe69be310c421a8df0a573286c2968c32a56f14b44f352b58bfe0c3c9484ba197ae2e841c58b5ea5672d645e9838b1735479652e8a4b0716295a3f4c0e70fd1394648c91e51269392e31182729b5f3b246d7814b1c9537fe2b885a69bf737ec14b82931bfd37ee6fd82951ca132ce0658cb2a563051c0994ced81aa33b2957c0e1088612b48f3806e99d733ac00792ad802a10425c3cb8716760e2c5dd52ab896e43e2954c24d04e120963008824913f180444f5081a042420480d4d35811e024c69a489f87fe11ea409c89f0a5a204a452c8a50a5a206a404c697019220226ddc6a11a5136660638d9896f71d445bd4db59d82051c7304d99874e36ea6cbc6790d2536566cb8db51b2a0a4c6cc4db5852a0a5c6da4ed18cae)) (q (ReplayFast.packedGroup 6 0xcac788801b070a0e045b58ae106861d043a88db506ed2dae03387651786006c1c2838116d619b41c586870fb61d4c1bb89a702ce2b8a645c30f21b12dae3368b6a9787006c1c289be80cf019c1c2801b22152dae19587c291c70e8c169908280cf1a8403385370aca49bc1e8854511c631dc21348e380ce49bc29b83d1021e19fc6ba91a7096e0df434e8c47006e031c1d1824d23d50dc61d191fc80cf019c1b8801b070a0e0490c88e295c32b8429689a491ff232c29688fe91c7238c3eec7dd134d238e2a98b6b0b5716ac4714b6ba2e62dac514850d18ee27b25b5c74b0fca14b462080790d0d202e015812480cf006c1c280671a4a202a4dfcb910a5a274a033c9bf0cfe0e141c0837d00ce469c70e8125019603f48e949bf870a0e041be869d026e19fc8d385371aea4c7c8f88895024a322c06547658eca0df41c2801b1e22154c5e189bf0a5a2daa5e1c325256e2f0c03c87c299fb47fc6d5476587020df41c2899500361d92645c3d124dd16d60638137234e14dc93783d119150dc699083710d4215942b6854519fa0df400d838502f616d26f0ce1905ba37822dac1370cfe07748d385371aea49bc1e89053074603448f580930b6a3ac2990c37119fa04dc350856d03ba15942a2837d00ce469c29b926f07a2414c43480d0a0a7031c645c0cb191533f600d838507020df478886a1074215b40bd8cfd20a62bfc29689a8a0a72abc2018ba899fb06bc829910b071633f46da8ea4a2172d1487ec52d1379414e74f8f851966059c5e24cef8432089401b4cb3a642279a645c67f21fa32ca3b2c52d15690dc635085650d420dc42b645ab8a5a255a1b8c5ab00361a841be8381070a322c1b8852d17210dc697483a302f615141b8852d17890dc60d791a7024a41bc08083711d4a059c3b2871f18810dc625b84cb064a154c1c5852d168a19fc1b88cf90b6a175462080792149322e2d5801b07021f762968ae28b570e141c089a7070a1a8434e838113a60c942b28545096e132c8d38125068603f4080874b0fca1f743328cf90b5617543458a288b5716ac0e347dd8cce19dc3448a288ecb0ebc3b187650e861f746454cd781d6078a00dc6a10ad20e041c29219003619fc992866719ae2ba48ec87c299af0e041c292190036199c992910b0a5e274c63b89ed0a0e429a00dc4bf2652149490c837d070a0e04992801b214612fc70e872901fa040427a932b19de284c4d389d311c60c942858cd7214a0e24990866920a62882677d32d0a5e2e4c8b987430ec60ebc63b8389071647fc8298b5080370df41c0838524324ca46989325003633bc995c9e70a5e2f32677c381070a4cac50989a713a626f48b99321064a19b43a190a50aba33ba995c38126564cb62978ae8a65714bc5c98b5122e60e2c3a087430ea21d8c1bb8185075d006e25f84cb07a61a743508c7700354ca61c28ca0a64f12fc2795325945214bc62c532387160dda92fc1a924bd4c861c589bca63f19848e9531d9f063d8c3178f8aa6371afc3a28176a4331a8438f508d95ca267c0df8ab8a0a71a742de8370803712fc00d926f211a311c65f40ab81560492506c25d23320ab200dc4bf243215a400d92b092bb414c5e48a0d0376257246fc95f126206fc46f49d591a627540e289e88ad311b42a08568a633195c32e866324514c5e0838142a5bf19b459d52d18ce62d92963c66b18114ac60878119006d1e560cd8794873306b41cc4ce9857a33a286cc5fb21b14a8e16492d0a537123c963400f81ca003a92dc19d2561492e235929aa48703649214dff8cd237fa05ec08b017936362448d8c87ef18141fb51238d5e448a634c48318d148fe2a98078a1e7181496f47bb8bd61eea05ad0f3016948262fe84748dd7035491f431386261baa8fdc03b24b53c5e0ad91fa9c0719ec701449989323c5a663c683198d42462ff9090a3db062c0bd51a7896e499a0b1c5e502c545f632886590c42171c24e869720e6493c03a4ff580c63fd2800c33b2001434624390d0a1ef19ac875428381b20a0a68dc2cb1a3532be34e8cae8ddf0534377509186fa4822623c339188d3f462fe8fd09f4b1c1c23c4e4b9c9609c26cec4b7022e367266ec52122f920f602a90908f2b035c9514729824a015c66144ab8346492a209d1ed0ad9026e14a809a879f01740d49178836f07bc6a58729234e1684248883d1f221e5471781b7085e104c1e784aa8f2b07bc6a590f70da601046758dcb1f6a49841338f6c836f07bc6a58729234e168441e8f91036e12ae2388fa4836f07bc6a58729234e168498b8cbd0e7a1cb41658491079e48ac3ca8dcb1eda039c66e84ab20be1e9c0db8ec8a62f07bc6a58729234e1684043808d1c5e3e947d5883d08e23e423cac5a11a9a1ca48d387951b963af61338fb49c0303647004399859a0e6216dc2db18f9378632a8ebc9bbf005c6f0843b086e10cc6ef4017802e3e6298ac6a90ac9409e32986610cb2409a989c11f022639da97ac6ab25e9117e22f8fa8a0a7414c0de81c513c1414e829892ea6230bac3088632a61f17fc81a530d87164c1276dc5ef1db6426a385d09b0caa1c2a985c12d16f54c261bf831703aa0f1a92bc1f924ad115e2ee8458872f11641cb845699730e1465c53078bde41b2982c32b1a754c0e358856ca6030fb426552778af6328a7a5c4311ee1) (q (ReplayFast.packedGroup 6 0x4cc25bac5050a1a2dd2998c12326614d0e99f934189960fbc8fe533f897647f299ec5830b0247f231dc6ad0bfa18ea99dc6ad0c894ce62868be6a66f14b44a94e399c72304428589509c7313f471c53358a5e27ea603d09f180d4cce8629206a663045401b532f83c20c5c1de4bbf93ba14b45df532d823e462a993c333264e4cae07e836ca65340049015327a17a2312992c41f24dd4bb60f092eca643407c8c251f9a3f23eaa322c5fd0c894c7e0ef8caaa6270504734530b86f6341297dc541264d4bde2978bf289e313dc2788421197d4b6e1c283dca1e730041bbc37716fa2cb4195866d0f862b3a1bbc12116fa0ddc5fb89ed25b614bc29687db17e62fb43de86b1097243cc5318bfd04ee2d0408a845b17110dde596812116fa2d9c1bb87db25b50dde3a9837713da2ebc0c28c86908b1ac442252df83b24c0a96dc6870cda2cb25b3d2df161e4b7c96d8b66a5bf2df41c58b2c9ea715c47a952b78a5e24ea0cac1951959378e13b91828b1b15cc2c64d959bc6052c6ca52b1896e4672951d1d50e512de60dd8e3e938327042978b789b73116c5f8c277168127ae4f58bf086030c0418680d084db030c16f808504d92fd606281e2959b0c948474ac1959a23ec2828ac0927b2fd449e850517c12fae1f7803697bb449c6dc493997d624e42828bdc8ec30e2c0e2876126094a36103897ca4f30804134497d870a25f292ec5f1247709bc773826aa43309bc135804d1dcf03c40424b8b8cbe2e2a18ac317062927ae29789ea80c7018c7734e1f80c6387a262c0630989118e03184628b6b018c2da483d80c620f2677c06319dd47f603192b0a3ef018c989422f80c608ba81ec063207939de0318e76a33b018c8ce4db380c636ca673c06319cd22660318898a3df018c8fb4c8d80c6323218ac063062946c6031923aa20f018c883519780c64972181c06306050c2603183088d8f018c3634e1b80c6386a8c5c06323dd0cde03183368197018c06550bd80c6465a741c0631d0530de0318c3699eb018c67a48a380c6228a110c063044108ce031823281a3018c068403780c600da80fc063203d149e3de87b6821b0434293504d84ea0b9441950398c0e17d26b1c32b26460e2c3688d63075e03e40c2816f05ee14c280dc607251940261058f72832b17f480c856d0fd603ac0ca8d2500464142530c6051991296688c8a60812f025c8c5497d8c0a02b415a48eb8f96455a380ca5911d61c040dd897c9b6b018c8d84be59b6a2f927eac18b03c53f2e031808f006e407c8c24f8783221fb63f681248223018c08e81109df303f409e4109821204f2165c5771f0d001e165800687d30f2c1f44ef18a0a4c2a652c6011949018e031904c9daf082c03448b78d620dfc45b4ebf8c12455a75cc03b10b93ad61c58ef9203539d628281bb261533fe334860919fd131e2638e749d2f0f8c6614069870a02b430282b680c701a403183f508a139ce06e80df206d1f063e08e689c7b17fc8d24cd1898e39ca662c23b1fc5216e16c93189053070481b80df02a9178e2f183fb198a1a322e0c67725f5128e30584a30c6116fe32a90bc8b773f8c7ea85f31ea9092e12f824b084616fc12b825b1c7a023c414424b8b7e096c3838cd1048e092c04785bb0b824362125c24b04b601f42df825f04ae018c42d80d11053024c04a88289c3f0244068485b90b6125423b4e0f9dae2ba26cecef10ac24022668ccd100e9216e42d8e0f089201341e88427018a0564042485b88920f4412f8e1f1d2e383c38291b723fe109c65f885b019e094c0188d9d074e327c75c8ba49c1f3a5c224825b009a0f4412f825700c6383c06482472561383e1e885c10b7e109425b810f1d6a080401b8e1b0126023c414c2ad1c1e3ae44144eb599a249aa74bc44904b601341e88085017e031483084270b7e16ec12390d9001649aa70fc449009a387c042844907a209348db91ff24d1387e1e884491c3e013403180bf018a032c213842506d6093c2dd90391d69389675f8e2503063a5a20ac49108293d7e33592de9d6b3ad47af44c7898e13642698fc8898f3f2c26a8fdc898b131c2628036a3f33edc3178f6ca3d7181423e51d3890e18bc25650c981e60ed418f44a18cd218248648d03205e33fc3f084a10d9a039c3184d038cd2340a885c07d129b077407a45ad8a1a14044a641f383e616b286fc14b21bd3a460d483531d224a8a773c0931dcd1f1604487c4a107134c255400781aa001a659ccb313a5412e29a8be69a8b35143424cfd99fa412a775d0831dd615548a04e3d80c601f471e50d980c6012493c50838aae4502829c35f25ed3ac62f88fb48e03297c4758a3d0e0228ba1f5c3eb23f139be04582bb22a936d6266893717e213fc4a141b79f6e3c347d58f9b036e3caa6d5c6ad0c8a11e40768d2497cb24dc4a78be50a12303a6bac4d109a639ba6aec6570cc2170a692c4791aba11d203cc4bd0155019e640865f1945006e1c2801b00ce01e490c8a0494270c3c5094bc38a5a2b7a509c6a121b11d9625b84cb24de349493440798eca2f0c192801b142614bc3e1852d00f1284e03383851426019c00d83850a564422612ca090a5a30926b5c52d17d134961e891fe88c712dc937846325612dae1d890370ec619246b54ae1840e0ab23b2c06700360e141c0899a80cf019c3b28bc30716) (ReplayFast.packedGroup 6 0x2e9c6378ef1065609dc0c283788a33025c1fc858318ae14bc0908a2682ff1a0c2d684cb02fe43ca260c4b50f090ff60dd8ef1184109ee04b86830a320ff487985ad150604848e386870fb61d4c9b7827b0a5a13042c08c6f249646449bb820b238e1a1c3ed875326de14b4260827b0f7a492c637933124ea091c22d90f10411146604b91c70d0e1f6c3a983f90b06315c297812126dd130661d8bc116862e3c9ae8a7284f71ffc439881b109a326c43040978236025c1fe827a878310842e542ff918a086c36d903d0db60ccc33e824d06d24c9c73b842110ae498c832429d866619f41268369218a463c15583a301f6031c0c3427b866619f4126836d04f63be407e829d05fe0f0225fc6971a6612fc8ce43c1918a082c36d83330cfa093425b812107821ac42b484cb07c64ae46b4923f0a5a207c1f79326878312dc50084cb0d2e0a0474142ff8a0e14344b181210d6215a42d5429d918a483c126867d17fa224c5318b7d264e061c13b8e0304ca17a213dc3330cfa09341b4836d218a463c15583a3018e03ec77c8187866619f4126836d0272130485e40fba44209a204bc11b04f60ff42cf80fb012d04d63c284b509bd03ee34190f31ebe475c09a880701f62d845ac91910416048483889bd26ee492c2968b4481f71ac4982837b0d0a1f643a680fb174a25c460f832b1a760e2464e83bf0782289418280f30a5a034494b8c3c81f70dec34287e10d9a1f6c3de87530e6a128c0c389c7232215cc1f383e504160484838812306420cdc3ea924b137e263c1068c7b04ee2d041bc851908c203ec45482fe830f1ac460b896b150a2e6c096832b04ee1b441bc8389193a0efc50d82e5030e0a7209acf5f0d0a1f943b38623026a24645258b1f05de0eb471f812110eb06ec65941358d0a1f943b387d90e9a1f6c3de8a5d13fa271c8c8857318f60f9c09089d3126a21d45b981351775274e9ae8e3f13a606ec49251d78a0214344a8409787fa09ec49b8097209f0dec4038b3fa60a132c933811507de4d7a04bcf5f0d0a188c04b8b6113fb2f643f287670fb21d348eb8a5c812f271c1f181211986025a13dc11b04f60ff42c1c67b024212dc8d384cb022a472c20684210846160c1d0926b0f4e02fc69781e3010a35c43f7852d0ff51e9e5ef919c8b070dec4038bdf1b6909ee08d812107fa1a0c87987a70b3e160c140880704f5160e1fe868321e61e9c33d858314021a5c4fe8661066a4d9c235933094034b8c88449fda0e24aac10d934486b30d6450d45838b3e09ec2c086972556492c9bb427b977a09ec52082ef1d8a12945a845818b02160c99847a78a0e14344b143558a5614bc4fe42f38a5e262213dc66d0d0a1f943b387d90e9a1f8436687db0ea627145009081209e0e2c99183550946022c13c827b075a066c17987a68bf326cc2968b3e826b0cac97984b50269025e5de89c514021a2c3ed87d90f5a1cd43a987bd0e9a3c7c9b18a410ae621dc13b82ef07c617e404b829c948325e42978a40a6ef0cd49984c97866619f412683690836325c92782e101924c9c1d15375a21a054252eca5d14ae23cc9868a6ca3af0bbc8eb83ac8c9b04b43268d3aa6e747042408b0c87fb04841fe530586f6198c25e84bb1b690ff62ee83f5213e113c22c907322ce11da0bfc3fd07da177419b91ab0b06086c123817f041146ae1f693308b8b39dc2e24f1fa6ba4c8c1c5904f030a25fc98288c892b300ac9a245c5848e09ac1378209059e020418f417f82fe473478f85c48af3050482344b3a35625621acc52f189104d63a6812d1a760d640f782c9026a1c8435b85790966193a9b8cb4d0a5e26e29b7c9b91446262c4f18e0b139d4d7e19b8db4a2ff1ac48bf511d933e14bc5724e6186fa0c2c4224c2b941e14b461540ab87ea181484d84bd015611f270ace6102963702344ce150e961f94344866d0cd22d4a70ad16b216a2c0a6fdc5f31bf529365c18a4d21862bf2552caf315662a945188e0b152d2cd63348b34931f263c2968a748c7b17f463b83f5224a11f48a4911c8c474d7c5ac405180a2385220fc31904e609c431182df05ba18f21fcc67b083e044625b91ca816702cc10d8110823b02a41fc40b38166047419b536d9a0a18fc1d3536b8bea2f62487c1bb121d48f602a80368c3b19ec30e4e4587ea449484f8e44966b19ac3368b34a43f26d4630c52f16912e661138068955b100c91e8af3157a4d745564a8398c22d5c5418b9926ba2f422b5cc0b0ad538ce7198ba69c7b38f495a921f00e94da60238272a68312dc9a05367896e14a435f934aa6cb14bc5e35363936614bc5a3536187424acc7c2535f97a6318c5428b9b26bb09dc840535b87e6462a9acc0c5063d130e261921695cf14bc57353578456019a9aac4bd04594bde1f984ca898b13142914e7fa29211d2116c22d043a00da722d073089d15fe2be857f2661114e97b84528c3f2fd42b540259ae2478c7228df71cfe009475742518cfa187c12885c29c2b02bc30b8e14a5ef452423b5235a5ee27b290bc67f242d256e91a81bb037e256a9a9c57f23f933f62be8cfc83d303140f4489d8c7617f444e8daaa06f06ec81b489d8c0e22729a8c3ed23154d3e10382ae97df0fd464a463d8d5e4b9431e4be397c62fba9a6cef906d94d2e34b84b90cc94d269338036a68f006c15a53458b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x285c4c48e3f262241ec2b8902f081604b487b83e5041a084c0d984df0c1e13020a9c3c50bfe0c3c0a98a13044e17849b482b682a70ff459a86850fb61eb446d87ff11b60f1418785ff07fa2cd434190f302a61a244e486ad166a429c8528b0515fa192c47b49c98d5a2a7454f8a970ae623de86390f68d132bcc8538b0682a70f1446d83fd166a1a143ec874d13fe232c0a9820b23221a245548ad515724c34481415388061a143ed830f0bfe1f8c36787e10eea1eb44e485770b4a08dc134806b008e0ab413a89f32102054c47b49f3957242ac43b4153837617341a981528b4b1ab486385a493932aec4828c9b1555232e465882511b227cc4ee930d1391232e4cc899511964c344c949ff8d0a1f6c3a18a8e91b70f14111838107fa4ad418787050bfe412415b4819941627d446d84dd13fd18fe2ff830f0d5a0e8471e864089b7278c0e28a0e878b206452e822707fa2cd434287e30d9e1f643cb87e10eea18fc5568ab50aee2a645958b1d154226e459c89171096102c87585cd214e06ec85284db0c260e6c30a814f10520f146844ab5953e429c5824aad955a100c57b4aad844e1a143f087751532100c5784a998aee340c3048cff04ea169417282ad046e412240cca5d080b089c40c8381045e0fcc2028337069d08be08a8123045d2a3e8438af295072d5c5a98b5505962cca539c4cb1b3e12ec214481b903641a47a28bc694bb0ff4523c6831d6128b61f18a2788520f6c2654a0997a20b2c5da49fd942e259c5e78c9b172d274e3048f4b25b926c62bd8cfc931f1ab4320495981ce474a487c66b25a1026e06a809a8a7b121429e475981ca31d20e5c0e50395187606e87588b9f173c30e48e585a64322466c35d262d22a602e910c914b0a44671416580be059244ec05b19e1220e21c8d8090eb038c960441d8342107229ec1a10a7921ce280929c839706840e5422f903208ba165c66f0595201688c8573147e28e4335922e87fb20141fe485791ca382c47b47a78fb61ef43d685730c1b21dc6a083e30aeb082c41043fd8f4e49c4306857507fa100c5ac868b0fb61d0c1a1864b20aa082c6c384030f7a1eb443b911907c628e4410c97d237a489a306c097157e1a0c87985750d161f6c3d688210c1a3502410c09715d918362ba80970d161f943b387e30d9e1f8436687db0f7a1d4c3d6887718f60f940228821154a215c550882d145623d42519157203a083483d860d087e4dd242bc68b0fb61d0c556885711ee4d7447248578fc61b3c3ec874d0fc21b34986812d145a0544426c43f2039208634587db0f5a15d443b83e31b1e0ff22bac0970c7d0f961f285750b11206e4ee88d9038a28221fec3fd100b17747da47858c7614bc487463b9362071446643fd812e1a0c3c283fd03ce3ed476485d70ba243cc34587db0f5a18ec40284030da24d8a1fed27110361e141fe85d7109a1a2c3ed87bd08062084599866b214a192c44e484d812e1e1440d91350d0a1f6c3de83fd0bae2bb4410c57311390ff640d87850d0643cc04b868b0fca1d9c1fe84030da22d5c5218911162e2de44d946d18d161f943b387e10d9a1f6c3de87ad2232350443b8c7b041e292451d88e712f2208451f821507ca128c83d85cd03761b42412c68b0fb61d0c2b98bdc87fb1a2c3f2876707fa207e54a8aa1145623d45bc899087fb1a2c3f28767134e2afc48483fd037638fc51b48058d161f6c3a188049037025c57987850d161f6c3a19271100b291c88c91168f0b35cc04b8785100918ee31d8af2900b1a2c3ed87ad0fff079c764863f0c76100c6c389a90a5e2c023d3c5d71f691e166b980970d161f6c3d687430c7e1e142018d8720ea26a443b83e30a5a330c57f47858c7e154c89a868b0fca1d9c3ed87530f5a0e849b08f8510ee32cc1f1852d19862a9c55a8d6315311b465b58b7b057e4432322cbc3133d18fe82d8af28c77423443b8e971335188e7ca8f9f08623eba2f4caf308062c6c48a9037136d1466091830b0a31172e30280a71e3516b68c293308b573f346ed84351f890f0633d866107820cda28cc2230d72466428c458392e228945b08bd919362e922b4c52d13991466665822304d2011c042880501864c6204bc097097f181469a82ff99960a76091817f8cc6461419b4097812e17444124097812e175c0bf829d0632489495292a8853b05fc04b83330cfa09341b4863f074505fe08d817e84f714bc659417f812e05fc1bd936c832b46ac265417f82fe025c3418195053a43cc09085d71ebe475c34287e50ece1f6c3de86ad0bfa18ec6d586450c0e116c172827b26d6188a13dc3b104f60eb214ec1210d5a32ac84f856517ea15420cac6ad0cf612dc09085690742472c8398075032906160438e0082ff04840bf80970bae06140f390a31ddd0616722893682ff025c2eb83f90d0643cc0bf818484f721d47284185896e19ec6c584cb24ce04548e58d570f4d05fe1d083f9096e19ec441850d0996499c7288115239635843d340978236025c0bf867d066609341b6818501fa0ccc33e824d06da3be436d8121097e229417f418582fe0ccc33e824d06d20db48628185027a4ca40188958830b325c14e417f8a3209ec403930506f6025c8e3817f0d0a1f6c3a981150242289c29681850b062d0a0c2c18512e5160e9258581a6ee36d20c2ca8f1842) (ReplayFast.packedGroup 6 0x5c09481ad0fb60f0c3f287670e861f6440f83910aee136c89392310a62243416589168a630ffc59a86850fc61b3c3f086cd0fb61d0c0dd834702aa082c65190271b062c2480e8a3889b72cd434287e10eea1b4454143c3966a1a143f186cf0fc21dd43ed874315e62d6c48a8b1b166e2ca485281bb08160d1c2f481550c96169c10582e500d64a220d6cb3512f226444d789b5136e26b40d69119081615dc4d985a70b4617ec2f0888902cb0fc42144129802e0ff459a86850fc21dd409481650786136c2018ab10a6214bc2f09089156d14c65598abb05962af226dc3c307fa2cd43428017025205943f0877509b6079c7da8ec90bc2256c0df81bb129224ec165895e89b70f0c1fe8b350d0a054c00b812902ca136c38084dd0fc21b34298893f1d7e2502298c7e50ece1f6c3a19087037638fc56544db878604a40a9801707fa2cd40b284dd0d0a1f843ba84db0a6215dc1e2853b920e0b2c47e45318806241226dc6850fca1d9c3f087750fb61d0c84381bb09b6144c71f8ef115b1144e51882cb1469136e5778e3f14650f0e00b83c30983100c55f43c387fa2cd434287db002e04a40b287ad0982079c1e144c18252054c00b83fd166a1a143ed874302ca1f943b387e30d9e1ef43d684c1148e17f426d8909104a25aa26dc5770d0a1f943b387e30d9e1f843ba81bb0b9a0ec417285a506a6053a260c4db0c5a1304482882512c913068438a3315d613046a044db880628cc5778b79120905962018af28253005c0948403132904a61fe8b350d0a054c00b8a2502ca1f84094851303ce3ed476485e113aa1a2426d88de8a270ff459a8685002e28940b285770a260f144cb451382520ff459a8685002e28940a981650aee1f8434483c5134613762f09088878b1f6c3a187d9224e43920b2c403134104a61fe8b350d0a1f6400b8a250e9a232a00bd357002d0066651889f0afd005e1fe8017003204a4630852f26c614b444d8e97167904a61bb81e7135e26d44d989ab0c76226c2058a2d1db900661bb801700320ff459a86850fb21e5c3ed816502524d943d6887707c6330c5de412993b604a44ee89d711a2137444d8e9713b1059600b801903ce054c1fe8b350d0a1f6c3d6816507870f0c40d8ec8878721dc29783e30a5a330c6018e7512a5059659a8a1b0d0a1f6c3d6887707c6330c34287d90e9a1f6c3a98f1f138904a64fa8a1510323a5c439401983ce2574764401782a60ff459a86850fb61eb400c8b61025205945878b1716322c4443b840b07c6465400b920882cb2cd43428b6102ca1f943b387db0f7a1eb41e183770aee1ab41e28911166617f40dd903b21ed0f1643b83e3078a239c9048db912150f1635681bb07620b942fe9209203619021e1c913174217320b2cb350d0a1f6c3de8979136a26cc44d85fd07c626a46dc847482532cd434287e10d9a1dd43ed87ad0d0617c41bb8a8310ee06b40948b1913a62c72094cb350d0a1f843ba86cd0fb61eb443b83e707ca1ef463d8d410fca1d9c296839113a62ce448b8b430816173425c92971bfe10ac0a08165025239ea1c8ca4512262de45ae41ad937226bc16589b48033054c1fe83c5003206b45e98b350d0a1f6c3d6887707c61ef409185fd232a4824057845b01da40e44c74017808e1c1c00b41ad86ee2cd434287db035a1d4c1c883c309c323b4705891e8787326c5cd4391966a1a143ed87d90e9a1f8c36787e50ece06b427087bd0ea61eb46a0887707ca0f8c2968f1f0722247448d84b9252e4654205842b008e005a1c8cc7b037617341d892ef07220e3c1e191e489c31d4c2708a811c162e52270c62d0f7a1d4c3d68d411e3e294449084c1837617341d892ef07220e3c1768293168218648c141ad93ce2cd434287db035a0ddc34287db0ea613044648e0b119d130634287d90f2e1d343ed85770aa61d4c78f89c3081604b487b864d09c2137c30983910a2614ec3d18530835b1d4c4c38e0b139500662a98b350d0a1f8436687750fb61eb41bb84c10ffe2f5c50488770032274c49840198aee1a143ec87970e9a1f8436687750fb61ef43d68d4110ee31ec1f283e713a621c45dc8a5b0a5a102c09690eb041a193427084df0c2606b429d84b500311ffe1bb8b350d0a1f643a687e10d9a1f6c3a98f1f0ffe205440b88ed1d7e25a240bc6850fc21b343ba87db0f5a21dc4e98972902b2cd434287db0a5a0ddc3f287670fc61b3c3f086cd0eea1ef43d681bb0b9a0ec49778391071e205463287e50ece1f843ba82cb1c7e29a240acd4110ee31ec1f289d314aa0f0e17682931682460c24683c28fff2cd434287d90e9a1f6c3a98f1f0fca1d9c3f186cf0fc21b343d6892103761ffc5408e3f18b91ffe43b8ef102aa29ac4268c1a89832cd434287db0f7a13044bd89dd13be278c89b84a089832cd434287e114421304344c6cd0eea1824165915712fd130634287db0ea64dba1e2c15307fa2cd434287d90f2e0f142608bad176e2f545e791c90816226c27083e30a6646548588fd289832cd434284c10fca1d9c3ed87530d1225b44778967205e3ad44914689993606ec7788b8489831f643a689e111ba27dc98689cc878b054c1fe8b350d0a1f943b38377078a2f644b88c9b0376294c71f8ba2878b1a143f287670fb21e5c3f086cd0fb61eb44f08a2311ba205440b8a1d13ee)) (q (ReplayFast.packedGroup 6 0x1f6c3de87ad0a6235042b9857482a30fd434287db0f7a1eb42048577078a100c56a4129825202c209ac0b1238a005a058c017016204be2f38fb48163005c1fe8b35016204d409781510362427c5df41b18d0a1f6c3d6887707c6350402287bd18f61f843ba82ed047a15dc21787e30d9e132c0a08cc3095e4bcc25081b9036214b449341b991a2278c09681c282a3275c296909f176104be0a883fd002e02c409a8b35037204bc34287e10d9a05040f8852d1cea427c4aa41f1930a236475f812d1432070e2f68e8083731a143f086cd037207042ce41b98d0a06e43ed41c18bda18f20dcc7ad10ee0f8c2bb84cb095e4bcc0d941b5933214b456841b38f5a21dc1f18cc303e906b68438ad482a30ff400b80b1026a06b459a86850fc61b3c08a813f036607040da89dd125604b49b28223067e18fc72b8bd11a0633fc0f88150836b10bc59a86850fb61ef43d68d4110ee31ec0228239036a23442978928836b1a143f0877505da08f43f186cf036a06c60968ef102a206c40dc8878836b04b44ed8ef102a2070c0da887884731eb443b83e30aee2cd431f84cb095e4bcc2508b7083832cd434287db13ae2ed40e0852f176507063d6887707c615dc31f84cb177212bc97984a08367088c1c08b350d0a1f843ba823d0fca1d9c3ed875304720bb409781b30c0a428448f41b3822a04fc34287e30d9e04b42178e571de205440dd81b3038200f44088878825f2cd409742ed8aee184c20785a2825f1a143ed87ad1a8221dc02283e30f7a31ec2bb842f0996330c25792f3184e0cbc196812f123a14b44674239966a1a1411c87da847b15dc30a8886847315dc3d68b35182e21dc1f184cb198612bc97981f596fe14b44e141ad8156005a09ac9fd016215c41fe8b350d0a1f6c44d83e30996330c25792f30ad22e32097c6850fc61b3c3ec8797025a3bc426f815103820f2c44e40b187fa30740588579125902c61fe8b350d0a1f6c3ec874d016230740d687ad166a15cc43b83e3099612bc97989211cea272a058c0b117a9005e00b83fd166a1a143f086cd0eea04d40978b0f164e2ca41bb81f5147a3afc8a58b2a83eb089c8a58a99165504be09a801707fa2cd434287e10eea169411c8391025e07d458882cb08160c9c58e41f587fa2cd434287e10eea005c09a85a504720e4409782f90d9a0f0c2058327026a08e41c8857707fa2cd434287e10eea1b3400b85a5025e0be41e1840b0b4e43dc30a839b0fb61d0c0fa823d0e4a1d6c86d86130596292442582ec878728fc75f914b16710e6e54b82cb08162a84193c5fb0bc20fc42148f9e85f32cd4113914b15322d8a097cb350d0a04bc17c83271476446458b43278aee2cd434287e10eea0c9c20585a70fb61d0c3ec90f70c2618540fa823d0e4a436c3ad8805108e290c176d0f708161a143ec87970fb61d0c893922f213a137c684839b05da1b2a193cb33223228fa17cc5770fc21dd43ed87ad152e20bc4168a9d1456102c87b8d4107ca083410985a70c2a2a4c11e87210d6e12d419887d4825f15dc59a86850fc21dd43ed87bd0f5a0f0c31683e705f204bc58f42f987c646dc43b921d166504be14885770fb21e5c3f087750fb61d0c89387d524620ca419384c1081643dc84e85a709be18540d5823d0e4a32f482e875b0e7a04bc1cd86cb1166070417c44c18f7a1eb459984038aea35021f3c7bd0f5a183454e43c38c1a2a0a1c8c13516c108e609a83fd16bd04d600b8135024208e42018ab084730ff400b83c3026a048459a86850a7608e41bb914b0aee1f8436683c5145e3afc5654239966a27fa09ac017026a048426041538aee0f145594135802e04d48a585a502a60e442bb83c307fa2cd43428239078a1f843ba82cb15ed08e62bb8b350d0a1f841e286cd0eea2b6475f8512826b16940a983910aee0f0c1fe8b350d0a1f643a687e10eea1f6c3a18619081643dc2d386130c2a017c11c8135210e240c9868aa8826b1a143ec87970fb61ef43a987ad10ee31ec1f2882510ae0f9c778812d0366070409a46198fb61d4c3a185e914d22b547058a4c8bd3209455245a58242005a2ceca691d7e30522bfc6850fb21d343ed8753081214c44128857261a2aaa298c40315d50f0e1e18531002d14ee6ea8ac88a634a4c1bb44db88062aea1e1c01707fa2cd434287db0f5a054c09083c3061e452c6ea84db0af2242226dcad51dae3502204cad7104a304a1e1c3fd166a1a143ed87e10eea005c0a981210e860e441e1853b216a082c54c897287870e441fe801702a6048459a86850d06102426d812d07864a4c2f844db8aee0f1456c44099a06413467f43c3828239b21c8c3fd166a1a1400b81211baa2bc20d6c96518264c345ca4153802e04a61fe8b350d0a1f6c3a18121151d02c660c896d261a2e7200bc3fd166a1a143f087750fb61d0c0a98017025206b41e180b1161e2a5451d8b19162244641658347162e2c7410583ff046f17842ce40b182522cb41fe801702a604a459a86850fc21dd40d683c3072202c42f08fb4816314bc058891111ce446447a40b1966a1a143ed87e50ece1f8c36787e10eea1d0c0dd85cd07620b9415f84db251e42941a3882902aa053c325820b00d606a413482370a62169c2058409108202c2298ca4522322d4a26dca9b0bfa27221c8c3fd166a1a143f0877502a6) (ReplayFast.packedGroup 6 0x341c6f3815107c60cac6618220847308e400b866d0d0e1f6c3a189c7210e0f8c66181170fb908e66f38aec845f1ef44104221932614b455341f5817e031c18f41f1913e4a5499f8c808387180444f83ff190244e499f41b9a29211420d9c11b002d05462b9858921c6193a097c5731951027e08b8017813e25c40a880170a1a027c5fe853707c60fe4693812e82a3005c2828c1f013f027c48c8151002e143404f81b318ee2cb20d9c50d0a0a26bc590852d213e2cba0a8c017013e1414286850b02a206e489081b283732cc46938b2282a3005c090809f0a1a054429b83e3036a31dc59241b59eb22a8a0a8c5050a1a142c0a881b3a38a2c820a8cb4716622c8c1fc8537235a2d2209ac20b1c9d027e00b809f026a06cc89081b526ae05420dac66d0d0e1f6c3a183fb0996040c25d81c3113e08820d9c135013e005c090823d238a44840a8c151035b4a0c105806682a323f428088fa826b027c0da866d02a21a1c3ed87ad0ea604d425b84cb07c621dc2704135813e19b400b81b3026a0b440f881b8826b005c04f81b3035a19b417686870fb61eb409a820b1a8225aa09ad09b0cc60fd409a41ad8cda1a1c3ed87430d0606b428081c311a607c449e41c3a13e421c47f41b382a2027c0da8121036506e683f894a836719b434387db0ea6379c42b4151813e24ac04f81b511d219b48c088f90242234468383e30a5a330c493409f813e448400b815103ea2dd400b81b50a0a142c04f815103ea06cc33686870fca1d9c3ed874307f6132c66190870cbe040c25d85df238a06e40e1822f037614b471f8c06845f2034110c2210031070e532852d12fd06e64cc8ad916f228c20d9d1211701054604f80170a1a14140a88d27175d05463368bab07f6330c5d886870fb61d0c8438ab3024214b44eb409f802e143404f8c7706ed027e00b866d04721a1c3ed8505036a027c3a98150813f005c04f81210cda08e434387db03ea14140d9409f8cda1a1c3ed87430f5a06e429b83e310ee027a0dcc0170a1a14140da86830372297c560858d17c106e600b81b90a0a47140d641b98386005a0dac1b5080a06e20f8c6831a0e0f8c2968cc3127214044a341b9845e07c44b5822f0cda06e4683832b07c614b4661891c83e308bc0f8866d11b206e419588ce85db12cc68383e319860bb4297933685db235c27e88d4845f005c28681b505da07d417c822f16f90be600b850d06ee31dc17c80170a0a305c176801703ea14143368d0707c614b46618b7e85f30bb400b81f50a0a07c463b89c285db06d42028239802e14341bb8c77002e14143368bb503720cac5b4422f87f608ba0dac1f1002e06d433686870fb61eb46f380ab11f6140447e8537224208e2168c8d50a02234a0dac0170a1a14140f8866d0d061a1c3ed8743036a44841fb9087158106d633686870fb61d0c3d681ad0a6e0f8c43b908701562b1a0d6c66d0d0e1f6c3a181ad1a0e0f8c6619087036907c609081f10cda1a1c3ed8743210e242211ec66d0d0e1f6c3d68de712022b4c28384b711f6132c1fd823987c621dc48141f58cda1a1c3ec874d06560e2c1ab8149190d07c694980170a1a1a0c0e191c521e5070e285866d0d0e1f6c3a187ad038612dc26583e3210e21dc57241c38cda1a1c3ed8743210e2b4a0dcc6870fb615cc68390e30fa906c657389a282ab2234922925882a7047c089889f191901c61f18848802f01c45b0801722421a2c3ed87ad0a6e0f8c43b9360825f31ac44d8c6282530f2c441407180e2160c090866d13fe01c60389121002d02c625292dc80e302c400b90210fb61eb409080710a6e0f8c43b8c77025101c600b80b1024201c41ac4129881a4ae2058c0170cda1a143ed8743013e01c633686850fb61eb4038409fa10e2bb2038d18910ed01961688252802f005c097806516c2019400b809f00e20fd466185f880e3027c03880b100ca005c1fe8b350d0a1f6c3d68d4110ee082c1f181290996198c09ac34f0257132c35088a107be1592094cb350d0a1f6c3d68d410fca1d9c3f086cd0f7a487c0948a410f0a3afc1d882931682116c892937082530e041488b350d0a1f6c3d688771a820114105842f0fca1d9c3f186cf0f7a1f843c2860507620ebc17282bf0d721de413a8609168235dc22d8155224a245a04fc12100e302c40328017085e0ff459a86850fca1d9c3f186cf0fc21dd43ed8743025201c454e89b3108e24445998b530376173441482ed076205541a3814f057e00f4095887880e304a40588065002e10bc1fe8b350d0a1f943b387db0f5a350443b804507c6132c7da84bd024a02ac2f68049009e207c6e58e2f223239cc04f8070825302c4032801707fa2cd434287e10d9a1f6c3a187d9026a04a44028fb5153e28ac2f68ebf154104d659a8a9d16a633ec8939231160504a61fe8b350f4e1a12058c06507fa2cd434287db0f5a2c6c58b887707c602c409089ab198614b458940b1952a429c57d4065802e04bc0588121025204d41fe8b350d0a136c0a981b1157201945b641b1904a2afa09ac129176e15e4497412981620ff459a86850fb61d4c0948135036204842bf85770fb61d4c1e2857910ad06c60a881210bd105465348e0b170504d609481350162005c1fe8b3502420fd40a886850fb61ef43d681b10aee0f14201890315ca071477841b18d0a))) (q (q (ReplayFast.packedGroup 6 0xf069909330877f0c7c93e43b183ce05046b84389885a11421bdd24b101200da19bc23b1f750a7e08d829e84c7098c03a433583563a8213ecc9d235e22da115c54b0455098e310800b04c6098413e42dd8bde35fa14fd04f053e13841d8834b01660fd484d84050caa196c32f84bb01924ca4216825908a90a7e63b80b2850f182462f4233a28a1492115c0b51f6507ce2958c54828f373c76681471cd9061e61c8535183902d662c8c410a6a308a059c0b30cba1a641df907104c2417c92940b3877e02d4266837b075208cc0598351118a1b6c199867f04c2095c82f83bd0bee0db41c48047010a099409c92e7043602fc06280d31b6a339c14381870f6a08fc65b822b053e13047ab8f371fee3ddc45281f2853f0b7463484310ee614ec5fe8a711ec23cfc7bd8e47053e33a216ecf351fca346c7f4422ba01a3ce47fe8d1b1fdd02ce119822b0236201c0598023077e417c04280c3062e0e9c1de4233a44a417c1df422b85ba0efc05a837b100e42ec11582330cae198419a905f21b20cdc0ac84f50bf6166c2cc869f24fd0cde82f8049010a0fcc18b914d0b350b7616e83bf06f6088c185905f078e0ef434f9291078a172c67a42dd816a0efc16e826508da086c130804b0e060dec82f903d078e1a7c19b811b0cf60214062846521e617e43114337877e0b740258703016a086c1a5837b26621f1c65b84da85bb02d46918703077e417c1e0833704d60ef416e83a6866f1c0c1e09071077e012419b86570cc6459c05a80f104b6021470181590c3213d21e0d071077e012482f80b504be099c2f883c10fd20ef220bc53b082e298a236c67710550efe090837b077e19741a7822306f6184c35883bf0cba0d3c2e9863b0a4d0efe309837b195a413c46280b50cfe0ccc309863b077e0db40fb86db049a14dc08a8cf90f8e34fa1dfc37b0d620efc05a8ca108da0f1c0f08845118a19fc1998f1102720d7c25b8537112a415c6738591236a15fc69c463b816a413c33f86130d6218ec1da91708c774c0c3094619997e17ec23b4613816e02d46918613209e0dec45c88c5043602d419986db112a0f842c283ef09b5184e82788c5016a061c04a92750c25185e11d8fbc89b711d423b869f0c0a136c8664613812e2812306c6210c190d4e7338f8306a63ca2306c53b1f7917ee02b8bde8bbf3f5c21f8fc2886b0f44830441f8bbe107c21a843f1f8d177e7e08dd108723efa2e6ce7d117a368a2bcc28b041102d609080b48a330314692441f9ba610c46eb40b5823602d424680bf0809103e04a83d326610ec6462904e875f100c2ef40b58a3202d446290710e060cd499883ef076202d620f930b063208a428c837b075e103c05780b5195915d62e68db6883f107c2648115075e0164358821b11322e241f7856520b21542270c24d0af1107e1d785190996107c3819304883f1ac426586550d22197c32d834b022a048c08d932903ee407c2ba8ca5083e224c6cf837709c1174e30b90cc883f17c412c8578875f0ebc83883350a322314381933107de0ec41d7c11b06f60ebc357841f081a1bec63c441f875e174c2f5841e875f046c30983af081a08ac2f885fb1bf218348db8dbc8c2b103475846138c2a184c954904e8c27046c12c86128c2b046c12a86138af2413a206c40d17c9146608d85188c1b2f94310853b202517ee66185fb081a29ca2fdcbe50ad2152c80745f987de3404998440d926e10320a5cf2b029639622fad2c510f2035471645e98e0e377a2efcf9b1c0e372a2e6cf2508723ca220fcd7f083d169606b90e880db01b47d9459d9ece3d9421a8dbe8b1b4adc4694583818607922bfc683012e17c22bcc3330aef19f49a64575847e4164975456997da412c5f9453b9bea2ffa298c0dd0399149e05a83be8a27126c96c44e19002140c44b44db95ba11da260cff71fd617cc7ab44bd8df21bcc21886f489433ebc6e7843f1f2912360918084881f1ac4976440d881a142427d894e881b25842818c0e88133ec47d185f31e9910161bd8b3e8807100c6e484371b89100e21d8e0487fb404c7bc862f200d0bb617688ed12ca247c293913687f7253c60781bd13f10fe60968b4e87e317c47de43e78c1228821e5c54f078b033c1d343c3812a11da1d8d1cf20e10ebe35586910caa4bd484c84cb100e086c1f79330873719fc09b92fa8723215428287f2871b3234065889486ef21ec3fc85010fed0d6660585668443020c110435797ee14344b5432f8f5a1ef443b91590be904ae1fa812a865b0a0440942ed92d20b2c4b242cf99ca39dc8f7427980d225f4167922884732d048c183cd091a1e0a0dac0691066363c7b481f911324844820409f84f20e3200bc09f16c208e400b811b013e2d6404f82ed0a6e0f8c0da4327a16215b2176cf5f013e005c08b86871a0e1f6c3ec83e30f5a330c0a889bf064a2a8a110cc9508a218142ee8e7e8367227c651810f0232323204fc1b3013e379c579409f8442448400b8221013e046c176866d0d0e1f6c3a18c770a6e0f8c20690871a0e191217cc093011e0ad2176c66d0d0e1f6c3a1853707c6421c683911c85a331dc2068536858f32ac8589194847b31ec2fa8b41058e1aea110c1b3044208e60e180168443005c11c81170442379c56a899f0a0214b41bb909f15bd088600b81170cda1a1c3ed87ad0fb2) (ReplayFast.packedGroup 6 0x48c08a85df058e091490186530436101688a85788763048c08a85ac87170c6c1c54391815e03b41c542e385c63212012c54b00490dde350864104ba3262196c097028e0ccc196868302360ddc131c21b072200bc04a858504c622521c8c21b022a19fc1998537081e098c6734377896e048c199829f01321a7444a84cb07ae1614122851924ba09ac2268268865b046c196814706660a7c1bb83b10122024c0158391254e1ebc12c8c9e876310141bbc32d053e046c0a386830666048c08a856b07620ddc953813d1c32426a2b5c2450a32480c92e826904d619548a343b18d06051c19681210236048c08a80990a4e1a8414f83b1235617c449b925d0b720924139831f18161592293c4b919862e2470d824507ea497228cd1cd231e3d24104432d812e16442bf820b024215ac08a834d0a320cb429385368ad7331c2b592b88aff164410d820b028e0484199858d0cce1a143ed87bd0ad615fa2c8c14702421a0c2c88a01013204ac75845ad8d3a1a8c2c08585006e1994264847a8b57159460583be8b23051c08d81150246048419986830502492c998824524ba31dc90186530412435c3d7458d89724d2c1f092728b030fbc65a88a08aff317c6328b9b150a44dc63145198a3215ae34291910fb61eb46698c6a8a33191c6be44c1a2ca210a0dcc1b908e911b60e281bb1421115600b8f40883f14bc4de417f82fe0e040e28a10871734ac4c74383896e16b21c0c93302fe27921a4c5fd25310bb62e98d2508f203ac2b542c7a6620fbc1d841bf837e23820a3c11b058e0fd417687bb028e1a8c35082ed06920d341638057070217848808df1010a01921c0c2c700ae051c1a482ed0d421a8c1c0808506361b821c0c2c7028e43cc02b834905da0e041c186a10d460e2c6f880af253e1e1a1c5c29f028e0e0c1c08349058e1a8c1f190f30716107c65f8519038d107e1d0840287172e847a08e512566362489d850d22050b1e1c5814705da0e04163438b828e0bb41a483810706107c31e829f002e051c35082ed0d460d3420f8df10706079c091811506920e840428065006a0e2c38f813f085211b426085aa87170e841c58f411fbd107e091834905da051c35086a30bda107c13386e10109107e14f814705da17ac00b834d046e0e847a085ed07161154879438b8a6e10321a4c34907ea0e2a1ddc04d01090d261a4838b828e0bb435085d707020e0c35181231be202bc8ca4349853e051c17680170d42458c2eb869d06920d3402b81150992486420f824707162faa176c3bb07ea0bb21ddc2ed028e1a8476d83bb0b010efe0f1856c87770a7c176814707020d241a685bb0bba0a7c09181150b8a0ec6091910685db0a7c1d0858d05da2d9c1df42ed8bee0ec42fc858d0bf6058c14f814707023c448db83e307420e0c350811b0b72050430c819505da18ec2b690b125d20a2c1dd857f0b22110c4798ddd1b350bb617689668c7721dc6c4896c8c332e845c38e510c27102c2818f9a8bf717e40a386a10f7d17e62c68581853e0e842c045f7869a051a2e9c3d3092e187c8a745bb802e231a2c6c1470762154414f858d0b731a842ccd05f0ad9163600b8f41074216ec08d8141032a25d220fc5b90b5248ea1dfc6210b310ec60a3834d0ba6107c0a3829f07420e041c186a30236048c0f381410bbe0ec4099858d077e46dc20143bf87420efa2efd167010a177c23c80c522da0fbc2648ca11ca90ec61d88e508bbf459c23e45d3883e0a7c0a383a10d42006438f85cb802e18847a081bc883f051c3509163083e0a7c0a383a10706046c20681411f0a079c1d08cb31e822e1c72890471ae23ed4133852f23d22c5220fc29f028e1a848b185ba877f107c2158429019e031401a83be8b77005c1a4869d2556048c08a88c71ced168e7da8ecd029239b22a8c6a922c50f0606783a48717025404983a1117e3d042dd434f8ae2168c667858a828f04840a3434b97262f341c58b50853b030c062862884470b5418f4187830e31320dec5f119890196139806504dd051e08d8146832b38547c2417f837a06ec5e5414782fe0d3c10d8229053a123414080c904460a7c0ca81470102078c63b8550828f0e841e08093011e02fc0638d2f03c6051c6558e510fe20c7c2e54195853a05fc1a7822904360a7c2ee85ef04ca0d2c63b81410d02174c6b885f7032a0a042ef45f7a03e005c40045df832a03242a8c5510acd174e5fa85d3235602fc0f145d38996196c8b78450853b05fc1a7829d043608a46ab848c8b973d547ba82951c6d136e619852b18911236998901f26010a7614f834f053a0994114821b0742123480f84b91f12213c4e2448d853e0e840bf834f0446079c14e826504c2459c10d819501223e2465991e5109e389443082ef10a10a761a7822904360a7c14e83c0837f25840df8932869f05fc8c3834e853b0e8426d417f853a123403b80bf02fe086c1e045998a763e2a2c8c7ad0f9624d4479901d12e50a7614e829f017e078c1d082811a5e02446b88e510fe61fbc69b87fa85db252c17689688b03188400b8f4104763e2a201c4030aff3f5c6ec84391f91149e1f7858089b70a0469781e709b604cc427886889b71ff429587fa82ff05fc1a744c1828e394214ec405053a0d3a236c3a103ce2d9c099858c88cb033c9ac44558bbe3762202c21b0452)) (q (ReplayFast.packedGroup 6 0x1862202c67f080911768fe901f25ed0f6e66d914908520f6c2914391a29246dc23a430588d61d92116c5d10af644ac1269177093a08b41828626845b09342bd867d0ba244ac8be900122ee12741c8822d07a2165492792e487e712ec033935519010a5e14b8f4286e312e4661926707e6032c2b440c7a37e0324063809501221c7c34c845d06e111ae25b8c4708c511a67e88476880b0cec90543c7821241f409e42d585aa1a22119c69f0d460f1a0a3c11f0bd20882086c54308d20432052c3f518ee12e4235824506ce0e741198405031e02940a3470389721a5c62386e0869f08441a747018cbe198c99446f9a45a1a22235c4b9023e044c01b846b0a52063c23b46f38bde1a3a370c4bb26591b6e5c5867d0bd2093436884cb0d0a480c01b83d11da11b5e2ee824d00f601541374685867603f434246d1803e499c33192028d97298c1088ace816302c43e482ca84470a7411146bb8bfa1ae46958e708d7317f40688fd11a491a966af84ca84c7098c63646938bba4aa2344c4b904651a1612690ce8d03015411a466d8a5e14ac27e89ee8ca70ce49094389818a0e22326c76b07d10c36053830d2215191663b87648c7f093433e91b323b604f231dd06b05e90c4e12c9199062518661d18e188bd300c419c8245240508869a8910680f3006463b83f5213647ac11080788b9f479c8e045c98bd211d228ec01704fb00640b3827d015a181428e81d9195e1b5a28ec16704fa14743ed87ad0b9e0f8c43b8605015a2bcc80485c88b9f059c6c7827d8b9e09f40b345cf8b9e14741f187db0f5a21dc31d8af28b9f330c30c85cf1bce364a052c08101490cd631f83351c9118fe0d181a71cd5147634586870cda147207ac6510d490296052831701e9173e2e78ae88c331864551463da50e42a228ecb510a0e13f45968c771675107e7e685a11e65059e00b801902cd08a61fa8565099615b41ef90b108ed059e11481670cda107a0b3c22902ce18fc2b986870fb61d0c89387d50646107e20f8b508453059c31e860506fa08a43ee89bf0a3a19b487e923e8c7b18f431fc1671ace341c1f18cc30fb90cbe303832e82cf18fc3028a25174a443c1be86d70452444c0b38c3c8c7f2bcc31ed1191bce292a31dd1191515186688c8a4a8bf70df4358902b099517e635890288bef1da465345e38bc614ac29689828bc729bc29789808bbf29ec297898a8ba7015447881248b9f446453f45c58632175c92a44c38066130a25dc4bb230916fe2df85e28b771a5c839807505a6197450f8651074e47d41b642d5a1ce4c6a136c2d504d916e600c885e8b5b013c7e545ab81ca467a2c8c3a912b516360278f868b030964506457f8a663baa2bccd530fa515ae950841080ff01fc4a644c59c3613122b4d3530cc9149e6068be289c3307c2808bfc897f1d941c1448d891a14142808944891b4ce44a8440f819e0e8a202c4b9076e08ca1d8d19926320a3c01887ae872b09342e7437b89720dea1c8c5d124a90e0e8d384b71c3a485c092437b9fce08ca1bbc54b1f663e6c7d58dcb087215a2118c23126b5002e185800a86ab03c415b434d8c060ada18dc49f19610bb65c38b6708162e82163c1ef24c2352a14fc6ad24d908a6358926c84371f1c091416382c619920e0c479114615b20b1c209203d051e23b846901a1048e82b8394822b12fc2b2409986aa309200cc1470666006412680990cf60da414f92a700320ccc14f867b049a0da486790c50272048c95840998236051c2708019828e0ccc00c80990e3e12dc08a869f0d4246146808db48133051c00c86790666058c08a811b240609141d8809904b21a4a095cc2b0a5e14ac501401982420062028c40b1285006609580510032231c0a381c10132086c1c141c1824604540a3867f26ae17f4199869d07621604016840e803304ac00c821b045204541a681c10d2e32b41bd41c182360064114814725ce04ac0e085fd053e0b1c356839105da11f2163c11b00a210341154019828e4b9c09581c10bfa0ccc04c811502461a8434e80190ca60b1c202831b049212342fe83770bfa34ac8c68d24863717f4134831b185a349470d847c880b091420242c78236048c2dc85de84c73c04600412b828e0ccc095867f023631dc9ab826302464d5c19980990ad64972095c12b04360b1c246d24b05024cc2163c12b0436048c08d8051053e0b1c246869f0b562812246c3f508f612321f8cd910d490b1e9ab8051047618841f8412ba6ae048c08a811b028e149c0a3809900a205ec163812b14090b1e0a3809926ae048c08a811b00a208ec310833325ce17c492e8eb3048a07fc2d68f6106c206f443182c680330ccc08d8c79022a0d3490180190ad709141d8451984ae146404244bfa3a20e5a226c0bf01090d3e205834e881f11340a34051897e0142196c037207a03f42794051a6ae014204bc03d19d5014604b814706660cb414f840f00a200b401780c90b0a4ccc44a4051822a048c090867f0bfa0ccc14f844d006a0fbc1d89195013202bc02882590a330aac1b4444d8cfe0ccc14f80371b6a091435088e306d1103e19685fd053e04840e0840f089a046c49b440f865a04842fe829f081e1136356811b07160efa207c32d028e04840e08351053e046c0f3840f01220074015808f017e0a04042813d0049103e09085fd0666) (q (ReplayFast.packedGroup 6 0x36621780d9236e10a4019813f0b990cde010924c866b00dc06591b8865f176c8ff431b8bca1ad218bd28111d50c5626884d91d010c4e00e844c860f2b3c8b58b7c85fb1a1c3348bfa85eb16842488d6485bb0184046848922a90b5615e8e2a84a303f43e3883c8053147433e851d0052355c8fb40298bfa175c16a824d04a200a48bb85c307ea10041f7849d1716355c8f783a324d50b563578d51206500a62eb824d0996196c33184b9171644948bd8028858b371c135cdcd0a36369a003cf211b823dfc71380071f15095627185b2849307e400c823484830e8403a422b8d5a17f41978640844308441928822842f13a4271905683c316bc68741d989021e7a0c3c6f721de136424792ad1c85051e01f806f2446037475d412b853a07aa08acd75098d037e2818b8681b310ac21480c52591035e4a2896f08162542028c051004a036433e911f0bd2103411582430d0a499c06b84ca81b3014401280d9081a1854115824306a2499c37c836707460aac183808503d61e6a06cc0510cf217a433c86d10dc2026a06bc6f9098a029684583668137387409280cb265501460288245004a1b8449b8f3c80a3026c84a8025081a08ac1268245081a0f6c7cd86e1081a079c764838107f611b402885908137026c12686151b2e0914126825d04b201a4052860508fa013c88340a58c2a19e420084c901ae049204dc24d0c2a365c0528025049a026c23b40a5848a1b8405240d786761d12052c249048a0a2412685f10cf2097412f80251c3a10a42c286210cca032c200804f082e167416a8bbd02560bbc2f1402587e6009203dc30b17310096012807b01ad022e87d834680f7009404592df014a01ec3f640a58116009412686b10ada163408a85810451022e012808b00f6029420d824d019615da052c0250116029412d80d6814b00948a180df01b2009404582dd0486451c135820b1df2051c33380a50a96063434381871f71037e06c802501160b74121914704d6082c77c923300f6049465091e10d12199c2a58a050d0e07647dc40d9804a022c03d8245203e03641ad83610cca088472d40d9848a01ec11090dd0779022e012808b0cfa093434985dd0bd20c2c13786d70469022e012808b01af090c84d408b81160974122802501b20c5c1858c2907ea114a045c02505ba035c13885ed04d2082c045839d085e3be412080df014a0d442a581e11d96331c3438187a02a383a06fcef9076e07540c8868901a2152c23f833501be02d40c38e0f198e40bc2598d451735037e6e68f2d1ede38c415e80df010e085a120cef904160d4465087090d120db42a582410cce0784765868703b340b40ec42438caa1c02120d06302f61ed4502854b198e1a1c3ed87ad03b23dbc7d68fbb1d4218bc71941d9830e076466984b283b318f495c40d7848a009406c80d701160094119836106b607620f0c54b016a21944ba41d99cb6199426481b881af022c1b0835b048a035c012418d8c42152c05a833681af035c06cc11f0441035e831916f01ae396c33240d789921142045c3bd0116190c1b3408b804a022c1be824925ca0ef406b80d903220ec415940d9a0c60e5a06bc2591ee6064483188a281170ef412290b125ca022c089811f006e0fb423e408b8492418c4519298804b0094358856d20be022c1da80d70cfa17a4126802504d21a041d985f881af009498180250116078484c83b501ae46d41d985f10d6231e206bd05f048a022c01283b3076a1ac484c80d701b20c4c45540d981160e7401286b1076a078484c81d90766091435c80d7a0520362045c0250d6215b431f905f004a1ac45cf8c9d2132063418c85f11f12035c18a847f011632840d28ea2831b1ac45cf932f25ca06341b38269027a07fe018801f04690636122824901a20c6c73880d98be21a0413940d79df20d9a045cdcf00b63ebc07081ff04aa3d44787808b058a4afc01e86bd19d64b147cf80bba36e128204dc365078d009684c83a9081a00940c0837f01ae026c758859f0cfa09342f480bb01b2011c08f80850db60c5c13287b881b33b240c68f2b1b96036406e830b225e0c547a7847f1b5d06360ce819b1cd248b474f40d986a23be43cd40bb9e560e741d48351076a3db415e8241197a1cf405d804725161ee205dcf2b1eda0af46e5826901be0bd41488c7d1e12388a04dc39d06fe06041d486af0632324c9848f6d01a2026c6e58047251638bc78690910f52435c15d8f4e813711fc7b686af0c5a0ea404d8f4f2436435a04dc0df00b606041a8808b01760aec91c8f2b0e761ce469691310ef639a404d81a31c5e063474f40d78c7e34147584025a13210341d48351004a011c71780d9073a437476480d705fa167c33e824d0bd23cac121829106163db415e863a84870ea41a882891e9e090c65e873d24863af47b642fd881a437475883190f261aea06cc40d008e38bc31f8eb10c5a0c647b680d905f9009684c840d1b960094758862d0d5e0c647b680df05fa0e741bb8ccd0d750dde206906325c210ac951837685fb3db41d483511f0a0ef415f858320c64b8417e8fb30e721d5c1cc862b1f6d009633e85e90c7e0e746d0824d1e560ea41a8848b197a1cf429186851df232840928729009e0092291c5b103ca03ac7b692431c5d0b5625c82d488d711ac68f4419a4de10648fe44779bc2) (ReplayFast.packedGroup 6 0x246db81e11c2203ac75b814d1e5215840768f1d00b6014c1d380d3017e342c12a8f2509060f7c79882c10c5e256400792af0f163964001803d10ea1dec61a8ef31e42066c07e83631d121f1c41e851f02f90f7e0f08e111e5600246db80eb1d6e05341d391c31e5207847088f2b001236dc0758eb7029a15840768f1d00a6034c36c871507be4b4c79043df818a153c2b686b1216509560088f23018a0f4421280b9888e3cba008cf2b001236dc0f08e1101d63adc0a68f290ac203b478e8053074e0f8c00881470db21b7438a872d12b207647988f2707b2113405c853107520eac79091bb1d3a1c1c23385af08b107860048db71e56014c79482551e4607840a2814b19223c942758ef883c302fc06280c303c23adc61b8f1d001236dc1d38ced05220a6414a8ef318fa3c6212ac0bf018a030c0f08eb7186e3c740048db7074e0954676829105320a547798f1900b209242c98f2e87bb12047934255817e031402980c303c23adc61b80091b6e3ca4685814502963be407e84ed09d613943e3883d012e3c920f0c0091b6e00ec7958053074e3ca42b092cb0daa1b74898872d074e3ca4069809d094e12041ef40099e56014c1d38f2901a603a40778e111d6e158412a8f23001206040c18e89076605ec7938511090217dc69e400981d2384479482551e4600247928f2b01de3adc2b080f11e3a014c1d380d31e261b9437487150e5a129c44280b91e622dbc7978149089607842758e5884ab00247928053018a342c1e88449084a095479740099e52120c0778eb71e56014c1d387590f1e1e348a88ce122620b5c0048411099a0f1e26a8e5902b23be216bc0e91c2203bc75b80d3013a0b5c0c081830a2211da04bcf1d1de6025c8c98f1485af034c04e8d8d07bd02262388f26802303b478e80e91b6e3ca47928483074e034c06280c3007e0b5c3e8806f0b3e1b4c36e86bd0e5a0044316862f0c4a3cc2008cf2921de31a426680eb1d6e03b478e848300c20e9c0698d0b095212b4793855319ba3a24044819b10ea00447378f211e620f1c78c42d781d207e6076827080a73ca47968053020b155479540539e5a07e479280531c22041475b81ab81de0fea082c08700c23ca424283a701a606ac0828f29090a0b5c6db80f11e3a0aec78c844d0f1a44c478a92571de50b5e7948485074e034c96b803b074e1af423641059e62041478e80f11b6e03cc75b8061074e3ca416b83dd0dfa1e3c3c586bd0f461bac29e814525f2133477c43dd820a3c740788db71e5212141d380d30c224b5c1d391510d7a105494d86eb099a39640a28ef885af3adc0438f29090a0e9c06981ab883a329a082c08700c23ca424283a701a60b0431789590b561e343c58eb722621dec3e280ef03563a246db8e5900760412029c1f91e4a018479683a71e5203b40758f1d1d6e0f74793808d00a63cc4160862f0b55014e0748db71e523cb41d382d700a63c8a16bc4852599014e793808d01d63adc0d080ed1e3a03a46db80611e520e9c0298f1905760b5c1f685aa80a7014c79380ed01d236dc7948417012e0a8c3e78248812f36dc04b8ef2882f3ca424283a701a61b4c36e90ef0e5a48ac25683ed8b3e18b414e43dd87ba1b7439683a71e52121421443dd81d236dc1f68f2883f33ca4796848507ba114c79381f91c2203a46db844d0f1e1af41f6c471082d07e67968f29090a07e4374872d089907e679683dd08a63c9c1ec80bf07da36dc0788f1d05763c648398f151de647540fc923c89171af48fd44539e5212141d3844d0f1e1e3435e8ce12262114c78e80ed01e603c47088eb71b6e00ec236d2cb1e55114e1d38f291a160b0415d8f311e32114c7088f151de607e42458f2300b247ec2368db6891734f478985110a36060423bc17b1d1111b606280bf07a2112401b842720c216dc8f0445381d236dc7978f311e524aec20bd2d51e450f767948f2d090a0f7470880e901d611346db8eb71e520e9c0698177082d11361d38f290853034c253441780b61e3c3c586bd083a000c03743dd9e523cb424283a707ba3adc0778eb91b6d0fee6db83ed80763ca424283a710b90f7679681a1010e3ca424283a701a646840d783a700b636dc040856710fd0e9e79480c51a1610bc7958443087a10dc6db8f231e4a3cbc07880e901de0f4495d8f1d1c223adc2128f310c5e158416083ed1e5a0e9c0d085b307ba139c02e8e5887db3ca479584431b6e03c478e84371e4a3cbc21e8f2325763cc41608487085e03bc75b856101d23844043862f01a60dbc72c805d033a38d21efc3b31e4d0e9e7948f2b087a3c8c2218db7009a10dc79283d1017e032c0778eb70ac203c42b383a7077a0d2c79043dd9e52121404380d31c690e9e06180bf01960e9a1e3c85b07be16a469543b38302060c74480ff1c990ec67268e88873333b478a8291052a3bcc16dc2db1e3105de0a68f2a820b041404e818102ed0e0636192f8863b02b4302929885370a6c18e873686230c442af855b1c810c46762855d02e501a68b987410ea20c941c2897d00d209d41728379062205840d783dc86ef1fac30f88a686cb089c033413f81961bb2005c6030cb6194432c865d0d3a35cc64582270b2e188409f800b00ea11c415b8267016d002e00590c486c3155c8a9435b8d5e4c3a09fc59b0d36199208ac11519a1))))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc132808504ce3bcc0118f1d05323c5438c86e71e62337c16092c2807b38441f1803d00820f0c6db804300223adc01c92d510ba1b54898852f1e25010601e8db71e3a384424586e30f1e1e0478a888505220a5477982db1e6100f670880410046012c7798f2f008600f41338f1d1e2a1b8c374876f0e5a2214798871907d23c92020ce11028a00040428f2f007b112c7958c911e4900e624384851e621b1c7964011825205140bb8db70002012404283f5028a14dc77c4005899614dc121916880071c6c1f44001817e000c32b8053000238440748011030200140a283810666013c04d4005800238440748db700b603b478e80051e5a014c75b81a11e52156401e848500060e9c06991c30da61b6436e87150e5a33cc0e686fd1d120bac3e24011800238440768f1d01d236dc0028f2d00a63adc0d08f29090a0e9c06980410e261c5435e80bd1e323cbc008814724a201bc7918ef30072164c15182488023000c0008e1101d236dc0768f1d1e520014796848500a63adc0d080410e2a02f478c82050022041c061814507020ccc027828901460492020c0011c2200440768f1d01d2001479680531d6e068479485590006034c0e581c907560514790835d070100060028f2d00a63adc7948559090a0e9c0698087094e1e343c5879122621c5404481cb013a0004020803b083a3bcc6db82611e3a0b9c050408980a63adc01e8181030611da029c03d000a3cb48f68e89034e000c02981fb018603144518e11010e03bc6db803b01e63c7479480051e5a12141d391fb0bea1b5415d91311e320a24148878080a7030c06288a31c2203bc6db803b01e63c741d380d31de609fc8fd403d800a000c33185110a4a00f40c086bf000500f679480051e5a041401e8eb700a6384400281ab1e5900f679480051e5a121400180d30ab206840448f21007a396408085390e7e1c5c0e481491e5504060028f2d09a63caa044c0051e5a3ca404481cb07563c740788db710063caa044c0051e5a3ca42ac8485074e034c92340539e52001479684850006034c07480ed01d636dc78e8eb700b61564008803d1e420ef41d582bf03961c3c781856710dd00f608381a1119a0d74266813b0a72051439f87170391004679480051e5a03ac75b855901d2034c72c92f91df61c4c35e803c800b00146058cc31e56014c6db80e91c22000c0088eb7011206040c186bf1d11022604480531b6e000c00280111d6e04247948b6f0e2e1cb4085810107a21d64792410b9e5202240088eb7000600140848b6f0e2244c40298db701d23844069809c8213067c0ce8f21119a3962080c0e91c22000c32b8663017e342c0208ef302023fd2044c0111d6e001400186610cae342c0a2814902123962029c0111d6e001479480c500d6014c0448e59033a3cac2b080c11e4a0f442128447007a1b6436e87150e5a14fc0858f27076607e4708410b9e52120422640c189aa1872044c003000a041c0a18339119a3c840088eb701823cac044818124ea302a044c19f0d8a3ca2029c011000a000c33086571a16051408492f88023001400186610cae342c0778db7002202fc06280c3186e3c744518e1101de36dc1d386eb0daa44c400180c319da3c5414882951de63c640fd828880230514084814a800b000c79484cd00223c8c02980891b6e488c36986d90dba43bc37b87690e2a1cb46348f2509d63cac72c800509563c8474481a9021605f475b91ed0a22148469e8f2682fb158429f81d903023934793408980a6004479184cd074e3ca407480ef1c223adc795856101121b8c3be850e81133ca4789818103063284744405380a603bc75b80891e4a13ac094cf2b02923962044c0111e4603a470880431e521334634877319c244c416b4053899a00447918f291b6e014c792803f0251014e275814a807b36dc1d391c280233ca400884831e4a121c79892bb1e5d004679580110006014c6db803d029a052c75b835d0de1014e00186570cc602fc026805309ea0f4406587cc80a7000c1ae87cc807b004426683a71e5236dc01e8eb70ac2014c72c84eb1e4a3524393850e80a700f475b83a7000a4174004c6d92385001601e8eb7033a13341d38f2901a6496c3ce8351000a0e841d48008807b133400183a7018a030c4518e110dd61b4c37b803d1cb212ac74486bf03aa0e8a01ec00306ba041c09d81db2375004606280c3017e3c840088e11007a3adc0778c371e3a0afc02981a500ff0edc74440539b6e00ec04383a701a621e201ecf21035e00f46db80f1009a0ef4795803d1b6e03c478e83ab057e067c0088e11010e133400183a71e5202fc2b08053028a052472c84eb0d863c940658061079215aa029c0870b4a21b4435807f0fe900f60cf80111c22021c26683a71e52034c02d803b1e5615840a6800925961b4c36c86f70ef61c541c787950a7e345c74481810e463962008cf2901d203b40758db71e3a3adc1d5819f0dde3caa004c561029a477496540039e52078470880111e46000c2408088800707847088f2b001236dc0758eb71e5215841d380d300062c349654003800613340088f2303c238440758eb7001236dc0298f29017e342c002803d1de605f4792861d1cb213b4272825082fb000c26681e11c2203ac75b80091b6e3cac02983a701a613ac72c819d21bd000e0088f231e56) (ReplayFast.packedGroup 6 0x5642b38ed50386132472c91ff011a39dc8f790f280770f4402b8f2b0012154c0068001006200ac07b80fd01fe396474481a3007638447948043013604c437f872d008236dc9a1808480833ca479580090aa6038422180408087003421784491b6e038403f403b87a202e407e8e5901fe3a240d180f71e5600242a9800d013604c4888905d0e261b643ca8eb720be36dc37584431e51003e007878e802b00242a9800d259e488a002c00d002a3c8c79480051c22064475b818f1d12066c0048553030203940e487130d7a488c6db87170e5a1c4487a81971a1632b47958567082610f43ac84a71e4a121c7988e9509323c8478c837302e214448394015800a38440c88eb7031e3a240cd81810012154c0068f2901ca072438986bd007600546db857523850056794803b1e4a120c0028e1103223adc0c78e89033600242a9800d030203940e487130efa3cac21b80151cb2056477c84cd0a1d00ee0028e11009e000401d80971b6d00ee0028e1103223adc0c78e89033600242a9800d03023ca407281c90e261af401d91c2808311c41ee84a6807701047944005800a36dc01d8181001a024c0298f28800b001479180090002010c75b81d30111010e7948009000a3c8c02180011e5606042a9800d013a3c9421b8483002a39640ac8088802b067477d84d5002a1c3a04ec057012f112408b8084800b0014021c0db1e51001679583e30302342c04b8e59008636dc0ac80048087010c00684410125025e02181810012154c00680a1099a13542698f251e5a02740c58096813b126c02181811d12068c07c809d0dbe0bdc153816e8143010c0c0839f030200242a9800d20ba1c542558efb1d12062c75b40979d6e301477d40938dd603543d84015a1de1bdc2088015026101fe23893731e4d003e6db800d0fad00260068f291e56034c0078f250012396404680931b6e038403f83d1012e24ec08d811702be2b144f481af0136143c3cc87270dee1b6425586eb24a21c340c4409b899a134c212849b1e59025e0078f2500fe0f4479480931b6e038479580d300123964046800d0002342c2b085551d6e3cb424d8425099a0edc74484ab20ba1b6437592511c223bcc0478191042e47f40f2407f812636dc7948f2b01a6003c79280091cb202340068f231986488c36986f7012e15840848eb7099a01fa04bc00d24461b7439686d90e4e143c0ec84cd01d9024e7948f2b01a6003c79280091cb2023402e905f1d6e03942b0819d11023cbc25d82670e323c747988959090e0b04364408d80ba10f42218f231e5e36dc13282672576417c7798f1d1e623adc0738487058218bc2b0819d030a38442388e35011a3c9a004c0d31e563ca40008009088644fc6db40099e563ca4069800f1e4a025c7968555001a24ec08b8159012636dc0048706812f0dbc661906681273c9c7968c8917d240c444740099e563ca4221800f1e4a034c00684cd09d63cb42aa893b0a1e055c39380091d6d003e0698f2b1e5200340008407086e040426684b7001e03f408385610aaa3adc796905f010e055c37884ed1b6e38443fb81e5020a00ec04981811e46026c79380a1012d003e0078101099a3cac794843701a639640518db720be3adc2b08bf2814700346a480c120ba3adc03fc4ab23da3a22007c101099a3cac7948483080e034c00680010502028c72c84f70a8e034415c800f1d6e417c6db80e11a3201fa051ccc300ae0a0408080d31e563ca400081070ac2155475b8f2d20be021c0ab86f10a8e38440f580a301a20e7409f4107820213347958f29086e034c006893b0a1e05643938d491b6d04067958f29086e034c5f384d50202396408b86431d6e15844f4837b1ad5034e7958f29085e034c63b83f51e46330c0858f2508a20f1c08281071c21042e006844b1b6e488c36e872d0212076479391490b5e3cc4243879e820f0fd46618f2318ee034c2178f2b1e5200340838f25089636dc91186d90e4e143c084c5551e5a126c2a4410787ea3c8c2178f2b1e5200342038c6908a21ddc393850f0ac23adc0ae819121b9041663480430c99034e5f780d28203135477c8e5881a731dc84f80d281db1c1c79340d3801a152c8f18f2c819b02d428e84da812710ec04940bd89563a22049c2fb0dd5000e00186d4801b0034794403d824a004608184ca801b00340088eb7028a00f402380190b19021e027819109ae02cc837403d801a004475b90b1032200f40a28001010e135c2fd81e4807b00340088eb70002342c0a28191216211cc72e400d801a00f4043c14b1b6d00f601e8f23028a0004026816c801b003400886431d6d00360a286c3080a13340088eb7010e00f47918e11028a000402b8f2f1cbe028c0508091012602547448f191e4e00340c081e3024a0ed41998dfc801b36dc01d80db19ee00343718f3122a24aec7928575106d028e6db803b00ae133468583d507ae0f4c1e8887d1e4e3c942ba928520dd028602b90ed027d026e2668e6507a23c9c3ef8f24812f02547928d0b107a025a043c03d1e46051400080870113397c7974087807a3c8c04380191c22036c0088eb71a1636dc134827100764af402c85930daa44c40a586430de241bc264867f030203342dc4087828a000421791b51cbe014e6db804188863caa01ece1101b60514000803d085e10c421f8f251b6e)) (q (ReplayFast.packedGroup 6 0x1a44328871f14c211cc7068a6314fe29b40588a8a801346dc31687c107720ed423980091f36372c73491f91c5e2fe403640dfa0be1aac34a8267106218b484c80f923f1035e6bc8c4880b31aac2cc80590d561c7c41880fd236e03fc84c810102823e6c06b8e69025a0ebc5f34059a5be03f419f86ab0d221a5406f805904ca04040928d8500624092080c6ab0e3e42640ef8fa881bf45fc35586910d2a03f46b7871f106246dc07f909901be3614193856d20be0404382825d02063654536850314c5040e49288f312d62b344b841018c5a0cfc13488e51ca60ebc3658bf681ff1aac34a85e5011642645ac857101fa0f8c35585890f561d7438f8b3b1dc62cb41658b6081fb1aac3df40f9877a0f143da408b8d561a4432a84cb01c20f8c04586ab0d2a20c484c85e518be03e43e98877150d03e63d9874b21c208448438a4481c31aac348865114c1037e355871f213230d2045c01910622bc2003c6a10d3a1a8c8d2903501160df45fa80071c3a453c3f38478800f022c15287e704161a84351869d206a0df49748bf503ce469400d909f0746330c94583bf07fe190c38480070d06005c01c836b0cfa0e2c31585f107fa415457b4007a13e0df41d186a10d46006c7d2837d01be1a548df855104b218ac00340df8d46006c7d283af1801022e35086a30d3a40d41be92e917ea46940458281186e228c156828f00621ca2003c00716ce2e1c5d080df2439001e201800681bf394406f8b668117022c35086a30d3a40d41be837703cd022e35086a30d3a40d41be8cd680ff006457b4039811600e408b91c509190116105822e807300e4070808b00fe140402289ed01ef01e404b40458a5a30f4296866b0d0e1f6c3de87ad0a0214146838d41008a08e413a895702ce140408d80f7012e296456140f78cd6341c1f181190d0e1f6c3d68d410416132c32f865b0caa1f640a883210c0a11ec9a1824502c501fe07089fb0a5a302201cc0e1257200e400c807e81c3427c270909f01c21234661811b07c63d647c08d0681c3427c66183ff17ee140460b408b81c2022c28384fd0cda427c5f3408b81c2280434186970502330c1f1909f081a149c08d8ae91bce405c7ac80f700ce0dc41058667011503de8828bf681db45cc5c940e1822e38e206dc01915d103566a08af281a700c4015934281834a043b187cb2335014633c8683246e365c2f280510d321a4203fc3ff00fe019a049c6a9012501ae334806a8173227c1f940af87b212548b087a08147224405c404b80961462050c62103790276347845e81371a64182400b8d32002a03dcbf7165a4bf404e80a100f6026c5ff833f17fa030405180ae8183089c6b9860303662fec25f83ff091a130205ec383004901ee2a9809b17fe0cfc949807b017a44ac93b860704162ebc531830725e2455a05ec09b17fe0bf43ed87e10fca1d4c366876716fa3bf45d78a6317f60bbc80e91571c7e184430783ad017303940aa40af867e1a1c17e88930cd61744895824d0af649dc5f38b8b22fa47c410e91b10995028e3ed874322e62df204ec09d0143222c1f9409da46a026c5ff807b06ca2fcc5d78a6305de0c4203dc07b17fe224c5be8a6317fa08b413b8d0317f5026e26e909522960ffc87f8237041627ac17e87db0e8645ac4e0409787ea31dc26582291c7612e461490b106b101c60388d8e81271aac1a5408d897211bc294403f8bce00fa044c3f9181d01fe02a803c80df00641c3406b8cde308a031c4bb269101269a08e1c8083293c159403f82a6430201dc319267500e61ff8601023212ec0f8847d015e41e423a4023885e32b429b9209232a1c1c02384bc802b00d401182348023111c8db400f80360d32006c57f1b3a4502002cf411d81000e288914e8003002400780031e4a000472c85370996330c3218e990acd0006000800f002100060078f231e56000421e8f288003049c0018f25001e00140048d0b007e3a2400a80011b6e012400c81250a6e132c32a86630ace126c04192ea80033adc0078f231e5600140048553001a0004035803b02be1b6438a87951c22023c0278c2905fe049200ac00f1e46001400480011a16010479685631e52014c6db8039002a38442438c291e620aa403186a50b59014e024815d00320492020c03f1d123cac0048553001a134c3999082807f003c01f8cc323d900fe01f8567001100fe007800502f2132a01dc03f2595000e0078f231e5600140048553001a10cc26581030006396426a92410f3243bc37b8187106e12ac79683b11e4d000e00784cb020614dc7918f2b086600343218eb7027a05646db803f01ba000c037400f9e5200ec7928f2b086e01040298db701c2003c0708f2b086e120c8af800880a73c947958437078e0fd45f340419e4a3cac21b84830012154c00684cd0a1e1e643be90ef0f1e20dc0208f2680873b842b3404188e2384406d84a68077015c79580050012154c006800107a200ec6db8449010a417c0ac8e5901363ca42b3808d0a1e2f9c3cc85410dee05ec05e403b9e520104708803b0073003479584430dd61b7439686d90e2a1b5489880d5000a00242a984a7090a121c2408f2d1e623c9c726809507323a2478e879500723ada020cf2b001a3ca40218db701c2110c2e7804080873ca41e880570076023c0008f2b0012342c224808520be) (ReplayFast.packedGroup 6 0x2dc00e808d0bae178418c86af1a0a13e41bf83370d0209a412982df00e9007605b85d70bda0c64357808f25ca40cc05e801d1015023e05b808d8bfa0ee2043c0770e9e175c2f083190d5e05146498ccd077a0dfc19b868104d2414c6b840778e9e17b418c814500ee021c1de87cd2441021e3a785ed028a011c0778e5f232901de2f680470bae0c64043804d08d209942f6804721220c642eb808700420a3403b831304be0234047839d01a1023e1718366811b0c642f685d7010e0134023863708f9021e1898085018a03bc1de9201061101d62fe8640809703b457440439ae201d2020d1210a6e003c16880412032125c0574041801e0b443028537096e010423887eb20e6010a020c00b18ee038404384bb011e0e848798545014e090430280171e820284020933d2442012a020c67b234e12dc8f08db306020102043c53718ee002c25b8567010e13cc046867b0782172a070c60508f102be005801b048237b2046c4f7086a13ca03ac3af1289003e00d8c77022e003c08f80330056002c03a801712ea0e847a08f851b8206540a686f1000901d625d800f001601d437892da80eb12dc00d800f023e044c0058d99006e132c03a8731011a02b4181802680eb12dc63b807509e23da203ad0511ed1012e7c28dc108863e0a020c00b003612dc33d92ab067a07ec9a74033a0be021407481988057045c63b800b096e19dc00491cb00561a6432e83a10baa02bc03a402b8a6e045c00584b70cee472c1e881130012048400d811f01f21aa46dd80ff107a4a32007c117001612dc048920d023e044c0c7818b001e19dc29b84f5195e0f4407c8037107a1a7c093400f8242044c08f8091022e31dc00584b7001e19ec73b802b1dce02dc955833d03f609e2015c01b0016063c0c5800f0056005c1d080331e82351a019c091023e044c73b867b0242063c00584b725560cf40fd8ae080570ef41198040801f14dc015818b023e045c005920d18ee003c89085f10b4625147738787197e3da2007c02b0316063c08b800b241a024463b801b006626c4007821f046100ce310920d0be2168c01983bd002e185a019ca4f056608cc00b897480570c3c2ff818f00360adc08982b30056002c01986a7041604840b0801704ea041a019d0b9206900ae89190b6804f46a415b400587420012005cc770202009c005810b020a19fc25b802b009600cc0818123043608fc1ad85f101c1040e34c8ccd251602da019c04b00560404013800b020a19fc25b8033112a415c10d83e1244d03863118102809700ac00c84be8067012c05b402b804e08940828033025200ac0708536825300cc30281051a024ac2019c027020201540948131005e00cc05b826504ae465a098c6590cfe04dc9038cf906be04c405b4137818a343405b413184ca171a094c4b70842108c265810102520c4c05b41298032481c34b90730252153401380550cfe08641964129804e015434c869b0202070408482d305b220ca080c10524de49a424d8c770eca1084080869b0d321a5c2a691610b6a0702080d26f096e16f48564027820249bc09b81050cfe31dc30285370c8a10041f7802704960db2080cc770c0a469c094801b020214dc013c01b05f2041433f84b709ea21641e88533093647fc07086990d2e16ec9038027055e0b640e0854c81c312dc44a82cf23ee0382094c01b05f2041433f84b7027214dc02b8101016e1f1c01b820712fa00640844127840e4d1a005c3f7234e041425b800b21f222542be801b0c06089c17c84c30719042e00481050cfe12dc08581370e3e031c1b686990402118a085c4b724ce14dc33f80190212042c34b83ef015a22c48ae8cae8217041433f85370f8e225425b926700360064084811300123c4438f80ff1a521a7c0fe8207040604fc8c782ae821303840924107975231fc57c410586720cec25b86051a02018a081c5f10c1904060238355010903fe01b8d29024903861fa80e081fb05fc0df40f9803640a2070c0d300321a141c140df9ece3dfc1d58ec281af243c61140bb8df6145c26a86f4811715e4861406d81761e1a004c6ab0d2a17ac00c800921322a8c771800901ae242404580090d561c7c56d8acf00da45fc57480b115e5035e004808b10621aac38f90991dc62b6c5678145025a0382036c01901be035c004808b10621aac38f909915422424096806d01c3102c28180d981b2050473c40df8012046c08b917f0361035e00486ab0e3e006456c4009801203f2036cee317fd016615e828280131aac34a85eb00b2002435586950bca319202cc3e30012426402c88b501c2384c52440598646022c2b883e31af60d0a004cee301fe03f404588310d561c7c84c91b700b2002403680d71822184c4b140d7a1321aac38f883101fe03f48db8059001201b404584a501ae25442848faa81af102c27d8f9a80db2f9c4a28bf3025a13fc989400980b2002408b923480131aac34a806d04ce016407f832301161a44328800920be08cc6648a7f0bca035a004c0090d561c7c27d8117266901b602c806d03a248d4355871f106203f48db83ae80db1aac38f90991f510026355871f2132037c7d480df00b203fc07e81d1028a1aac348865110621a5438f909901a6050c004870504b209740368cc921620dec70685e280db1aac34a825d04b2426441887050116))) (q (q (ReplayFast.packedGroup 6 0x5e9838016807b005c84d86552125005e00c803d003e00fc044851d002e427c04c403d8c02025c00b83f5099600f432f88c0812f00fc00f8c770112025c08491d9225a1f0a04bc11b007e427c00b899a8113005c01f80a4810326ec33989f8809f2be41928ba8807f03dc00bd1c5007e045c0908c77003e427c066854b028200ac02780171cd5013e01c804e802f25d42958088800b005c07e81e7000900de01b8ba8809f147434587db0e8641d4576403795f2319c5488acd18e1007e1fa8c7701c200dc01c801f01063ed42ee81b8803f006404083f5009e007c01e404f810200640708125009e4a62040d1c5006e019c3ed874302120064025403787ea038423d80370106045c08c810f2686132c25d808108fa032c122865f18520a846778268806f006401b8097246e029684f8a04806f038463b923707ea11ec8e28025015204741a480b50df20fac089818f006e3a2c12280a4816b48dc1fa8c7701c211ec8e28025015217b42a580b51f71009600c80250d2e152c05a8d4e8153427c8e292370d6631dc2a580b501c203b408580a907ea11ec0898197006e03d42f4410b81c248dc20d86210476065c1f840eda532038684f8605246e1a7c11480e10c0230c4070923700560064302869f045217f434d8c7703e614ac5028a7d15d222bc08b8211004a03b41778bca81c331dc01c8fb502161804302869f04520424070410b8bba181434f82290bfa48dc1fa8c7719860632084c52b213e00aa040c3f518ee020422b8388820f0f9c2979152816702e4059410580aa16e2059c017016609f46f38b58816702cc13e8aec82071a7c0b240ab8a1200ca04bc0ab012d030600c8aec8177310c03a8a76814710f4019408798c61824632407b98b60a1c62e404580320092019c033223e0112019cbfb020e028c022807b1126021c015852d0a5627b45f980ad070a003c35486e11f4a047c08b903f17ce44a466c8033028202ea043c8930b3e011404386a909724a5c3dd8cd906022ffc3108b6707424c72043c69711262ebc2cf80a3008a2fcc29789ed015a0e1465c8117023e1c74043894502ea0714310853b006e009c97f8ece80f703045be8a6300322b3c19283511af201ea060cb2d14c60064567917501722fda051c103021218145318107175e028c59680c117fe2d9c5bb40c18d461a6c660804481470114082860514c6041c5d782ef01824a0418b87630f9638fc1d6901d059a121c05141098c022fda083c0090089041684a8bfe808b00645678c01020a2fdc28e80670fb61eb45fe887707c601144f6852d198600aa022cbf70a3a019c3ed87ad17fa21dc1f1857300320d1402286ca820b30040818587035a01ea081c019159d040608a8c1d083e3f8a07fc0c90a9d03b65748c5114fa0a6c5c9406780ce00e434540678a6e0f8c00586870c92191c8908067150a16243d9874b0032002c1a18a3680cf4484033868b18ee0064076839b022e03e63ee9119257103b6076911906ad03b6484850d159d019e005806722420382033c06700161a2c283850b224203b499288f300ea25aa033c00b096e1a2c34386690cce22ec5448c4d00ea141c2858c5f17f625bc03390bf20ae1062076cbf700ea298a070cc4900ea29fa06dd0570d0101de03b82f481b301dc45440d180ee0f3a05ec07721a102de03b86b6816301dc90240af80ee468a053c07722a9028603b9178811f469c08440798cde0d3a015c02b17da01e463b8c0880f301e4620802b17da17bc26680a10a96023c5a286730b7e30cc00c8ae3223e30e42b88fb51f72133c28a40a180f231040158bed0b7e30cc00c8ae3011e2d148578c39014241dc32a84cb210e0f8c3a3876d1b11028603c8c41005617bc5f6408f80f23104015923717d901e6047807914ea028488c8c32814302849418b4500562fb41a3874b0fca1a1c33492c7072a30e2050c02b026a2fb203cc02b17da0c7403c402b816e31040158c330bca17043dd906d181230fc617911f016230e2015c0b71882447c01580b7188202bc5a291bf185e045c068402b987202dc6208019014e02847da80bd18123c44015910881a314bc50340bd885e13342058f9b0022289a057c0af188202de053801915c6361c5c840af817a02dc61780af181200644ab8831003a30e461f80b1816230f205ecbc5003202bc6048957115a02dc6178051168a1d845c840b7815e15448df8c091872102c4ab80a7168a04b406c40af9e22255c33b8c2f00122f140e29097187e12940b982ef14ea003c50040a7814e30cc05789570a1a14242818c41185e0c6c60440af814e30cc0578c410bca17048368c0909f630ba057c0a7186622b42808c0900ce469c10e845c814f029c4ab850d0a12140c6208c2f1e223022053c0af014e2d12057c8ad015e31048df86791b2e30bc34884fb0d3211ac60440af915a1404604865308c5029e1a880a700322b8c88f8c390ae202bc6c483e3099612bc33840af8f661d2c84340a195c60d440538a750422430c3a3876d19a60282053c51d1881028688f8c38811f0064571408d852a0a6477b4077811a01dc433408d803220e2043c02b0d1101de3aa8efc80eb01d4090911915d201dc1f1852b19862b8a03bc51d223220ec44d8af10a561c0c571407580ea446400c89a680eb446429780da803b1d3c0a28077010e) (ReplayFast.packedGroup 6 0x23c2978ae917260884627408f9346273c1108a22805300a40838af3144a14bc0498a7916962ddc5e440298c661dfc3e587ad1b1200a2038d2b300e23f3c7ed80cd1fc101ae048809500d501be7748edf0a363a12005d1210015015e08b803a80170064086853700de023c0058f11001236ec38f400b821a002c34c871e8017043429b806f011e12dc00580570226002433f8105246e0fbc03180cb066a09146fe82ab07460b4c07d406f80de33649378d97088e026a08cc0bb1c262ba2086c00b006d042e29580ae81fb002496f803a803b007408440f58baa1a6492440ed9f5e03b46e780891f6903b67d7906d02120eec07780ed1f6a159c2d180cd09d63e7a076cfaf01da3e7c0668fb481db46dc96c85131f7203142cf849d07a23ebc7da85670112373c1dd824b02b605140ef80011aba433c73683c109a6497c7c44033888a00ca06cc4310065033621b8032818f10e4019409f887600ca04ec43f006502662208032812f1294019408d886600ca044c4430065021e2058032810313ec019402b8a5200aa03fc6970055012601e905e805f00bc024401d80320072037cd23018d01ae2a78d310a99014e6cb809c809f08447d3927a8077025c035808d003214b4015810b009e17f414f806b0bae00ec99d830f070d013e05a810b0a5a00ac34b8053021200f4019806f0162006428180b30b0e01ec027806722e6209c01b87470e821d243a18215041e124c3b686cd0ea21b3c3b180b707ca128c0dd809f20f603640a74053807a00cc037806b021612ec03f802b0d2e0a0425c9297198649d49a18c47084a043c238917f194204841d0845500a6348404b407f838601bc2968087013212c4066807f065601ec011857300de0204327874100fe046c8438088819b042c076934300620084035933d0132070c01184bb00f6006433e8339049e02241928827211e082c0668209219639841868285066a103c642408da4e2008a037c06f021501e608c80791c2e0a4c7104079811a0a5a035c10b00d601be168810c80d700f4019806b01fa042c05c802301ea17f4086829f00ea02c4037860700f203e600c806680df39c403740f5821a00f405c83db01f203d4310812480d701ac086c02b0a5a025a035c0fd02160b44035803d07b6043407c812301ea188405c81258be23fda091c07b0c0a03f426e86ad1b62008c86a86070c723dc411587b682430e8422a8402823f0c5473d84d31fe504762278623006501b6036803281430c9419180a082333bdc70482951dfd042e057852f012d012601a80488047008c63340818046020201bc023006d013e011804e804b008c0124109804625d206bc02301ad03f60118c6c81f3008c13140f780462bd207ac023047503b6011881c81cf008c45740e18046225a06ac02311850336011898c8183008c54640bb804629f205bc02317b502d60118c728167008c5d440b18046308a057c02318b102a60118b648143008c58540998046274204bc0231451022601189a4810f008c4fc407f804626ea03dc02318e101d60118a9080cf008c57c405980b2000201cc5250055008e01e80b30072019c3ed874322e6008a038c08700f500e605c803880bb12e401540238172008c060403980462e6a014ca1d0a5e312a011c03d006600a428e80670fb21e5c3ed87bd0e861eb4011829100e20f941a2820b042a01fc2b9887707c6208403a800b24ea449c01c845b06861924194823d00ba018426f885280ff147403387db0e8600a48b98ba480e301c403ac51d00ce1f6c6ac802880e300a4011851d00ce1f6c4df87430f5a01c2014c51d00ce1f6c3d6801901aa082c3de8af3004615cc43b83e310421f7400c851d00ce1f6c3d6808915e5008e011802900ea01fc04b8019003a23bc53c904505e5025e00c801d263e23ba03fc01900ea008c13e80670fb64a0457940758052008c13e80670fb61eb43ec85731a82082c46285c500fe01d451b8a57151219a4917407f8052008c18c827d00ce08ac3ed402980fe008c13e80670fb61d0c8b9802914ad01fe00c8a370053008c13e80670fb61ef43a987ad250200a403f801915e6035443b860b0c12084c106883515e209340008aaf1a9a2fc413b8721079a338405b8461066205ac1bc407f804609f403387db250201fa014c02304fa019c3ed928100fe008c00c827d00ce1f8436686330c62039c3ed92810f7a1eb41d48af301aa378c93240238032026401480970302008c28e835100ce44643ed87e10fca2bdc3d687350eea1b343b3901d22ae44cc71f819f01ca0b34243911900ea154c5578835014e02bc05080b1197a44c4395872d094e02a430d86690ae2226c66984311d1e169a054c87704ee3c4c64140a59d1600aa04cc09900322afa04cd1190053295c28e80670fb61d0c00c9173146d008e04b80990f5a17f401e80330032008c03a9281022e2bcc4ce887704560f8c77385370b91008e01e8033005202643d680a9022e02941f19195032e008a054c0190052026451b8587015200ac2958b931ea602ea054c7ad1d2e029643b911a81331f6c033851c812f059c0338099012e08446ad8a56813300640b380670fb61ef42c38af3013200ac29680f912ed026693a845b155e2fc451b40978032059c03387db0e861eb46a0858b0c960d0457940899d2e21da01fcd151ff1)) (q (ReplayFast.packedGroup 6 0x8e00180051f5200c40a180c5006a008c2138042804700140628035084a007200dc01b004637940668df6804702240638ff0801714d40074003818a0014075800b0d3e019c23c854f018a00d4001805d076e00e2005c035018a001421280190016008c0ee83368047001403787cd186a03142a7806f004e14b42958093022a27c2005c035018a001421280ef03ae073c2a78053007e1954011800a803b018c00e872e80130024176405180123d1a009c051002502ce0048ef481631a3c00940af801204aa056c00903e902ae004834a815300245c340a180120efa04dc7bb0025026600481e8812f0024821409580123f52049c0091965024698a8012811b0024974408b80122e82043c00923c902066cb801280ff00246dd407b80123c5a03bced5002501d68df801280e7002415540718012477a037ccd9002501ae836801280d31a5400940678d52004a032c6790025018e33a801280b700245dd405980120e8202bc00903cd014e3488012809f002423240238012008a025c00903d5011e009870b0de6002400985d9010617bc84283972292033c0628e4b00a63da418f40458102003a01fc013007e004c88f803b1f5601147cc809f011a37247d78f8f04ce3dac023825f04ca11c40008f0b1f46013c02b82d500963e0c17082d91f623d3420485a10f11015e7cc8fab013e37240228faf04be0994785808d1f1e11c47d1804f000207bc06982671ed60d440ae8ec700ae00140a1405781c600047338353033a0b8403b8fb0809f002402783511f56027c6e4804502b20e941a9404f80123eac7d7809f1b92099c7b58001008a0b5402583a31f05012e15e804b01c60574763404ba1b632f424482dd01a2067c733815b1d8d011e0098fab1f5e027c6e485eb1f5e099c7168f6b04ca3c2c12f800103de49846a586211f6101160098fab008201147cc809f011a37247d78f8f008e0eec1338e2d0f76097c132829d1ed6000478582c71f61011601d8041a23e004a01fc5ef1f5d003e00987bb0032003c3a3804a807700148db8a26801f004c62b800518221db4366803b223e00fc626800f010e0f8c7cd8ee5072100ee366876d007600fe00980051822447c6268087007e17947cf81030d2900fe62b8c491b12028c96e8c528077004c2f28fb4806f408c009400f8ee21db46c4800f012e3122019c5ef002500260048012805f2ba45a6808b188900a601881ff00c9009e00983b70d22195401c40259b823e1404f80991efe46dc7be40238316079a00ec5db0025006e7f69005013e37ca003c01b0026001c76a401b80261aa434880130d5219448144013817200ec07c8013067e00da009c0b30026008c1928069041600ba009c0b701fa042c01e803b0032007400d801300f6019c05a805d09960ffc01183e30302009404b80ae804b001406b80a1025e15cc2c487ab0ea202c425a87ad0f961d7c31a863100ea02a405982f105d2182c1ba804f17e20e4c360401d80760df43028d01015a1b8418580268037004c00e80d50035007600e803d000a1a6c01280570089009600280e1101e039c07f80971f590076680801b800a00ec08b8024802717f4057803b0a5601fc647400f810e00ca005c0391caa0b140638f9d1d36146c7cb40058032462400291210026082c011858f0f661d2c1a38066800b004c0148013007a006c00e91210032001407e800f0016008c6aa857300f5003e06080970175002e574809715ed001600980570026002c01f800f0082001201fd1890016004c29b9121003a042400d8023007a12dc01f811901da11541d085f11e0a3e1433d80f70112472c6e0826725764c7201fc097015603dc786401d8026015c009801d0016004c084862d003600f422a83a11f123c142eb803f0d5a15b4361905f032900fe7c4810900b600fc023826704be389c02c8f6280b7477c0248dc1013a031c7be81c71efd00fe3618132805f209c03d401b8032004c89080231e16006c00780750422019a014c00f0075006e01d8013896e002c33b801300361b0c279401b8976006c25b9267001619dc0098111212e00f4890849b23fe01ac2ed868d0d3200a4007918b23ee0414123913d04da189a014c6770976006c0058013096e499c26580192242002407a856f07420f8c014827b03ce428c76c402980961d1c3b685891891006e00586770026044401e86a920ee0cbc2b240139e2219dc84b911f0052006c148810f096e045c01e80190cee0024005802f0a6e181490a8d0102ae0564031871f0d1e07b410c8d1d0d320ad4157820108e20c040b4847f194200ac03882b1257601bc039801300b63aac7528e871d5e15640494013802600fc8a9900280b7016c28d8eed20223f747ae8f3b1d4e03741648dfa80e709ac6f5406f80e601bc6d48dad1b4a1584049406f80b602240378e8d1d263aa47568ea701ba0b0c6fd40738122016c044806f01ba025428d900b1fb23d6c2f98072812b004c7fd83611ffd0246048826b0026344c8a98dee812337a428d8df280e300f433b84b709de33548f980711f32023e0448dc480e3033404f8dc8805300a425b8019224219dc38f869901b61a7c88f810f022e00f40178d01242a018c0ac927880531c7c29b83e30cee1a7c88f8f11212e045c00c8009007a448400582e5185a05a4111929f08f2116c03880290bbe) (q (ReplayFast.packedGroup 5 0xcc0018ecd0b4615844b14001800e000c05c80410136006400483e300ee46dc006800b019a02242b08f9f1b8a099c12f8f670002017c00780df07963e740d08011078a1ed47d040118c5e00bc05e400f808a016a005c003008200248db800d01ca001c04d8f9b00c2120c00a8fb504ce0134132825f1eda3c340db800103de0a74042814501a6002c3da87a51f0a47a47a7819f21a5002e24f83c502863ecc7c28e6909b23a42004c003008200247c88ec901b23e6c66d8fb30ace156400740098006010405180cd1f1a10ac66d85670011001e020801f00ea0014003800b014603347c680090855002e0038041003e3e4406c800a800f0204020801f000a004c12f8001000e0994133809b00060044006801b019a18840db401b81ca017c1a88f671e0e0af416a8cbd24c238a42388f970902029c0ce81591cc5004e00d80150022023c7cd4007800a01d400f80410032004c0648313000d006e00d80a30112370a00dcf91013a372a004c0cd1f1a126c7c98555001d000e001800900ea007200ac0cd018e372a004c01b000a000c00a803300820f1402480090049007603881170131006e00a8033003600fc04480410076417c6e2401b802a00cc020800b80763e6a001c003002a00cc020803f02ba001e0038dcb013a031c7c8883f1f35001e0518089019a370c41f8dc4800700140208015006602e404d80190016015c046806700ea028400180f301de001c12985d304d1002e0058067012200dc0eb82a70caa1944265809503263444015400b8032002c037807f0025002e0208015006610ac04d800b000602fc370400b8166153c0288e1f014a488400e801b001602a200ac06b004601c40588041002a01b421580ef0776047200ac04100d602c4034802300e2153c02b80810282026c057869f0d4200541cb8f6901024524010825704b632ea011c0b10082057401e806c802b0054020809b0c4100560118081016201ac05c804101360064013804f01e602b48ad854f00520084215842d010600541374029803201ec0148142804f009c00c80b90046015411a81f702ba09c2013c02302ba09ca011c06b00820144040809b012e392c077804a80430164013401d8042007404480cd1ba500866eb8fc7013e3f5a00ecdd9018e3f22006cec9019a3b0a001c0210032008c08b802d000a008400180770032004c01a80c5084a0074018813d01d203c4061854f0c521f340da828b001a099401c800900f2021a01cc1151a863b4c533400d804e003408a8ed314ce095c6a1400d801a02aa013c101011602a408f8d6c804701f419b40218046008401a802d01960194122807306d1) (ReplayFast.packedGroup 0 0x3f000a00040198fb5000e00040238141002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33062 : (runProg 6 (evenMask 217) (s33062,get4 s33062 0) p33062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h79 h84 h92 h93 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s33062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4044,(R Z7837 u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5032 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5707 u63 63) u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6911,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u84 Z186 84),Z4487,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1047,Z5298,Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5988,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u127 127),(R (R Z7288 u52 52) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4792,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1209 84),(R Z5424 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2250,(R Z6384 u104 104),Z2250,Z2250⟩,⟨Z3433,(R Z7518 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z652,Z4929,Z652,Z652⟩,⟨(R u126 Z1544 126),(R Z5552 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),(R (R Z6676 u104 104) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R (R Z7735 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4193,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R (R Z5050 u63 63) u127 127),Z899,Z899⟩,⟨Z1805,(R (R Z5815 u63 63) u127 127),Z1805,Z1805⟩,⟨(R (R Z2872 u117 117) u127 127),Z6985,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4633 u117 117),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1105,Z5324,Z1105,Z1105⟩,⟨(R Z2024 u104 104),(R (R Z6064 u28 28) u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3203 126),(R (R Z7359 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4821 u93 93),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1235,Z5445,Z1235,Z1235⟩,⟨Z2336,(R (R Z6456 u28 28) u92 92),Z2336,Z2336⟩,⟨Z3500,(R (R Z7588 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z4947,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5580 u63 63) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2632,Z6758,Z2632,Z2632⟩,⟨Z3742,(R (R Z7753 u28 28) u92 92),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4335,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5215,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,(R (R Z5837 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2928 u104 104),(R Z7025 u52 52),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5354,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z6212,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3324,(R (R Z7444 u28 28) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z544 u79 79),Z4846,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5483,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2428,Z6524,Z2428,Z2428⟩,⟨Z3563,Z7634,Z3563,Z3563⟩⟩,⟨⟨Z775,(R Z4967 u93 93),Z775,Z775⟩,⟨(R Z1655 u92 92),Z5629,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2659,(R (R Z6839 u28 28) u92 92),Z2659,Z2659⟩,⟨Z3806,(R Z7771 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4412 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z5250,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1893 u38 38),(R Z5857 u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2962 121),(R (R Z7248 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4749,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),Z5395,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2214,Z6300,Z2214,Z2214⟩,⟨Z3373,(R Z7475 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z599,Z4887,Z599,Z599⟩,⟨Z1385,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1385,Z1385⟩,⟨Z2472,(R Z6596 u52 52),Z2472,Z2472⟩,⟨Z3614,(R Z7687 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z804,(R Z4987 u117 117),Z804,Z804⟩,⟨(R u65 Z1704 65),Z5674,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2705 84),(R Z6859 u108 108),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3862,(R Z7793 u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4064,(R (R Z7846 u52 52) u104 104),(R u1 Z7 1)⟩,⟨Z859,Z5036,Z859,Z859⟩,⟨Z1771,(R (R Z5795 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2826,Z6952,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4506,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5306 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z6004,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7322 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4798 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1217,(R Z5428 u93 93),Z1217,Z1217⟩,⟨Z2260,Z6408,Z2260,Z2260⟩,⟨Z3445,(R (R Z7525 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4933 u117 117),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1553,(R Z5559 u93 93),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6692 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3670,(R (R (R Z7739 u28 28) u52 52) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4240 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R (R Z5056 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1815,(R Z5819 u117 117),Z1815,Z1815⟩,⟨(R Z2876 u127 127),(R (R Z6994 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4645 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1119,(R Z5334 u93 93),Z1119,Z1119⟩,⟨(R Z2053 u38 38),Z6092,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3302 126),(R Z7383 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z497,Z4831,Z497,Z497⟩,⟨(R u57 Z1245 57),(R Z5450 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2346 u110 110),Z6472,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3506,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R Z4952 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1606,Z1606⟩,⟨Z2640,Z6770,Z2640,Z2640⟩,⟨Z3757,(R (R Z7758 u28 28) u92 92),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4356 u117 117),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z948 84),Z5219,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1848,(R (R Z5842 u63 63) u127 127),Z1848,Z1848⟩,⟨(R u57 Z2941 57),(R (R Z7178 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4734,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5358,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6232,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3328,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z553,Z4869,Z553,Z553⟩,⟨(R u74 Z1320 74),Z5489,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2449 u79 79),(R (R Z6544 u28 28) u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3569,(R Z7641 u52 52),Z3569,Z3569⟩⟩,⟨⟨Z780,(R Z4973 u93 93),Z780,Z780⟩,⟨Z1659,(R Z5634 u117 117),Z1659,Z1659⟩,⟨Z2664,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2664,Z2664⟩,⟨Z3826,(R Z7778 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5279,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u102 Z1899 102),(R Z5863 u117 117),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3020 57),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4771,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1186,(R (R Z5402 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2232,Z6328,Z2232,Z2232⟩,⟨Z3380,(R Z7480 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z615,Z4891,Z615,Z615⟩,⟨(R Z1389 u92 92),(R Z5512 u93 93),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6628,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3620,(R (R Z7691 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z808 u79 79),Z4995,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5680,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2709,(R Z6869 u104 104),Z2709,Z2709⟩,⟨Z3868,(R Z7817 u52 52),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4099,(R Z7850 u108 108),(R u1 Z14 1)⟩,⟨Z882,Z5040,Z882,Z882⟩,⟨Z1787,(R (R Z5801 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2832,(R (R Z6961 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4511 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5312 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6020,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),Z7337,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u74 Z472 74),Z4807,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1222,Z5434,Z1222,Z1222⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨Z3470,Z7533,Z3470,Z3470⟩⟩,⟨⟨(R u74 Z689 74),Z4937,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1559,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1559,Z1559⟩,⟨Z2596,Z6708,Z2596,Z2596⟩,⟨Z3692,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4284,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z5199,Z909,Z909⟩,⟨Z1819,Z5826,Z1819,Z1819⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6998 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4670 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1125,Z5340,Z1125,Z1125⟩,⟨(R u57 Z2095 57),Z6180,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),(R (R Z7393 u52 52) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z515,Z4835,Z515,Z515⟩,⟨(R u57 Z1254 57),Z5474,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6488 u52 52),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3522,(R (R Z7596 u28 28) u92 92),Z3522,Z3522⟩⟩,⟨⟨Z759,Z4959,Z759,Z759⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5617,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6787,Z2646,Z2646⟩,⟨Z3780,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4372 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z961,(R Z5230 u93 93),Z961,Z961⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5848 u117 117),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2954 121),Z7204,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4738,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),Z5382,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2194,Z6252,Z2194,Z2194⟩,⟨Z3339,Z7455,Z3339,Z3339⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4875 u63 63) u127 127),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1341,(R (R Z5493 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R (R Z6564 u28 28) u52 52) u92 92),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3589,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3589,Z3589⟩⟩,⟨⟨Z796,(R Z4977 u93 93),Z796,Z796⟩,⟨(R u65 Z1689 65),Z5640,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2696 84),Z6848,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3832,(R Z7782 u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4457,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5288 u117 117),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u102 Z1957 102),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3033 57),Z7259,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4782,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,(R (R Z5411 u63 63) u127 127),Z1198,Z1198⟩,⟨(R Z2237 u108 108),Z6348,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3386,(R Z7486 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z623,(R (R (R Z4900 u63 63) u117 117) u127 127),Z623,Z623⟩,⟨Z1393,(R Z5518 u93 93),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z6644,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3642,(R (R Z7696 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),Z5022,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1744 102),Z5691,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2713,(R (R Z6874 u104 104) u108 108),Z2713,Z2713⟩,⟨Z3984,(R Z7827 u108 108),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z5044,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1793,(R Z5807 u117 117),Z1793,Z1793⟩,⟨(R Z2850 u63 63),Z6976,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z259,(R (R Z4618 u63 63) u127 127),Z259,Z259⟩,⟨Z1088,Z5319,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6044,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),(R (R Z7353 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R (R Z4812 u63 63) u127 127),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R u84 Z1226 84),Z5438,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2304 46),Z6440,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3488,(R (R Z7568 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R Z702 u110 110),Z4943,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1578 u63 63),(R Z5574 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2610 u122 122),Z6720,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3725,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4311 u63 63) u127 127),Z35,Z35⟩,⟨Z932,(R Z5208 u93 93),Z932,Z932⟩,⟨Z1825,(R (R Z5831 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2911,Z7010,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4706 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5346,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z6196 u28 28) u92 92),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3320,Z7417,Z3320,Z3320⟩⟩,⟨⟨Z535,Z4841,Z535,Z535⟩,⟨(R u121 Z1276 121),Z5478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,Z6508,Z2423,Z2423⟩,⟨Z3545,(R (R Z7625 u52 52) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z769,Z4963,Z769,Z769⟩,⟨Z1642,Z5622,Z1642,Z1642⟩,⟨Z2652,Z6812,Z2652,Z2652⟩,⟨Z3789,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4396 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z5235,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5852 u63 63) u127 127),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u121 Z2958 121),(R (R Z7217 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4745,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),Z5387,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z6272,Z2207,Z2207⟩,⟨Z3355,(R Z7459 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u74 Z574 74),Z4883,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1365 u28 28),(R (R Z5498 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,Z6580,Z2463,Z2463⟩,⟨Z3608,(R Z7674 u108 108),Z3608,Z3608⟩⟩,⟨⟨Z800,Z4983,Z800,Z800⟩,⟨(R u65 Z1698 65),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,(R Z6852 u108 108),Z2700,Z2700⟩,⟨Z3858,(R Z7788 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4478,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1038,(R Z5294 u117 117),Z1038,Z1038⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5968,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z3048 121),(R Z7274 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4786,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R (R Z5417 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2241,(R (R Z6364 u28 28) u92 92),Z2241,Z2241⟩,⟨Z3425,(R Z7508 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z647 u79 79),Z4922,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5525 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),(R Z6660 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3649,(R (R Z7728 u52 52) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),Z5027,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1751 102),Z5699,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6879 u52 52) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4016,(R (R Z7833 u104 104) u108 108),Z4016,Z4016⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4046 u63 63) u127 127),(R Z7839 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5033,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1757 102),Z5789,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2816 126),Z6926,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u84 Z187 84),Z4488,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1049,Z5300,Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R (R Z5992 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7301,Z3071,Z3071⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4793,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1210,(R Z5425 u93 93),Z1210,Z1210⟩,⟨Z2251,Z6392,Z2251,Z2251⟩,⟨Z3437,(R Z7520 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z654,Z4930,Z654,Z654⟩,⟨(R u126 Z1545 126),(R Z5553 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),(R Z6680 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,(R (R (R Z7736 u28 28) u92 92) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4196,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5051 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1808,(R (R Z5816 u63 63) u127 127),Z1808,Z1808⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6988 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z287,(R Z4636 u117 117),Z287,Z287⟩,⟨Z1108,(R (R Z5326 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2036,Z6068,Z2036,Z2036⟩,⟨(R u126 Z3208 126),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R (R Z4822 u93 93) u117 117),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R u57 Z1239 57),Z5447,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2342 u110 110),Z6460,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3501,(R (R Z7589 u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4949,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5581 u93 93) u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2634 u52 52),(R Z6760 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3750,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4340,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5216,Z943,Z943⟩,⟨Z1836,Z5838,Z1836,Z1836⟩,⟨(R Z2929 u104 104),Z7026,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4724,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5355,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z6216 u104 104),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,(R (R Z7446 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R Z545 u79 79),Z4847,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5485,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2429,(R Z6528 u52 52),Z2429,Z2429⟩,⟨Z3564,Z7636,Z3564,Z3564⟩⟩,⟨⟨Z776,(R Z4970 u93 93),Z776,Z776⟩,⟨Z1656,Z5630,Z1656,Z1656⟩,⟨Z2661,(R (R Z6840 u28 28) u92 92),Z2661,Z2661⟩,⟨Z3821,(R Z7772 u108 108),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1009 84),(R (R Z5257 u63 63) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1894 u38 38),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2963 121),(R (R Z7250 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4750 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,(R (R Z5396 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2226,Z6304,Z2226,Z2226⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩,⟨⟨Z602,(R (R Z4888 u63 63) u127 127),Z602,Z602⟩,⟨Z1386,(R (R Z5507 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2490,Z6600,Z2490,Z2490⟩,⟨Z3615,(R (R Z7688 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨(R Z805 u79 79),Z4988,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1712,(R Z5676 u117 117),Z1712,Z1712⟩,⟨Z2706,Z6863,Z2706,Z2706⟩,⟨Z3863,(R Z7796 u52 52),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4068 u93 93),(R Z7847 u104 104),(R u1 Z10 1)⟩,⟨Z864,Z5037,Z864,Z864⟩,⟨Z1773,Z5796,Z1773,Z1773⟩,⟨Z2828,Z6953,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4508,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6008,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7326,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4799 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),(R Z5429 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2261,(R (R Z6412 u28 28) u92 92),Z2261,Z2261⟩,⟨Z3446,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u74 Z679 74),Z4934,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1554,(R Z5561 u93 93),Z1554,Z1554⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6696 u52 52) u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3689,(R (R Z7740 u28 28) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4252 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),Z5193,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1816,Z5820,Z1816,Z1816⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6995 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4646 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1121,(R Z5335 u93 93),Z1121,Z1121⟩,⟨(R Z2054 u38 38),Z6100,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3303 126),(R (R Z7388 u104 104) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z500,Z4832,Z500,Z500⟩,⟨(R u57 Z1248 57),Z5451,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6476 u104 104),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3517,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),Z4953,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z5589,Z1614,Z1614⟩,⟨Z2642,Z6773,Z2642,Z2642⟩,⟨Z3775,(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4359,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R (R Z5221 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1854,(R Z5843 u117 117),Z1854,Z1854⟩,⟨(R u57 Z2946 57),(R (R Z7192 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4735,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5360,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6236,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3333,(R (R Z7450 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z555,Z4870,Z555,Z555⟩,⟨(R u74 Z1322 74),(R Z5490 u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6548 u28 28) u92 92),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3570,(R (R Z7646 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨Z782,(R Z4974 u93 93),Z782,Z782⟩,⟨(R u1 Z1663 1),Z5636,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2665,Z2665⟩,⟨Z3827,Z7779,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z141,Z4421,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u92 92),Z5280,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u102 Z1902 102),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3021 57),(R (R Z7254 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4772,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1191,Z5403,Z1191,Z1191⟩,⟨Z2233,(R Z6332 u104 104),Z2233,Z2233⟩,⟨Z3382,(R (R Z7481 u52 52) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z618,(R (R Z4893 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1390 u92 92),(R Z5513 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6632,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3632,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z809 u79 79),Z5000,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u102 Z1739 102),Z5685,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u84 Z2710 84),(R Z6870 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3875,(R Z7821 u52 52),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4100,(R (R Z7851 u52 52) u108 108),(R u1 Z15 1)⟩,⟨Z883,(R (R Z5041 u63 63) u127 127),Z883,Z883⟩,⟨Z1788,Z5802,Z1788,Z1788⟩,⟨Z2837,Z6965,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4512 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5313 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6024 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z7338 u104 104),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4808,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1223,Z5435,Z1223,Z1223⟩,⟨(R u46 Z2296 46),Z6428,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3471,Z7540,Z3471,Z3471⟩⟩,⟨⟨(R u74 Z690 74),(R Z4938 u93 93),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1565,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1565,Z1565⟩,⟨Z2602,(R Z6712 u52 52),Z2602,Z2602⟩,⟨Z3694,(R (R Z7745 u28 28) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,Z5203,Z910,Z910⟩,⟨Z1820,(R (R Z5827 u63 63) u127 127),Z1820,Z1820⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7000 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4672 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z5343,Z1126,Z1126⟩,⟨(R u57 Z2097 57),Z6184,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3315 u127 127),(R Z7397 u52 52),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z518,Z4836,Z518,Z518⟩,⟨(R u121 Z1265 121),Z5475,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3524,(R Z7603 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z764,Z4960,Z764,Z764⟩,⟨Z1635,Z5618,Z1635,Z1635⟩,⟨Z2647,Z6794,Z2647,Z2647⟩,⟨Z3783,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4385 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R (R Z5231 u93 93) u117 117),Z969,Z969⟩,⟨(R Z1867 u104 104),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2955 121),(R (R Z7205 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4739,Z334,Z334⟩,⟨(R u71 Z1163 71),Z5383,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2196,(R (R Z6256 u28 28) u92 92),Z2196,Z2196⟩,⟨Z3351,(R Z7456 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z571 u28 28),Z4876,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1358,Z5494,Z1358,Z1358⟩,⟨Z2454,(R (R Z6568 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3591,(R (R Z7651 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z797,(R (R (R Z4978 u63 63) u93 93) u127 127),Z797,Z797⟩,⟨(R u65 Z1692 65),(R (R Z5642 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2697,Z6849,Z2697,Z2697⟩,⟨Z3833,(R Z7783 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4460,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5289,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u102 Z1969 102),(R (R Z5872 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3034 57),(R Z7261 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4783 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1202,Z1202⟩,⟨(R Z2238 u108 108),Z6352,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3388,(R (R Z7491 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z625,(R (R Z4902 u63 63) u127 127),Z625,Z625⟩,⟨Z1461,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z6648 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3644,Z7699,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),Z5023,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),(R (R Z5692 u63 63) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2735,(R Z6875 u104 104),Z2735,Z2735⟩,⟨(R Z3996 u93 93),(R (R Z7828 u52 52) u108 108),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),(R (R Z5046 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1794,Z5808,Z1794,Z1794⟩,⟨(R Z2851 u63 63),(R Z6978 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z268,(R (R Z4620 u63 63) u127 127),Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z5320,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6048,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),(R (R Z7355 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4817 u93 93),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u84 Z1227 84),(R Z5439 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,(R Z6444 u52 52),Z2310,Z2310⟩,⟨Z3489,Z7572,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),Z4944,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1579 u63 63),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2611 u122 122),Z6722,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3727,(R (R (R Z7750 u28 28) u92 92) u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4312 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z5209,Z935,Z935⟩,⟨Z1827,(R Z5832 u117 117),Z1827,Z1827⟩,⟨(R Z2925 u104 104),Z7016,(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4708 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5347,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6200,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3321,(R Z7418 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z540 u79 79),Z4842,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1277 121),(R (R Z5480 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2425 u63 63),Z6512,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3546,(R Z7627 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z770,Z4964,Z770,Z770⟩,⟨Z1646,(R (R Z5624 u63 63) u127 127),Z1646,Z1646⟩,⟨Z2655,Z6818,Z2655,Z2655⟩,⟨Z3801,(R (R Z7767 u28 28) u92 92),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4402 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z5244,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z5853 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z7227,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4746,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5389 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R Z6276 u104 104),Z2210,Z2210⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩,⟨⟨Z577,Z4884,Z577,Z577⟩,⟨Z1378,(R Z5499 u117 117),Z1378,Z1378⟩,⟨(R u46 Z2465 46),(R Z6584 u104 104),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3610,(R Z7679 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z801,Z4984,Z801,Z801⟩,⟨(R u65 Z1700 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2701 84),(R Z6854 u52 52),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3859,(R Z7790 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4480,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1041,Z5295,Z1041,Z1041⟩,⟨(R (R u102 Z1975 102) u110 110),Z5976,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3058 121),(R Z7276 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4787,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1206,(R Z5418 u93 93),Z1206,Z1206⟩,⟨Z2247,Z6368,Z2247,Z2247⟩,⟨Z3427,(R Z7510 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4924,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1539 126),(R Z5527 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R Z7732 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5028 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1752 106),(R (R Z5701 u63 63) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2809 126),Z6903,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4020,(R Z7834 u104 104),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4048 u63 63) u127 127),(R (R Z7843 u104 104) u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5034,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1758 106),(R Z5792 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6940,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z189,Z4490,Z189,Z189⟩,⟨Z1050,(R (R Z5302 u63 63) u127 127),Z1050,Z1050⟩,⟨(R u7 Z1986 7),Z5996,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7302 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4794,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),(R Z5426 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2252,Z6400,Z2252,Z2252⟩,⟨Z3441,(R (R Z7522 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u46 Z656 46),Z4931,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1546 126),(R (R Z5555 u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2556 u117 117),(R (R Z6684 u52 52) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3666,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1813,Z5817,Z1813,Z1813⟩,⟨(R Z2874 u117 117),(R Z6990 u52 52),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u102 Z288 102),Z4640,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1113,(R Z5331 u93 93),Z1113,Z1113⟩,⟨Z2047,Z6076,Z2047,Z2047⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7366 u108 108),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u74 Z487 74),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u57 Z1242 57),Z5448,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2344 u110 110),Z6464,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3503,(R (R Z7590 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z4950,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2635 u52 52),Z6764,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3754,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4344,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),Z5217,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1839 u52 52),Z5840,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2930 u104 104),(R Z7031 u108 108),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4730 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5356,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z6220 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R (R Z7447 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z546,(R (R Z4848 u63 63) u127 127),Z546,Z546⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R Z5487 u63 63) u127 127),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2432,Z6532,Z2432,Z2432⟩,⟨Z3566,Z7637,Z3566,Z3566⟩⟩,⟨⟨Z777,(R Z4971 u93 93),Z777,Z777⟩,⟨(R Z1657 u92 92),(R (R Z5631 u63 63) u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2662,(R (R Z6841 u28 28) u92 92),Z2662,Z2662⟩,⟨Z3823,(R Z7774 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1012 84),Z5277,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1895 u38 38),(R (R Z5861 u63 63) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7251 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z4768,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨Z2228,(R (R Z6312 u28 28) u92 92),Z2228,Z2228⟩,⟨Z3376,(R Z7477 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z606,Z4889,Z606,Z606⟩,⟨Z1387,(R (R Z5508 u63 63) u127 127),Z1387,Z1387⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6604,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3616,(R (R Z7689 u28 28) u92 92),Z3616,Z3616⟩⟩,⟨⟨(R Z806 u79 79),Z4989,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1715,Z5678,Z1715,Z1715⟩,⟨(R u84 Z2707 84),Z6866,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3864,(R Z7806 u52 52),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4088,(R (R Z7848 u52 52) u104 104),(R u1 Z11 1)⟩,⟨Z871,(R Z5038 u117 117),Z871,Z871⟩,⟨Z1779,(R Z5798 u117 117),Z1779,Z1779⟩,⟨Z2829,(R Z6955 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4509 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5310,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z6012 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7327 u104 104),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4804,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2262,Z6416,Z2262,Z2262⟩,⟨Z3454,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z680,Z4935,Z680,Z680⟩,⟨Z1555,(R (R Z5562 u93 93) u117 117),Z1555,Z1555⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6700 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3690,(R (R Z7741 u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4253,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z5194 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1817,Z5821,Z1817,Z1817⟩,⟨Z2878,(R (R (R Z6996 u28 28) u92 92) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4648 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1123,(R Z5337 u93 93),Z1123,Z1123⟩,⟨Z2055,Z6172,Z2055,Z2055⟩,⟨(R u126 Z3304 126),(R Z7391 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z503,Z4833,Z503,Z503⟩,⟨(R u57 Z1250 57),(R (R Z5453 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6480 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3519,(R (R Z7594 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),Z4954,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5594 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2644,(R Z6774 u104 104),Z2644,Z2644⟩,⟨Z3776,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4360,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z5226 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1860,(R (R Z5846 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u57 Z2947 57),Z7196,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4736,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5361,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨Z3335,(R (R (R Z7451 u28 28) u52 52) u92 92),Z3335,Z3335⟩⟩,⟨⟨Z564,Z4873,Z564,Z564⟩,⟨(R u74 Z1331 74),Z5491,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3572,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z783,(R (R Z4975 u93 93) u117 117),Z783,Z783⟩,⟨(R u1 Z1666 1),(R (R Z5637 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2693,(R (R Z6845 u28 28) u92 92),Z2693,Z2693⟩,⟨Z3829,(R Z7780 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4441,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1019 84),(R (R Z5284 u63 63) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1923 u117 117),(R (R Z5868 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3022 57),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4778,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,(R (R Z5407 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2234,Z6340,Z2234,Z2234⟩,⟨Z3384,(R Z7483 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z4894 u117 117),Z620,Z620⟩,⟨(R Z1391 u92 92),(R Z5515 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),(R Z6636 u104 104),(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3633,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3633,Z3633⟩⟩,⟨⟨Z811,(R (R Z5001 u63 63) u127 127),Z811,Z811⟩,⟨(R u106 Z1740 106),(R (R Z5686 u63 63) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2711 84),Z6871,(R u84 Z2711 84),(R u84 Z2711 84)⟩,⟨Z3881,(R Z7824 u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4105 u117 117),(R Z7852 u52 52),(R u1 Z16 1)⟩,⟨Z884,Z5042,Z884,Z884⟩,⟨Z1790,Z5804,Z1790,Z1790⟩,⟨Z2838,Z6973,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4592,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5314,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6028,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),Z7347,(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4809 u117 117),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1224,Z5436,Z1224,Z1224⟩,⟨(R u46 Z2297 46),(R Z6432 u104 104),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3472,Z7546,Z3472,Z3472⟩⟩,⟨⟨Z692,Z4939,Z692,Z692⟩,⟨Z1574,(R Z5572 u93 93),Z1574,Z1574⟩,⟨(R Z2607 u122 122),Z6717,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3696,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4309 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,Z5205,Z915,Z915⟩,⟨Z1822,(R Z5828 u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7003,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4690 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,Z5344,Z1127,Z1127⟩,⟨(R u57 Z2099 57),Z6188,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z7405,Z3318,Z3318⟩⟩,⟨⟨Z519,(R (R Z4837 u63 63) u127 127),Z519,Z519⟩,⟨(R u121 Z1270 121),Z5476,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,(R (R Z6496 u28 28) u92 92),Z2402,Z2402⟩,⟨Z3528,(R Z7610 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z765,Z4961,Z765,Z765⟩,⟨Z1640,Z5619,Z1640,Z1640⟩,⟨Z2649,Z6795,Z2649,Z2649⟩,⟨Z3784,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4388 u93 93),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z997 84),(R Z5232 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1868 u108 108),Z5850,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2956 121),Z7209,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4742,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),Z5384,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2198,Z6260,Z2198,Z2198⟩,⟨Z3352,(R Z7457 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4877,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R Z1363 u28 28),(R Z5495 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2459,Z6572,Z2459,Z2459⟩,⟨Z3593,(R Z7658 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z798,Z4979,Z798,Z798⟩,⟨(R u65 Z1694 65),(R Z5643 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,Z6850,Z2698,Z2698⟩,⟨Z3835,(R Z7785 u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4465 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1023,(R (R Z5291 u63 63) u127 127),Z1023,Z1023⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5956,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z3046 121),Z7262,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4784,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1203 u20 20),Z5415,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2239 u108 108),Z6356,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3390,Z7503,Z3390,Z3390⟩⟩,⟨⟨Z632,(R (R Z4903 u63 63) u127 127),Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5523 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z6652,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3645,(R Z7703 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),Z5024,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5696,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6876 u52 52) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3997,(R Z7830 u52 52),Z3997,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),(R Z5047 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1797,(R (R Z5810 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2857,(R Z6980 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R Z269 u38 38),Z4624,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5321,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6052,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3199 126),(R (R Z7356 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u74 Z483 74),(R Z4818 u93 93),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1228,Z5440,Z1228,Z1228⟩,⟨Z2332,Z6448,Z2332,Z2332⟩,⟨Z3491,(R (R Z7578 u28 28) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z710 7),Z4945,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R (R Z5577 u93 93) u117 117),Z1584,Z1584⟩,⟨(R Z2612 u122 122),Z6725,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3729,(R (R Z7751 u28 28) u92 92),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4313 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z5210,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1829,Z1829⟩,⟨Z2926,(R Z7020 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R u7 Z317 7),(R Z4709 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5349,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6204,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩,⟨⟨(R Z541 u79 79),Z4843,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1282 u93 93),Z5481,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2426 u63 63),(R Z6516 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3547,(R Z7630 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z771,(R (R Z4965 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1653 u92 92),Z5625,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2657,Z6823,Z2657,Z2657⟩,⟨Z3803,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4406 u93 93) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z7235,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4747 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),Z5390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z6284,Z2212,Z2212⟩,⟨Z3359,(R Z7470 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u74 Z583 74),(R Z4885 u117 117),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1379,Z5500,Z1379,Z1379⟩,⟨(R u46 Z2467 46),(R Z6588 u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3611,(R Z7682 u108 108),Z3611,Z3611⟩⟩,⟨⟨Z802,Z4985,Z802,Z802⟩,⟨(R u65 Z1701 65),Z5672,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u84 Z2702 84),Z6857,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3860,(R Z7791 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4484,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1044,Z5296,Z1044,Z1044⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5980,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u121 Z3059 121),(R (R Z7283 u104 104) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4790,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R Z1207 u20 20),(R Z5422 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2248,Z6376,Z2248,Z2248⟩,⟨Z3428,Z7513,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u93 93),Z4925,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1541 126),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),(R Z6668 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R (R Z7733 u28 28) u92 92),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),Z5030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1753 106),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6905,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z4024,(R (R Z7835 u52 52) u104 104),Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R (R (R Z7844 u52 52) u104 104) u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R (R Z5035 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨Z2825,Z6950,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5303 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z6000,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7303 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4796,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2259,Z6404,Z2259,Z2259⟩,⟨Z3443,(R (R Z7524 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u46 Z661 46),Z4932,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1547 u93 93),(R (R (R Z5558 u63 63) u93 93) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2560,(R Z6688 u104 104),Z2560,Z2560⟩,⟨Z3668,(R (R Z7738 u28 28) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R (R Z5055 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1814,Z5818,Z1814,Z1814⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z6992 u28 28) u92 92),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u102 Z289 102),Z4644,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1114,(R Z5332 u93 93),Z1114,Z1114⟩,⟨(R Z2052 u38 38),(R Z6084 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3301 126),Z7367,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z493,Z4830,Z493,Z493⟩,⟨(R u57 Z1244 57),Z5449,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2345 u110 110),Z6468,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3505,(R (R Z7591 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4951 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z5585 u63 63) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),(R (R Z6769 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3756,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4347,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R Z5218 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1847,Z5841,Z1847,Z1847⟩,⟨(R u57 Z2939 57),(R Z7036 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4732 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5357,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z6224,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z551,Z4868,Z551,Z551⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5488,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2438,(R (R Z6536 u28 28) u92 92),Z2438,Z2438⟩,⟨Z3568,(R Z7639 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z779,(R Z4972 u93 93),Z779,Z779⟩,⟨(R Z1658 u92 92),Z5632,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2663,(R (R Z6842 u28 28) u92 92),Z2663,Z2663⟩,⟨Z3824,(R Z7777 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1015 84),Z5278,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1897,(R (R Z5862 u63 63) u127 127),Z1897,Z1897⟩,⟨Z3018,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4769,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1184,Z5400,Z1184,Z1184⟩,⟨Z2230,Z6316,Z2230,Z2230⟩,⟨Z3378,Z7478,Z3378,Z3378⟩⟩,⟨⟨Z609,(R Z4890 u117 117),Z609,Z609⟩,⟨(R Z1388 u92 92),(R Z5509 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6616 u108 108),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3619,(R (R Z7690 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z807 u79 79),(R (R Z4990 u63 63) u127 127),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1728,(R (R Z5679 u63 63) u127 127),Z1728,Z1728⟩,⟨(R u84 Z2708 84),(R Z6867 u52 52),(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3866,(R (R Z7808 u104 104) u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4092,(R (R Z7849 u52 52) u108 108),(R u1 Z12 1)⟩,⟨Z873,Z5039,Z873,Z873⟩,⟨Z1782,Z5800,Z1782,Z1782⟩,⟨Z2831,(R Z6957 u52 52),Z2831,Z2831⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5311 u63 63) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z6016 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z7333 u28 28) u92 92),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4806,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u84 Z1221 84),Z5431,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2264 u42 42),Z6420,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3469,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4936 u63 63) u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1558,(R Z5563 u93 93),Z1558,Z1558⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6704 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3691,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4255,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z5196,Z908,Z908⟩,⟨Z1818,(R (R Z5822 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2888,(R (R (R Z6997 u28 28) u92 92) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z294,Z4668,Z294,Z294⟩,⟨Z1124,(R (R (R Z5339 u63 63) u93 93) u127 127),Z1124,Z1124⟩,⟨Z2083,Z6176,Z2083,Z2083⟩,⟨(R u126 Z3305 126),(R Z7392 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z514,(R Z4834 u117 117),Z514,Z514⟩,⟨(R u57 Z1251 57),Z5473,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6484,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3521,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3521,Z3521⟩⟩,⟨⟨Z758,Z4957,Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5597 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2645,(R (R Z6783 u28 28) u92 92),Z2645,Z2645⟩,⟨Z3778,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4368 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z958,(R Z5227 u93 93),Z958,Z958⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5847 u117 117),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7203,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4737 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z5362 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2190,Z6248,Z2190,Z2190⟩,⟨Z3337,(R (R Z7452 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4874,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5492,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6560 u28 28) u92 92),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3579,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z795,(R Z4976 u93 93),Z795,Z795⟩,⟨(R u1 Z1672 1),(R Z5639 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2695,(R (R (R Z6846 u28 28) u52 52) u92 92),Z2695,Z2695⟩,⟨Z3830,Z7781,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z163,Z4443,Z163,Z163⟩,⟨(R (R u84 Z1020 84) u92 92),Z5285,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u102 Z1956 102),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z3032 57),Z7258,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4780 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨(R Z2236 u108 108),(R Z6344 u52 52),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3385,(R (R Z7484 u52 52) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z621,(R (R Z4897 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1392 u92 92),(R (R Z5517 u93 93) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2507,(R Z6640 u108 108),Z2507,Z2507⟩,⟨Z3635,(R (R Z7694 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),Z5021,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5689 u117 117),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u84 Z2712 84),Z6873,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3976,(R (R Z7825 u52 52) u104 104),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4107 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z5043 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,(R (R Z5806 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2848,Z6975,Z2848,Z2848⟩⟩,⟨⟨Z247,Z4616,Z247,Z247⟩,⟨Z1082,Z5318,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7351 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4810,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u84 Z1225 84),Z5437,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2299 46),(R Z6436 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3475,(R Z7555 u52 52),Z3475,Z3475⟩⟩,⟨⟨(R u74 Z695 74),Z4940,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R Z1577 u63 63),(R (R Z5573 u93 93) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2608 u122 122),Z6719,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3716,(R (R Z7748 u28 28) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4310 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5207 u63 63) u127 127),Z917,Z917⟩,⟨Z1823,Z5829,Z1823,Z1823⟩,⟨Z2905,(R Z7007 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z314 7),(R Z4693 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,Z5345,Z1128,Z1128⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6192,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3319,(R (R Z7413 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z529,Z4840,Z529,Z529⟩,⟨(R u121 Z1271 121),(R Z5477 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2403,Z6500,Z2403,Z2403⟩,⟨Z3530,(R Z7616 u52 52),Z3530,Z3530⟩⟩,⟨⟨Z768,(R Z4962 u117 117),Z768,Z768⟩,⟨Z1641,(R Z5621 u117 117),Z1641,Z1641⟩,⟨Z2651,(R (R Z6808 u28 28) u92 92),Z2651,Z2651⟩,⟨Z3786,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4392 u93 93),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z999 84),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5851 u63 63) u127 127),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u121 Z2957 121),(R Z7211 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4744,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),Z5385,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2206,Z6268,Z2206,Z2206⟩,⟨Z3353,Z7458,Z3353,Z3353⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z4882 u63 63) u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R Z1364 u28 28),Z5496,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2461,Z6576,Z2461,Z2461⟩,⟨Z3606,(R Z7671 u52 52),Z3606,Z3606⟩⟩,⟨⟨Z799,Z4982,Z799,Z799⟩,⟨(R u65 Z1695 65),(R (R Z5646 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2699 84),(R Z6851 u104 104),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3854,(R (R Z7787 u104 104) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4468 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1032,Z5293,Z1032,Z1032⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5964,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z3047 121),(R Z7268 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4785 u93 93),Z387,Z387⟩,⟨(R Z1204 u20 20),(R (R Z5416 u63 63) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2240 u108 108),Z6360,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3422,Z7505,Z3422,Z3422⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4921,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5524 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6656 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7716 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),(R Z5025 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1750 102),(R (R Z5697 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6878 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4004,(R Z7832 u52 52),Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4120 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z5048,Z897,Z897⟩,⟨Z1799,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1799,Z1799⟩,⟨Z2858,Z6983,Z2858,Z2858⟩⟩,⟨⟨(R Z270 u38 38),Z4628,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,Z5322,Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4820 u93 93),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1232,(R (R Z5442 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2334,Z6452,Z2334,Z2334⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4946,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5578 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2613,(R (R Z6754 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3732,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z5213,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,(R (R Z5836 u63 63) u127 127),Z1831,Z1831⟩,⟨(R Z2927 u104 104),(R Z7022 u104 104),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5351 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6208,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3323,(R Z7442 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z543,Z4844,Z543,Z543⟩,⟨Z1288,Z5482,Z1288,Z1288⟩,⟨(R Z2427 u63 63),(R Z6520 u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3550,(R Z7632 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z774,(R Z4966 u93 93),Z774,Z774⟩,⟨(R Z1654 u92 92),Z5626,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2658,(R (R Z6829 u28 28) u92 92),Z2658,Z2658⟩,⟨Z3805,Z7769,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),Z5249,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1888,(R (R Z5856 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z7242,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4748,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),Z5391,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,(R Z6288 u52 52),Z2213,Z2213⟩,⟨Z3372,(R Z7474 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4886,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1384,(R (R Z5502 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u46 Z2469 46),Z6592,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3613,(R (R Z7683 u52 52) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z803,Z4986,Z803,Z803⟩,⟨(R u65 Z1703 65),Z5673,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2704,(R Z6858 u104 104),Z2704,Z2704⟩,⟨Z3861,(R (R Z7792 u52 52) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z185,Z4485,Z185,Z185⟩,⟨Z1046,(R (R Z5297 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1977,Z5984,Z1977,Z1977⟩,⟨(R u121 Z3060 121),(R Z7287 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4791,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1208 u20 20),(R Z5423 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2249,Z6380,Z2249,Z2249⟩,⟨Z3430,Z7515,Z3430,Z3430⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4928,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1542 126),(R Z5551 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,(R (R Z7734 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),Z5031,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5706 u63 63) u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 Z2813 126),Z6906,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4040,(R Z7836 u104 104),Z4040,Z4040⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33062 ok33062)
