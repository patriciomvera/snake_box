import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s23998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918820093004709916) (lf 90117) (lf 90117)) (node (lf 128104984289417) (lf 112157300392012) (lf 128104984289417) (lf 128104984289417)) (node (lf 52232641470535) (lf 1071946878650138660) (lf 52232641470535) (lf 52232641470535)) (lf 3244301)) (node (node (lf 112161730035853) (lf 11543199788) (lf 112161730035853) (lf 112161730035853)) (node (lf 16107577512) (lf 138001997799494) (lf 16107577512) (lf 16107577512)) (lf 123160269373654) (lf 3211601)) (node (node (lf 117659959222418) (lf 9150593965840568942644) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074925) (lf 1130522264061280282) (lf 4094074925) (lf 4094074925)) (lf 1117024664621465768) (lf 3506557)) (node (node (lf 15235063971) (lf 1117010363385823290) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1130534361642156102) (lf 44535388921925) (lf 44535388921925)) (lf 958549) (lf 14227767307))) (node (node (node (lf 1597603) (lf 810740299017388072) (lf 1597603) (lf 1597603)) (node (lf 1400994) (lf 116555346903124) (lf 1400994) (lf 1400994)) (node (lf 66526963769431) (lf 1044942872669356094) (lf 66526963769431) (lf 66526963769431)) (lf 3195163)) (node (node (lf 5436219409) (lf 8855392013067104190508) (lf 5436219409) (lf 5436219409)) (node (lf 4094074901) (lf 1130517864806744072) (lf 4094074901) (lf 4094074901)) (lf 6913024067) (lf 3277151)) (node (node (lf 50031738740763) (lf 119858981978166) (lf 50031738740763) (lf 50031738740763)) (node (lf 401441) (lf 137999715647524) (lf 401441) (lf 401441)) (lf 1957999) (lf 1008892084880637963)) (node (node (lf 99517413531813) (lf 1117024657037197370) (lf 99517413531813) (lf 99517413531813)) (node (lf 1827025) (lf 7453250292487068925960) (lf 1827025) (lf 1827025)) (lf 16712130791) (lf 1008923970718318603))) (node (node (node (lf 13221601413) (lf 131952670539816) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1117010363385938006) (lf 95119232770189) (lf 95119232770189)) (lf 1558297154224275530) (lf 3506477)) (node (node (lf 46731190509587) (lf 98962757861428) (lf 46731190509587) (lf 46731190509587)) (node (lf 135252212596902) (lf 1130525561656688652) (lf 135252212596902) (lf 135252212596902)) (lf 61029808365607) (lf 3359083)) (node (node (lf 10478020867438799962132) (lf 8855392018564662329398) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 46734412128323) (lf 1130500274902138922) (lf 46734412128323) (lf 46734412128323)) (lf 132507192074417) (lf 11543085063)) (node (node (lf 100616656707747) (lf 119861129461846) (lf 100616656707747) (lf 100616656707747)) (node (lf 16175079633) (lf 6272640659568023879692) (lf 16175079633) (lf 16175079633)) (lf 25502318652) (lf 6346436651858344083484))) (node (node (node (lf 106507) (lf 1008898682622050344) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1117015860944126048) (lf 4228243495) (lf 4228243495)) (lf 15101305045) (lf 3522881)) (node (node (lf 14295408773) (lf 7896125296833490157620) (lf 14295408773) (lf 14295408773)) (node (lf 33539064422427) (lf 1130512368188047382) (lf 33539064422427) (lf 33539064422427)) (lf 1908841) (lf 3424627)) (node (node (lf 6375596059) (lf 14630469690) (lf 6375596059) (lf 6375596059)) (node (lf 15503777987) (lf 138001997414462) (lf 15503777987) (lf 15503777987)) (lf 2023669) (lf 100062672109579)) (node (node (lf 26940786647049) (lf 131956428636256) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698569923) (lf 8191102048734865047574) (lf 14698569923) (lf 14698569923)) (lf 3227907) (lf 100066027552796)))) (node (node (node (node (lf 155659) (lf 981870487788011548) (lf 155659) (lf 155659)) (node (lf 1044931881915941000) (lf 9150621000632472748108) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 103367511432038939215151174) (lf 972868784883220518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687)) (node (node (lf 253963) (lf 1116987273641410604) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 138004682154094) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315920) (lf 3424597)) (node (node (lf 14563844233) (lf 12214288438) (lf 14563844233) (lf 14563844233)) (node (lf 516155) (lf 137999849668640) (lf 516155) (lf 516155)) (lf 61030076801099) (lf 3408255)) (node (node (lf 8338730055520019054755) (lf 1080983764853276730) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 1130534361910591562) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007221) (lf 15435874315))) (node (node (node (lf 1409359877) (lf 11274764328) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 9150621005030519259220) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564384981) (lf 999913472794427454) (lf 14564384981) (lf 14564384981)) (lf 3522845)) (node (node (lf 1812127763) (lf 9150566939844758159404) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751380) (lf 1130484879725854732) (lf 134152566751380) (lf 134152566751380)) (lf 126459072495778) (lf 3490145)) (node (node (lf 85232590957989897477251082) (lf 12214681654) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 1130525563267301412) (lf 5033746499) (lf 5033746499)) (lf 62129856897071) (lf 774711497837576203)) (node (node (lf 810742502202319010) (lf 13691027532) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1958091) (lf 1071931485487349768) (lf 1958091) (lf 1958091)) (lf 16577781943) (lf 119853479051275))) (node (node (node (lf 7231862348606289805445) (lf 8265096200508301541416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 8486511200076538052698) (lf 792728653582860428) (lf 792728653582860428)) (lf 12765570287405265141786) (lf 3424565)) (node (node (lf 46732801122309) (lf 1116991671687921716) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986125593821334) (lf 1130496974890811412) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 108203214782563847118798918) (lf 3506539)) (node (node (lf 86322065875085) (lf 981884781439172662) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 1130514568553513002) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1085498367919390896) (lf 94564711235595)) (node (node (lf 126455112851618) (lf 14362165334) (lf 126455112851618) (lf 126455112851618)) (node (lf 5839167571) (lf 7453250294686092181516) (lf 5839167571) (lf 5839167571)) (lf 137455329968348) (lf 774704901707366428))) (node (node (node (lf 1155085) (lf 1080956277062664232) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 131948912394340) (lf 7583703087) (lf 7583703087)) (lf 14832803997) (lf 3162439)) (node (node (lf 117110136348821) (lf 9150503893848021368884) (lf 117110136348821) (lf 117110136348821)) (node (lf 32439015923739) (lf 1130531059885998102) (lf 32439015923739) (lf 32439015923739)) (lf 66528037642343) (lf 3408249)) (node (node (lf 86441664369572614550798358) (lf 868410) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 138002668585022) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 112155286781959)) (node (node (lf 7046832169) (lf 16107044964) (lf 7046832169) (lf 7046832169)) (node (lf 12544308436063486623812) (lf 7674611231267590848538) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3350935) (lf 981870486714007580)))) (node (node (node (node (lf 548883) (lf 1035913683316555804) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 8855401042256591503444) (lf 58827831894059) (lf 58827831894059)) (node (lf 8191327264458147414166) (lf 999892582073352234) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157)) (node (node (lf 2214731789) (lf 123156845821996) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 137997836353544) (lf 12148170915) (lf 12148170915)) (lf 123709958095064) (lf 3424599)) (node (node (lf 118757323341960) (lf 981884780365168694) (lf 118757323341960) (lf 118757323341960)) (node (lf 4228341807) (lf 138001997414432) (lf 4228341807) (lf 4228341807)) (lf 1630363545429098570) (lf 3539327)) (node (node (lf 55528357437477) (lf 126450683117626) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724033677) (lf 1130525566756962392) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479) (lf 981896874993221643))) (node (node (node (lf 2483200005) (lf 112161460944936) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 981902373222563926) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272277) (lf 1044953867785797694) (lf 15101272277) (lf 15101272277)) (lf 3162407)) (node (node (lf 10134659219) (lf 1116987273641754668) (lf 10134659219) (lf 10134659219)) (node (lf 3691405351) (lf 1130493675819008012) (lf 3691405351) (lf 3691405351)) (lf 107598678058756990325784612) (lf 3424613)) (node (node (lf 14631010459) (lf 8043699250522946633782) (lf 14631010459) (lf 14631010459)) (node (lf 13356277955) (lf 137999849865254) (lf 13356277955) (lf 13356277955)) (lf 16108085478) (lf 11274616839)) (node (node (lf 810742502202318980) (lf 136353133035596) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1071978771065159878) (lf 6272586616372495335436) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8121147481) (lf 1117012562409111563))) (node (node (node (lf 581639) (lf 8043744278822639026216) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 1035947768177016922) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 9224371956933029675210) (lf 3309881)) (node (node (lf 12147925139) (lf 119858847760436) (lf 12147925139) (lf 12147925139)) (node (lf 991287) (lf 1130517865612050452) (lf 991287) (lf 991287)) (lf 128108608413863) (lf 3375473)) (node (node (lf 990878240020267148) (lf 1035927976967716918) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163408068740) (lf 1130534359763107882) (lf 112163408068740) (lf 112163408068740)) (lf 958547) (lf 12080021511)) (node (node (lf 26940786663461) (lf 14630551642) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839151123) (lf 8781415867995595816972) (lf 5839151123) (lf 5839151123)) (lf 7449862207) (lf 9150359765465805717532))) (node (node (node (lf 81000834017446539126980612) (lf 1116985074618548264) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 9150666050922397696102) (lf 7583703085) (lf 7583703085)) (lf 6510338139) (lf 3293511)) (node (node (lf 10256632915856606773254) (lf 8486457135990288580660) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11584825526706189451290) (lf 1130494776270176282) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 62129454227497) (lf 3506553)) (node (node (lf 2617548835) (lf 112156897542202) (lf 2617548835) (lf 2617548835)) (node (lf 12175256454401242972170) (lf 138004682096702) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 2056403) (lf 119852807700491)) (node (node (lf 92919941079177) (lf 136354877866086) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307530437) (lf 972862187813453850) (lf 119311307530437) (lf 119311307530437)) (lf 3383707) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 1008922871877861460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9076798001593970114710) (lf 972874282441359408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 3288473609) (lf 131952938975276) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1130500272620437512) (lf 1482805) (lf 1482805)) (lf 1859683) (lf 3473755)) (node (node (lf 32437673631771) (lf 1116992771199549494) (lf 32437673631771) (lf 32437673631771)) (node (lf 516129) (lf 138004682096672) (lf 516129) (lf 516129)) (lf 16175177933) (lf 918820090991050763)) (node (node (lf 88253503491431971867082756) (lf 1080990361923141690) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854107422429315212) (lf 1130534363923857512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974903) (lf 981901273039798283))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (node (lf 11068316684945203691532) (lf 8855446079352376918102) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1794139) (lf 8560226106682844512324) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 137998105034764) (lf 34638307680295) (lf 34638307680295)) (lf 57731273482311) (lf 3359079)) (node (node (lf 18143888236565) (lf 8043735279319965663286) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1130522264866586662) (lf 15235342531) (lf 15235342531)) (lf 62129856716849) (lf 1116985074618007563)) (node (node (lf 88858040197222780681601030) (lf 126458065109076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1513262256791060496) (lf 8781343810401557757964) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 136905708437720) (lf 1117015860944044043))) (node (node (node (lf 9740061023700435124228) (lf 963862686348263464) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449485359) (lf 123152416669792) (lf 7449485359) (lf 7449485359)) (lf 15101305051) (lf 3506491)) (node (node (lf 10537312389) (lf 12080463924) (lf 10537312389) (lf 10537312389)) (node (lf 991273) (lf 1130493676490096662) (lf 991273) (lf 991273)) (lf 8781695141208057757862) (lf 3482023)) (node (node (lf 4228128799) (lf 1116992771199942710) (lf 4228128799) (lf 4228128799)) (node (lf 1468220762288046086) (lf 1130517867491098672) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 811091) (lf 100059450884107)) (node (node (lf 26940786663433) (lf 136354072559706) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 7453250299084138692628) (lf 14295916691) (lf 14295916691)) (lf 210014103650366) (lf 8486313007608072929308))) (node (node (node (lf 112711552966797) (lf 8486313016404165951532) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030833321) (lf 137999716098084) (lf 132503030833321) (lf 132503030833321)) (lf 12913153249393756520478) (lf 3457357)) (node (node (lf 84023517546408279781031942) (lf 8855401024664405458996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 1130511268944838682) (lf 4094124061) (lf 4094124061)) (lf 132506789404841) (lf 3391869)) (node (node (lf 6644129827) (lf 1080980466318344250) (lf 6644129827) (lf 6644129827)) (node (lf 120410282221763) (lf 1130514570432561222) (lf 120410282221763) (lf 120410282221763)) (lf 1728691) (lf 7114014731)) (node (node (lf 128104447402121) (lf 954875277900152908) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002017000365523092) (lf 107756703432736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681) (lf 131951865233436))))) (node (node (node (node (node (lf 155653) (lf 954848890023739420) (lf 155653) (lf 155653)) (node (lf 792726454291169416) (lf 1080976068271964236) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 47834326425623) (lf 8560289139485441769508) (lf 47834326425623) (lf 47834326425623)) (lf 3162383)) (node (node (lf 918828892453707908) (lf 981879282807029804) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 138002266234954) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 3244369)) (node (node (lf 10134659209) (lf 9150620987438333214772) (lf 10134659209) (lf 10134659209)) (node (lf 4094074909) (lf 1130525562596212762) (lf 4094074909) (lf 4094074909)) (lf 131957033582760) (lf 3539325)) (node (node (lf 11476983971) (lf 1008926169741606970) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1130517869235929162) (lf 44535388921869) (lf 44535388921869)) (lf 958517) (lf 15033171979))) (node (node (node (lf 106663500726404) (lf 819747495050919976) (lf 106663500726404) (lf 106663500726404)) (node (lf 1417261) (lf 1080980466318475348) (lf 1417261) (lf 1417261)) (node (lf 66526963769429) (lf 1071964470836232254) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 1204243) (lf 9150539918246993887276) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 1130525561388253192) (lf 3557072917) (lf 3557072917)) (lf 6913024035) (lf 3318163)) (node (node (lf 50031738707987) (lf 123157516910646) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441185969645944864) (lf 1130512369127571492) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 62129856929895) (lf 85768618082315)) (node (node (lf 95119098552453) (lf 116561923440716) (lf 95119098552453) (lf 95119098552453)) (node (lf 1958097) (lf 8560081958509419560968) (lf 1958097) (lf 1958097)) (lf 16712130775) (lf 117654858416139))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 9150621006130030886998) (lf 97318390243469) (lf 97318390243469)) (lf 1558297154224275482) (lf 3522861)) (node (node (lf 46732801122323) (lf 1035926877187293236) (lf 46732801122323) (lf 46732801122323)) (node (lf 135252212596886) (lf 1130534357749841932) (lf 135252212596886) (lf 135252212596886)) (lf 65428391780423) (lf 3391851)) (node (node (lf 10478020867438799962124) (lf 8043744286519220420662) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 55531042086981) (lf 93466340605994) (lf 55531042086981) (lf 55531042086981)) (lf 132506789224625) (lf 11543085067)) (node (node (lf 127005875314855) (lf 123159664394326) (lf 127005875314855) (lf 127005875314855)) (node (lf 132506252353741) (lf 7453232280287582666764) (lf 132506252353741) (lf 132506252353741)) (lf 2056429) (lf 756690503197851676))) (node (node (node (lf 221195) (lf 9150593959243499175976) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 9150666047623862812768) (lf 7449468967) (lf 7449468967)) (lf 15101305037) (lf 3547567)) (node (node (lf 14295670933) (lf 8265060178308352278580) (lf 14295670933) (lf 14295670933)) (node (lf 34638576115755) (lf 1130514567211335702) (lf 34638576115755) (lf 34638576115755)) (lf 62129454243941) (lf 3539315)) (node (node (lf 4228112407) (lf 15033172026) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 111058526748734) (lf 127008023044291) (lf 127008023044291)) (lf 2056437) (lf 1080963973643681803)) (node (node (lf 2751766537) (lf 136354475212896) (lf 2751766537) (lf 2751766537)) (node (lf 14698569875) (lf 999881586957074454) (lf 14698569875) (lf 14698569875)) (lf 3252619) (lf 7822239228152575868956)))) (node (node (node (node (lf 286731) (lf 9150593952646429409308) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1117004865827848268) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 999890383050096678) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455)) (node (node (lf 385035) (lf 112161729380396) (lf 385035) (lf 385035)) (node (lf 3959840803) (lf 1130480481410842632) (lf 3959840803) (lf 3959840803)) (lf 1585320401457315872) (lf 3490133)) (node (node (lf 10067542152) (lf 918834384642457654) (lf 10067542152) (lf 10067542152)) (node (lf 516151) (lf 138000118136864) (lf 516151) (lf 516151)) (lf 61030076801067) (lf 3441023)) (node (node (lf 1351717) (lf 1117012562409111610) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 1130525566220091472) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023543) (lf 868363))) (node (node (node (lf 2483101701) (lf 981877083783774248) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 1080980466318524500) (lf 33538124898341) (lf 33538124898341)) (node (lf 15101272279) (lf 1044949469739221054) (lf 15101272279) (lf 15101272279)) (lf 3522847)) (node (node (lf 5570224147) (lf 1008900881242652716) (lf 5570224147) (lf 5570224147)) (node (lf 1098977826827436180) (lf 1130485979237498892) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 57731139264581) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 131953610063926) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5570617411) (lf 1130534359360454692) (lf 5570617411) (lf 5570617411)) (lf 7449960551) (lf 810740295393411083)) (node (node (lf 774711505958748292) (lf 126457528238156) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1827015) (lf 8560262102494514708488) (lf 1827015) (lf 1827015)) (lf 16577650871) (lf 119853881704455))) (node (node (node (lf 73735) (lf 954855486690852904) (lf 73735) (lf 73735)) (node (lf 1062946280693907620) (lf 1008926170412744794) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 122610379350171) (lf 3473717)) (node (node (lf 10182836931262867980292) (lf 112162266251316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 450613) (lf 137998641905684) (lf 450613) (lf 450613)) (lf 108203214782563847118798886) (lf 3539307)) (node (node (lf 121506572230797) (lf 1008906378800791606) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 1130517867088445482) (lf 117111747289283) (lf 117111747289283)) (lf 1085498367650955440) (lf 94565113888779)) (node (node (lf 1035927981128999074) (lf 131955757547606) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6107603027) (lf 7674611223571009454092) (lf 6107603027) (lf 6107603027)) (lf 7986864223) (lf 94568469331996))) (node (node (node (lf 42334217805837) (lf 1116985074618499112) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 136347495776356) (lf 3288703017) (lf 3288703017)) (lf 14832738461) (lf 3211591)) (node (node (lf 117110136283269) (lf 7896161325630509187124) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455804051498) (lf 1130534358420930582) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62129454243881) (lf 3424633)) (node (node (lf 6509830173) (lf 16107044922) (lf 6509830173) (lf 6509830173)) (node (lf 50032947060803) (lf 138003205521470) (lf 50032947060803) (lf 50032947060803)) (lf 2023635) (lf 112155286781963)) (node (node (lf 57727649128457) (lf 16643981412) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544308436063486623764) (lf 7674638252865355120666) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3416479) (lf 85769020981276)))) (node (node (node (node (lf 548899) (lf 8855473069064303984668) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 9150548947436481200212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798002144061571222) (lf 1071950177185021994) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077)) (node (node (lf 3288473613) (lf 11543543852) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1130493675550572552) (lf 12148170899) (lf 12148170899)) (lf 123709958095056) (lf 3490135)) (node (node (lf 14496743560) (lf 100062269489206) (lf 14496743560) (lf 14496743560)) (node (lf 516157) (lf 138002265882656) (lf 516157) (lf 516157)) (lf 1630363545429098538) (lf 819740897712504843)) (node (node (lf 55528894308389) (lf 131948912345146) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886822541) (lf 1130531064717836382) (lf 130305886822541) (lf 130305886822541)) (lf 8121147447) (lf 1008918473160097803))) (node (node (node (lf 4630814725) (lf 116559507521576) (lf 4630814725) (lf 4630814725)) (node (lf 90671650296583557193433100) (lf 8486484176279750525014) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16711885013) (lf 1071978764487606334) (lf 16711885013) (lf 16711885013)) (lf 3211559)) (node (node (lf 10403094675) (lf 9150620983040286703660) (lf 10403094675) (lf 10403094675)) (node (lf 4228309031) (lf 1130494775330652172) (lf 4228309031) (lf 4228309031)) (lf 13134604253569890156580) (lf 3457381)) (node (node (lf 119857237680274) (lf 918834386253217846) (lf 119857237680274) (lf 119857237680274)) (node (lf 13624713411) (lf 1130512369261789222) (lf 13624713411) (lf 13624713411)) (lf 1974385) (lf 1008898681950502923)) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 693631312589963276) (lf 1712209) (lf 1712209)) (lf 8121032793) (lf 123152013983755))) (node (node (node (lf 1122313) (lf 8265105207707556298792) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 8855473103149164445786) (lf 3288719403) (lf 3288719403)) (lf 9224371956933029675162) (lf 3359035)) (node (node (lf 14295408787) (lf 123157382692916) (lf 14295408787) (lf 14295408787)) (node (lf 8120623145) (lf 1130534358286712852) (lf 8120623145) (lf 8120623145)) (lf 131407143297191) (lf 3408241)) (node (node (lf 120956816359564) (lf 8855473083357955145782) (lf 120956816359564) (lf 120956816359564)) (node (lf 116561454579844) (lf 138000520953904) (lf 116561454579844) (lf 116561454579844)) (lf 974947) (lf 12080021515)) (node (node (lf 2751782949) (lf 126458467762266) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 1071933684510605324) (lf 14430150867) (lf 14430150867)) (lf 210014640652382) (lf 810733698726395932))) (node (node (node (lf 95118293049477) (lf 9150666016837537234984) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703081) (lf 1117024657037197418) (lf 7583703081) (lf 7583703081)) (lf 6510338135) (lf 3342663)) (node (node (lf 10256777031044682629126) (lf 8855392017465150701620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499771) (lf 1130496975293464602) (lf 499771) (lf 499771)) (lf 66527500738601) (lf 3187075)) (node (node (lf 2885984291) (lf 1035940071326974010) (lf 2885984291) (lf 2885984291)) (node (lf 12175328511995280900106) (lf 1130512371275055172) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2056371) (lf 123151745236999)) (node (node (lf 128104447402149) (lf 16107044970) (lf 128104447402149) (lf 128104447402149)) (node (lf 9003002018649834406084) (lf 765702099425329184) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 9150359772062875484200) (lf 1597573) (lf 1597573)) (node (lf 11544125602) (lf 8855446078252865290324) (lf 11544125602) (lf 11544125602)) (node (lf 1777753) (lf 8560262124484747264048) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 5435957257) (lf 136350985551916) (lf 5435957257) (lf 5435957257)) (node (lf 3557187621) (lf 137997836599304) (lf 3557187621) (lf 3557187621)) (lf 6913040483) (lf 3490139)) (node (node (lf 32437539397651) (lf 112162400469046) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228259873) (lf 1130494776941264932) (lf 4228259873) (lf 4228259873)) (lf 16175177901) (lf 954848888546885643)) (node (node (lf 95119098552483) (lf 1117019159478976570) (lf 95119098552483) (lf 95119098552483)) (node (lf 8707854109071898083468) (lf 6272523563778688778248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798679) (lf 1008922871206674443))) (node (node (node (lf 13221568645) (lf 11275108392) (lf 13221568645) (lf 13221568645)) (node (lf 11068316686594672459788) (lf 9150593984532266614870) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232909905995) (lf 8560289163674697580624) (lf 52232909905995) (lf 52232909905995)) (lf 3195179)) (node (node (lf 14161240211) (lf 819754095341912116) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 1130512367516958732) (lf 34638307581975) (lf 34638307581975)) (lf 61029942616135) (lf 3408231)) (node (node (lf 18143888236557) (lf 8265096208204882935862) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1130525563401519142) (lf 15235375299) (lf 15235375299)) (lf 1657386792662138960) (lf 810742494416699403)) (node (node (lf 88859811084653856798556166) (lf 14227947604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1513271052884082704) (lf 765688905285763084) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 1121531563521933528) (lf 7114358795))) (node (node (node (lf 1188972292932182022) (lf 9150548923247225389096) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3154468903) (lf 1080987063388242016) (lf 3154468903) (lf 3154468903)) (lf 14832853205) (lf 3522875)) (node (node (lf 12147990677) (lf 131953475846196) (lf 12147990677) (lf 12147990677)) (node (lf 1405189058061565992) (lf 1130494776001740822) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 9076843046387410583718) (lf 3539313)) (node (node (lf 6375612447) (lf 13690830906) (lf 6375612447) (lf 6375612447)) (node (lf 1468229558381068294) (lf 1130525564072607792) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 811059) (lf 918834384642424843)) (node (node (lf 2751782921) (lf 15033204832) (lf 2751782921) (lf 2751782921)) (node (lf 14698602707) (lf 972858889278570516) (lf 14698602707) (lf 14698602707)) (lf 3162371) (lf 8855247889082935050268))) (node (node (node (lf 94568470126724) (lf 9150395803058917769260) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879678120) (lf 137999850315814) (lf 11879678120) (lf 11879678120)) (lf 123710025195735) (lf 3490125)) (node (node (lf 12282159251) (lf 9150548929844295155764) (lf 12282159251) (lf 12282159251)) (node (lf 499765) (lf 1130512368456482842) (lf 499765) (lf 499765)) (lf 136904835915945) (lf 3416479)) (node (node (lf 11208532131) (lf 1117009263874179130) (lf 11208532131) (lf 11208532131)) (node (lf 14698504387) (lf 1130517868967493702) (lf 14698504387) (lf 14698504387)) (lf 9224480056518695862450) (lf 131948912001035)) (node (node (lf 97318121808009) (lf 8043744298613848326220) (lf 97318121808009) (lf 97318121808009)) (node (lf 9003002018649834291348) (lf 7453250307880231714852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293449) (lf 136349911810076))))) (node (node (node (node (node (lf 286725) (lf 9150539909450900865052) (lf 286725) (lf 286725)) (node (lf 1044931881915957412) (lf 1117004865827799116) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 65427317907527) (lf 8781695104366632828964) (lf 65427317907527) (lf 65427317907527)) (lf 3211535)) (node (node (lf 139275) (lf 1008900880973905964) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 138002668888144) (lf 3691421747) (lf 3691421747)) (lf 53332689952801) (lf 3375445)) (node (node (lf 14563860629) (lf 1116991671688314932) (lf 14563860629) (lf 14563860629)) (node (lf 4094009373) (lf 1130531060154433562) (lf 4094009373) (lf 4094009373)) (lf 136355080093864) (lf 3359103)) (node (node (lf 12013887651) (lf 1035947767908483130) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1130525565817438282) (lf 42336231399437) (lf 42336231399437)) (lf 2040053) (lf 819207))) (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1117009263874310228) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709622509781) (lf 999907975236206654) (lf 123709622509781) (lf 123709622509781)) (lf 3473693)) (node (node (lf 1543675923) (lf 9150548925446248644652) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1130531058946473992) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15504007363) (lf 3408225)) (node (node (lf 85231410240267290920763402) (lf 12214632502) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 1130514568150859812) (lf 1597507) (lf 1597507)) (lf 7584211051) (lf 85769020735499)) (node (node (lf 99517145063557) (lf 117661435084876) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663175) (lf 972852292208803848) (lf 1663175) (lf 1663175)) (lf 16712130743) (lf 1117010363385823243))) (node (node (node (lf 13221666949) (lf 918826690074476584) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 1117010363385987158) (lf 130304007577741) (lf 130304007577741)) (lf 1558297154224209946) (lf 3178801)) (node (node (lf 46731190509573) (lf 98963160514612) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107986125593821334) (lf 1130488178797658132) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 65428391780391) (lf 3441003)) (node (node (lf 10478020865789331144716) (lf 963870382929657910) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953868503918561476612) (lf 138000118300714) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1085498367919587536) (lf 954857684640038923)) (node (node (lf 127005875298467) (lf 14362116182) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429430988) (lf 765688906628022284) (lf 131956429430988) (lf 131956429430988)) (lf 2056413) (lf 92369446043676))) (node (node (node (lf 352267) (lf 1035920280117870632) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1080990361923141732) (lf 7449600047) (lf 7449600047)) (lf 15101304989) (lf 3178821)) (node (node (lf 99516339626117) (lf 8486421107193269551156) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115739) (lf 1130517865746268182) (lf 34638576115739) (lf 34638576115739)) (lf 66527500755045) (lf 3252619)) (node (node (lf 6375596055) (lf 819258) (lf 6375596055) (lf 6375596055)) (node (lf 15503909063) (lf 138002265882686) (lf 15503909063) (lf 15503909063)) (lf 2007219) (lf 1116992771199516683)) (node (node (lf 57727112224777) (lf 15435874404) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 1071939182068744214) (lf 1744981) (lf 1744981)) (lf 3260675) (lf 10469457948)))) (node (node (node (node (lf 548875) (lf 1080949679992897564) (lf 548875) (lf 548875)) (node (lf 32438747504683) (lf 9150666036628746534988) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511405016791359471638) (lf 8781695105466144456742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326223)) (node (node (lf 9961448981879765155846) (lf 116559775957036) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3959840787) (lf 1130485978969063432) (lf 3959840787) (lf 3959840787)) (lf 1585320401054597152) (lf 3359063)) (node (node (lf 118757323341960) (lf 954863182198292534) (lf 118757323341960) (lf 118757323341960)) (node (lf 516127) (lf 138000520839200) (lf 516127) (lf 516127)) (lf 61030076604459) (lf 3473791)) (node (node (lf 55528894275619) (lf 123152013983802) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082829) (lf 1130531063778312272) (lf 114912724082829) (lf 114912724082829)) (lf 991351) (lf 16107044875))) (node (node (node (lf 4630585349) (lf 92366090747944) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 1117009263874359380) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885015) (lf 1071971067906097214) (lf 16711885015) (lf 16711885015)) (lf 3277089)) (node (node (lf 3422773267) (lf 9150593961442522431532) (lf 3422773267) (lf 3422773267)) (node (lf 134152566636692) (lf 1130488178260787212) (lf 134152566636692) (lf 134152566636692)) (lf 13134604255219359170628) (lf 3375461)) (node (node (lf 120407060603027) (lf 136351656640566) (lf 120407060603027) (lf 120407060603027)) (node (lf 5570650179) (lf 1130496976098770982) (lf 5570650179) (lf 5570650179)) (lf 13503521126143666995246) (lf 819747494782369803)) (node (node (lf 810740302977712260) (lf 13691076684) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1958087) (lf 8781695088973470040072) (lf 1958087) (lf 1958087)) (lf 2039929) (lf 119853881704459))) (node (node (node (lf 188423) (lf 954855487093506088) (lf 188423) (lf 188423)) (node (lf 1062946280693907596) (lf 9150593986731289870426) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 122610245066907) (lf 3522869)) (node (node (lf 10182981059645083369476) (lf 116560312827956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8120623157) (lf 1130512368053829652) (lf 8120623157) (lf 8120623157)) (lf 108203214755541699262988326) (lf 3211631)) (node (node (lf 120956816408724) (lf 100062672486454) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289221) (lf 1130525563669954602) (lf 117111747289221) (lf 117111747289221)) (lf 1085497268139327664) (lf 1080958476085461003)) (node (node (lf 126456052375714) (lf 136353804124246) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107619411) (lf 8191120057635816423436) (lf 6107619411) (lf 6107619411)) (lf 7986864191) (lf 774704904525938716))) (node (node (node (lf 80999653353768227677749252) (lf 1035920280386322472) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 1117024657037197412) (lf 62125695672361) (lf 62125695672361)) (lf 1826911) (lf 3227975)) (node (node (lf 7822230220957683957892) (lf 8265096207105371308084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455804051482) (lf 137999044313114) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 66527500754985) (lf 3449251)) (node (node (lf 10625756950164884652048) (lf 16643981370) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 138003608223806) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 117653516009483)) (node (node (lf 7046766601) (lf 15435907174) (lf 7046766601) (lf 7046766601)) (node (lf 12544308434414017740820) (lf 882790193923866650) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3482023) (lf 112160655638556)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150620974244193681436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 9150566961834990714964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076770979996205891734) (lf 8191264189316566958122) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293461)) (node (node (lf 5435957261) (lf 126455380754476) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 1130494775062216712) (lf 12282388643) (lf 12282388643)) (lf 123709958062288) (lf 3359067)) (node (node (lf 14496727176) (lf 1035927976698921014) (lf 14496727176) (lf 14496727176)) (node (lf 4228358193) (lf 138002668584992) (lf 4228358193) (lf 4228358193)) (lf 1630363545428901930) (lf 85765799510027)) (node (node (lf 55528894341157) (lf 136347495727162) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898132676) (lf 1130534363252768862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974951) (lf 112156897542155))) (node (node (node (lf 9463472261) (lf 117659019165736) (lf 9463472261) (lf 9463472261)) (node (lf 11068316686594672508964) (lf 9150566962934502342742) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16711950553) (lf 1071984262045827134) (lf 16711950553) (lf 16711950553)) (lf 3227943)) (node (node (lf 14161191059) (lf 1080958476085968940) (lf 14161191059) (lf 14161191059)) (node (lf 4228309015) (lf 1130496974353940492) (lf 4228309015) (lf 4228309015)) (lf 13134604255219358924836) (lf 3506533)) (node (node (lf 14631002258) (lf 8486421108292781178934) (lf 14631002258) (lf 14631002258)) (node (lf 13624729795) (lf 1130514568285077542) (lf 13624729795) (lf 13624729795)) (lf 62129856913489) (lf 92365687947275)) (node (node (lf 56628540153895) (lf 123159530176596) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192781) (lf 7453178237092054122508) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466164312) (lf 123152416636939))) (node (node (node (lf 9740061023700435124228) (lf 963862685945610280) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 1080983764853407834) (lf 3288719399) (lf 3288719399)) (lf 9224371956933029609626) (lf 3391803)) (node (node (lf 99516339626131) (lf 12080414772) (lf 99516339626131) (lf 99516339626131)) (node (lf 434217) (lf 1130488178931875862) (lf 434217) (lf 434217)) (lf 9076870068535266394310) (lf 3441009)) (node (node (lf 2214846491) (lf 9150620988537844842550) (lf 2214846491) (lf 2214846491)) (node (lf 116561924366468) (lf 1130512369932877872) (lf 116561924366468) (lf 116561924366468)) (lf 974931) (lf 1080962874132037643)) (node (node (lf 22542605918217) (lf 14630600794) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698586323) (lf 7453376395475658784780) (lf 14698586323) (lf 14698586323)) (lf 210014640652350) (lf 98966515908636))) (node (node (node (lf 112710479093893) (lf 98967589650476) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703057) (lf 137998105485324) (lf 7583703057) (lf 7583703057)) (lf 6376087639) (lf 3195211)) (node (node (lf 10256777044238822162438) (lf 8265105214304626065460) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094124085) (lf 1130500273828397082) (lf 4094124085) (lf 4094124085)) (lf 66528037642281) (lf 3219847)) (node (node (lf 2886000675) (lf 112157300195386) (lf 2886000675) (lf 2886000675)) (node (lf 12175328519691862294538) (lf 1130525565414785092) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1859795) (lf 6711361547)) (node (node (lf 97318121824393) (lf 16643981418) (lf 97318121824393) (lf 97318121824393)) (node (lf 9003002018649834406036) (lf 93462649454624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529) (lf 10469802012)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (node (lf 1409195) (lf 9150593983432754987092) (lf 1409195) (lf 1409195)) (node (lf 53332287348821) (lf 8781695110963702595632) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 3288604689) (lf 918828888695078956) (lf 3288604689) (lf 3288604689)) (node (lf 3557187605) (lf 1130512367248523272) (lf 3557187605) (lf 3557187605)) (lf 7181475939) (lf 3539291)) (node (node (lf 50029725442067) (lf 116560447045686) (lf 50029725442067) (lf 50029725442067)) (node (lf 499761) (lf 1130496975964553252) (lf 499761) (lf 499761)) (lf 15906480301) (lf 963856087935844363)) (node (node (lf 99517145063587) (lf 131948912394298) (lf 99517145063587) (lf 99517145063587)) (node (lf 1712331) (lf 6494001586253917896712) (lf 1712331) (lf 1712331)) (lf 7986798647) (lf 116554944118795))) (node (node (node (lf 10000375941) (lf 126455112319016) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 1035945568885309526) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 8781695128555888640080) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)) (node (node (lf 7748434236364146507923) (lf 12080070708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 1130514566540247052) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 61029942616103) (lf 3424615)) (node (node (lf 15944730714125) (lf 954863183272247350) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1130531060959739942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792662138928) (lf 819749693805658123)) (node (node (lf 88859811120685952419553286) (lf 131955623329876) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12396716473473078755344) (lf 6272631652368769122316) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 136905574121688) (lf 131948912345099))) (node (node (node (lf 11342520453) (lf 981877084857778216) (lf 11342520453) (lf 11342520453)) (node (lf 4228243499) (lf 1117015860944076896) (lf 4228243499) (lf 4228243499)) (lf 14832853197) (lf 3350935)) (node (node (lf 14295474325) (lf 136351522422836) (lf 14295474325) (lf 14295474325)) (node (lf 34638710399019) (lf 1130496975025029142) (lf 34638710399019) (lf 34638710399019)) (lf 9076870068535266164902) (lf 3359091)) (node (node (lf 2080595991) (lf 14227767354) (lf 2080595991) (lf 2080595991)) (node (lf 1468229559387742214) (lf 1130534360165761072) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 679987) (lf 1008906378532012043)) (node (node (lf 7046766631) (lf 126458870415456) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 8560289130689348747284) (lf 14430134467) (lf 14430134467)) (lf 3187075) (lf 9150395794262824747036))) (node (node (node (lf 112160656171140) (lf 100067101294636) (lf 112160656171140) (lf 112160656171140)) (node (lf 131953275011240) (lf 138000118751274) (lf 131953275011240) (lf 131953275011240)) (lf 15101321431) (lf 3539277)) (node (node (lf 14429905047) (lf 8486511179185817124916) (lf 14429905047) (lf 14429905047)) (node (lf 499757) (lf 1130514567479771162) (lf 499757) (lf 499757)) (lf 136905372803241) (lf 3441021)) (node (node (lf 11476967587) (lf 981902372551442490) (lf 11476967587) (lf 11476967587)) (node (lf 119860459299010) (lf 1130525565549002822) (lf 119860459299010) (lf 119860459299010)) (lf 991349) (lf 13690830859)) (node (node (lf 128104984289445) (lf 8265123241897275113548) (lf 128104984289445) (lf 128104984289445)) (node (lf 1761367) (lf 7674611236765148987428) (lf 1761367) (lf 1761367)) (lf 3178765) (lf 8265060165114212745244))))) (node (node (node (node (node (lf 548869) (lf 9150548916650155622428) (lf 548869) (lf 548869)) (node (lf 1044928033423917192) (lf 8855473095452583051340) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 52232641372183) (lf 8560081975002093977638) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 90119) (lf 94564711350316) (lf 90119) (lf 90119)) (node (lf 3959857203) (lf 138003608412254) (lf 3959857203) (lf 3959857203)) (lf 53332287299617) (lf 3391829)) (node (node (lf 14563860617) (lf 9150666023434607001652) (lf 14563860617) (lf 14563860617)) (node (lf 4228341815) (lf 1130534358689366042) (lf 4228341815) (lf 4228341815)) (lf 136355549880488) (lf 3383707)) (node (node (lf 15235113123) (lf 119853881704506) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104460) (lf 1130531063375659082) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2007253) (lf 819211))) (node (node (node (lf 872488965) (lf 819747498272145448) (lf 872488965) (lf 872488965)) (node (lf 33538393350187) (lf 1035944469642133588) (lf 33538393350187) (lf 33538393350187)) (node (lf 136903762043093) (lf 1071965570347876414) (lf 136903762043093) (lf 136903762043093)) (lf 3490077)) (node (node (lf 1812111379) (lf 8486484153190006341676) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751396) (lf 1130534357481406472) (lf 134152566751396) (lf 134152566751396)) (lf 15504007331) (lf 3440993)) (node (node (lf 85232590831888008332066826) (lf 126456051843126) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1130517866685792292) (lf 4765294659) (lf 4765294659)) (lf 7584211047) (lf 1080949679992307723)) (node (node (lf 99517413499013) (lf 123158993305676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1827019) (lf 999873890375680008) (lf 1827019) (lf 1827019)) (lf 16577781975) (lf 1008926169741606923))) (node (node (node (lf 13221798021) (lf 7896161319033439420456) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 9150666042126304673878) (lf 130303739076749) (lf 130303739076749)) (lf 1558295504352788506) (lf 3375413)) (node (node (lf 46732801187861) (lf 1080962874132086836) (lf 46732801187861) (lf 46732801187861)) (node (lf 135252212498582) (lf 137998641659924) (lf 135252212498582) (lf 135252212498582)) (lf 61029808136231) (lf 3457387)) (node (node (lf 10478020867438799912972) (lf 8486484158687564480566) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11953940561512599404548) (lf 1130512369530224682) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1085498367919587504) (lf 1008900880973791243)) (node (node (lf 100066833784994) (lf 126458199326806) (lf 100066833784994) (lf 100066833784994)) (node (lf 1728595) (lf 7305676342096147333132) (lf 1728595) (lf 1728595)) (lf 1941725) (lf 6641602571436743295004))) (node (node (node (lf 614411) (lf 92366091092008) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1117019159478976612) (lf 1450033) (lf 1450033)) (lf 14832804045) (lf 3342661)) (node (node (lf 117108525670533) (lf 8855355988668131672116) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1130525562327777302) (lf 34638576050203) (lf 34638576050203)) (lf 57731273498665) (lf 3375481)) (node (node (lf 6375858207) (lf 15435874362) (lf 6375858207) (lf 6375858207)) (node (lf 126458200121538) (lf 114357061681214) (lf 126458200121538) (lf 126458200121538)) (lf 2056439) (lf 475147)) (node (node (lf 3288670217) (lf 868452) (lf 3288670217) (lf 3288670217)) (node (lf 46734814781461) (lf 7453250302382673575962) (lf 46734814781461) (lf 46734814781461)) (lf 3318163) (lf 918820090991296540)))) (node (node (node (node (lf 286739) (lf 1116978477548732444) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 963886875604074580) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061571270) (lf 936842186350641194) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773)) (node (node (lf 1140957193) (lf 117659287601196) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 1130488177992351752) (lf 12282405043) (lf 12282405043)) (lf 1013431976714764496) (lf 3408215)) (node (node (lf 14496743572) (lf 963870381587251254) (lf 14496743572) (lf 14496743572)) (node (lf 4228341815) (lf 16844832800) (lf 4228341815) (lf 4228341815)) (lf 58830516477995) (lf 3506559)) (node (node (lf 29140078370853) (lf 1117015860944044090) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713566560397) (lf 1130534362313244752) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 16643981323))) (node (node (node (lf 2483134469) (lf 1116985074618155048) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 9150666041026793046100) (lf 33538393350181) (lf 33538393350181)) (node (lf 136904298930389) (lf 999917870841004094) (lf 136904298930389) (lf 136904298930389)) (lf 3178789)) (node (node (lf 5570256915) (lf 1080958476085919788) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 137998104789004) (lf 1499191) (lf 1499191)) (lf 13134604255219359170596) (lf 3391845)) (node (node (lf 10470252690) (lf 7896125297933001785398) (lf 10470252690) (lf 10470252690)) (node (lf 6644392003) (lf 1130500274633703462) (lf 6644392003) (lf 6644392003)) (lf 16175194343) (lf 92362869374987)) (node (node (lf 810742502000967812) (lf 131955086458956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1958111) (lf 6272568601973985820684) (lf 1958111) (lf 1958111)) (lf 8121147497) (lf 1080983764853276683))) (node (node (node (lf 319495) (lf 9150539916047970631720) (lf 319495) (lf 319495)) (node (lf 1062944631225090188) (lf 1117012562409193562) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 120410684874907) (lf 3408183)) (node (node (lf 10182981059645553156100) (lf 117659824472116) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 450601) (lf 1130514567077117972) (lf 450601) (lf 450601)) (lf 131407277777063) (lf 3285391)) (node (node (lf 120956816408716) (lf 1080963973644058678) (lf 120956816408716) (lf 120956816408716)) (node (lf 116561924366530) (lf 1071950177655177258) (lf 116561924366530) (lf 116561924366530)) (lf 958563) (lf 819754091852234763)) (node (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (node (lf 5839151171) (lf 8560054939110678544396) (lf 5839151171) (lf 5839151171)) (lf 7986733119) (lf 774704904928591900))) (node (node (node (lf 81000833945388945089052676) (lf 8855473075661373751336) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 1117019159479009382) (lf 3288702993) (lf 3288702993)) (lf 53332690034775) (lf 3260743)) (node (node (lf 1237015) (lf 954862083760619572) (lf 1237015) (lf 1237015)) (node (lf 11584834534455803985946) (lf 1130493676758532122) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 66528037642341) (lf 3473785)) (node (node (lf 1335331) (lf 981896874993221690) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 138004279394366) (lf 58829979607107) (lf 58829979607107)) (lf 2056419) (lf 119852807700487)) (node (node (lf 97318121824421) (lf 131956831289446) (lf 97318121824421) (lf 97318121824421)) (node (lf 12544308436063486509076) (lf 936833390257618970) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3514795) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 9150666010240467468316) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 1008922871475208276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9076798002144061472918) (lf 8781695107665167712298) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326229)) (node (node (lf 2214731785) (lf 11543593004) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1130496974085505032) (lf 12282388627) (lf 12282388627)) (lf 123709823844560) (lf 3391835)) (node (node (lf 1269787) (lf 100062672142390) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 138003608223776) (lf 516145) (lf 516145)) (lf 1630361895557480490) (lf 10469212171)) (node (node (lf 55528357404677) (lf 126450951569466) (lf 55528357404677) (lf 55528357404677)) (node (lf 8707854109071898132620) (lf 1071984262515638376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974935) (lf 112157300195339))) (node (node (node (lf 10000343173) (lf 119858042454056) (lf 10000343173) (lf 10000343173)) (node (lf 11068316686594672508940) (lf 8486511197877514797142) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1117015867454570708) (lf 7969930296323065118788) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260711)) (node (node (lf 10403111059) (lf 9150666019036560490540) (lf 10403111059) (lf 10403111059)) (node (lf 3691307031) (lf 1130500272888872972) (lf 3691307031) (lf 3691307031)) (lf 1892455) (lf 3539301)) (node (node (lf 1286173) (lf 918834386655871030) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 1130517866820010022) (lf 14161600707) (lf 14161600707)) (lf 62129856913457) (lf 92366090600459)) (node (node (lf 56628540203047) (lf 14227898452) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750395921) (lf 8191048000041778364428) (lf 53331750395921) (lf 53331750395921)) (lf 136905708437736) (lf 1080987063388209163))) (node (node (node (lf 1188959098322862084) (lf 8486466136592473571368) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228259887) (lf 1035951066443448416) (lf 4228259887) (lf 4228259887)) (lf 9224362949183415074970) (lf 3473723)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (node (lf 991285) (lf 137998775877654) (lf 991285) (lf 991285)) (lf 9076870068535266394278) (lf 3457393)) (node (node (lf 2214846487) (lf 1080963973644107830) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1130514568956166192) (lf 1630279) (lf 1630279)) (lf 974899) (lf 1116991671687872523)) (node (node (lf 3288670247) (lf 131956025983066) (lf 3288670247) (lf 3288670247)) (node (lf 14295916739) (lf 8781559983183671934988) (lf 14295916739) (lf 14295916739)) (lf 210014640521278) (lf 7822230220953321111580))) (node (node (node (lf 112711552835717) (lf 810742497637990444) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494582086001678942224) (lf 137999045009434) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6376054815) (lf 3375437)) (node (node (lf 10256777044239291965446) (lf 8486466143189543338036) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094124077) (lf 137999044558874) (lf 4094124077) (lf 4094124077)) (lf 136905372803303) (lf 3375485)) (node (node (lf 3422904355) (lf 116554944118842) (lf 3422904355) (lf 3422904355)) (node (lf 13758980291) (lf 1130534361507938372) (lf 13758980291) (lf 13758980291)) (lf 1859763) (lf 7114014727)) (node (node (lf 128104984289447) (lf 136355548954736) (lf 128104984289447) (lf 128104984289447)) (node (lf 9002984002601856041108) (lf 909820588183601184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913) (lf 126454307012636)))) (node (node (node (node (lf 1597587) (lf 7822230227550390878248) (lf 1597587) (lf 1597587)) (node (lf 11544125602) (lf 1035944469373681748) (lf 11544125602) (lf 11544125602)) (node (lf 66526426882133) (lf 972885277557686334) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 5436088337) (lf 954857685714108460) (lf 5436088337) (lf 5436088337)) (node (lf 4094074917) (lf 1130514566271811592) (lf 4094074917) (lf 4094074917)) (lf 7181492323) (lf 3244383)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (node (lf 499745) (lf 1130500274499485732) (lf 499745) (lf 499745)) (lf 131957301805228) (lf 981870486713761803)) (node (node (lf 99517413499043) (lf 136347495776314) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712327) (lf 8560036922513145774088) (lf 1712327) (lf 1712327)) (lf 7986667575) (lf 116555346771979))) (node (node (node (lf 11074117765) (lf 11275157544) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 1080981565830103126) (lf 97318390292621) (lf 97318390292621)) (node (lf 50033349713947) (lf 8781695136252470034526) (lf 50033349713947) (lf 50033349713947)) (lf 3457325)) (node (node (lf 1220629) (lf 954862082686664756) (lf 1220629) (lf 1220629)) (node (lf 100617260679318) (lf 1130517865075179532) (lf 100617260679318) (lf 100617260679318)) (lf 57731273252903) (lf 3457383)) (node (node (lf 18143888187405) (lf 954863183674900534) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1130534359494672422) (lf 1613893) (lf 1613893)) (lf 1657386792259289136) (lf 94561892663307)) (node (node (lf 88859811120685952352403462) (lf 136353669906516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513271053890756624) (lf 7453223273088327909388) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 2056411) (lf 131948912394251))) (node (node (node (lf 11275411588) (lf 1008898682219397160) (lf 11275411588) (lf 11275411588)) (node (lf 7449468971) (lf 9150621011627589025888) (lf 7449468971) (lf 7449468971)) (lf 14832853149) (lf 3408193)) (node (node (lf 12147925125) (lf 7822338320538517733428) (lf 12147925125) (lf 12147925125)) (node (lf 34638710399003) (lf 137998776123414) (lf 34638710399003) (lf 34638710399003)) (lf 9076870067985174806694) (lf 3391859)) (node (node (lf 4228112411) (lf 14362001466) (lf 4228112411) (lf 4228112411)) (node (lf 12027736550504384708614) (lf 138001863180350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13651122103079349665842) (lf 100062269456395)) (node (node (lf 3288670245) (lf 15033253984) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 8781695095570539806740) (lf 14430134419) (lf 14430134419)) (lf 3195139) (lf 819740897981153308))) (node (node (node (lf 112161729912964) (lf 819749697295401004) (lf 112161729912964) (lf 112161729912964)) (node (lf 16107577516) (lf 16845283390) (lf 16107577516) (lf 16107577516)) (lf 14967070935) (lf 3178833)) (node (node (lf 118209782145171) (lf 8855446060660679245876) (lf 118209782145171) (lf 118209782145171)) (node (lf 499741) (lf 1130517866014703642) (lf 499741) (lf 499741)) (lf 136355549880550) (lf 3473789)) (node (node (lf 12013838499) (lf 1008923970718318650) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1130531063107223622) (lf 1679437) (lf 1679437)) (lf 958565) (lf 14227767303)) (node (node (lf 128104447385737) (lf 1035940071327170636) (lf 128104447385737) (lf 128104447385737)) (node (lf 52232775721031) (lf 8191120070829955956772) (lf 52232775721031) (lf 52232775721031)) (lf 3195149) (lf 8486421093999130017820))))))
set_option maxRecDepth 524288 in
private def p23998 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16e42198707083624fc3428c748c63158c2b98567056e0b2c1688b3103de07dc15386309a6b135c1d684da806334d401888c59a6e231269cc30b122d231657b85630ae6159c1858917058207bc0fb82a70b6e231416b899e9a6f158c2b9856703620b0c48b830b15be0b2c16882b7118a267c59882a703e616da69ac0310c2206c42b985670586245c1858d328c232bdc2fac31715e908362e183c30a9103d62cb84730bad00c61848af719260c242fa8af703622b7c0268223043a2d1410686111662328c31c86a30c3e00c432d86630e22028c07880f502ca165c2eb4611836215cc2b382c30c2234ce5a98321161d18462b1857303de2c8415388bb032a25322fac3090c3217d40d882b715bd17d60d88adf009a088c5988d35164207c40bd81ef1536087c5a98d31168a02641148055157217d469786f51596184405282cb1a6534d60d88223043a2d14112822d16a62ae40fa8d2f021518c62db89048c330c2457b4031861200c2307c02d00b10a361598af080630bdc17682ef051a0a24143820d0c622bdc54d8d35157206c456f8b0f02ae34bc565804d01e2186430e86f30d9e183c31b8d33194600c459881f1164134d61168229164207ec5a9463195ee2c3c04b8d31009601542f985f50de61bd4318861119462cc46998ab9045a08a459081ef16a534ce2df8d2f1596032c09b81309a5f16fc6974d318b7e009c0148ab9159634be0598149026534b6144830f05d934ae32d86630d3a110a694c2ed0be317c432947058e0e1c146454d2795e6143457e4d258072017a691c1d715e1316e62d8a8e95530ca400a413f8166324a09ec13d027e2aa409c8aac827f04fc09d8ac4827b2b1c576813d155d344e585815502ae2bcc0d88adc99b3336402786090119085610a808d197618ea118c2311a262ad2690cb49074a2d1a68fc175098e06fa68ec6e50c69346e0788adc846308c41148b1c998f013c0ec8cc69a33143459a40f9809a023466f80f89a2f02840464b7f8e0e194a25ec4bd098e2dfa68ac2b712a1344e1128ab09a23255c29389508c8b2cd42638b7884ef191413b4d0f95e22bf426383a515f531562af85c118aa1b72686cd090bad342e2be8c8b1a13170462a87049a0f28e43564d0596f60eac5c54caf895e157c65786ac9a0731a425746fd8dfa1702680c03f00f5337666e863499ff013c6794cd78c061bcc2fe4cb9808201fa409c03500f519ce29289968ce316fc5298999023e204a334c5c5197118362e28035006e05422eec0270bce01640dd85f300261774334835a8bd319cc04685e90c19179e31886390bba179c2f9867119ad33f602c80050375334e66982590b7e33545798b4716962a5c29c8a53133204842f1c08d0c06181c2ee85e30be619b466bccd700b133ee046835b0c0e1b9433642418482087267cc04f00a22cca67bc3a7170533d60b7822099e705d40dd4cf186520d6a1afc329080e0d7a677c01d044133b65ab83a516a933ae1d28b7c99d3013466d4ce780aa000c0784cdb99b60232672c6e50c35338e1908b1099c30c8458b4cdf8c363376372860699b7182466ccc6d01e1335e003835a99ab018c0328af299a7028404c8aa099a301540468c9f993e17ca667c24b0307060c1104ccd8c0e0232665c1cf038e0abc0784cc982062b4a663c02900a93316379863099870944660c17d044132f61bf83a5071e0e345c08b77171e0c9c65e83a7172932fe3798668997b01440b0808d0c06181c2ee85e30cfe19b41dc846f06b132ee37a86049973040c0a64cb7806a017a65ac5bf026132ce2ee85f300a932c607880550c321bcc2f94caf8e0e1b72656c09f171d32ae02680f09953179c31c4ca78e121b0e37d86c2994b18e404685e70c1506c62df8ca0835306a400c81b0994705d40dc4ca1816e04d264fc6f30c0519163228c9d8bba180c0464c9b826e04e409d8ad3158600f403d4c9997020e945c44c9782f6072236bc53d0bdb17b436b4c958b1a1754624cc490b69324e2df8134884f161c21385b8992310cc63845ef8bde1bc2647c5870b91323607e82c4991716342eb4c898b6a15f42f586e8990f036c642c589190917c62f886f78dee1702642c28f0551320e2d28c709903122c37cc6a50bd717ac37c85c098f331e42454c7f82fe008a63ec42d0b7131ee2cc85d698f31a1c37d86a498ef161c1e9842908d203741fa4c7587960faa639c5a3085a31c62c285b88dc31b842af46898dda1a22637c58509ee16842db4a0d8d361aac32c46958e0e1a52346c7070d1919263768648868b0d1400a86650de6176a504c489140f1bac37686a6843705f410d4a058b120a9a4ffc9ff140a138c2778a08940b28342728a0693ff281450184e913fd31b6367861c98d715fc25a8c698b821ac437686fc82ff05fc0c0857a88230e942084c678b461202632c463072d318e2d085ba98c3118c1cd45bd8b0a16f262fc1fb00bd3176068819f0045105e20b856b0821316e54f843d1545316623585c898af0db422085c10d2a315638386f698a71ba4357c6fb0d5d31462e0863f0db21bfa627c4630b9131362bc856b03860b12625c36d088d31263738a398e0e1c12508ca111436107c51c4a118842108c5084c4787ae0f640114c4584e214fa183c289060e0bcc1754c4383060732620c91f0842248a2dac57d0b69) (q (ReplayFast.packedGroup 6 0x363630286f50bbe180c37985fd077a018c0258d37043a0884560822302de009c1b5cdab00da0dac08ec11d002935be02585bf197a148c6b74cbd809616fc65e4d6f877e0eec237837f06b20c941be4cbd99ba0d74192846f1ade0df21decda5077a025c04d839d16290ef6091806302c20ef46c68b7104be012c04686070dca19b430186f30cfe36941ce8b69074a32f45b04d8d824636941de816100c617446d4809b1b1936a612e804b011a180c30386f30dca19fc33683a51702363465ec04b0b7e11d4238835907720c941bf837c877b32f41de867183062d121decdad024632f45b88da51b1633ac2df822100420df41bf839d02fa08741118567074a15bc26f816100c6012c2e1808d0c061bcc2fe867f1b5636a469b80790a9211c46d78671077a2cdc2638b7a9b5f14942938673023e20426d6ccbd1689183e0258b3f16ba2ddc0ec860e997b36940918d8b197a060c69e4d8b8132023c04d8d8b073a2d6469b8abe997b048c6758da502c2018c025808d0c061bcc2fe85d1197936ae01380709b532acc55d8ab11b4f131c0ea85e2997b018c2df8b51043a0884111802102fa0df4595837f197a00ac0388ac29b4b048c21e8d6516c9368e26284c118a936861598b3482470ea41d181229aaf02646ab4cf1809633c266ec04b06b5048e66e8b851716048c5b64d9f82aa2c5a091ccdd075a2df4194809b0246018c025815f19662d3412e808d0c06181430386f30dea1b9433f863b0cda0d6c25b85310a660eec1bf836d07020e0c10b8b75158236761118cb89967012c0c18221167605f41308cb31651366e1138c549b2f19fc1dd4cdd8746048c2e2849308e2258a554c04b02de004c002817506b6016466e8b348247048c0908d9716da018c1738b4d03060ea41108b3b170a05bc0be8261165200ac5548d9987462e2a554c04b0136023430286f5075a177c5548b7c9b2f10f46cb83a916c9365e17381211b2d36560258b491706060c04d8d949b2f10f403183a900962c4c5a48097030636561108b3502fa09845928cb3811a07540158cb29b2716fc4ea4d91972a101c5754d8f873a2e2a6c6c39d171d360e6c18b889b172d345a5843d073a2d226c4c00700ad361e58c8b7119360b9c111812b001e084a6c2cd711689360e2e88b849adb0b9c286843d087e085c10c8a870b9a0c146b64d8195ce10f45714d7f972a10f464c4d7d970217445be4d7b8dca17826bacce71ae935e65b08b6d074a10f45b24d778006015a6bacb4504be2dc26b9c40701e5231666a8d73025602a44624d739a720b9c6b14d719ac62d4209ccb0b02722b226b7c37f077135860258019004a35826b6c17902ee31526b5c6551ad3349c5834d67957a2b0c21e83758a1a0dd26b2c5d11711358e2e88b4c99cf09746734cdd839e33726b0c059039e07226afc25d161535761828c549ab709741738011002604ac1b782189ab317445ad4d5783d6178e02585e28b97172c1748c549aab101c07c4d538586071a02dc04b00b535466a08257168932ce659860299d733ac1318265166133ae59f826116e110166758b84880310142008c549a9f17445a246fb85c20ba42e586fa85730ae462a4d4d8a1a261a652cca503751bee196832f18a91b7e37d86df0abd208e18488229a9705d41738223042534fe1858d3e9a93012c0ea802b00a9351e1fe84830901078e01581e300a935165a8823d1655090e1218af49a8717142b3857100ca019c5858b491a420e941ce84070832124c5a584850f41350612e825316a5339e1328b5099bb12dc0e44cb1890a0efa2fdc04b0bf61a8c31c81b9001e001465845fb809617ec30f8ce6837b33740de4d3f8b7e0c244884d3d8ba22d4269dc22304f532ee00a808d1976177a660cb1f19822d0269ccd39160d08f60be823c9a730b9c5a84d37847e0872680ccd70119327e37a8605011931f65a082e716a508f611e821e960315bc2b38d3492b30b9c1094945879a11bc22146558bee014c0d8813f0215186638486118df619522fbc611128a2b1430c81cf0bee1a0e01b805e8bef2a3c34185f692af15cc2b382c08d07251456285b90ae6159c08282c28bef25645828b01009618640e78c7512ae015c2fb86e50d0618640e782810a66150c57f83bf090e2bb24abc09b12ae0a0263ac02700562ab4121caef048609ea4acc1ed0c31255e2a18afe928b186416a8944929b090c6804945817e15cc2b182a911b124fe2b185730551231657385d115d522ee0468c9f00ad21fe00b803502a604ca2dcc6530b7117be2f7868a90bb110c416c7090d2f1bec34b45b98c32158c2df856705b20b3c4ac89490b7210b421a8945090211d45b646eb8dda1baa413c60b01191a1657b81b115bd186630c882d06121a12349c6930d561c3a343c6fb0d0d1a1657b81b10c3220b42b9856705e61a1469682c3104d1a162df885d0ac615cc2b3865b0cc61c44161882718f60b4423a887118fa216230cc0310c3234cc0d885730ace0b0c329c3091a7118660188610854f013c65181b919ea2bca018c031118a0a9c30c463183860b02153c1b10ae6159c16188c5054e09e443f83090c622b7a153c8c5061215cc2b382c3118a158c56f8631054e07f42db8b6f129a25642778956854f16fc4a48a7f05e6158c2b98567054e2c8445d82a305360b5c17689590ca6) (ReplayFast.packedGroup 6 0x337c079467180ae001c1ac448382aa2c3a1b9c5330a4e0962013c37302460eac5b0837302460e840138b6886d7181c372866d0c061bcc33f804b0b7e0ca46788359098e0ff459784810a72120a013c37302460e9c5b2836b06e6048c1d78b7114ea009a1b5c123074e0dcc5b2806306e6048c1d78b71004e097c0258121011a181c372866d0c061bcc33f85bf06522c6a013c3730ce2048c1d783a10b86009c2a4837316e20e9c1d581170ade159c26f8053043a088c037812104b2131c5ba8b2e84b319cc4cc406f80de018c025836b16ae2cd40ec853904ed01be12c8263165d014e025805316822cb40ec84c719a5009e1b9867106e6048c1d78b71074e0eac1d08063009615bc2b384df004e2d9408e806f1a6e2cb41318dad1a2617a2037c06f02aa2aba08ec5c50b8601a41c1839712ea14ac4b9402786e6048c0318121023e0474013806f0bff34dc5a2406f86e6048c1d78b71074e2ad40378ab2823b0dcc09183af16e20e9c5a48b3500df098c08e4027804e0ca41c1806f0c0217fc37286f50cda1a046a34d898576143448b4b8787420eac5bd437382460e9c1b944c597062e3c28684c495632c2c69b8aae95532afc69b8b4a94f32d4469b8ac286e70dcc04d808f0132048c1d08dab17062d6455f8d371b1a2d2a53ac50d12d105e6310863b0cea05e2262c3570ade159c2628b3686e7048c1d38ab104ba057c09180630096023430286f50c4218ec33a837314ea05e46d14a7586e6130c09143bd82be018c1de44c387560ebc5c0437395620974031815f0096023430286f50c4218ec33a8db902f22a0c26185210c0e1b9433686030de619fc2f982e7024611b41d08b8315520864109822306e62d5c5ba82270a720d6c1dd832b18ad0dce031815f0096023430386e50cda180c37985f306e6337425d827b03ee2e1a1b9c04b1b1105e6173825d02be018c21f8d5b0a1a0dcc10c821706fe003c0b9817902ee088c2e68125026e0c140358c5514ea29e453dc03f0105130e6dc835715620974031815f0096023430286f50c7618842618b350c8a05d40ed8ca4898714842b383570ade137c173825d02be018c21f850d0432265c10b800f02ea05e40bb84c3024a29ec6ae4db9824636e46de8dba8907120c1df4dbd95620974031815f0096023430386e50cda181437a863b0c42180c379867f0be60b9c0918d5b1b5633c46a384b706fe0db41c18d61042e088c1d7807f158536e60918db91b770ebc5c44db995620974031815f0096023430386e50cda181437a863b0c42180c379867f05ce048c6ad8dab1a8e0db410c8175075e2cfa6d5c3a1075e2e3a6a3c04b0b7e0d646a383b89563048c1d38dab04ca057c09180630096023430186070de61b9433f866d1562060c5a48db51b5d36de1df8d4706b136d61948183009616fc1d08b4b163733c41ac83fd0902120c29383be956336ac132815f024636c408e8ab11636368e1d58b789637048c0af806319fa10fc58d4cfd87562cca58dc2650096023410e8221044605bc0be83ab0c0e1b9431a86030de618bc132804b15022d5459181d9005606640dd81b9050a0bec6d14ab184ca018c0af804b011a181c37286350c061bcc2f9835706d62cd43228b5703b233f21b5c063009602341b58b2f03c3180c37985f3009608840be8b1b0056078402a436b8096023430386e50cda36b208ec06300960234091823d1a6e0874110822302de04741d58b790c0a1bd42ef86030de617f4031804b16462aec015836a823b018c025808d0c0a1bd42ef86030de617f4558802b1b662cd45598329023936ce02584c703aa3292558c6050dea177c30186f30bfa018c0258b2515620ca4013811d823a01b26d8c26500c6057c025808d0c0e1b943368b49165a36b46d7c3ab168d36b62638cf09b57048c1d78b5103062cfc675815f00c6012c04686030de617cc6d48b5d048307640258059004e00ac5618241165536a630186f30be62d440c18b3f1a9235122fdc1d9057617ea6cac25704c22cba6c7c04b16662d1c5aa822103b205bc0dd4d8b874636521dec0a905730aec07c412382460ef415c8d8b16da004e6c7806302be0b9c0094d8f8136363a009cb9504be0e945be804b011a180c30386f30dca17cc3368da91b562d6c0098d8f16eb170c1d985390a922676295899c8027012c04686070dca19b430286f50c76178c1ad81cf03c2004c1938b2904262dd40bd8047044606aa6d5c3a5172a2df412f804b011a180c37985f30c0e1b943368da90c0a1bd431d867f073a2e2c6d58cdd096e12ec5c981f7039205bc29582189b57097c2df832500260df410c837f0a4a0eea6d4cb9516fa012c59d84c71b4b36241ad4d8b877a018c5a68d8b16da057c6594d8b9b160ae61de82b9012e2c5a6c6c50d05ce25a26b6cb3b172a15bc2b38b7d098b137c18ac4c7132d0ae61de8b8516da048c1de8b9500c6012c0af8265011a181437a86210c760ae40c18b4d0a1a0b9c6b68219001e049215cc123077a2e54031815f0096099404686050dea18ec59d82b9169a1434173817504310ae61de8b3b02462e54031815f00960994046843f1b1a2d6c0ec82b90a720c545c544c18a12315218acb5b03b2012c110816f073e32942638b7c8573099404686070dca18d45438277062a088c10f816f194a06e426284c10571))) (q (ReplayFast.packedGroup 6 0x2dea2e5c1e3000e060c031804b0df629d46ba808d150a172c5b44a858c0a1bd433a81e314ea001c0c1802700c62a2400983a1074e36ac1978b8294eb0ebc6cc46fb83c6001c0c1802700c6012c37d8d75011a181437a867514ea2d144fecb6916e20e741978b648df7018c2df83a907462e0c5b48a8513fa2d2a338c5bf16fa2d345ca83a505ce35345c24013804e018c5ca8b4d00260cbc5c243758ce22d32197c32906e90cb62df898308e625f20f1c1e3065a078c0038183065e35d40138063009616fc04686050dea19d458d8a7f168a2d845b883a507562d945b6850d15b21bec4c34b1b800e060c1978d7500c6012c04681e30766009c2df85c3163617445b982e7130e1434292852b131226142a284d116fa0e9c5bc4b739b5e2d320f1c1e30907057c2414ab38052015a0f1c00703060cbc6ba802700c6012c04681e30c0a1bd433a8ab316da2dc41d38b6506522b62559c00703060cbc6ba80630096023430286f50c76188430186f30be6078c0138a8905ce04ac001800f00b2084c0e78d3a9513060c5a683a70c0e1b9433686030de619fc0c18da91b6a2d220f1c32f000e018c025808d0c061bcc2f98a7516e22a2425b84bb16de07dc0e4817b03c62c82544c04b011a181c372866d0c061bcc2f98da494eb018c025808d004e16fc33885d11b510cbe0038183004e018c02585bf075e0ea41d68161065e2d845408b4716fa2de44fec2e704ba261c046850f0b9e181437a86210c7604a4095800f015e02b46ae8212865f0ebc003818300c6012c4fe808d065e018c02589fd011a0ebc0038183004e178c108c3b30b8a1214249821093fb0ea41d780070306009c031804b0c06181409186f30dea12dc2f9867f0c4214c42998541077e27f45b68b4d17260b9c0f6812b000601624fec3a91333181c372866d009619ac5b2832908e60d62335c47312e9178e6af8b0e865f2db412e8b4c842316fc4c18a4b04220c445a241238c0e1b9433686050dea18846788cdd02462d92196c15502c20eac58841bd837a02320b0c1611b3d001e003832d16d20cbc2e5c3a116d90cbe0b08007065a2da4598806300960e741cf83a316ca2d846758b710652131c67d432d800e0cb401385bf0ade159c1d083ab075e36ac5c38b3709be131c1848984865b001c1968ceb065e35f41cf8371971617445c7432f8ade159c1ab84df1646057c031804b011a181c3728635004e16fc19784c7130a0b9c18785d1169a33d40df432f82be018c025808d0c0a1bd431d8621004e16fc5ca8a89171e36a41ce8d6505ce05d44c381290256084c28785cf015e02b46ae432d82be001c031804b07520e8c1d68b83166e2dec1948261011a181c372866d06b604e625b84bf0a6215045c6400782722cc4003802700c60eac1d783a716c22dc45b284c7065233c456c866b0dea19d209cc15f000e009c031804b07560ebc1d38ceb011a180c30286070de61bd4372867f0cea19b409c8b33166a2cfc19489991a8d04e6031815f0096023430286f50cea18ec31086030de617cc1d783ab074e009c09c8b7914ea27f41b8413980c6057c025808d0c0a1bd431086030de617cc013813905ce35dc095413980c6057c025808d0c0e1b943368da91b62131c11e85e319e2075459241278096023430186f30be601640028ca4800f04e4013806300962acc5b68a7f16c205841d283ad16ca33ac5b8808d0c06181437986f50bfa188433a8ad9000e0044196832f0256049c17c8b730b962d125b9cd37043a2ae4111838300e12b661ba8371168a0e0c69b8ab8956704e402580271566018c0af8ceb011a35f456c8b229637181437a863b0c42057c0318c991b52356c58d4b2396762ba62e88b3e95b30e9430286f50cea2b6458d85d102be009c0318ae89637181437a86750c42057c0138063193236a41b882e706fe0e041c1812916ee2b0c09b804100f92ba66598b8506ea2d3256cc6030de617cc025800703b60162559c15f00c60ea41d68b791666098404686030c0a1bcc37a85fd0c4218ec33a8a7506e2001c6ad8b471a6e087455d822300e129d6130806306fe0e041c18b73157634dc0208b471a9601fa4fec15f00c6012c0038d5b00b22d1c0ea823d164526661ba8383118b2cb469b8ab28ce30b9c4b0413986ae009c031804b0b7e15bc2b3813916da2cc40b0867116e233ac26f84c7011a294430186070a4a1bcc372867f0cda0efc239835c8ce3009c031804b07522d94194867119e212dc25f85310a822dba338c66b0cda1bd437286750c0e0dc4046838304b617fe2ff8ab88273018c025815f027233ac04686050dea188433883fd118a009c34048c580c6057c025808d0c0a1bd43108027022e23146c88cb3047a08842038ad902de36cc56d46718c0e1b9433686030de617cc025867092eb012c30286070dea1b94310866d02460d6209cc3a902be0ecc0138063009617142df85c3092604e4046825d04c2362c59d8b2d161234dc242839715660e0c4fe41398752009c02585730ace181430386f50dca1884336812306b233741fe84b70a62150409c897392e612fc59d840715b525ce5c9840715d11a062b98567027304e416081008273057c031801d014602c4110812b024e0b9c09c412382be009c0318011065204ac1738d8a804f048c013809701360e8458a4673811a) (q (ReplayFast.packedGroup 6 0x1bcc2998d968023012c03385e919e1000e091805300222dc401380030132023c04d8013073a2d942868d9284832cc45b885bf0ade159c26f8b61098e2942091c38f00a7000c04c8097161a000c04780971561004e2df8b5916d22e3c55482e70ba2261c5c5850d19ed00461d180030136023c04c8b5916d20e3c554400792ae34fa001c003004e014c0c186fb065609b4001848300c6012c091800700a6060c6a8808d0c0a1bd433a802713fa0cac13680030906018c0258123000e014c0c18d51011a181437a86750c76188401382e7025604a4008800f014e04dc109822304520894120806307420e740098d670ba201ec5698043165509062df89870b8615241208b8e8657048c0298183062e2d12136c0030906018c0258123000e014c0c18d51011a181437a863b0c4209b419583a316d10cae001802700c60b9c0958129001e029c09b8213044608a411283a315a22afc593804300f509b60c183a31695078668c8b3e80a707840018ad903c209b40298b3f19fa0efa029c48304da33ac09181d900c6012c04686030de617cc02941e18906018c025826d19d6023430386e50c6a181437a863b0c42180c37985f302460d5c0f0832b05ce2cc45b881d9098e33ca195c5670ade137c003802700c616fc4c3812b0252261400780a7026e14ac1098ad30c1e088c114804500f62b0a0f0c56704da15bc1ab84df19d6120c091802700c6012c2df81e116622d145b881d9098e2944652816f0a4a095e10f822304ed0786136848300c6012c675808d0246095c0f08b2c84af009c003800304da0cac2418063009633ac04686050dea19d409183a106ba095c110435d96a2353c009432b8ace15bc1ab84df0b7e170c59b8549171e131c1ae8a5284db0e8c00180270ae6159c5b482c11a7d095e0b783748247001c091800316b20e8412b41238006001c1d18b58815b0b9c15d891080a70164002837480070dac1d980070b8602b42a48053004e048c0c18d7504da057c001426d8b7e2dc45b08b450a720e94136400380c6012c04686050dea18ec31086030de617cc0c183b3000e170c056854900a6009c08b832b075619c42e88b511a72000a195c5bf17022d1c29c82e71311048e1b583b3000e170c056854900a6009c19583ab02c216fc0138053015a0ecc00385c30a920dac19583a519d6018c025812316e22cc45b2853903b2295413b850d044608745a24123804e014c05683b3000e170c2a4832b0756048c110816f06ea2c8a1dfc5d116750dd6031804b011a181c3728635004e07640dc82af1a7d048e0568053004e045c33885d11a72048a195c56f0ace2e0426f832a86d7001c056805316a62d545ae800707563562056c053000e009c031804b0b7e0dac1ba81831aa20ebc1d483ad02c22a045bc8b7d16c22d1c04682e70c0a261c37a850f0b9e188431d812b001e02bc0568d9b04250dd6029837506d50e3e173812286eb001c013806300960ebc1d6816116662d8413081d9011a181c372863506ea12dc298853304ee088c69f821d055e328c5a343759666012c6798d8e86d7001c1d68b5486bb1494528432b8a7201ba12bcb5303c735645ae4123804e16fc4b040538766001c01385bf0b86014c0c181230a92095c0f1815f02c22dc45a283a70a7209b65b2850d14a9078e013800700a6060c09183b30b86152412b8d7500c6012c2df808d0c06181430386f30dea1b942f986210c7619b40f1800305ce0ba41708b7114fe14e452a850b0a5633741ae859706563152001c02700c6012c2df812b1312000c007805904da084a12bc5bf18fa2d744c382418a4a26220f1c3b30b8615242df8b4516822d4429c8a550ba214ac5a68cf1074e2d22091c3af02c20ea41d78053000e009c031804b03c6350404686030c0a048c37986f5096e17cc33f86210a62358429983bf07760dfc4cc8b8516da0e0c1738ac1025204dc03e41e387520ebc0298183000e018c0258b45169a2d0412b866a80a70d5c1d98007004e15bc2b385c303c6152426f805302be2dc4037853916a501be2df8a550a56294a029c00703c633ac029820b00c6012c04683570ace15bc26f83b30b861524013806f06ea090459d8b31167e0e9c173836b0c8a09621bac3570ace15bc26f85bf165e31f45ae84c7130901be105800719d601bc1208ae916610906031804b011a181437a86210c061bcc2f98027022e07640938059098e000c5b88d39025501be5a985d116b9014e2e18007022e0ecc0f18053043a08840be825104460084031804b011a180c37985f30cfe0dd41c7806f04822cfa1c7c5bf06fa0dfc1c783bb0a72183a029c3570ace15bc26f85c30a92014c5a84375965e33046d38b5c83c70ebc0b083af004e018c2df81e316da32cc1ba41e38752001c031804b0b96078c110817d12ea2cc45a98b2104aa07640158cd092eb001c031804b1b2a19ae0468603024625d437984b70cfe14c42998473077d172e1d4800700c6012c6a0808d0c06048c37984b70cfe14c429983bf077619ac1bf8b3116ca2d4c1c1838103b209dc55c8d9d16bd078e1d48007004e018c0258b41168a095c046860512ea1bd41fe84070c421a0456e40078906172c0f180070306009c37dcb870df62a2456c85d10ce12b665b4839f16c12a2637d8b8f073e2e02542cb4b073e2d1a37dc3a3075a) (ReplayFast.packedGroup 6 0x35445a0401180222e345a58b5900ca355a0f0c13900962acc56441678b7e004c0478135003a088405980a30362000c1d78027074604e40258d9502ce019404686030de617cc0f08139166e2b446638b5883c3004c6ca8003075e009c1d181390b7e023c09a801d044206c4051816700ca15cc2b382c9077e34fa047c0030be9004e00186550096004c0478af70d0a2dc469881e100ca097c2868b65073a0e9c09c8b6d02ca22ea0f0c08f06bd015e1d5805683ab000c6b5408f800619540ea808f030607845448a850a1a172c5bc839f170507860098183057206c42df8135003a01642b9856f0ace0d5c0f042b98006195457f8b07073a349a047c00303aa0ae401380130caa16fc675808f15120cac0d88135003a028c1108a850a1a0ee42e5c3a5073a2dea1dcc36f02720e7c5bc432b95fe0e7c57d42b9800619542df83a11b560e9c57f8b83026a143400e82211695023e00981d5011e0e741b8408f8006009c0098ceb0caa16fc04781b1026a0074051822106de025c6b88b190a1a2c4a047c0030caa2c1c5788afd1a4e019c11e8d3704422bbc556816f011e36ca0eac013000616fc0ea832b004e0ae40c18ce7077204d4059818319ce000c013809b0caa012c6b88065011a180c37985f30b961434202c5d10809172e04d804b15662b4a15cc00303aa0cac013801319d60ae2195c0030caa130c1d583a7065614345bc42b98136012c2df83b9036204d400e80a304420dbc1b483a51a422ccc15c8ae086df000c32a804b02ce019404686070dca186c2e5850d166a0dbc57145cb80962bac1b78b3e82cf012c0b38b2d15ba019c15d808d19be346a1dcc09b000619540258afb160e0e946938afd047a34dc10e806715de2ab4111808d00560e0c66b80708023026c025801102ce0e3e56781f780ca00a445d41d58ae6159c00981d50362014c2df8135003a15bc1ab805903c313540fb8d5280a716fc09a801d0442028c0d880030caa014c1d381e106eb058c5758ae30623143456e41e199ce026c001865500960c441218065011a181c372861b03c2012c2638aeb06df0aec07843118136012c0088b3502ce0ae457140538362159c1ab856f09be16fc09a801d0442339c051801f01360ecc0018655009615c401383b108320df41bf831100a63614032808d0c061bcc33f83bb077212141b7852316310dbe2df847314650c46001802719ce012c5a68b3b15ce0ae603282bb19b1014e673809b0006195402580530486019404686030c0e1bcc372867f0cda0ee46b7846f15d60ae459f424396a2131c596405399ce026c0258d3d00ca014a0eac0030caa2c1c0ea8183048507560018b0704ca026c32a8af1098e0754121cd27074e015a0eac003009608f469b8aef155a07542ee41e580062c1c02bc5d11605014e04686030c0e1bcc372867f0cda32f2009c3a30272004c001868515ee34c402583a9075e0eb45b28b6d16c20ca402b401380a60e8c09c80030b7e159c2b883a9075e0eb4013824300262bfc53a8b83036204d40338ae50832028c203897d06220792121c003075e009c1d683a30272012c2df832b15f6019412e81b1026a023457080a30c06181c37986e50be6186c07885cb05762cca009c003075e009c1d683a900a60e8c09c85bf0ace15c4009816715fa2e14032825d036204d457184190146101c4be81e5861e03e2009c36f0306000c1d78027074604e402585bf002606c409a801d0146016425b8cf1002219bc12e86cf169a2b7430e8d7280b315cc2b382c30399004e033836f0306000c1d78027074604e4133804b15e609740098011011a0dfc1c08383096e180c57c8aad0a621bcc020807f0a8217cc13c8b0518ea090c0f2805886df000c1d7802707520e8c09c85bf06de2cd40b38afd170a0984032838e86df000c1d780270b7e0dbc0d88135003a08841ba825d0bd3098459643758652019c1d181390096004404684b70c0e14c437285410cda25cc1ac436f80060ebc01383a302722bc41308011096e12fc298826d8a822c12029c3a30272014c001868515ee34c432a804b07520ebc1d68b6516da0dd45b040538746014c09cc09701362c52029c003075e009c1d683a904da097403283a3009616fc04686030c0e1bcc37285f30c3604e42e5805315fe29d40d8813506de2b922e5c003009616fc57d81b1026a2b8400e80a301662b34014850b99960152241c1cf055e071a029c003009616fc0298afd170a06c409a8ae306df028c6b9413984da019412e8003075e009c025808d0c0a1bd42ef83ad07520e8c1b783bf166e04e45c1436f80ca000c32a804b0b7e2bec5998b79026a05d41b780a3016600540148acc877f000c1d78027075216fc0298afd170a2cd41c7c1b1026a2b8c051835d85763552136c3a306ba09b40c1800315e606c456e85bf026a02cc56480290caa012c1d483af075a059c5a6832b06eb0dbc02bc40700ae0d641b5ccbf0be50d7e00185bf15ee048c5a2426d86ba000c1d483af075a09b41958167004e098409c435d811e026c554413980ce000c025808d0c0e1b94336805315fe29d409c81b106be2b92195c0030b7e2bec0918b4684db000c2df8af102462cb20b3c0030b7e2bf45a4812399de04d2029c0030caa0db4009402782c6059c57381b11605004e033804b0022023425b86030a62)))) (q (q (ReplayFast.packedGroup 6 0x10f44a140138026014c09241e196da2c3c2e285bf09262da42428a4a82532e542e2812882730b9c09c850d0ba235b209cc5670ade137c2e28b81172a10f40f081d50253124c0f58b8e824b35a42fb40538272004c029802d19aa078c1d583a119f204945b28b3516f207645c4808d0c0e1b9431a8da11a3d04962b380130ade335409c805303c60eac26f83a108da00b40928b3116c22dc4263850d0482265c08f86691021049667c85bf05ce079409289870a1a2c6404f808d0c0a1bd4310863b1b0e04a20f2c4c51a09049617385670ade137c67c81250a1a05e44cb86f50c0a023404f8b09098e2c42092cb3f163205d404f808d0c0a1bd4310863b0426088c64d8125014e33220f1c1e306ae0e7c0f285c5092600b40fb8b6d16762e5458b8b8b0ce2013c04f8c9f02f107de2df843d0df607ac5878b71090a143452541eb8b7e0b9c2e88983090a2c620f1c56f0ace137c1d883b303aa078c0f2cd8316c9078e0f18b6d172a0b9c2868d6c83c7159c2b784df087a1bec0f082410a1a2dc20f0c5bf05ce17444c28b3f097e2e620eac2010a86140a029c0030b7e15bc2b38a9515362a7c55382e70a1a261c62d83ab09be0c5454e4013874600b40098aff00a62bb2009c3a3027200b41d783ad002605f40ec81d5162e027c53a41d99706027c58941d585ce059c2e284930ace15c421e832d037b041c207417d96d2027c587416780062a4404f8aa0827304e466a8b0b16922d44596804f005a059c046809f16960e846a78b4c82cf2d44596804f0c0e1b943368d4f16e60ca4121835a82730e8c5a5802d1616014e04f8012805b00b412e825b166100b62f48b4480270eb467c83af07463354046801300a600b41468af6805b0eb467c808d0c0e1b9431a83af000600b40e7812715362cc45b0820119e612fc5b74127855e34fc6d0843d05662cea016c3ad19f2023430286f50c76188430186f30cfe0ebc1d1828104f614cc111802d05ce2da45878cb116d9014e1d68cf9011a181c372863500a62bc457d82a702ea06fc0e784bf04da0a02029c3ad19f2023430386e50c6a181437a863b0c420ebc2b985670582014c0e78ca316622cd459d8097887a34fa029c3ad19f20ebc140827b0a82088c01682e716622d845b78175097e06fa016c213001e05d40958b35087a2cea012cb010a61004e30486cf0d42181437a8621168a2d245798b4b169a2c2c21e848508f20ff434040118d9e184a001c003009616fc009801115ee2d4c34281b1026a025c00e801f014600945b283a506fa2d841d4839d074e0dfc1af82211aea2dc45b6806502ca05f40464025800600443428af70b7e04d4051801d0026025c6988067004a2cc40c1825f005a012c09c4025800600443428025005b055c5874025802600445a9800315ee16fc09a80b31596025c66385f30de6180c12a806700960232008c01300060044016818304be0ea4012815902ce06c4576402586d2009464c83a7080900962df804b00a6009409a8097003e028c059837d073a0e9c1bf81e3024e05f4046806515ba350c5a6417d8096180c30386f30dca19fc30d817d15ca35cc5c5417d8a720eea093c04b16a207dc569405383620092016c011000600b41d38026805b004c6ca8011074a0da4001802d19da2bec599809903620caa016c01300220ea40168053073a0e9c1b8402d9b2a0ea41b4800300962c1c57a8af11a1e02640ec81270bce002c0dd4025874e0792008c0030caa0044012818303aa06c41ba8011004a060c0ea85bf026a02cc051801d0026025c0d88ce7009600b45718acf169200a40328139811a012c30186070de61b942f9861b0a1500b60088025030607542df81350166028c00f801d0026025c0d880030caa0ee467381390096019c04680030caa060c188804b0c06181c37986e50be6186c016850d1592346c01482af00aa073c0e3402d8c0e1b9430d86030de617cc0258ad3170200a402a80f303d60ff45cc84d106cd009609c8011002633ac01281b102ce0044675801302720dbc012c003160e075457a8afd15f62bc403380250756009a012c1d90132000c32a804b011a180c30386f30dca17cc31a802515aa0aec0de81b90a4605bc12b402583b2026400180250162331c56240258006012c6a4805515de0094016817d00460cc457c41398022004c00186550272060c0ea81b1012e0ee41ba81d50b7e04d40598ce700960efc0f0838f16910786673804b00ce023430186f30be6000c32a85bf026a02cc1d081e10877143418d8b18877f07542df8135014606c4001865500960efc033808d0c0e1b9430d8311087614346c880f28877012c6b98b4c86230c4457543bf80962d245718b8500ca101c33943b996ae2d042868b5c827300440098ceb027206c40b38013002233ac09c836f8b7e04d4051801d0362025c110836e8273000c5838afd15e204e4263806700062bd40ec809900960acc0de432b8bf62b8215cc43b18a9059e0b1815915ad025e04b8099161904e60ac8aec811f0db441b40118026000c02585bf07460ebc1d68139004e023c0d88135003a028c059822104be00445aa8b7915c22b340338029011a180c30386f30dca17cc30d8cc700aa03c42418b328023004c2df808f026a0074110825f016606c400183af004e0e8c0b38059096e133c008425f9a82) (q (ReplayFast.packedGroup 6 0x2d5a09cc0130272001e0ae8006827303e45ad41298b8a170c126814f015a0b9c094813902bb10f40a8c31b162d04e62df8883063608a455741298b7e2c3455b8b5b027610f43f4411d80062a6418d8a9081f310f400340ad968202a618d8b0a812f2da45b285c50b862ae41cb814f070604ec40040958032017a038c5c30a8a2e3c5618b99070627fa037c43d0ba204a202bc4970901014e2e28493000616fc62d8aa315422a442428982804f16fc48b891106da242a009c02700a62bdc58380570026014c0138b0715e22bf457b8d370b8a15cc2b785670b86137c57d84c700de0b2456a82bb03aa0e5c2e883a1160501be2b380270ade137c0298b0715e22bf457b80131a6e17142b985c301f20e8416083970566078a029c0270026088400c80030b86014c54d8b7100e20d5c1d5839f024204746bc8ad90a8a2dbc29a806e80e3004c10580530bfe08f4590802f1662013c0138b6500c633ac110816f16c20ca40388adf0152057400a85df0dea18140468091161d01c6598802716e22d8426385670ade137c0018a9b0026082c2ff8b65044234dc2e285c3015a0e841cb8b6902060e0c0a8813d0ffd014e03180270026088400c821d044634dc11e820b0ae6159c0af807106ae0eac1cf8053012a0b2408e8121012e10145c440978b8615142e283970272025c0de8213057601bc59b8535167906f60ea81278a56344204bcb3f0576025a090c01903ed04762b7856703c9025e2df8b8f14f235fc1c1893080a7000c0298a9e812b004c03883ab1a6e17142b985670582040c0a8813d024e06f2029c003152a013c029407182be018c0138ceb002634dc2e285bf0ae615bc2b385c309be0484164809708da0e841cb807115062cd45718b890c8a2e0c55e82bb128e254448a8935012a0b7c1de83cd18ad01c62e185c51a6e0e5c10e82230442159c2b784df19f205bc105807103c6095c15d8ae515560c3c08e41e39a6e082c0ea8241118a078c59b41d58b7e07544a34241898e2dec55d81e3870614ac49b41d592a20db449a407180c62bac5c78a791a8a2e040548070812f009c6c18013047a34dc10e8223004e018c0af80970ace15bc26f83b103aa04842b982c903c6084c69f41e38ace15bc26f85bf03c62cfc5998b3b167a10f425d894683c715c42b384190b7e078c4a38943097a36445c041e3887a10fc5ca8a87097a254448a850905ca0b7c2e68c54812f33e40018a9f00a60e8404b41218ace33e40098221003a08741118d37047a082c2e285730b8603e41d0839702420b040808103020e11f40a8813d037a0acc4628b39166e2c2424387fd070636820dec3090fbd03e60138013044202b404bc003154e174455140278026088469b80030b8a15cc2b385c30ae20e8c1cb83af075a009c5818afb15ee2bf45478af115fe2ab4056838305922b5420c82bb080e24ba013c013075a0ebc2e185c51a6e0e8c1cb82210416000c2df85670ae2009c54d8b6516d217fc5b68b61015a0e0c21e8adf0832101c4fd402780c6009c1d18013043a088c1108d37047a33e41d78121015a025c59a8ae316f22e0c55e8b8504c20aec0548407012a03e204bc3af0ace15cc1648cf900c634dc1d1822102de0874111823d027202a404b8b8b16fa2ca45608071865200bc1c1809500e200546bd86008273170c2e283970b7e36045728aab070625bc18789308243000c0298a9e815b00742b985670ae20b040de810080a7000c54a8aa115262a2c130802f070602546808070802715bc2b38013004e04940af816116ca2cc45a28b710756143426f8b610482131c0908996804f014c57b83af004d014e1d78160802715cc2b380130592014c09281e3015a04e45b28b3116e22b7c28682b704d90a360018a9b06ae16fc6bc805f006e00d4306813d101109b61ab85bf12920eac6bc4243839e017a09cc139171217441d58b84827315cc2b382c906ae04e41598256842710f46c082bb167504e617385bf1222245c21e850d09862e52056c1e300a615cc2b38013059215bc26f80ad16ca2cc45b08b7115be131c2868d14815b159c029856f09be078c092857300260b2417380ad166a2b8c5c4864505762452056c1e300a604942b9856700260b2405683a105ce04e42df824304262442121c5670ade137c1218257856a2b6a121c2bb15c22bac18883148427159c2b784df0b8a170c48b89150a1a0db459f8b81121612fc1cb8b99006a07de100805e8273000c54a8a8d1b122a9a056c1390159078e02981250ae6159c00982c9168a2d245968add16a20aec0f183ab1ac507ae58e81710371079602f820109ad078e5a88a7d0b7e15bc2b38b4709be090c48a894712a20b9416f843f0b9a1302029c5730ace004c164805315ee2bf457983ad15e22b5415d85f70a1e29dc2df85670ae20ebc57d84191606101c48789430b9e0b7417182b880a7004c02983ad0ae6159c164802d19aa16fc2b883af0832078c5b28b3116c22db456f8407087a0adc4a141e3875e0e8c17385710ace106467c85c5092607946c081e301522cd45bc8b8503b20d720f2c5bf12220cb459d82bb15cd078e21e8d8116762c5c53a80a90576027c66d40ad8ae6159c16480030b7e2a545468a9b18b602b2029c5730ace0b245a28b49165a2b7415d83ad15ba16fc2b38571075e2d1c20c8b4d080e) (ReplayFast.packedGroup 6 0x4fc087809d0362024408b85b90b8a158c2b88311004e058c15a80a3078632d40a9839107f210dc1fe80f70c3a1b3c31b8ca303d5027e2b78567001e080426b81fb022e16e4056809f171102b605681b1022e16e42e28027196a054c03c827e815b170c697824f04fd02a602f80370b8a16fc43f409f8a4a03e2013c311004e0aec596850d167d009600381b10ae6159c164800f074600bc0e78201004a09e410e8093800e06c42b98567059200b4049809d86322c4a049c1b1012217142e18067013a024c0b182b5004e0e5c69780a3194618e4351809e81470c64584409f8c16187c04680f1014a2b1c04f8ad0813b0c64585402f800e01bc00381b10ae6159c164800f0b860274017827a813b001c0d885730ace0b2400780978072317a049c31915ad0246026804f15b501c60518c92801f045c2dc81b100062a5454f8a91151a09840ac82bb001e2a9c2868a9700df0884036c01d1925003e033804f00060e8c0b3808d0c0e1b9431a800f037e05bc0ba8221152d003e00184b70a6215041d68aa5097e2a72003c00f15fa001c0c18125075a2bec1948af715e6097466a83a315fe2bb40288159013e023430186070de61b9433f866d06b612dc2988533075e32c4581402f996e093a009c0db127d003e003818319aa000c2e1800f00262a6c5b28b53168a00bc5b8850d00da017c01b8039006a18341258231027a1f3a036cb7103062d145a980031536170c0fc81f10a8e2dbc590824b0a6e089445a402f87462c3c0aa8b53013a060c12f83ad16c2014404686090d9e1a845a28a7f0b8a16fc5b483af09262db421e848503c2260c23c850f05c20ba42004013801e0574048802f0742004a02bc17b035500be0488007001e04740af818304be170c03780ad05ce048404981f903e2092c02b802f0b8a170c03f8813072a053419880dd06a500be0038183001e02b417385c50b7e170c1cb802f0ede1ddc1b68768805f001c0c1800f023a024c0f885630ace07e42db81cf012202b4173815f04be335401781c3062e02a202bc5630b86092c2b385b7039e33542b784d500da00bc40985c5029a16fc2b385710cd2042420a8056805f170c2e2839700e20dcc0174093800e003c08e8183015a0b9c090805e80df02b4037815116b502461d18096805f00bc0488b0d01262aba048c09d01222ada036c05119c62d52017c08d0c061bcc2fe8127161a2c7c55b813b005e08b40364127846209da090c5c50b7e170c01b80350c1a00ec09e83990fd21fac1b687e6812f001c007811d0306170c1d7812903aa00d404b85310a9a07e402f409780be070c69f843d19c1003e00783a102422d940038183168a049c5b8850d00062a6c0fa8b0f196e025a090c00f0742003c090817300062a7c00381f5024e060c5a4815f1aea33542e1813903b21514046812b02c105ce0288da282c307d430286f50c7634ec4ac412b83062d240018a9f02de05cc0e48b25007206f2090c127001e001c0c18cd5025604840f183a105ce07d40c18d750b7e04e429981e50a1a261c0bc86f50d9a14b425b816083cb32b458c41e383ea060c5858091196e2ad2090c00f074204820b0c09503910486003818319aa003c093812b02be35d42e1812105ce04e42a281610756023402887770a1a2e020b0c2e703ea181437a863b04f6088c10b895902de05cc0e481bd00721434595412183ea060c6ba85c3169605845a381390a8a048426881c882c316fc0288329011a180c30386f30dca19fc33681390a6636da09cc1f5050104ae0af81831aea000c2df8aa7152e143417389870eee05e437a8605011a0e840b34127875e003a029c003152e059c54e825d00a20ca467d400f800e060c66a80030b7e05840078a9b16ca2d145878b6d03ea10f40298b711aea14343d5828d16c20cbc33a86f50c0a02340488cb71571014e5b6800315362c3c0c183a3075a2da40be8b6104221214028808d0c121b3c3508479080e0ffc56f810716d5003e0038183001e2e145a482e71aca000c54f8b85162617142df85670ae20e8c1d68493170612144c1847512fe103c0838418801f003c009c12b0ba20c6458c400f82c2001c0c18cd50ac616fc2b383a300260eb4029812703ea09ec14082230a6615042db8139001e027c5858b1705ce10f44c582d9105504e618c8b14801f023430286f50c76188430186f30cfe003c095c319162d003e21e800f19622c2a007c2e712b2003c095412784ba178c5a68b4b087a0842029c5c5092601445a38b7d16f62c4417384850ee5004e0018a9705ce014a003c013000e2bd4576809d15ee0564578804f15fa019c6ca808d0c0e1b9431a8d2305660a9a003c007002634ca013c309004d03e607c830f133a096207cc12712a502a61dc8652800f004c0ae8013000e02a418b8d9502be018c0018a99165e2d7407c8b5b027200d4027800315322c341d083ab04422d645aa816f013e131c1218ca48273170c661821c8153004c0038d9502be018c0f1813907420eac67c80a905ce079468b86050dea188431d81f7001e05d40958179167d07de21d821883cb13145bd41e39b2a16fc1dc8b2f168231f45ae8777130e1744185817916b61bd431983ab1a3e2d52003c01302ba004c1d7800703ab17142df8b0d16b610f41d1849316b212141848982837b13e402f415d862e))) (q (ReplayFast.packedGroup 6 0x16d212dc25b19fd17862d585e08cdb146c2e444dd8b12316226cc4dd0ad21362335c58d0ba519a628e80790735199e1848c8a8cc7126c108466188ba0ee232ec5971a19196e2f98cbf037519562d180708ca70f2410b42598bae096438746518b4a01c2131c26301e5113622681348c9b10ac2474645827605a4288464382d21a6231fc58f0b6918ee1e985ab0af518e61eb83508c6b1274108462d81fa16ac316463388ca124a316c3db01460e9420c43e78b1a16d21c5c55907ce06e20b1c30500d604ec0b1838a8c571274356815f0a2118a6291849f0a21093628e80790499189e0f086d488171a34205460f8b020a243074621893615fc62a461f8b4201c230ecbe3056e302a30dc43518e1184e51c85d48ae30c3c2b8460f861e061a306c3430421182e0c58c6a8c1305d410b46078a421752302c11f0bd317a409f460388c210941df4601893a07da2ffc3cb043117f636b813a8bf704ec0b082108bef0dbc28945f59a1217520c3c2f7030d17a60ea8d2c8bcf047c69445e588e2110a1bac3750df910ee21d82168bc70cfc63541ef82f607bc0e445e181fa0f4c209c41307561052146c52b0bd61c242ed4187841e0a320c2c185030e15ea2efc17b03e607222eec0df0119176e2ca85d48b9f173c5d181db180d173e0f481d703ce2e7a2e6c4ef13dd172e27484e513d1170638286e68623119421283d3062116ee24e81b88b7302e409a45b7894a16a42bd44bb8976014205bc0b7020115c610785251825158e235807902a5158618f84c48a5b0bec296455f886a16f2296c52d0a870bcc45e445588c2115229cc3a1092d14de34181128a5b16942b684b3140a0bcc17f87df05fa1f240d082cf0f85145624d81f68a1f149c29e450d8792107410c450b8936149c0fb84cb02ba1ab225ec3c9097914261e4841d08e631e410c44d1893632ba262c41d08e6130e07a84c1891612fe0be870e897b107407a82190d121c2a25ac465092112ce06d809086b711a41ad44b18ada12be0718090895b118404a448787b603c2241c0b3025d11fe29285d488af0f5404a43f585e60fd222ac49707421242229c581027511460f086c48893160421d823086ab01141a8434f869e006c1aa438d871a0f1221ec13b0bda14fa21dc1750279109e2d18c70881f058c1c3440588b60f5407b4401831602321fec6870d5e08442ac821687f711d422443f987921a1c10b43f787aa024a1fac30905dd0fce07e85ab08310fbe14783ba87db0f4c04e43eb98a208e21f4c13b02d2145a1dfc3d301ed0ef614780f8877716ac07e82c2877316242e443b18a4a14521c8c15f0ced0e3e2d580fd0852104a1c1c47108890dd6344821886e706f409f437183420a92073c0e701250dbe0af86f686cf108c10c80bf02a50d7e2b085c886bb03a407c435b81ba03da11bc271046d0d660638144867306fc11c432f82f2111a178c28705e10cb6033806106510c56033806506290cae074808c86530ed41c3431b80c6018417f816b02850c5624e8516862303a407b42e78796111a172c1630c490b8e22e80a885c311940a942df97ae131c5ea42dd806a01f2164c47f07b6028a163c0b7025d0afe28e8398857702e409742b987b6116423d80a2855b06a40d5829101210aae2338c8e855311a42e442a786720cdc2bd42a5851e2812058c0b102010a362f882ea84ef119c07b426d80420d42130c5850b9105fe0bf81ae83b3076409f425f98d206e2123c2470b91097668485d284b305f42444257857e15b4163424381be317202ac46d1a85012e0258054848315fc25841b98afe12ca027c04f03710146028835a837701441ac40f3809e06ea026c04d01e508f62c182a4846316041f742298b020fb210cc58107d5085e2c083e8842715fc25a42118afe12b20fbc57f095d07ae37686e083cb1bb435e41e38dda1a420f0c6ed0d61049e3728126824b1bcc09241298cc604a20ecc6630cc10756331865a838f198c32641bf8cc6190a0dec6630c5105f635586a882f31aac34d41758d561a2a0b9c6ab0cf505be355862682d31b6436341678db21afa0b1c6d90cf1058636c86b282571c1c095415f8e0e1b020aec7070d71055e32e866682ab1a8c32841518d9e18b209fc7030b8104f638085c082771bfc2e041398dc6157a095c6dd0abd04a63158168802b179400a41278bc20052092c5db002904862d18426823b161463140f98b120aaa07bc58707e903c62df8452815b16fc22a40a98b7e115a051c5bf08a1027e2c383fa813b161c1fb40958b0e0fca049c58707f102462c482a8811b162415640718b0a16da037c5850b75000e0018aa680b3000c551405380062a62018c003152d00be0018a94805b000c547402780062a6a012c0031549003e36c863e800f001c6998007062e0c645864007800e045c001800f004e073c01881f5004a2a6a013c0070006009c0548a9a804f003c00381b1022e15cc2b382c30b72071c04a8025801e060c0038003153e2a5c012850d154d00960018a9102b2019c0c181b10b7e0eb41d18053096e016400e8134801f001c0078b6500de019c58781170d0a055c59881b1012215cc2b382c90b7200b45a2850d16e20e8c0be808d0c0e1b9430d82b700e203c2007c00700de158c00381b10ae6159c164800f005e08042db802503f6073c6758093013e) (q (ReplayFast.packedGroup 6 0x2526112853c8d0711cc2108682926310cc49845d58a4a14442a985d4928f10b44a1c4fb023924fe0ca830118d524de2b58c90926b27cc27789e69263037404f492f8a3209822adc6490ab608f248bc5a9094e15ea48ac47508e228ea43cc2fd10f1244623480dd0125243e62985b486ab116c1ea835488ab10c422a4355812a101419983549217116c1ea80470086024a3ecc52b0fb2329c2ed48c594120f9a45dc27904a1182630486b4916b0f2c441c3c914691f1e17f82fd0f8d21fe1a189ac895712ac62a4871868610ea415c52b0b2a174a40fc3cb087520461a183fc90131bf40f0829d071631522f9c41b0be5123e231848e8f631ec435a47b9883e1ee2400c4730ba51ffe142859d02551ff62d482c48fd7168c037443b8b0210ea3f4c3c309251f9e2d287da891f0f0c24747df878615123ebc5a90fad1f762b680708fb713f403847d9893e14ac28847d789ee01c23e9c4e10c0e15123e7c1e10d450fae03583ea8f9301ac09e817307111f0e16b88d88647099c19147b98422314c1f347b182ea08c23d5c20905ba09423d2c06904a11e6e20f89c88f2b0d0c329478d88e632023bbc3c914611dce2388d0c8edf12746814645893a19123b4cbb3177217445db45058a9209e4282474989de236a3a2c1e10b751d0e2cb84751a190e6e1ce839a8e47122c50385b48e0f13bc4fa454385f6150a073c467069a039a382c2d112491c0e16c881e8e030f7401146ff8462085c151838a8df7166418585d486cf11ac374868706cd074e0e984ca8c9b118c1e1864c8df3283417346438452111e0ba86b482a305442a785510a2e190c22341518dee0fa434a81508deb0bfc3ec46f388462782376c4ef0a791b9617f87dc828f05ac0a346e38936138c2fd46e18b2a149c2e946dd8b42135236cc5250a5627ba36bc42113651b3e23a8a368d9b0b5c4f546c782d6320235fc2d505ae21c2058c0b1022507660ec83228d730c244ca44c388e61074184816b09851a6e0ba86f107cd19f634d89f28ceb149464a467185fe1f6a334c5270bb518ee16b8a608c6715fc24e82ff07d118660b586748be717ac37483e688a311440fb45e18ff6177e27787f88b9b1ba42da456f85f60bfc3eb450b8afe103a0a0c16b0281137e20e88ce898f108c20e89cc897718642ea440f893a0fa2206c2ff05e61f4a1fdc42311b90e1e45c82d111b90dbe271850a86731654338432d88521782178c5910819098e2c3863a83f713942e640ef879a0fea02ac0ef00a906a623586688327138c28a418f861631ea040c06300ce2bf41d28afb00ca2bcc0c18af107522c1c2b78567098d002e1c3878d0102002c030806500ce2f2428d8753031e086c5df418f8a36064a005c753070e1ae41bf86c70a3e1d4c1c383390d8e02042e38085001a002c000806100ca08740c7839d07520e945e88bc703f62ef40d48b9b009617cc65f8cc500a212ec13184b7179e177c5e041fb80c201945e58bcd1776124c2428747032a1eca0d4c1a903fe07ec2a541938f0e06543a1418f80c201940e7818f03522ef20b6c49f0a2d02063a983870672064c04041518ab2111a040c6c70d721afc1bf807f007e00d404081370b060214000808900ce018403284df182a2fec5d0818f17ee012c2fc815102da121420741938ea60e1c19c86b906fe171c3638cb900fe006401f836f073a087c35f86b90b8e0194178819317fe2ff42498bf3090a1ecc1a1879a83271e1c0ca832c831f064c0c7874885e3019c03083890cee19f45bf81bf0c66018c03282f086df006c01e83f706f90ce63c58753070e1b3c2c1806100ca0e9c36b836f031604fc19c86cc86df01940338bfb00c22f242c186b906de0dfc36e8083007a1b6236ec06700ca018c5f380611792052436cc2a317b11b5e3a983870b061b3c1b7821c89bf0dfc03f8019043d131e26384df0f110dbe28d87bd06de0c52367c3010d9b1d0c363c51b0f190e1e1c387528d8b0ed4244432d86861d12172c32d05ca0c6a1c3c3870f151b06218848e8d7f0bd4180873e8c67018403287750c661cfa35ec3010c67065411c43878d72171c031806700c21b0418186bd0d8a1b24375817302f20cb41c48387067e0ecc363863306861b3c3cd86bf012a0f1c1ea84470f4d1afe20d86bf0d9a1ee2367c5c709251b3627783e68d8f1af423686b900c6019c03086c902d205cc0bc870d065a0e241c38445076614943c1846d0b8e174c33585970d8e1afc24b46c78f4a11ec3d846338e4618cc3d946c180ce01941d8858306dd1afe3c1842f0f0e0d0c3c0440f881e04ea35cc6b90b061e5428e85190e921ef43dd830106de1af6033806507611ae635c87430a3a1df235cc58300c201940ca830107d5187e27d861e8d67007400b81ac8d6315dc26d46ab8af20b12058c0b102291aa602180ec8d470d0c2dd440d883e0f2420646a188c203da34dc5270a4a27b2275c4eb09d213d441e44eb908613ac4f8469991aa26dc06387f48d2327ac27a883a8d1b0d0c41845cb89c613bc4f8444d93d6172c4f240bb81761132345c3d501e11a1625380228d07163462485d28d03108c644444f8176113c09a467f84f6146c140466d88ca19b233dc04100f5098e26382628cf3119c04946758df21232027c171009d19ce10783068ce3149c264466f8a4e0c2c2ed45ef8bde) (ReplayFast.packedGroup 6 0x2cbe21483be8f930c143e443eb860a0faa596c41f0f29172e2b684b2889b0bf456f436b8046311c1a58a6483f715dc2b482c083db11340fd85cb13ed016e133820480a307b4028836b00b5012e04d804a9627146c13c8b1296570c244bb491386160c2448944cd8936133242bc46b0729102e20583e68c3b03f421b4619948613cc42b435386660d4a225c2ff0c310ace159861c8263112c0984aaf86162aba3f2c2ff05e61f924bfc59712fd2ca617e82ff0f952c9e21a842d0901207e2d9881e891b0ed42464b258792107c10c43e9841e0fa20ecc2f303b11976184865c8c8b15fc3224b238a3a3162590c3090be92c7e2b6857709a92c762cc87729637169403746b18232046c65d467f8ada1ac22a5c109012115162a5867f0a89136e0e184db0aee0b02503c3c70ab2281c5324b1983422a7a58bc51b04c10b8e00f83e1025e0b8a487c90f0c692c5606e8562962706841254b1198a208ea587c3430c692c3662981928bf7126c2fd4ae9936e13bc4de46298b320c3c17c85f48a47148c57486288a27099c28942a98b0e0aa211ac2f7046909b61fe85cc803300641364b0b87a62c262d580fd08290ad62c385bf056900d601a807e953b00fc03f438f87a60e3a022c60308c21094022809485d70c3c14482ea94cb11a4049486f8ad62a721b6c20f12b60db44b0486988ce027a432c4fd0b7913d62c085ea885f10bc03744eb89d613d4437886909d22192437c4e509de21ba27ac4ed09e613d453244eb89d627da0c2c185043d164e2c98591123d199633289f694af005c52b4b0785120bb2582c06500c62ec252bc01f06a1287e52b8a1f0846299a581c28f00860242266c4e509992c0607e811295ff2bec55386a2835f011c0d74afd9552008c068809095f712941b184da959b0f2420f869b8d36086255cc28f159a2ae257cc4ef15ef15fc64485531a052bd60748c8495e7062c1524af1956e03c2577c5bf08be0982576c0e908092b2e2c48aca95d7038c0464ae9870214ea313c6270dd92b9e0b3870c928b19a468381928a2712740b081690a2607da330c5bf0cc114d63528709091214d42e9468b88b61a2a055c11f1289029605580a504312b961e48408856b116c2e442b3856a0acc5f04ae3850e04aa564c6af0d861454289c5130316082c12549ff830a08820d6cc850359050617f81408dcb0bec372436f8b2a0dba15fc079057d1f1e23489fe8c6f0bec3e345f988b22b2222bc45b08ad03ce2d2861a800b18dc2fc804b000a03ca570c03918fd2b7e2bf85ea95b7068450246a188621a8256cc2f90bd52b5e218849095ab05ac24545c18b820f9a569c47118f503fe07f841295a303ec1624a8b8b52070c69a42c988be0b22526c58d151528d62d484da86fb0df40034915922a28d45264a7994f2008a567c221049d2ab616c8aac959b05ec3514acb851e16da11ac20f04692b2623d84868baf155c2eb4ac7879227021d0c30905d902b61d080ac958b15ac69a4ac38666008a560c9630846257255fc58d19112aee2bc80909233175c63d89189517165c5454ab983921a8a53cc45f07c604b453c8ab7874e02a253cc45f01e204b4011488394f2220c50a4ab5923a248c211892c956715341d18546956316a4553857a955f0c244844aad85ae2072555c3310045208e18588228e070b5c38140d581aa008a554c2910526008a553c295052e008a552c149022928d62398a349547267c295899a89bf137c46643fb85ae0fea550c0fd04ad2a7e06d808c953b15e416044bb86120bcc25d82ee95370b5c165892c923316544aa45cf86160c2448c41dd8b9e07b40f481dd17390afe23582be9533117c0514a97861219a254ac2d710e92a4e16b88da95230e9c632479b8f3626ea547c4e10b7924161058904951b11942e44a8b8b2a290a482c3690a2d1afe35f8904951315b46384a87893a1442542c4f309de21023e9c58d0dd21c243e985b495071dbc5024a81868626c253fc51f0b91262e4c586f68d6f1adc11d4a7d861634243344a7987960f345094a7788e2266253ac4731331089e11383e694ab169c2bd8685894a1a12529c917004529461a580929497011c1a8802103551ec62ae8442863f0c7c245440b88161b9a3b7c19d034a008a351c5ab191908ae1a187b10d45089e40886e8844b15fc11385eb0dee1dbc369815f0a7a08942894227844e1b4c35786c30c0208ac28947cf8afe1f3a51bc5b518a61802518c343135d28261a189a68c27184c368485d8b2e0f3423a885d0bad24be23a818e898313042eb445188d624ba117c1f300e1089e24e853d044e08bc2288512940f0cfc0dc46658b2e19924fec57f13f927fe06e843301ed144e24e851293fb31a431a46b7837e1ada4fdc229088e18d23e7c7cf0df91b5e1a186d6935b15fc3b7499d86d20cfc1ca49998b1a0bf46408997863234324c5c6950885262623986e0930f0ed44de49858a4a1bea4c1c2a709b525fe2ca89c692fb09c429e46658a4a09721a3c1250cca0d1a2f2c3cb0bc925d617d82fd10f50fee46983fb11991b5e1e4843a898f25d426386d7137d25d64da89e3083e270a49bc46901ba10cc49b80f692e71084467496f893e148c289495985fa21d21cdc59319110e661cd839892af1bdc34a8c4a926311a449846318b5218c24a9c5a5086601ba4a8c1c51a69))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc283869112b21f942c987f116ba2f0616c82d110492d765ae892c8b2711bc28386910b26256655789591862131c06d810c92b3036c4ac446f88de1f945578bc096bb26fc4b689d916ba27325e0cb3d125e0b444ec8743139924be4908743123d1fc63f887ee8b271f945578b3d17821bdc2f58a390dd2164c4ec892f13992f064968921123e11d42e0446f955e2cf458c8bc10902131c21b8c2f08de0b4448a4bc189660a4c06d8465026b04d40a6499985e62e72086c46505c2053465b8ca10219256621b846505c2053465b8bc088df24b4491846f133221f2440c88112b12f1e16a88d49783328408544ed89da2792237c91f08de24821dec0e307792cde0718c8496072c0c0114387870e2cda5ddc46901ee027c1eb8bba91030bd4180888096ab2d540d440e781ce0daa2c9c5930b692efe08b8d2c977b0bcc4b2497392e6234a5ddc351177301040a94bb785e60bf44404b9d973a25b25dac57515152ec62348b4101ba10c424880bb02992e8e27984e510790dd659e89c511aa1fd434c83c906060dd23f8c7fb083e1fc25d0c2cf10850e1e16b8386881b0bec206408f811e20fa382c70513d5204617d88dc8aab321c5c44529868614a2113c4ef044d154e27786fd03c22be4644818b0aa6155430683751742246a304c51d04c11236190848c84db0d0c13685530aaa182410845cd902217325d0c0bf07792e7e28a883c8d570f0c3554b9d92ca13bc4b54b9b90fa2c8c3f04b958a3a01e412745138bda144c29e4b9385a224225c7c92b09de24b25c6c2d711ad261e4c389b491970b5c4654b8b937e2a044f54b8985ae23523cac4290809111e30684470f290b3616688bc970f0d2c44740d581ca03525c2ca9b01b60e1a5c1c2f913152e06273866287ef116c1fb4a4980f22922255c4ab08752df60748abb14c90ee628d83b8868f12841a34b7b8936138c10846e38afe1b8a2cfc59f16a10ab642189f109ce27aa023c04705592de620a8c3492b7256c1da896a96ef20a41698908926b11a404f4707926a29ac3838a7296eb03f4087424984420922542c42d02391a465ba8a850d2227a25bac9f70d2213c442148919122226a50dca630de6286a0f8c1f11a492dce030806717692db608f885c84e709ac13988b696d715fc2c08a24948f311c04948738b520b0e14782c287c70f8c1f0802290a7107c2118852903721cc138881a945f16946484a119422298c523841d145d2da652d8473147d2d960d0808c817b0f8c05e4b5d88ea2d72288c3810a212246211889084a701941298ccc8edf01940308bc68cf7118c1e1839482830dcc0a0435d8af20f5c1ec876f06b907de17e826b032207da098c0bb090604c407b43978ada15dc26b4395872e19ec1ca4b618afe2b62506ca0d07052d7e1da853e965f0f4c5978429139e2c1419880948e1f11c434645d78d3a05e40ea870f0bad2d7608f83cb1a562c1a346c11f0d192d6e0cd81a300452d661e984ac96a70c2437b8d0d16fe155c1d045d78bae0e823a4c74911b9298652f882b14c127fe1e1854c831f2d4c0c7441187b6028c1ed8487058e1042366c6cd11a920362b6856513fd177e2ef880c96af13bc599c96505f21fd24ffc5730af227fa097c12f015102e605c813296172c0c5544b0581a60384011469789fa1a5a400c59710010b8e1bc82e2899b163c2664ac58aea2b12330c51d0cc12bee2d38b3294a3119c5284181830206ba4e7c429161527062d38afa92330184582404587a6011248bcc8b12310d66181835887430bcc1d04857852a245a3dcc9c108e6273a355c463092d15ae2b586aa8a53126c27287b884db0d0c211826c8883122422083b306d2215a1b3c3c906cd09a613485290a792d5613383b30a7d096623982588553146c1544b53897e2b521a3c49b09460d1a2f2c11f0bc92d46239830f1a192d2e293853a856b146415a4b478b020dd229cc4650a712d1606e8114968310c41ad498b823e262a59fc3170cd1179e14485e695af16846384a7188c22b5a430c5a909b5208643082d914c11afe35f82d705b2208220ac41514e214ac53944158a4a149c537415b882a2bf20acc15b02b21702588c30500d62c4259ec57f0b0226da59dc4a7044114ee309853a911f119c04a421580ca085202dc1b300b51f2e447887d0f960b2c43a4ae78a4e19a457384ca94630a1c17a823c911f169463880f3112202fc219842d111a223c25e830911011f2e63980e3111a223c1e480bf14622a2420d8881153e1f2c17c837495132a245024a318afe224a02bcc85054a037c02b496f83f6135a3d8c30901e91c0623481528da328c44de45d98a7a1b4451c85d88d2f09e42a341398936166c09c468d99160bb638486110d2e1ec4176465b90761a34419447d89f61942025c65b0095105e107896e816b02d4380439f88fa12541cf841694a7118407180f70af20f5c1ec876f01f101f61478acb14a500f601e807c8827169c0e18c8d01fa15e42094b39907a138c41d4b37925a0b2c46e46b78042087a0fbc6b703ed2cd628c8c4e9177146c0d188ba96070d3433c441596060a920d6c28f01be03e201cc0fd08562cc40e181c5054a00e41ee8363082900e601c81ac966712941b184d48073010c01c8110835b008c06881ac96630a3c35145fd8afa17f2524c51d04a128ce51984731491) (q (ReplayFast.packedGroup 6 0x90a12dc52112dd090e2d6869109d207642d682430842096c14489c4848716b40f685ad051216bc5ce89c511aa0bd4121417f8b0e16fc485817e848711cc2be82428513070c2d484e101fa2bfc06c805d0215096e50f8c771479090e2f5853483b316b434887f50416070c4f485ad13b62e740ec8aa11389082e2d681ec83b316bc2d9857d08e62b6429a41ad834a06b20b1c28f190a090c502414185fe13d2086c987134503c617c830f15a611c408f82ec813326b44fa4005817224b44f580050132278c0a0838712da1fec167884302d60bcc2bf830f0b321dcc31481d916a21bdc68689d90a42099c4e68b7f08da04341ed8d2d060e26fc08b820b01e22c4c2e3845d1136152454089b10766058a0a0c0b90132278c4f5857f12da24b4179830f0b321dcc5a886f71a1a27644e68b7f08da117c5df848681330e1c00280b912da0bcc4f5857f125a0b3c4218133028202644ec4141925a0a2418785bf08b20ee444d818713e902e616880b90e0a0e1c12d87e5155e15f448487e112460b6415e8825124205040718b650f2a21f46208a75123d050649182bd124205ac2c6857d123a2ad426284c1123e11b414c83db08ba121c051811706d20c440a080bf16c90c46494849d07d221f214cc91d069e246c1a18bf881730b441c382d9104a02e4099c43114a502e612d87e112121c141c387e5155e001448e8299083616cc20f84111242047c346846d091e0d3c48d834318d62fb40c581330172034407c4299923a15f418889210b7e11641dc887d05321bf4344835d069e246c1a18b2d183e10ac48f435d8a320f0c3e9431187961a3423a887108da247c326891a85d714644ff42cd88c20b32169c42516b10b362128490857b0be4387429985ee2b7a12dc2d1070e12cc1418aaf0afa242416c8825163221f40c3892882630b843368b35153904663dc847108ea270a026c51909b90016002804d13d624b44b6857f02321fec17c860513b2043437b4119800a01344b682f308d224b418780dd18ee11544e6814d13c603d408b87090c2234b2086c30f14722dfc63d846d160e045c34540a788b60f5453884310262125c1ce80a8809b0e1c16880a7172601340028925171e2abc55f841b01c61f842be840512421a34238892f0c06248a053c2d1000a01343828b8f157e03a4234841b15da03dc1df835d021a3102026c7e502320014053888104b60bd446a88db0e92013420d80dd02350136187804c84b7029c166811882372eec03c8700814f0bcc0028119177a03a45ce825b08360f9c08d86e912c21abc1ea8a65067e029a12dc0e908d203dc1ae8b7682372abc1f386e714721704569847512c60c444af411985e62422053c40104250266144859913d626fc59e846e800b00141c3404d8cea2362002cb3d096a00144fb892d12da0c3c2cc80118dee28e400840058132029c25a8005167a2afc1cd804d123a1fbc4de86290a4a26ea026c005014e12d455f839b08362cf420f8411009a1bcc14c89ca809b17c41878289083e108c2c684391a5a0bac08b847b09ea18a408c811b1a1a193c29382d308f21a7c6728d1d009a096c15e447b8fe217e43f9441188362ad448f829988b20a621cdc41b12ba2b0420f845912be0a6623d8410814f12d40028b3d08be0e6c14c80a701b6053408b85e885330e6c002845f096a16fc2c4849508360a6429c8553061e131c06d84b307b6054c0a6808d022a15b4149811715c207c465b80351a5a07fc1bc81d51382028c388846d122d125625a8abe873712d4002895d173a12541cd89088b2725b417c87fa896b12d43f245138a4a144a25ac4b505e625b22a9c41b01b602342a981148a73106c06544b59332001422f84b505ee14e420d80cb01b602340a9814d154a154c448888c8aa72c6469245398a72154c48e89bd061e19d44dd45538b1a0bdc2df85890b9a154c2c98899164626ba2c9c30f07ce1ba41fe82f70b7e162433a887f1646225a2a9c1370b7e2e6c2c9453993d22494187867513cd12d64ae84b5092b106c20f8ac112be11ec15c839d092912d64b58aaf0cea25a2237c3cb0dee04ac24e89f48533106c55a80cb8a7212d2008c47f13e9001655780050fca032c04c8005155e1f9406580110e0a16c41688aaf12560a64384847f12510a664848b610fc1004655780050fca0044065cb3d125a25b44ec85e70ff500463f28abe800b0014008841b170a043455a82d11741004655780050d22141c5b7846f0b122cf4618842b00221c1406581fd974224b2065c58914ee0b44591891d0aa624aa008cb6f176e2ef44ac8b23069e0f146108c2b05e6256c5044005955e2cf400289990022106c0538599019627646868471170a00a44f140cb88362ba421180db0052286c27789da814f2e3c4924011800a26645ce801101331c141688b8e80232cf44df89eb125a27641448599079612aa002caaf167a001420d8b5d170a00a455a8011163900a6232814d1942043a008c2d1156900162378aaf167a00145e58c30800b073c09b8aaf053213fc25b8bcf170a2f6c046809103e607fc0fe8c09174a306412a85b9005202640028bf10022029c0654bcf88de2abc59e8bcb96ba2e145b2842b14ee24b458ec9d9163a278a53bc2d11242248c53b887c96bb2c645db495985e625722c9c91d1256089c48d446f955e) (ReplayFast.packedGroup 6 0x152217cc92b0fc2242429c82f9087914e6495853912351526348802481af03a406b454588e620e229dc9f713620ed44f1446b88d211ac1a74539876a248a100c6d90cf907d610081f50cfd0ace59382b28a6b1e6c4fa42b382320aca297c2a50171076e0ed8c0c81e3278407887f889eb18ac300434b8a4a14ea06bc34b01ad13ce2bb833c89df249c271892489db25dc107889e89d3083c45140f192d624ac07889d689cb27244dd84bd13bd13764d389a501821fb2264c49f0a5620ac1ff84c889b71abc3618635133a2a1a039c0dd00e513662db86851561135e51e87b1132110862c8842089ab11e42da442188423222269c7e3121a24e408f83a0898b0ed462244798dd611e2260c2110ab208a2255c33f0955076617981d88973233c20f88cc896b16b43f843eb87d623ac21088ec80e711940a980730ac62d0421884af8c7224d2255c18b0945035e06b8090894b0f5455b868a877316fc22c83b8865727e41da8a16808f0cac074804716f9128e5aa8a48894328ac3378a2681af15e406b44238b062b8a176c431168909b6211826c855b0bb415644978a361a5a24ac06316e512462be8b6a890f0f5c52844838b862b3a23dc0630d6100e62d3803888f315fc37e44758b562bfa03ec58900f904e62bf813888df160c3ff42bf972a241415f444b84422e521bac48306e901d603a8048887326b43cd4401880225021c9c0e315761a82170c39305c1035e14880d716150076554801c88230bcc17d88c688130d5c572401d95fa0074541440194562284339897887f31efc18a87bc87e706942ee43eb8846107c47a43df85f61bd21b2c07311750d064bb893d144219cc44f42bd946611c436742b985fe0bf43e040e5926a32e438040d581ca06940ce80d481cb281404680e51551056e0ad88c105ee21da06acaa901aa0242059c0b308090aae28e82aa853310c4355428b8856032a137c2f305fa221a098c5890966036c54f85730261094e307899282b70bd4180888682831a1426b40b98b5a02e201ac03502a503161ef80c481470f8c0514133988e03fa095c1030ad5049e429829881ff2c1435040f988c20ebc36040c58b5603fa060c47315a900560608015057a0d940998b888183056c1b282bd002a13940998b8c80830bf417f87cc802b0ae42aa82b9080226dc1fc89c5083e0f243c287870b1a0af41b28041055e16b42be84e10fea0bfc366828f06e2224c1f989a902822d1c21d86f70d1e1c2405f80c501820d0407c801512ca062c095866705160fac5888477024e09bc12943f985720fe2200c15b13ca0ae602082bd06ca056c27084e50572271c20089b9083e0f243fb82ff05ae21c446b89ab06e20fca15cc15b09ca0ae4200c2d7190e235a15cc15b09ca26e402082bd06ca15f43fb82ff05ae235c1b8889508561aac4d583430f920da415c881f13a50fce14b8519075219ea1edc2fb10f10af615e89db057a15542d9840107e6163c15e89c508e625943fa830907b5100615e83f985ae0fbc46a43f3857a056c4f243e985ae23da1eec31909150f6e0b584c0857b056c27289dd12ce13940ad82f3061201042be85b305ae235c64387f702d6112c15e8ad90f1a32041d989d30fa6271c23685c70c590efe22c85c88357008400d81aa8737046468643758d160e9c059436582b60bb65d184ed107502ce1ea845b025e02cc05442a787f21c2214cc84708422122121c2f3117d076617e888482b70a6414784af048607641768375054e056c14c42a78b7e12041b2415b851e16242d484e1073607140ad84a5054e13521cdc28f0b1216a427084d909ae0a9c253815a86cb16b421b83650b7e04645c84375808214bc1ba40eb8b520b0206bc0eb01ad0dd602081d909c20dd21cbc467072e03dc04a834b16090e5e23383d7188e2c141a6809e870f129c2ba84a5160a03da1bac3c10a890d9618884f306bb271420f89b6862320d420f883285e314dc08742ed85e20ebc17642f185320bb459881c509a60fcc1ee815a85db138457d829905da07140ad42ed96620a660ec8aac852f14643ef4045808a0d445ac425b8086042a121c52f0081082e17f86c681cf0374073417f87aa05fa0ecc1c30b52138416084db075a0e5a096c1c30b52029a020c5ad03da16b434880410386138435183650cfd01062d681ed0b5a010434840a7851e0b02020c0a709de272c020812d026e070c2d480a709de16b42be84e102ca2e740ec824313ae07ee1e68475170504b602080a709de16b44e585e10196106c64387490082029c2c685ad0afa2ec45ce8ae905ea0a1c09640418416029c27789e10b5a1a440e189cb0afa138402085df04b62e72020c4e113c2272c0e181fb137a2ed42d4816508d20374488815300820a263428a8a84b716a456c870904b620020fdc3c908e610840fd858d0b5228d426b83570a421024349866a825b0f2425540a78b5a07b4053812d0b5a1a44215841281af035c011424388b22b1409741d9874a0ea426c40a793d2082c4e285ad014e1a420d6c521072d029e2aa85ad0afa1fd45ce8b57014e27441e684751315029e2aa812d038613842df8ac5014e06b4574841f06e906b62d481c302ca16240d6807c82cb0a5c568412d83b2276a05ec12d017900561e4858f0972128c25082f1081200540b28c6d195507664f481d9190e))) (q (ReplayFast.packedGroup 6 0x8be2bf8184845708bc112c5a5051e0b140828c82843f15fc12f420f81c603da0e6c13d027605d40b081b90ab2126c1148a28803b007453541a1948628a420e8a5e830b31a4098c1b90b76126c53740838936020a06dc0db06e2001a086caf30b5d01ee0f982a4809b118c03d804c81b7001c59b800707de001c6438007002a03c40c58b29021a036a097c9bd083e272a086c43906b903de642800681e30a9400340e98936132a06dcb29000e035e00a8abe81ab0ecc26d40b386aa02ca04dc82b0a562b24384404b85fa012a041c3430c861832028cac501ed00ae17e802a809b0f0c6308353072900a60c28212803b265410788b0800f00740038131005100f603f81528053007406a8007003a162401483e1077e00f40268b650122147c1bc82e1025d013606d801c807b020c1d58a98805300f4003801d01b610d4014403d8c0614c405c85cf01e1001e00e800701a900ae1798888800f0074003809b0009001e026801d000e180c55780b901e21f742594007800e0074010802b0d6e180c557805101ae00f2054ca2d09d225ea028c01d16fa2abc003802100561adc301803d80a202a4137803c81532abc003801d004200ac30184e1176e02a40c5825281532a7c00e402b8342112a003c603000e0cc400e8b7d01060cdc010804d155e2c641e2821f00a208045db802b027e308c616803d08be02a40ea84250a72045c583895a800f00740868007039a162407441cd821a007409784b281d311ac1a780e916ca29fa097c57909e500ae02883c5040204bc5db8c2d1846304c015803d10fe0e041b6888a825f2abc59e812e821b007458c804d06760014086801d06662df41b48021043e2abc028812f976e0804015803d0c8a21fc611410d89f61b72026c3ad0099020e19a80d4809b007404183a9000e013408641198276112421d816107150436002861f0a61026e2e587da810700141d4801d07e612cc2bc857705220a4c3e3834f067a008a028c57f0455012e17f87d0807b27944f48a7d124900ae59e89b9137a29f448e401d810606840028a8901062b6c2b680050fb6007429883f300560a440d082830bbe10b45938224803b0fcc041802b003a0c945b28adb0522068400282830bbe2bac05f85770af212dc27d8943128e0ddc0848b2706c22c7c19e83a3067e2abc27287e50bd204644fe8ba7184a30a404d80508057020c0d080051512020c0d08aeb16ca02fc56d856d000a1f6c14183f30c3e2abc14982910af2073c20d8109020a00f40158325003900f6084860509c204141d281cd007a080c133804b0442171c127404b885a04bc59e82b305f100ae29883c504021f946008ba9185a309c5f2802b021a012c2018b46850710d454440f189fe07b45bc4083810603c4002821b886a21920c3c6fd0e8a1782078c083072603c40c38435151216f40c5821b09c22ca4141891304562ca409d816913ca279c4b28893082e27a2141caaf04a726b42aa418781722ca42488186845b26545368a9714cd061e20a85cf0dee28e42ed85e6830b16ec38340f181e2250c00240f1810610d4002408396521774002808301e213f443287db0a32195420d85670ada162c1308091140a117405f821b030a244c11586fd027e1a240ea8341168e17fc3bb4185965215fc557839a81e317740028b29030e250c116800507e6020c0c389430a622ca42bf813b0bda2abc10080f10316155454789ac81e32dc42c4808d140a1f2c60080d10af215b41488563030a01bc0788c1309c225220c3c5dd000a187c5948187045b244c59e89e5051a279a115c581168613b45104187800a020c30f8531085a061c0ce81a50bbe1204112caaf023208046194187800a2ca42bf86f7147204fc0ea86fd0d121774041861f085a106c0468a05017e034406f82830522158c0c38b470bfe2b1a0c3c40109a626142504083800a17745948083031629ec10d822510ca250c1e28531155e08ac129818705a604fc0ea83410aa60ed41008c2c845714c41a7857f027605a4100855517a6308c54389ad070a1b4427189aa844b00142ee8b29085a08943ed858b04562cf44e289db124a2d444b2422b8afe001411287db0ada024405f85a1085a106c041818b0bba2ca409e817d155e139426e822b051a26e2112c005085a106c041821b0316177459483c5155e180c298822504a60b4c0c386f7147219a426b42258a622ca455783c5069e15fc09e813b040215540be8169185a308c24e851109b9061e2c0832b16cd020e0028589011a281406f85790ae615b404181850fb6061c4a18aaf0a6208043e58c01182608b45e94187800a28142b687db05220a0c04680bf0bba2ca420d842d0212180c557860509c2139410087cb044a2cf40c38964844b15fc37e813f0d12075411285f88c0b073410346038c3e00122fcc4010da208c22f4c5e9138a276c20e89b68bd304644ed8925031e1fd22f3c0b9082a1bec4aa45e1945a282c36b8a448bbf0b8c57e45dd81c602442b68c9100090efe2df83be8b8715fc0c345b3893616be2bf8d028b4f18040c98a6e8aeb22d45a3457194e626b4536456385c6008a1bdc59516950b261bd82c88aab279c4f6894513e5154e4b889331402183c44e4425941226d2169c94b131a29642b888aa84a722bc4a78a2304a629a2022c42505a60cc402245498a0e) (q (ReplayFast.packedGroup 6 0xafc0d4827906da16b421b8c1b062e30c20d4c291057e0db413980150b6a1ba437785ed04da01e41b382f907fa0cfc0d484a30766062c29f831d15f10be637785ed0dd21abc16b836084db0b5c1364291857e0db400a8290857f09cc00a836f01ba11a415f827906ca0a4c2da86e90d5e1f0c1c0863503820be215fc273002a0a4c2da86e90dde1abc36185ed0f861274300863503160cfc15f8b8d1526148c465436f802a0a4c14841f380ba0dda089c18b06dd04463f28c8881f30e3c07c80fd085607cc1528b3103e2044a07cc111071e07cc1dc82a50316321407180bf190e03e400a83e903f3163451b85ef03f10fa62d68535093a16bc17f84b483f307e41f0c2d910990b1664b82c4871f07cc14783bb071e07ca060c58d01810e3e6438c8501c60a3c50285ad098e062c00a87e515ed08b626780ea8183049c2da8a370dd21bc4343817d03f2030450741f98bfe2c9416c885081b70b6406d41f381f22ab2088c0f90b5a141a07cc0f9045a0f8427c851b0b5a10ac0628111065a03b40228297075e123a088c42b071e2c040fc86a281db146c00381a303e607fc3518111071e03b21f0c5ad09fe03e4126c1c3154108b607c83e107d609e41f485ad07e607cc11683ed04990fce28e824b03060fb640686a2845b16ac00381f303fe0594354822c87d703e407e800707d209bc1f080150b5a13fc0e187fd0ae61594591837887d30cb407c43e1800e0f8414fc0151196001c137858d0b9a32241f4829f11990fa600383e38a862bda1f0c3e118ee03e21f0c0f9000e0054022818b03fe0f84206826f15ed0f8607e8429022503e607c8007002a0f7c039803f07a30f9c374800707a10f7e00a800705260f9c37483d18afe150c2f543bf8386037408d839b820e095a1cac5730c610e3e2b9856515190e2e110824a8703001c14980dd04e600543e18a37121e062c19f8203122224d4083856a81f3001c00a80f9067b00fc1484227800e00fc00a80450316232c11383808523103419e42278ade089c1484381807e2bda07cc00701f20da41c080ff88620cac07f438580ba2a9a07fc1c30c6221bc14a80fe870300541498379881a2afa171c5bf0b0e0f541718857160a2c0a1b4c007002a0da42308431008a068c0cd818b000e00546238095067e10346354369881a0ace022818b05262bda07cc5ad09fe146c1b482b3078603e414b410b838207e4171810b0ac50dde03b80e1069a0122159c007052609cc00a82b286e3066c5ad810b960a03ec0854369800e0054022818b081a0b5c4d688d886cf0b5c47f88f906ce23ca19dc6bb0e120cea1b0c8f311e21454255866284db09cc00a836d0b6a1bc40be86e714721bbc2f686e90d0e09b41b083690b9a23844c488e486d309b446f848d06d10dbe28a83df15ed0b86003804503160054170804503160a441ef831312890b862d78c6b09360b5c170436d85ae0faa1a5c6fd0ab616ba06ac52508fe0d2c06a870886bf159c1af436984da2d7c46f436191ea23b459688e286af2c3431f41b3836618821aac1d706dd0a5e1e18505052d06be00c81ae86a711cc4624345959a212a022c52f05ae011446a422583821a8a022c0b9054a10342978045119506ce14d85ae808b02e41528045017200540d98293157d06ce02280b905b20b5c00a8225139e0e3c1ab846d103a15f468585eb06121aec55081b303861334461422584de2afa022c52f0afa02e400a8abf08360894059804505ae0d12112c0b9002a15f437e81e1044a16b43818b0f0d7d089605c8015157e106c112803e868b22f446887d503f6233a022c045139d074e24d81e103ca074c28a434186ba2afa19ec47907cd0cee37083ff06710cde2158225844a2c04062805d01d90cd622d84a48667001c55c432b87ae2e1a192c2f316a509662cb825884db09b447342f9867e291a136c8ff04da23ca170c8e5068623c2169c95d083e257a051cac30145036606c8bb884bf097c18b847e85671034644429385ae25ca060ca190182200a148c2fb0ce109ce2c8858f07d109be2d683fa822303f42158110824f0b64093426397be0a8c602425f8a4a17f2129c0fd044a10ac29b422d822a1874085422b821200d201dc0fd02222c2401d8aaa844b10ac5ba403f85ae12e201ec153007e00f2107c273103506962c8840a80fb0f8c03e419d88520fb2096c0d101be008a086c2cf125903de4c7897b083a2602023c007008d03c60c885ae81b72134433884510da14a442c40a987a20d1203dc3430bf5013617f8804800f01340968006809b013400380f70ca201ec112804d84a6001c1f7820f0152001c1b88b2901b608ac07b80bf01e206740d28491009a131c37e86f70d121a542ef825f021a09ba026c519009904362ba80aa8153001c1b88b2901b614c420a821d021a02a4078818b0dfa1bdc0f08a39045a07b4149410d800e0dc41478291043a036c20a8531165207b427f8b99182e098c00e849902190a46078818b01b61054298800706e22ca40f684ff172e105437e81e10522293459042938b4e15c2148c99b132a064c4d0426f900a201c286880a8157284c50a80ab1439097e4bd89810a1a263a115c22b04a7321c003422b800e094c2d280f7045603c2129c0db000e0dc41078b8b092203c40c58b29030a27aa054c58101522d3a127c7b11489) (ReplayFast.packedGroup 6 0x13844a98035000e25d403f8113188e138402e820904ce15fc09d800f01ba001c06c804900d2033c11d40d981ba0fc4072407f81ba11a4532815301b201fa097c39b040d014647d88c908e60c92015c051005600f601a812f113500ae01a8051005604cc09b83d9007904de0038881031603742f18678826701d409981358226311a03ac0dd00ba0d3403a413382660354097800712ea037433c833f013d04ce0978c77000e0114088412f88661f1c093c3970227070443741118902245427f8c03019f065446e402b81ba01440038035080a0fdc219833f0056033c06a809e820f093c4cf40fb81ba0fdc1a68487154e02f41b581c101aa041c2b48110817b03ec05e4111843a0622083c0dd07aa16fc24385870af612a407fc1c10581033e06e8405086600d4028802b07ee0cfc30580dd080a10cc09b83e5039e00d4157804509fe14c420a8c0517be06540cb80cf05b6055430a409f8afe24fc2fd890280a3037463b8469000e00d42bf809f00a2036c07c843312621f1c4a1833f078e053408b88810afe1bdc2fd8695114e0af422140f992ea039e45488a50e860c2444440db81ba1014219889a813f001c0c5809f12ea16bc635849b067e244403989f0813f001c0d7893080e715e4318405181ba11a400380350afe014420d809f067e01cc3f3897501cd01ce06e8405006a24dc63b8481000e25d448a8adf00e61b4c4838901098a23a2028cc77000e00d42bf80db0fce25d407c891515be1c24028890111f6320418c80f480a315fc00387e712ea04ec0b081950a2a01444f840f98fce001c4ba80dd0afe0fdc19f80e78bf624fc028890281b724dc63b800701b612044ba891515be1a94039890712021b144744073927e065419f8c0300e613fa06dc0dd0afe10141fb8433067e25d449f890704e214ec21e40c18afe1342021c57f069500f606e8469026900d601a8043007a02565988057800e015a01ec03501fa0a7c01a832d04de010c00a803c807f0a541124035806a001c01f809505b20c4204ac043006a001c64382d90572035a01fcb37006b00fc55680db006a0a6404a8273002a0a4c073409581b6010c0608637006a00542bf84f90be6025206dcaad006a036c2188397038203fc01a8431020e0cfc07c410790de223a07cc04305ae236c54a82710425039e2da86e90086030431b8ade81b70dbc060caad006a0304021801501aa2ec4149827301b503562d481c309f22ed45458165094e039a060caad17620a4c021801501aa09cc2da86e90d5e030457b851507b503060c5801501aa09cc2da86ef0bda059c06040d5808600d400a80d50089030600a85ad09fe09cc136404581ba121c039834d154e18c201ac043002a00d40608c87000e01140c58b29024d030601a803f802a010c01f803d91022afa01ac043007a10c42308035000e0ef40718a4b013d00d601e8043006a01142308431035e12b404f83d7160a05ec437403588c2037401a82ec807b2cdc01e80c104e60a4c021801501b7220426a40c18526010c00a80c101ab062c4408af68183010c0228aad00a311a406e84f90386081c115805080e7070c06e8911126a313408380da807b010c00a8073018200f455681c301aa036e13f820281ab11a406e8034807b005402180c108d2037401e40c18c6e0aca039c5ad0086005413984ff052616d437486af022601cc0c58aad08d2037405a805d045612bc1ad40b584fe0822039c5b50dd21abc0994043818201cc152858901f200540888043166a0bac04b8024808701cc00a80f9190a0a940cf80b50b1a010c06080d10222001c231851d01b6062c05f81c500fa03542f78a3707c217fc4ea40d58b5a14742d8812f0a6a144c06a870d0626097a0e2c58d038a28dc4f6835713e507162d6858d025e14d410080d50c020c5c3134111802a03e40398c85054a067c05a8c8701b61634088834f000e005416982d90612196c610412785b2196c63540db81820e4c03940c180e60a9464280e3190e067c0c580bf000e03e400a80b5018201cc0038c8501c6005407c82a5033e02d409380d10316010c05f80db03f201f62df807c8183198406040b581a2010c147858906662cc405a8a5503e2009206dc01500e6001c152818b190a038c2c68333024e28dc06d409588ce16a404a41a98382066c1024095870e34d40e2839680e72ab404a80f9038601cc13c8205034611d404a80730a3609e407c8015038608140c5812b05260f8a039c0950b52070c0b280f900e627045ad829080e70f7c0d48073007e00541e841a987be025400a833d01fe0da411340958352025407e829f88560e7a04acaad035203e404a82790a3604ae1e0854c812b2ab40d4809504e603e400a8073053d0256556809504e603e400a812b053f00fc1f386e90dde1abc0b385ed0266062c136ca93171a149c074805b0dd904ce5498193171904ae09581a303e504ae07c81a908620cac23181330382066c102820704ce04ac19f821395262e34100862716f504ae447812b013d0256022819b03460b84022818b035200542bf843108c2311c04a833f0426078420686fc83532ab413681a9053e0afe15f83ba853f06a41368c77053d0b261648a78857f15cc2b28b2285231a8c1c2820684db09b400a837884db06a4196826e835306a45564113822601120d4c0f9002a)))) (q (q (ReplayFast.packedGroup 6 0x10e00c803517160d3c1e2853b008613fc0f68c38808700d400c81c300862a8421b405189c22c6c0f6404989be23f2021c3c5069e104c4a1803d9716131c29d8c36807726f437f88da805715fc09d8161023206e424d89b8805331ac2d9802393560d0c4dc401988aa00f401d87e70032008c014832d01a603840158007006a010c48a86e50afe01d2021c2790ac6066c0e082030206095a01dc03d0032008c01480e1006a012421985a506560e5c55380fe805300640158029065a00d43f3837500e500a601a8023145e0142011c019005200f40e1804300460caa014c01901c2034c342802909f22a2a014c02b0032033c06a80350afe001c37281c3005227d448a8665139900a60598023820a095a00cc03d0032146c0148467090e00ec33c839907b201dc0898022807700d400c87e7005200f4035803b0056001c372857f00b2245403ac9f113ea1bdc51c882a80b3121c19f803d04f21f9c0158007006a101402c807503161b94117407584f206a428d838a80b30d34085805903fe0dc2014c03d003201ac01d87e70056001c01a86e500ea15fc09d816104f2146c19f813103161eac270802880eb0fdc039c57f139a1fec4ec81fb12d901ae13c851b09f22aca00cc03d006a00642438043017a012629881ed09fe10545cc82aa8087161c2d481c302ca2d6c0f980730d0a0e5455840198056006401d8007006a28bc1e286e503da13fc021833f07ee028a021c57f005317ec4f84019807a00ac00380350afe16a40e1807501aa05943728043122a04ec0b085ed003201240398035122a1b942c3857f013a024c2e385c50052136403584e10359012606a81c3000e00d40d1805d0092081c10184e1048a0454014c6e50afe04ec20d89f50a26205c1058a62803300d406a802b000e1b940e1803d0b0e0cfc00c8029031601fc02e82dd06a2311c24183310b6e07d4124407f800e081c10184e104ce27f450588d90c762d7c539406b922a027420d825d0b2e201c1058a3a808700d406a802b000e1b942d481c302ca161c2bf85bf07aa0fdc19f833502760584014818b13ea27f42708207057601fa01ec06b0056001c01a80b5065a010c3f3809b01b202fc31b857f0dee28e437e8649122a027c01e823d1462155c551825c81b300d402187e700d600ac05a832d0136245428c80070c6e15fc37b8a3914c218dc2bf813d02fa1bdc51c813b001e058448a8467020e027c07385bb067e21a41cc841b00d2122c190823a813f18dc2bf86f701ce28e40ca803c8137010c15a806a808701ac01a802b016a0cb40038637013e026c05f8a2f0afe07b402186f7031628e408888ad116e22944c488b2813700d4015806b013e02d41968007013602f6219812704ed026e24086370afe24540f684ff013604ec5ee833f02c221a420d80bd0a2a20541058a5e817b07b40c582a3022221ea04fca2f016a02f405f80070c6e07b4021818b013d02f61ea80070c6e101433c8433067e07b404d40b5800e036427c8bb5017a02d433c8181151503662d481c302ca0b8c03a80d5000e18dc06c80bf0afe1bdc51c86fd0c92039c01e819501b728c44b640d981aa16a40e1816505c601d400386370afe1bdc51c813b02c201cc073803d0cf2065419f802881ab10cc4a140cf807e273c1b18b0480d728bc03540438afe04ec0b085150086240a035c02b006a001c196806a817b034c07084f9051100ee01f83d308520674062803a80d718dc2bf86f7147204ec00789e3139a23744d887fb113603d40358195062e08ea05ac5a903860594103805d0d0a05041d68a348147120448a853b1875027e27f81ed000e18dc04d833f08ae042405a409b8afe027c2fd88b280ff017426c40758852104a01ec90111f61ec4464402b80562c5401e404581ba10cc08d403d805600f40cd81a3188e0d6c20d80dd0f8e062c63b8035008a014428d82791566146c2348a47067e00d427081310d5a1ad451c817d00ea2454635831f14c101d652b80a308da29844f8809b020d01461e284ff03da1054298853b1879011606e84690b0e0e541238152807b24dc0158c77006a01142408915007a014428d82790496037408d818300b30e6c101405189fe07b420a8531187d00f663b891509020374234858703860efc02c803c808b00ac06e8c7708d2001c01a857f080a0f545788117008a01d409780bd00a207b403f40bd8a3609e4667407f8a621054131407587ee006427f851b04f20e2a028c0511201011606e85bf08d2161c0e183bf007b080c2e4824502a500ae015803500fe00f405e84e112a6001c4ba80dd18ee011448a8075019d02f6270895313c501d60c580dd09c2254c2bf813b15be1bdc0b086a50d2a281c03a8911126a2ed420d81ed0a32110203ac18b000e0cfc0c08a8b026101160c5800712ea15fc1fb817f067e16a40c2403d80fe00ac2708953006a001c4ba8c7700ea00f405e8915019e01144f1813501ba31dc1ad867908360cfc2bf813b1902058406a81950261035647d83190e85011606a8044819f13844a989d8817b03742438075154e13844a985870b7e0f5405e84d901f607b203fc02b09c2254c01a800712ea03742bf80cf00fe062c09d86f702c2281c01a800701b213844a98c7700e627c424d88dd12da25fc21140d981ba06bc53240cf98ee036c07c407f8056) (q (ReplayFast.packedGroup 6 0x56c06b406f88c22cba026c02901e60132014c0290022276a014c011005223542c688930602005434089b7065a10844e240298052013600889ea803b0074535849f0a5617da025cbc7107500e61a386de806b122425f86e0805331cc0088a2f13b6004400c89b70046271200cc5810b0623ba008c06f00ea00441528039066500460378c8700ea0a3c00c8589006a00a464280e3054a0044026818b0b2615fc025404d88c62cd403e894d05d608b41064011802200640378035190e0a940c585930d220262025cb8b043e061c24e8534805301bc64380750032004401a80a90316012c64280bf01c6024c1dc8883012a0ab45c58029010627ec02640958a36067c231835f0392029a049c019006a00440548531082a14042758843012607c40f78bad03ce028a049c531082a30340ed81d7175a025c051404b8152062c0378c8700ea00642c48011006a02ac071804a80fb0f0c3f485191521012e025807d075e0e8c2498463005101f603e8093166a09ec1064093809600a61568028810728b45378083141501f62758501041e09f4051407580de0fbc0378075054a067c0d38c85017e006401a8093190e0344071807d110615fc2c986f70dfa1a54344809d098e0862049c06f190a02fc00c8011006a024c07180bd09ce186452f805d1451024e03782a5190a02fc00c8035190e038c0c5809280eb01bc04a806f190e02d4054818b019e006401a804b002215fc05980c515be04fc04f8709037e08d40f4807510c5033e59b806e80eb01d442d40b580de025405a40b3803200d40258011016502d600c806f190e02d2059cadf0e1202ca062c7d1115a229445184c3111102f6431884f00ba216a049c5930125028e29880a2816b004401a804b0152062c56f8709135a02ce08388208157321403740a9854a01ba051c4151839027e4c780f70086260204ec805015625ea049c57f0b5e1bf42ac849b0d1228a40d0821880df006401a88dd05aa01ba03dc30908e2179408f85d680eb1ec4417406f803200d40088842803303cc00c406b8b0a2c8a02cc5a518de31c40828058803316946388019190a169408282c280d30164082850300dd017625e83190a11016614782c48047107402c401998e628bc008801900ba01a4011806b05aa233a035c57f00b101a602e82d511990176008805d00d2107441a40698afe016441a405d802220ca02cc04306261582028c4f10b2a149c0e986d50a7a077c1aa402385aa137a00cc83905aa234a008c035000e008c079881100b2014413c851b00460044270812a8023014402c802301e6006401a806b00ba2e2c008405d8856031401f82790a360bac11080ed0495004601180350032004402e80f3000e01a2035c0350032008c02c801100a20174079851b000e15fc46e896d13e227344bf8309050e126c03d83c913621b7c14b87090c0d0146008802301e60142034c57f0bf601a4481401180b201ac01a802301e609342bf896d139a27dc1848597002101a62bf8c6b0dfa0a8c0f086890981017607989be80b3008c0798007006a237401a802301e625b401a802301e6226c18489f5050e170a01ec61312f900ee1e2834f086e00f2011c035000e00ec01187e71021012615388008077008c01d80490fce006400380350afe01d428d827911ba278c02c8b8b057e1fec063813f037a071c0a3806904a2062c06d4059806a008c3f3803b00b227c42ca89e3000e237400c807504f2146c024805d057e1fec063857f027e07340de818b0f4a051a02ec49b000e00d446e803f0afe26c403d813b09c205840dc818b053608243d5862100ba0f2c16489d880eb008c3f3803b00b2012400380350afe27c424d88dd113616540ca813f038e036c2bf880880b303f40e184f908ea270402e825b0521012600c803500461f9c4df403b80461f9c01d40238046001c2a14023813e31cc011402b832a16ba011c0490056008c00c80070152016403a809313ba270c46983c90b36027203ac57f014604ec37b84e300e901661bf89b913661e04466877f00b102a62bf80a9003226f2051c0a3138d02a64e589e101471074021409f8092014204ec49b03650166271849b0b3616bc019818d053618841e780a880a300d42bf89f703da01dc4f8404988fa070c550803b803200d42bf84c713c6010c4e6402b807631cc01580190076001c024847d00a2016424d84e316f61ad43578175013a027c19d8652813f0bec47a409d96f61ad40ba8007013a0bec26f409d8ca608c415088ce80b3001c02c402b805600ea04dc47307ba03d2049c4e313b901ce35686af14721b4c03940438b2e11cc4cb878c807700d401d8007102100ee01a803b00861b8c4f84043803200d44df8019000e00d42bf813b0dfa058434480430dfe2372021c41b0826131a01dc03513ed008e00c8007008600ec368847d0a86008c271807f8afe01de09d86f700eb17b451c8073967e143a01dc043000e00ec23e804900b2138c5bd86af0da60c74287405985f6235a028c2fb0485012600384108077010c015c01908fa31cc01d804918d6014420d802a8093001c2bf813b0dfa1b8c0b086890092014420d89b90dfe235a024c57f0dfa1a2409d81610dc608442ac8059137208a4151804880b308442ac8217137100ee003857f02761bf40b0868913de198c028841b0075) (ReplayFast.packedGroup 6 0x208c011883f00862bbc28d881905fa0a3401d4043906220fc00d803700820a94411808f0fb200ee637883c806f14cc00a40238afe00ca002c00500222092002c0370f8a008c41c8005003615140c782cb08362a2440e4037807e00b6639801a8047006c079882500460b2c40e4023803610d45448005802a0014008803a800b004400d8833024200fc00284f7107a138401b86b300661f1440e8303031620941428023008608f405f81010059010e24d864b0c8e05842378241079a0cfc22b88368047008c00d4005806e006c40e80710b4a001201dc825006e20743e2818b0606031c142823d038e006c6378c73107a00fc1e48139006500de0088825002a1f1417f818b0066208c2bf8599007600dc28c8831007b1f3c41f403b80361f1417f8833004604840718405007e1d0c41b40378afe0bfc2fa85eb0dfa148432f81e1007600dc19185468077006c27084f7173d00de00d816b0abe20e2019c0370066235201bc011124a001c167883a80670044165892480631674293830b007900be179813f03aa0e841fa855d02ee255c10a402d8866043a00dc01b1085005e213805f002e00dc080810e804f004449d82cb059e23b40038848804b055c30b4021802224b200fc0110219006e0088bc0800b0b2c4124003802a02e42b3800309c201c40fe40038036017c2df801f0042001401284f7039600bc0198027124a209449489270a56165400185410442014c649803103a200b417480c109ea10fc49040278036017c01081cb005e00cc18780268067242441481b512cd00a60088004804710cc4194015808200540118011059624940088023059600cc014855f12460bec2c18043124e13bc03f403380222a6a014c02309c2160c00882fb05960b5441284fb00ee249a011c0110ea21d4c45c82cf05a2207446e830b0b32235401d802309c213ec46b85270cde126c4a280730cc600f4385870d0e2200a401981e50bda0ac415b8171036e066419c853d03d618bc193832104ea32fc64e8125037611dc05781288047004445c82cf103a0b4446e830b0abe234c0248433085a008c4664049823a1fac46b803f0a4e126c271894508e61764014818b00b500560088015000e2f0449688250092248c02089250afe01440258ad7124d012e0088433085a2474011c023007d010e08e8a850836010c01f4049802200540038bc1009224b200ac011000e2f041678843002a20e4024c4350c3601242de4015859e001c025883d008219bc38685ed0e16079438486110d5e149c185859d0e62004441d80151672126c331818b06f603a429e826906720c9c0198a9f01420ac40b888290f8a11ec1d0404b800e00445e082cf108616846388007086610b4419803f0b02008a024c5a10a05011621a80ca8083004449580410596236a020c00710820044167892a807f010401f88ce80830044165891e807f00440038835059e247a01dc57f0b06235201cc011117100d612a81d1009d00762c18303027500665578026802b20ec4208825107a0c2c4a2401180320fbc00c801d0092034406f8685002216a44a880150091004600c801d051e03ac0088019000e007401a87d7190e0a3c04880e3017e012c59984e100ae0d0401d401580220064003801d006a1f5c0718c87017e0054025812d054a01040d5403580320124068801d01be1a142d4828f000e162401a8163007200fc3fe81030a0e15244c1403f8032001c02480e3017e00e40088015003a00d40b182a503e2011414085070d2200fc1ae89ea808b0a940f8800701c602fc008841b0a922b2c1e380070d2226dc34d89ea8073007400c80490b5231c40828872806b004400c80070092038c05f8035002a09f400e828f0a0e015c01c87fc806b0064024801d0b520a3c02280350ff9011602b8018803b0064643801c8073040c0ee4035820a31c200ec019000e004401a80450072007464280bf00960054020c2d900770ee44078a41149e1ae45b68994803b00e400c8035000e004402480bf002a0b64008803500720104248801d14cd005643580150075012e008804b05b22904512805d14b9012e42a885f00ba212a024cc850031011600c8035000e00442758c85017e038c01d82d9003232140718491000e13ac008880f14ce29b417f8076807f306c0f38baa807721541a2886a80732cdc00c4035803200d40038c8500b20a9201ac0190b4a001c64280690549006600c80110095006600c80111711006600889eb18e6004400c87e70d9900a62ca8ae6803300a400c8011055e00e401a803b14b628fc3de8a0314da284451180150b1a16d41e48b690d06170437488c50e4606941328687076e05640528ce8807700d401c80190022131c01d8015138a276c01f8352806b00444f48011138a00444ed8039003200d427d89430836011201ac4730022006401f803913ca26dc20e8034808b165c0088473007e096424486a710c2078c2048b2a807f0ed44d44039945e00443664029802200a200cc011003200a607986cc803300444f480110d9a00444e2801113b600a401f804508fa0dfc00880190b2e23543c3878513ca26dc2938989083a0f2402e80490e12030c064829d007100fe00886cd145e00444ed89c5136e1a6402e4029805200fc129804c807f00a4026828b007e01bc19b404d80220134014845506ba))) (q (q (ReplayFast.packedGroup 6 0x2e400080090016004439e400b80120004005873b000e0b3c394400b8002002400882cb0e790026005878f00c601840328009000e0034007801b0c7a19040df8a3902de1b6c18d88d306b2009c06a87890a4e19bc4be875d09c2254a007c009000e1d4c004878f001a003c165801c801f0044005831b0c4a003c03280610d7a0b2c3af401d8f6e1f9c3ae400d80121e3c006801d00c2019400d81bf0db610d42af894309c21e2400fc52712f9007616580f304361d8a006c0110012001c3c7874f000e10d44a185bd10ca1e2427080310ea9002600582ff0f1e01840328011001200340b58733003a189400787350d7a08e4395818b050500763c7843500160bfc000801f00c601840a280bf022a043c4118813058e2eca006c00b05fe018c030814300120194008872d0c462dfc183872e801300440048191059e1d7a004c26b00160bfc030806504660024005864102de0bfc031806102850026005826b05fe018403282330c8205bc18d80110f1e003403082cf0eba1d8c2af8c6f00121d7a006c00b04d60bfc0308065046619040b7831b0c7a28e4008878f059e0c643ae86690c3616843c440098f12138424d81f6800300340048001003a009c3d3878f00c6258c184885d02421e8200ec3e500a90026004800100c6019c032801d0d9205e4017802505fe0542012c00100ce019431987a8803b1e3c000801d004a00be03180670f5a0b9c07784450f3e1e8c23682cc804b018c033806507620c540b683f90f521e2417385a109ee10bc3ce401d8f1e019c0328179003a0ec40b6804b07f100763dd82ff0afe04f2004c01d02f2002200ec78f0002007c38f806300ce0b9c077871b02421c72004c65900110036000801f001a1c7c023803a801b000418d80530c45002e00f87168013007c031806507ea1c52000c78f003e01240178043007a00043da845904c2002c00380f30e6e0b3c3b04001803e019c03283b10d961b240b481bd02e61c344c280450e2e0034004800100c6019c030806505fe0e24229801d0a1605141a48025019901163c7879301e61d6a01ec04d007a011438c404d8e4a0b943cb40438f1e007c02480430e4a1efc17f8b1708b2116c3da879f063616041b9404380861e3c00f804900ce01940268b1708b21c8417f850b0f65013603380650e4e0bfc28587bc808b019c03282ff063618940de816900a1010e02183150065010e00f86cb037a0c6c38b402f88ba1e3c00f80490c11007e0178043005e0b2c3ab8007003e1ce2017c045005d011e185806300ce0e0c4168ad2805f0044023802f00ce013439f875905fa0c2c5b1806700ca1dd42078778809b011c033830916c6018c03283f503aa0bcc09f4047874e011a025cc6f0f11011e032804f008e012c008875906163042025c04700ca013c1848c10808f00bc031806500961e24023873f07ea195c0b4804d18de1d32026c06700ca0ec43a5404780961e24026806700c201940238c6f0ef6006c31e8a3902be17543bc4047809a018c03282f705de195c0b48057008e1ed202bc04f00961e24026806100ca31bc5e2838d17ea121460740518a2e153c09f404b98e6012a026c30b00220c243ac404b805e0134025806300ca11cc2ca84bb0ed9013602785d100ca2fd45a1839d181e1214026404f805e0872026c02f00c601940ec89630be20fd2025c06300c201944b1874709760fd42ca86570f12003c637801b0f6d00be025802f009a018403380651792048c24a404d809a012c017805700c201945e2806500c224646508baf179a0e94028876f080e013a02bc04b0752048c026802f00c601843b4404d809600bc1d38c670b0a019c0308abd092a16e405d857b00c2019c0328bc9075e0eac59d804d0f11012e2df806b0095013e184876c809b0b7c0278bc2809716fc22f8b17009900be017851b15de012c04082a900aa014c02b87710f320bcc2c086f680af018c03383830d3a075403283f50ecd0156031806700ca1e9c4b180270df20fd2017c0790446021404380890116018c033806500b2015c02a87930f4e258c1fa802f0cb21544197405580c6019c030806500a619dc194805480af015c3db40598096117c02c805b008201e4031805d17de0ed43be405d80f201741da83090ed50176031806517d208fc18b8bea80b70e3405640598f6e018c033806512c60fd432b816907621ed202ac76b00aa1e4202bc06300ce01943bd87af00ab28341fa405380c601945bf805307ea1dc2029c69500c6019c1c1405199420e942d1844f0831013e0088c42809b1e0c3be878b007a0102025c1490296161402585c9048e0234005404b810201b411080810362019c0328add169201541d38b4c802f10d400b4049996a0202023c3150f65010e0088764807b019c030806506520e441d8403b80221c4a016c49b09ce03c2011c3010045005e2de801509fa109c6418017016100ae27180408047126c015401b85fa08da002c5950991000e0028003103a20a417a802d007e160c2a2865c800b00b4002801b01e610d4011843501e611940a78cb70161008e01680b705e1000e00a803b000a20a40118af50006010a011c2f3006600ec4188023031600f441940438552011a001c5bf00060df201dc01b00260012011c005003600dc02080230027004c2284023806e0104002801b054a) (ReplayFast.packedGroup 3 0x1f9c16585950ba600642af8922803300a42398655007d004e0038875089a1a94369870900260104015801e8027001c014886518e610d420d803f0136234a007c02b00450036014803718de0102005c5950a4e138c24d816102ce064c01a84ca8013001400140018002209a002c2cf000a0b6401040058022003c006891d000a005400987e118de249c2c48033001221f4330800b00322cd4491807b1211006600885670ae600642a58c70800b003c008800d002a246c019891d18de0d0c6398927170200fc273849b0d5a111c51c815d000a24a2007c2d5007100362588c9080170b3c008892080130c1401640018022)) (q (ReplayFast.packedGroup 2 0x14b44b3859f007d000600a8029006615fc2ca8001000a000c00384970fce148455785430be900060048033001e1d040098007110215fc01485eb02761b4c38482cb10fa1f9c020802b0a4e14f4334826904ea002c1868ca90001003e019801300521134011800f0e12138416587e7003214ac49440198052) (ReplayFast.packedGroup 0 0x14801700220034019857f000227744938029000a005400187db18e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23998 : (runProg 6 (evenMask 217) (s23998,get4 s23998 0) p23998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h63 h64 h76 h80 h87 h93 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u95 := (R (R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96) u127 127)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5008 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1015,(R (R Z5739 u114 114) u117 117),Z1015,Z1015⟩,⟨Z2200,(R Z7538 u95 95),Z2200,Z2200⟩,Z3375⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5926,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,(R (R Z2450 u79 79) u127 127),Z3690⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5401,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 Z1518 62),Z6280,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2714 u114 114),Z3878⟩,⟨⟨(R u65 Z847 65),(R Z5557 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z6652,Z1925,Z1925⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4475 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5084 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5775 u114 114) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2248,(R Z7774 u95 95),Z2248,Z2248⟩,Z3443⟩,⟨⟨(R u7 Z344 7),Z5274,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1300 28),Z6012,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u57 Z2521 57),Z3754⟩,⟨⟨Z615,(R (R Z5446 u36 36) u100 100),Z615,Z615⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6368 u95 95),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2825,Z4095⟩,⟨⟨Z901,(R Z5584 u93 93),Z901,Z901⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6823,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,(R u121 Z3046 121),Z4595⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5135 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5805 u114 114),Z1108,Z1108⟩,(R (R Z2316 u46 46) u61 61),Z3533⟩,⟨⟨Z447,(R (R Z5334 u93 93) u114 114),Z447,Z447⟩,⟨(R (R Z1389 u92 92) u95 95),Z6092,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,Z2626,Z3801⟩,⟨⟨(R Z675 u46 46),Z5470,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1717,Z6452,Z1717,Z1717⟩,Z2911,(R (R Z4205 u36 36) u100 100)⟩,⟨⟨Z945,(R (R Z5672 u36 36) u100 100),Z945,Z945⟩,⟨(R u103 Z2064 103),Z6959,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5174 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5848 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2386 126),Z3619⟩,⟨⟨(R u76 Z481 76),Z5364,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1455,Z6208,Z1455,Z1455⟩,Z2666,Z3837⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 Z1803 103),(R Z6576 u95 95),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u121 Z2949 121),(R Z4355 u117 117)⟩,⟨⟨Z982,(R (R Z5690 u36 36) u100 100),Z982,Z982⟩,⟨(R u121 Z2126 121),Z7224,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321,(R (R Z4954 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5032 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1022 u92 92),Z5745,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2210,(R Z7601 u95 95),Z2210,Z2210⟩,Z3386⟩,⟨⟨(R u7 Z308 7),(R Z5233 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z5950,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2475 u46 46) u64 64),Z3710⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z6300 u80 80),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2731,Z3882⟩,⟨⟨Z859,(R Z5563 u93 93),Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),Z6672,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4495 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5103 u36 36) u93 93) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5781,Z1079,Z1079⟩,⟨(R u76 Z2272 76),(R Z7788 u95 95),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3458⟩,⟨⟨(R u1 Z398 1),Z5290,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6032,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R Z2556 u114 114) u117 117),Z3762⟩,⟨⟨Z623,(R (R (R Z5450 u36 36) u100 100) u117 117),Z623,Z623⟩,⟨(R u1 Z1672 1),Z6392,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2832,Z4123⟩,⟨⟨(R Z912 u114 114),(R (R (R Z5657 u36 36) u100 100) u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z6855 u95 95),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,(R u121 Z3059 121),(R Z4627 u114 114)⟩⟩,⟨⟨⟨Z87,Z5150,Z87,Z87⟩,⟨(R Z1123 u94 94),Z5818,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2321 u61 61),Z3566⟩,⟨⟨Z460,(R Z5338 u93 93),Z460,Z460⟩,⟨(R Z1393 u95 95),Z6124,(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2634,Z3808⟩,⟨⟨Z683,(R Z5484 u117 117),Z683,Z683⟩,⟨(R Z1736 u36 36),Z6472,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2928 u128 128),(R Z4231 u114 114)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R (R Z5676 u36 36) u100 100) u117 117),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z4923 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5180 u114 114),Z247,Z247⟩,⟨(R u32 Z1191 32),(R (R Z5857 u114 114) u117 117),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u126 Z2393 126),Z3642⟩,⟨⟨Z485,Z5371,Z485,Z485⟩,⟨Z1464,Z6228,Z1464,Z1464⟩,Z2671,Z3859⟩,⟨⟨Z728,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z728,Z728⟩,⟨Z1871,(R Z6584 u95 95),Z1871,Z1871⟩,(R u121 Z2955 121),(R Z4377 u93 93)⟩,⟨⟨(R u28 Z988 28),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2157 u46 46),Z7338,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3328,(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5047 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,Z5758,Z1038,Z1038⟩,⟨Z2237,(R Z7657 u95 95),Z2237,Z2237⟩,Z3413⟩,⟨⟨(R u7 Z336 7),(R (R Z5251 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R Z5972 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2503 u80 80) u128 128),Z3719⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5423 u93 93),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u63 Z1568 63),(R Z6324 u80 80),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R (R Z2740 u54 54) u61 61),Z3886⟩,⟨⟨Z877,(R (R Z5572 u93 93) u114 114),Z877,Z877⟩,⟨Z1963,Z6692,Z1963,Z1963⟩,(R u57 Z3021 57),Z4523⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5127 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5790 u114 114),Z1088,Z1088⟩,⟨(R u76 Z2281 76),(R Z7792 u95 95),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R Z5301 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1343 28),Z6048,(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2584,Z3778⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5456,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1689 65),(R Z6416 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z4141 u36 36) u100 100)⟩,⟨⟨(R Z916 u114 114),(R (R Z5661 u36 36) u100 100),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u103 Z2024 103),Z6920,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u28 Z3081 28),Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5157,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5828 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2342,Z3586⟩,⟨⟨(R u76 Z469 76),(R (R Z5355 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6152,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2649,Z3826⟩,⟨⟨(R Z703 u94 94),(R Z5499 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6492,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u57 Z2936 57),(R (R Z4265 u36 36) u100 100)⟩,⟨⟨Z971,(R (R (R Z5681 u36 36) u100 100) u114 114),Z971,Z971⟩,⟨(R u57 Z2099 57),Z6981,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 Z3231 63),Z4935⟩⟩,⟨⟨⟨Z270,(R Z5188 u117 117),Z270,Z270⟩,⟨(R u32 Z1197 32),Z5866,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u63 Z2404 63),Z3649⟩,⟨⟨(R Z514 u12 12),Z5377,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1472 u61 61),Z6244,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2679,Z3863⟩,⟨⟨(R u1 Z814 1),(R (R Z5536 u93 93) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1893 u39 39),(R Z6600 u95 95),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u121 Z2959 121),(R Z4391 u93 93)⟩,⟨⟨Z999,(R (R Z5700 u36 36) u100 100),Z999,Z999⟩,⟨Z2164,(R Z7366 u95 95),Z2164,Z2164⟩,Z3341,(R (R Z4993 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5061 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R Z5770 u117 117),Z1049,Z1049⟩,⟨Z2241,(R Z7701 u95 95),Z2241,Z2241⟩,Z3422⟩,⟨⟨(R u7 Z340 7),(R (R Z5255 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z5988,Z1288,Z1288⟩,Z2507,Z3738⟩,⟨⟨Z602,(R Z5429 u93 93),Z602,Z602⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6348 u80 80),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u126 Z2812 126),Z4079⟩,⟨⟨Z885,(R Z5578 u93 93),Z885,Z885⟩,⟨Z1975,Z6712,Z1975,Z1975⟩,(R u63 (R u57 Z3031 57) 63),Z4559⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5131 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1101 u54 54),Z5799,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2295,Z7810,Z2295,Z2295⟩,Z3505⟩,⟨⟨(R u65 Z430 65),(R (R Z5315 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,(R Z6068 u95 95),Z1352,Z1352⟩,Z2616,Z3784⟩,⟨⟨Z653,Z5465,Z653,Z653⟩,⟨(R u65 Z1701 65),Z6436,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2888,Z4183⟩,⟨⟨Z938,(R (R Z5667 u36 36) u100 100),Z938,Z938⟩,⟨(R (R Z2052 u36 36) u39 39),Z6931,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,(R (R Z3120 u92 92) u128 128),Z4667⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5161 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1139 7),(R (R Z5839 u114 114) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2377 126),Z3595⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6180,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2662,Z3830⟩,⟨⟨(R u7 Z713 7),(R Z5504 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6516,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,(R u57 Z2945 57),(R Z4315 u93 93)⟩,⟨⟨Z976,(R (R Z5685 u36 36) u100 100),Z976,Z976⟩,⟨(R u121 Z2119 121),Z7112,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4947⟩⟩,⟨⟨⟨Z293,Z5203,Z293,Z293⟩,⟨Z1221,Z5898,Z1221,Z1221⟩,(R Z2423 u39 39),Z3675⟩,⟨⟨Z519,Z5387,Z519,Z519⟩,⟨(R u62 Z1510 62),Z6264,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2699,Z3874⟩,⟨⟨(R u1 Z830 1),(R Z5548 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1902,Z6632,Z1902,Z1902⟩,(R u121 Z2963 121),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z1006,(R Z5711 u114 114),Z1006,Z1006⟩,⟨Z2187,(R (R Z7453 u80 80) u95 95),Z2187,Z2187⟩,Z3355,(R (R Z4999 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5017 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1017 u92 92),(R Z5740 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2204,Z7564,Z2204,Z2204⟩,Z3382⟩,⟨⟨(R Z298 u69 69),(R Z5227 u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1235,Z5930,Z1235,Z1235⟩,Z2454,Z3691⟩,⟨⟨(R u76 Z574 76),Z5410,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u62 Z1519 62),Z6284,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2715 u100 100) u114 114),Z3879⟩,⟨⟨(R u65 Z849 65),(R Z5559 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z6656,Z1928,Z1928⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4487 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5088 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1076,(R Z5776 u114 114),Z1076,Z1076⟩,⟨Z2254,(R Z7775 u95 95),Z2254,Z2254⟩,Z3451⟩,⟨⟨Z387,Z5275,Z387,Z387⟩,⟨(R u28 Z1302 28),Z6020,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u57 Z2522 57),Z3756⟩,⟨⟨Z618,(R (R Z5447 u36 36) u100 100),Z618,Z618⟩,⟨(R (R u32 Z1630 32) u64 64),Z6376,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2826,(R Z4099 u114 114)⟩,⟨⟨Z902,(R (R Z5653 u36 36) u100 100),Z902,Z902⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6837,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,(R u121 Z3047 121),(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5136 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5809,Z1114,Z1114⟩,(R (R Z2318 u46 46) u61 61),Z3534⟩,⟨⟨Z450,(R Z5335 u93 93),Z450,Z450⟩,⟨(R (R Z1390 u92 92) u95 95),Z6100,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,Z2630,Z3803⟩,⟨⟨(R Z676 u46 46),Z5473,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1729,(R Z6457 u95 95),Z1729,Z1729⟩,Z2923,(R (R Z4207 u36 36) u100 100)⟩,⟨⟨Z952,(R (R Z5673 u36 36) u100 100),Z952,Z952⟩,⟨Z2070,Z6965,Z2070,Z2070⟩,(R u126 Z3197 126),(R Z4907 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5176,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5850,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2388 126),Z3620⟩,⟨⟨(R u76 Z482 76),Z5366,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1458,Z6212,Z1458,Z1458⟩,Z2667,Z3841⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1805,(R Z6577 u95 95),Z1805,Z1805⟩,(R u121 Z2950 121),Z4359⟩,⟨⟨(R u28 Z984 28),(R (R Z5691 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2128 121),(R Z7262 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5040,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5748 u117 117),Z1023,Z1023⟩,⟨Z2212,(R Z7602 u95 95),Z2212,Z2212⟩,Z3388⟩,⟨⟨(R u7 Z309 7),(R (R Z5247 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1253 57),Z5956,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2477 u46 46) u64 64),Z3713⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5420 u93 93),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z6304 u80 80),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2732,Z3883⟩,⟨⟨Z864,(R Z5564 u93 93),Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),Z6680,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3018,(R (R (R Z4499 u36 36) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5107 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,(R Z5783 u117 117),Z1081,Z1081⟩,⟨(R u76 Z2275 76),(R Z7789 u95 95),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3467⟩,⟨⟨(R u1 Z402 1),(R Z5292 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1339 u94 94),Z6036,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2563,Z3763⟩,⟨⟨Z625,(R (R Z5451 u36 36) u100 100),Z625,Z625⟩,⟨(R u1 Z1674 1),Z6400,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u63 Z2836 63),Z4127⟩,⟨⟨(R Z913 u114 114),(R (R Z5658 u36 36) u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z6879,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,(R u121 Z3060 121),(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5151 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5819 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2325,Z3568⟩,⟨⟨(R Z461 u12 12),(R (R Z5352 u36 36) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z6136 u95 95),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2635,Z3809⟩,⟨⟨Z687,(R Z5488 u114 114),Z687,Z687⟩,⟨Z1743,Z6476,Z1743,Z1743⟩,(R Z2929 u128 128),(R Z4239 u117 117)⟩,⟨⟨(R Z967 u67 67),(R (R Z5677 u36 36) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u57 Z2089 57),Z6977,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 Z3228 63),(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5181 u114 114),Z267,Z267⟩,⟨(R u32 Z1193 32),(R (R Z5858 u114 114) u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u126 Z2394 126),Z3644⟩,⟨⟨Z486,Z5373,Z486,Z486⟩,⟨(R Z1469 u61 61),Z6232,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2673,Z3860⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1876,(R Z6588 u95 95),Z1876,Z1876⟩,(R u121 Z2956 121),(R Z4379 u93 93)⟩,⟨⟨Z989,(R (R (R Z5696 u36 36) u100 100) u114 114),Z989,Z989⟩,⟨(R Z2159 u46 46),Z7348,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3331,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5048,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,Z5759,Z1044,Z1044⟩,⟨Z2238,(R Z7659 u95 95),Z2238,Z2238⟩,Z3417⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),Z5976,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2504 u80 80) u128 128),Z3722⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R (R Z5425 u93 93) u114 114),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z6328 u80 80),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R (R Z2741 u54 54) u61 61),Z4063⟩,⟨⟨Z879,(R (R Z5574 u93 93) u114 114),Z879,Z879⟩,⟨Z1969,Z6704,Z1969,Z1969⟩,(R u57 Z3022 57),Z4527⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5128 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1097,Z5791,Z1097,Z1097⟩,⟨(R u76 Z2284 76),(R Z7795 u95 95),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3500⟩,⟨⟨(R u65 Z418 65),Z5305,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1346 28),Z6052,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2585 u54 54),Z3780⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z5458 u114 114),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1692 65),Z6424,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,Z4163⟩,⟨⟨Z917,(R (R Z5663 u36 36) u100 100),Z917,Z917⟩,⟨Z2030,(R Z6923 u95 95),Z2030,Z2030⟩,(R u28 Z3091 28),(R Z4651 u114 114)⟩⟩,⟨⟨⟨Z141,Z5158,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5829,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2344,Z3589⟩,⟨⟨(R u76 Z470 76),(R (R Z5356 u36 36) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1403 28),Z6168,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2658,Z3827⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5500,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6500 u95 95),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u57 Z2939 57),(R (R Z4267 u36 36) u100 100)⟩,⟨⟨(R u28 Z972 28),(R (R Z5682 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2112 121),(R Z7008 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4938 u93 93)⟩⟩,⟨⟨⟨Z290,Z5190,Z290,Z290⟩,⟨(R u32 Z1200 32),(R Z5869 u117 117),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u63 Z2407 63),Z3651⟩,⟨⟨(R Z515 u12 12),Z5379,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6248,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2681,Z3866⟩,⟨⟨(R u1 Z817 1),(R Z5537 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u39 39),Z6604,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u121 Z2960 121),(R Z4393 u93 93)⟩,⟨⟨Z1000,(R (R (R Z5702 u36 36) u100 100) u117 117),Z1000,Z1000⟩,⟨Z2183,(R Z7399 u80 80),Z2183,Z2183⟩,Z3351,(R (R Z4995 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5071,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5771,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2242,Z7728,Z2242,Z2242⟩,Z3425⟩,⟨⟨(R u7 Z341 7),(R (R Z5256 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1290 28),(R Z5996 u95 95),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u57 Z2509 57),Z3739⟩,⟨⟨Z605,(R (R Z5443 u36 36) u100 100),Z605,Z605⟩,⟨(R u32 Z1614 32),Z6352,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u126 Z2813 126),Z4083⟩,⟨⟨Z891,(R Z5579 u93 93),Z891,Z891⟩,⟨Z1976,Z6719,Z1976,Z1976⟩,(R u57 Z3032 57),Z4563⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1102 u54 54),Z5800,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2306,Z7846,Z2306,Z2306⟩,Z3519⟩,⟨⟨(R u65 Z431 65),(R Z5323 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z6076,Z1358,Z1358⟩,Z2619,Z3786⟩,⟨⟨Z654,Z5466,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6440,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2899 u54 54) u64 64),Z4191⟩,⟨⟨Z940,(R (R (R Z5668 u36 36) u100 100) u117 117),Z940,Z940⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z6934 u80 80),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,(R Z3121 u92 92),(R (R Z4679 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5163,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1141 7),(R Z5840 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2380 126),Z3596⟩,⟨⟨(R u76 Z478 76),(R (R Z5360 u36 36) u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6184,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,Z2663,Z3832⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6524,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u57 Z2946 57),Z4327⟩,⟨⟨(R u28 Z978 28),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2121 121),(R Z7141 u95 95),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3317,Z4949⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5206,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5902,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,Z2428,Z3677⟩,⟨⟨(R u76 Z522 76),Z5388,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6268,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,Z2701,Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5549 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1908 103),Z6636,(R u103 Z1908 103),(R u103 Z1908 103)⟩,(R u121 Z2964 121),(R Z4411 u93 93)⟩,⟨⟨Z1008,Z5717,Z1008,Z1008⟩,⟨Z2188,Z7506,Z2188,Z2188⟩,Z3357,(R (R Z5000 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5019,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1018 u92 92),(R Z5741 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2206,Z7566,Z2206,Z2206⟩,Z3384⟩,⟨⟨(R u7 Z302 7),(R Z5228 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),Z5934,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2463,Z3707⟩,⟨⟨(R u76 Z576 76),(R Z5413 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u62 Z1520 62),Z6288,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R (R Z2716 u100 100) u114 114),Z3880⟩,⟨⟨(R u65 Z854 65),(R Z5561 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6664,Z1931,Z1931⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z4489 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨Z35,(R (R Z5090 u36 36) u100 100),Z35,Z35⟩,⟨Z1077,(R Z5777 u114 114),Z1077,Z1077⟩,⟨Z2269,(R Z7779 u95 95),Z2269,Z2269⟩,Z3455⟩,⟨⟨(R u1 Z389 1),Z5283,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1313,Z6024,Z1313,Z1313⟩,(R u121 Z2547 121),Z3759⟩,⟨⟨Z620,(R (R (R Z5448 u36 36) u100 100) u114 114),Z620,Z620⟩,⟨Z1659,Z6380,Z1659,Z1659⟩,(R u63 Z2827 63),(R Z4107 u117 117)⟩,⟨⟨Z904,(R (R Z5654 u36 36) u100 100),Z904,Z904⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z6852 u95 95),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,(R u121 Z3048 121),Z4615⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5144 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R Z5812 u117 117),Z1118,Z1118⟩,(R (R Z2319 u46 46) u61 61),Z3545⟩,⟨⟨Z458,(R (R Z5336 u93 93) u117 117),Z458,Z458⟩,⟨(R Z1391 u92 92),Z6108,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2631,Z3805⟩,⟨⟨(R Z677 u46 46),(R Z5477 u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1734 u36 36),(R Z6460 u95 95),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2925 u128 128),Z4215⟩,⟨⟨Z958,(R (R (R Z5674 u36 36) u100 100) u114 114),Z958,Z958⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z6973 u95 95),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R u126 Z3198 126),(R (R Z4909 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5178 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5854 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2390 126),Z3632⟩,⟨⟨Z483,Z5368,Z483,Z483⟩,⟨Z1459,Z6216,Z1459,Z1459⟩,Z2668,Z3854⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u103 Z1808 103),(R Z6580 u95 95),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u121 Z2953 121),Z4363⟩,⟨⟨Z986,(R (R (R Z5693 u36 36) u100 100) u114 114),Z986,Z986⟩,⟨Z2136,(R Z7264 u95 95),Z2136,Z2136⟩,Z3323,(R (R (R Z4967 u36 36) u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5044 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1025,Z5750,Z1025,Z1025⟩,⟨Z2213,Z7632,Z2213,Z2213⟩,Z3390⟩,⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z5248 u36 36) u100 100),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u57 Z1254 57),Z5964,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2480 u46 46) u64 64),Z3716⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5421 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u63 (R u32 Z1563 32) 63),(R Z6308 u80 80),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2735,Z3884⟩,⟨⟨Z873,(R (R Z5566 u93 93) u114 114),Z873,Z873⟩,⟨Z1954,Z6684,Z1954,Z1954⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4503 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5111 u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R Z5784 u117 117),Z1082,Z1082⟩,⟨(R u76 Z2278 76),(R Z7790 u95 95),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3472⟩,⟨⟨(R u1 Z404 1),Z5296,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6040,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2581 u54 54),Z3775⟩,⟨⟨Z632,(R (R Z5452 u36 36) u100 100),Z632,Z632⟩,⟨(R u1 Z1677 1),Z6404,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R Z2848 u39 39),Z4131⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5659 u36 36) u100 100) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6883,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3071,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5153 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u94 94),Z5821,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2334,Z3570⟩,⟨⟨(R Z464 u12 12),(R (R Z5353 u36 36) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1398 28),Z6144,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2637,Z3820⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5495 u114 114) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1756,Z6484,Z1756,Z1756⟩,(R Z2930 u128 128),Z4243⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5678 u36 36) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u57 Z2095 57),Z6979,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 Z3229 63),(R Z4931 u114 114)⟩⟩,⟨⟨⟨Z268,(R Z5183 u117 117),Z268,Z268⟩,⟨Z1195,(R Z5860 u114 114),Z1195,Z1195⟩,Z2401,Z3645⟩,⟨⟨Z491,Z5375,Z491,Z491⟩,⟨(R Z1470 u61 61),(R Z6236 u80 80),(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2675,Z3861⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1879,(R Z6592 u95 95),Z1879,Z1879⟩,(R u121 Z2957 121),(R Z4387 u93 93)⟩,⟨⟨(R u28 Z990 28),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2161 u46 46),(R Z7362 u95 95),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3335,(R (R Z4991 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5049,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z5766,Z1046,Z1046⟩,⟨Z2239,Z7675,Z2239,Z2239⟩,Z3418⟩,⟨⟨(R u7 Z338 7),(R (R Z5253 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z5980,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2505 u80 80) u128 128),Z3733⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5426 u93 93),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u32 Z1608 32),(R Z6332 u80 80),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R (R Z2743 u54 54) u61 61),(R Z4067 u93 93)⟩,⟨⟨Z882,(R (R Z5575 u93 93) u114 114),Z882,Z882⟩,⟨Z1971,Z6708,Z1971,Z1971⟩,(R u63 (R u57 Z3029 57) 63),(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5129 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1098 u54 54),Z5794,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u76 Z2287 76),(R Z7796 u95 95),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3501⟩,⟨⟨(R u65 Z422 65),(R Z5307 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1347 28),Z6056,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2586 u54 54),Z3782⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5459,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1698 65),Z6428,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2884,(R Z4167 u114 114)⟩,⟨⟨Z926,(R (R Z5665 u36 36) u100 100),Z926,Z926⟩,⟨Z2044,Z6926,Z2044,Z2044⟩,(R Z3092 u64 64),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5159 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5832 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2345,Z3591⟩,⟨⟨Z472,(R (R (R Z5357 u36 36) u100 100) u114 114),Z472,Z472⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6172,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2660,Z3828⟩,⟨⟨(R u7 Z707 7),Z5501,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6508,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 Z2940 57),Z4303⟩,⟨⟨Z973,(R (R (R Z5683 u36 36) u100 100) u117 117),Z973,Z973⟩,⟨(R u121 Z2115 121),Z7016,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨Z291,(R (R Z5196 u36 36) u100 100),Z291,Z291⟩,⟨(R u32 Z1202 32),Z5878,(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R u63 Z2413 63),Z3663⟩,⟨⟨(R Z517 u12 12),Z5383,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1507 62),Z6252,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2684,Z3868⟩,⟨⟨(R u1 Z823 1),(R (R Z5538 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u39 39),Z6620,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u121 Z2961 121),(R (R Z4399 u93 93) u114 114)⟩,⟨⟨Z1002,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1002,Z1002⟩,⟨Z2185,(R (R Z7425 u80 80) u95 95),Z2185,Z2185⟩,Z3352,(R (R (R Z4996 u36 36) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5076 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5772,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2243,Z7732,Z2243,Z2243⟩,Z3427⟩,⟨⟨(R u7 Z342 7),(R Z5262 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1291 28),Z6004,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u57 Z2512 57),Z3741⟩,⟨⟨Z606,(R (R Z5444 u36 36) u100 100),Z606,Z606⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6356,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,(R u126 Z2818 126),Z4087⟩,⟨⟨Z892,(R (R Z5581 u93 93) u117 117),Z892,Z892⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6807,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,(R u57 Z3033 57),(R Z4567 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5133 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,(R Z5802 u114 114),Z1103,Z1103⟩,⟨Z2310,Z7848,Z2310,Z2310⟩,Z3527⟩,⟨⟨Z436,(R (R (R Z5328 u36 36) u93 93) u100 100),Z436,Z436⟩,⟨Z1367,Z6080,Z1367,Z1367⟩,Z2620,Z3787⟩,⟨⟨Z657,(R Z5467 u114 114),Z657,Z657⟩,⟨Z1706,Z6444,Z1706,Z1706⟩,(R (R Z2900 u54 54) u64 64),Z4195⟩,⟨⟨Z942,(R (R Z5669 u36 36) u100 100),Z942,Z942⟩,⟨(R Z2054 u39 39),Z6947,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R (R Z3123 u92 92) u128 128),(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5168 u117 117),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1143 7),(R Z5841 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2382 126),Z3613⟩,⟨⟨(R u76 Z479 76),(R (R Z5361 u36 36) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1449,Z6188,Z1449,Z1449⟩,Z2664,Z3833⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1790 u36 36) u39 39),Z6532,(R (R Z1790 u36 36) u39 39),(R (R Z1790 u36 36) u39 39)⟩,(R u57 Z2947 57),Z4343⟩,⟨⟨(R u28 Z979 28),(R (R Z5688 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2123 121),Z7170,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318,Z4950⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5210 u36 36) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5906,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u103 Z2432 103),Z3679⟩,⟨⟨(R u76 Z529 76),Z5398,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6272,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2710,Z3876⟩,⟨⟨(R u65 Z843 65),(R Z5551 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6644,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4471 u36 36) u100 100)⟩,⟨⟨Z1009,Z5725,Z1009,Z1009⟩,⟨Z2189,Z7507,Z2189,Z2189⟩,Z3372,Z5005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5027,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1020 u92 92),Z5744,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2207,Z7586,Z2207,Z2207⟩,Z3385⟩,⟨⟨(R u7 Z307 7),(R (R Z5229 u93 93) u114 114),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u57 Z1242 57),Z5942,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2472,Z3708⟩,⟨⟨(R u76 Z581 76),Z5415,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u32 Z1554 32),Z6292,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2718 u100 100) u114 114),Z3881⟩,⟨⟨(R u65 Z856 65),(R (R Z5562 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6668,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4491 u36 36) u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5098 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1078,(R Z5779 u117 117),Z1078,Z1078⟩,⟨Z2271,(R Z7781 u95 95),Z2271,Z2271⟩,Z3456⟩,⟨⟨(R u1 Z392 1),Z5287,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6028,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u121 Z2548 121),Z3760⟩,⟨⟨Z621,(R (R Z5449 u36 36) u100 100),Z621,Z621⟩,⟨(R u1 Z1663 1),Z6384,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u63 Z2830 63),Z4111⟩,⟨⟨Z907,(R (R Z5656 u36 36) u100 100),Z907,Z907⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z6853 u95 95),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,(R u121 Z3058 121),Z4623⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5148,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,Z5814,Z1121,Z1121⟩,(R (R Z2320 u46 46) u61 61),Z3563⟩,⟨⟨Z459,(R Z5337 u93 93),Z459,Z459⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z6112 u80 80),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,Z2632,Z3806⟩,⟨⟨(R Z678 u46 46),Z5483,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1735 u36 36),Z6468,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2926 u128 128),Z4227⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z5675 u36 36) u100 100),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,(R u126 Z3207 126),Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5179 u114 114) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5855 u114 114),Z1182,Z1182⟩,(R u126 Z2391 126),Z3641⟩,⟨⟨Z484,Z5370,Z484,Z484⟩,⟨Z1461,Z6224,Z1461,Z1461⟩,Z2670,Z3858⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6581 u95 95),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u121 Z2954 121),(R (R (R Z4375 u36 36) u93 93) u100 100)⟩,⟨⟨(R u28 Z987 28),(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2145,Z7337,Z2145,Z2145⟩,Z3326,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5045 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5757 u117 117),Z1032,Z1032⟩,⟨Z2236,(R Z7655 u95 95),Z2236,Z2236⟩,Z3412⟩,⟨⟨(R u7 Z335 7),(R (R Z5249 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),Z5968,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2501 u128 128),Z3718⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5422 u93 93),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u63 Z1566 63),(R (R Z6316 u80 80) u95 95),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2738,Z3885⟩,⟨⟨Z875,(R Z5570 u93 93),Z875,Z875⟩,⟨Z1957,Z6688,Z1957,Z1957⟩,(R u57 Z3020 57),(R (R Z4507 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5113 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1087,Z5786,Z1087,Z1087⟩,⟨Z2280,(R Z7791 u95 95),Z2280,Z2280⟩,Z3488⟩,⟨⟨(R u1 Z405 1),(R Z5300 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1341,(R Z6044 u80 80),Z1341,Z1341⟩,(R Z2582 u54 54),Z3776⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5455,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u1 Z1678 1),Z6408,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u103 Z2857 103),(R Z4135 u93 93)⟩,⟨⟨(R Z915 u114 114),(R (R Z5660 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6905,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,(R u28 Z3080 28),Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5155,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5826 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2339,Z3574⟩,⟨⟨(R Z466 u12 12),(R (R Z5354 u36 36) u100 100),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6148,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2646,Z3823⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5496 u114 114),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6489,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u57 Z2935 57),Z4255⟩,⟨⟨Z970,(R (R Z5680 u36 36) u100 100),Z970,Z970⟩,⟨(R u57 Z2097 57),Z6980,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u63 Z3230 63),(R Z4933 u117 117)⟩⟩,⟨⟨⟨Z269,Z5184,Z269,Z269⟩,⟨(R u32 Z1196 32),(R Z5864 u117 117),(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2402,Z3647⟩,⟨⟨Z493,(R Z5376 u114 114),Z493,Z493⟩,⟨(R Z1471 u61 61),Z6240,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2677,Z3862⟩,⟨⟨Z811,(R Z5534 u93 93),Z811,Z811⟩,⟨Z1888,(R Z6596 u95 95),Z1888,Z1888⟩,(R u121 Z2958 121),(R Z4389 u93 93)⟩,⟨⟨Z997,(R (R Z5699 u36 36) u100 100),Z997,Z997⟩,⟨(R Z2162 u46 46),(R Z7365 u95 95),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3337,(R (R Z4992 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5054,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,(R Z5768 u114 114),Z1047,Z1047⟩,⟨Z2240,Z7687,Z2240,Z2240⟩,Z3420⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5984,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2506 u80 80) u128 128),Z3735⟩,⟨⟨Z599,(R (R Z5427 u93 93) u117 117),Z599,Z599⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6340 u80 80),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4075 u36 36) u100 100)⟩,⟨⟨Z883,(R (R Z5577 u93 93) u117 117),Z883,Z883⟩,⟨Z1974,Z6709,Z1974,Z1974⟩,(R u63 (R u57 Z3030 57) 63),(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5130 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1100 u54 54),Z5797,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R Z2289 u100 100),Z7808,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3503⟩,⟨⟨(R u65 Z424 65),Z5310,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1349 28),Z6060,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2613,Z3783⟩,⟨⟨Z652,(R Z5460 u117 117),Z652,Z652⟩,⟨(R u65 Z1700 65),Z6432,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2885,(R Z4175 u117 117)⟩,⟨⟨Z935,(R (R (R Z5666 u36 36) u100 100) u114 114),Z935,Z935⟩,⟨Z2045,Z6929,Z2045,Z2045⟩,(R (R Z3119 u92 92) u128 128),Z4663⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5160,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1137 7),(R Z5838 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2346,Z3594⟩,⟨⟨Z476,(R (R Z5358 u36 36) u100 100),Z476,Z476⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z6176 u80 80),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2661,Z3829⟩,⟨⟨(R u7 Z710 7),(R Z5503 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,(R u57 Z2941 57),Z4307⟩,⟨⟨(R u28 Z975 28),(R (R Z5684 u36 36) u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2117 121),Z7026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4942⟩⟩,⟨⟨⟨Z292,(R Z5202 u114 114),Z292,Z292⟩,⟨Z1205,Z5890,Z1205,Z1205⟩,(R u63 Z2420 63),Z3671⟩,⟨⟨(R Z518 u12 12),Z5385,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1509 62),(R Z6260 u95 95),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2697,Z3873⟩,⟨⟨(R u1 Z828 1),(R (R Z5545 u93 93) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u103 Z1898 103),Z6628,(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R u121 Z2962 121),(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z1003,(R (R Z5705 u36 36) u100 100),Z1003,Z1003⟩,⟨Z2186,(R Z7428 u80 80),Z2186,Z2186⟩,Z3353,(R (R Z4997 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5078,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5774 u114 114),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2245,(R Z7772 u95 95),Z2245,Z2245⟩,Z3428⟩,⟨⟨(R u7 Z343 7),(R Z5271 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1299 28),Z6008,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u57 Z2518 57),Z3753⟩,⟨⟨Z609,(R (R Z5445 u36 36) u100 100),Z609,Z609⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6360,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R (R Z2821 u114 114) u117 117),Z4091⟩,⟨⟨Z895,(R (R Z5582 u93 93) u117 117),Z895,Z895⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6816,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,(R u57 Z3034 57),(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5134 u36 36) u100 100) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R Z5804 u114 114),Z1105,Z1105⟩,⟨Z2313,Z7852,Z2313,Z2313⟩,Z3531⟩,⟨⟨Z440,(R Z5330 u93 93),Z440,Z440⟩,⟨(R (R Z1388 u92 92) u95 95),Z6084,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,Z2623,Z3789⟩,⟨⟨Z663,(R Z5469 u117 117),Z663,Z663⟩,⟨Z1712,Z6448,Z1712,Z1712⟩,(R (R Z2904 u54 54) u64 64),(R Z4199 u93 93)⟩,⟨⟨Z943,(R (R Z5670 u36 36) u100 100),Z943,Z943⟩,⟨(R (R Z2055 u36 36) u39 39),Z6953,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5172 u114 114),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u7 Z1145 7),Z5845,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2384 126),Z3615⟩,⟨⟨(R u76 Z480 76),Z5363,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1450,(R Z6200 u95 95),Z1450,Z1450⟩,Z2665,Z3835⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u39 39),(R Z6572 u95 95),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R u57 Z2948 57) u61 61),(R Z4347 u114 114)⟩,⟨⟨(R u28 Z981 28),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2125 121),Z7172,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5218 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5918 u95 95),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R u103 Z2438 103),Z3689⟩,⟨⟨Z535,Z5400,Z535,Z535⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6276,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2713 u100 100) u114 114),Z3877⟩,⟨⟨(R u65 Z845 65),(R Z5552 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6648,Z1924,Z1924⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4473 u36 36) u100 100)⟩,⟨⟨Z1012,(R Z5738 u114 114),Z1012,Z1012⟩,⟨Z2194,Z7509,Z2194,Z2194⟩,Z3373,Z5007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23998 ok23998)
