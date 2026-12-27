import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31938 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963875879145439243) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 123153758814248) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 1130500272888872972) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 8560036924712169029644) (lf 8523800663) (lf 8523800663))) (node (node (lf 221195) (lf 1035947770123173978) (lf 221195) (lf 221195)) (node (lf 102266058326154) (lf 963869283015376948) (lf 102266058326154) (lf 102266058326154)) (node (lf 1761367) (lf 1130534359360454692) (lf 1761367) (lf 1761367)) (node (lf 3391773) (lf 8191210135125922136086) (lf 3391773) (lf 3391773))) (node (node (lf 12013756563) (lf 864774698050256920) (lf 12013756563) (lf 12013756563)) (node (lf 974887) (lf 981890277923422272) (lf 974887) (lf 974887)) (node (lf 1826911) (lf 8191020976244990836744) (lf 1826911) (lf 1826911)) (node (lf 3391835) (lf 7231871364596804927524) (lf 3391835) (lf 3391835))) (node (node (lf 50029725442067) (lf 918820093004709916) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 8486457149184428113996) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960491) (lf 7969849198544423469064) (lf 7449960491) (lf 7449960491)) (node (lf 963856087935844363) (lf 7674755358550294872112) (lf 963856087935844363) (lf 963856087935844363)))) (node (node (node (lf 1138823) (lf 119852807815179) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 837764095804915756) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535523156041) (lf 1130511268542185492) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438225983) (lf 675621310113693716) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112711552966797) (lf 126452897726564) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 98963160858676) (lf 96768634470540) (lf 96768634470540)) (node (lf 1777753) (lf 1130522265135022122) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 909811792090497050) (lf 3309863) (lf 3309863))) (node (node (lf 99516339626117) (lf 8265096191712208519192) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 8486466149786613104704) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926708973726) (lf 693629111553441800) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244399) (lf 6494019617145101828134) (lf 3244399) (lf 3244399))) (node (node (lf 18143888236557) (lf 98960878764072) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468229558850879554) (lf 1008923972731666518) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 62129856929895) (lf 8560226073697495678984) (lf 62129856929895) (lf 62129856929895)) (node (lf 117657073008680) (lf 8781650082664010203198) (lf 117657073008680) (lf 117657073008680)))) (node (node (node (lf 2483134469) (lf 112159246549068) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 94565114347564) (lf 22542605918217) (lf 22542605918217)) (node (lf 123159329734800) (lf 1130531059885998102) (lf 123159329734800) (lf 123159329734800)) (node (lf 3178761) (lf 8560036929110215540756) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 131950724382826) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 8855301948771138011194) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272277) (lf 1130525565012131902) (lf 15101272277) (lf 15101272277)) (node (lf 3359035) (lf 7969849208440028119066) (lf 3359035) (lf 3359035))) (node (node (lf 963853893275631750) (lf 837755296490520604) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 105560230625344) (lf 8523341883) (lf 8523341883)) (node (lf 123709958095056) (lf 6493992579054663139336) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473791) (lf 7674728331454972461094) (lf 3473791) (lf 3473791))) (node (node (lf 4228128799) (lf 1008911876090232872) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874249) (lf 1035951068054077536) (lf 57729796874249) (lf 57729796874249)) (node (lf 16108085478) (lf 7674512144379207122956) (lf 16108085478) (lf 16108085478)) (lf 98965106786356))) (node (node (node (lf 1122313) (lf 116557293273172) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 963869282075738164) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698569923) (lf 138000118136864) (lf 14698569923) (lf 14698569923)) (node (lf 3326223) (lf 7010501420816051503126) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 83569997578264) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 963872583295090746) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 1130531064717836382) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 972874282441244704) (lf 3342663) (lf 3342663))) (node (node (lf 2214797321) (lf 7822230220953321111580) (lf 2214797321) (lf 2214797321)) (node (lf 1581246) (lf 1008923970718318664) (lf 1581246) (lf 1581246)) (node (lf 135805726957799) (lf 6494019600652427411464) (lf 135805726957799) (lf 135805726957799)) (node (lf 963853892201398296) (lf 7453340383171314171946) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 53328528777241) (lf 112156897542184) (lf 53328528777241) (lf 53328528777241)) (node (lf 119860459298954) (lf 1130500272620437512) (lf 119860459298954) (lf 119860459298954)) (node (lf 132506722107568) (lf 7453178237092054122508) (lf 132506722107568) (lf 132506722107568)) (lf 954865381221548043)))) (node (node (node (node (lf 155659) (lf 105562176782400) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 126450951569448) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989720716) (lf 1130517865075179532) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023655) (lf 8191120057635816423436) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 1080983766665396314) (lf 1269899) (lf 1269899)) (node (lf 3288703019) (lf 963869284760207412) (lf 3288703019) (lf 3288703019)) (node (lf 5973401623) (lf 1130511269750145062) (lf 5973401623) (lf 5973401623)) (node (lf 3178785) (lf 8191237156723686408214) (lf 3178785) (lf 3178785))) (node (node (lf 46731190542357) (lf 918817891968155672) (lf 46731190542357) (lf 46731190542357)) (node (lf 532533) (lf 105560230395968) (lf 532533) (lf 532533)) (node (lf 69825498701911) (lf 6051207670890045292552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277151) (lf 8191102056431446442020) (lf 3277151) (lf 3277151))) (node (node (lf 85231410240267290920763402) (lf 8486484144393913319452) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 1080976068271964236) (lf 117111747289221) (lf 117111747289221)) (node (lf 13355938164155175485482) (lf 7453367386077380771848) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1035913685262712860) (lf 7674728344649111994430) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1204363) (lf 126452897726536) (lf 1204363) (lf 1204363)) (node (lf 98967120789636) (lf 918828887084433452) (lf 98967120789636) (lf 98967120789636)) (node (lf 53331750395977) (lf 1130534358286712852) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884026638398) (lf 6125012668180596998164) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7527046286980775231620) (lf 131950455947364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 8855473082258443518004) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348809) (lf 1130507971886301232) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260715) (lf 7231871359099246788634) (lf 3260715) (lf 3260715))) (node (node (lf 7822122132367603810436) (lf 8265105198911463276568) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911276699) (lf 8265123235300205346880) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 8191047997842755108872) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 7231916401692590342182) (lf 3482023) (lf 3482023))) (node (node (lf 1279038238836817932) (lf 98962757812264) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5436416069) (lf 8486511200076538052698) (lf 5436416069) (lf 5436416069)) (node (lf 69826572574823) (lf 8781650052977196253192) (lf 69826572574823) (lf 69826572574823)) (node (lf 126452897726504) (lf 8560262135479863541828) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 10000343173) (lf 1080976068271767563) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 94566456573996) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 1130494776270176282) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 8560081965106489327636) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 702645107438092312) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 1008908577555415098) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008925627905638552) (lf 1130522266879852612) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522875) (lf 909817289648668704) (lf 3522875) (lf 3522875))) (node (node (lf 18143619768341) (lf 954848888546983964) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935583390) (lf 8855473088855513284672) (lf 105565935583390) (lf 105565935583390)) (node (lf 7181492323) (lf 8560027915313891016712) (lf 7181492323) (lf 7181492323)) (node (lf 702645106632753163) (lf 7969903258232626429990) (lf 702645106632753163) (lf 702645106632753163))) (node (node (lf 6375596059) (lf 1080969471201902632) (lf 6375596059) (lf 6375596059)) (node (lf 58829040083011) (lf 131948912394340) (lf 58829040083011) (lf 58829040083011)) (node (lf 1974385) (lf 8781316788803793485836) (lf 1974385) (lf 1974385)) (lf 963869285364187188))) (node (node (node (lf 9740205143287027277828) (lf 1008923973335646294) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 58827026571307) (lf 1035926877187407924) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522516036) (lf 138002265882656) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293461) (lf 7231871356900223533078) (lf 3293461) (lf 3293461))) (node (node (lf 936845489248239752) (lf 7084360455804573614104) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557072917) (lf 8855419042361449857082) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956382669815962) (lf 5534653800828964536328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211601) (lf 909831583300042784) (lf 3211601) (lf 3211601))) (node (node (lf 84122774184073) (lf 7527109337371195686940) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 119853881704520) (lf 565315) (lf 565315)) (node (lf 1108016365787996386) (lf 7674611221371986198536) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 83571944226840) (lf 7453367404769078444074) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 87046200935750735069642768) (lf 1008922871206674472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 855760899175350284) (lf 2023651) (lf 2023651)) (lf 981886982677020730)))) (node (node (node (node (lf 548883) (lf 105562445267008) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 8456585256) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 1130485979774369812) (lf 7449747535) (lf 7449747535)) (node (lf 2015464) (lf 7969849200743446724620) (lf 2015464) (lf 2015464))) (node (node (lf 42334217805837) (lf 123154362826848) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 981883681927544884) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 1130525563401519142) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293473) (lf 8191291199919214952470) (lf 3293473) (lf 3293473))) (node (node (lf 83418980840614172431630340) (lf 83569595187224) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532505) (lf 7896161332227578953792) (lf 532505) (lf 532505)) (node (lf 69825364451415) (lf 7010438362724686807048) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408225) (lf 7453277329477995986980) (lf 3408225) (lf 3408225))) (node (node (lf 102815008792731) (lf 1035913684658733084) (lf 102815008792731) (lf 102815008792731)) (node (lf 116561454579844) (lf 112158642618444) (lf 116561454579844) (lf 116561454579844)) (node (lf 876589) (lf 8560172030501967134728) (lf 876589) (lf 876589)) (node (lf 102258474024971) (lf 7969903271426765963326) (lf 102258474024971) (lf 102258474024971)))) (node (node (node (lf 1597603) (lf 8456306699) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 954857685714108460) (lf 6912548903) (lf 6912548903)) (node (lf 101553901283135817486237712) (lf 1130494776001740822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3219847) (lf 7969687075554907602964) (lf 3219847) (lf 3219847))) (node (node (lf 385035) (lf 8456536075) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 1080962875072053300) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332377) (lf 1130522265537675312) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244337) (lf 7010528444612839030810) (lf 3244337) (lf 3244337))) (node (node (lf 7822230220957885309060) (lf 981868290106933272) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004372998013082) (lf 8855419045659984740416) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287299617) (lf 882780298318970888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3449251) (lf 8560081975002093977638) (lf 3449251) (lf 3449251))) (node (node (lf 86321998758028) (lf 102259413696552) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973352521) (lf 119853881786458) (lf 5973352521) (lf 5973352521)) (node (lf 69826438324303) (lf 666609712812425228) (lf 69826438324303) (lf 69826438324303)) (node (lf 131948911853579) (lf 8560262142076933308496) (lf 131948911853579) (lf 131948911853579)))) (node (node (node (lf 11074117765) (lf 963886874261880843) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 7822284277342989189172) (lf 3288670245) (lf 3288670245)) (node (lf 6107586627) (lf 1130511268944838682) (lf 6107586627) (lf 6107586627)) (node (lf 3244301) (lf 855766396733489174) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 702645111867277336) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 1080966172667084858) (lf 105564995944592) (lf 105564995944592)) (node (lf 1558297154224275482) (lf 1130522267282505802) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 909818389160312864) (lf 3350935) (lf 3350935))) (node (node (lf 2214797335) (lf 85768618180636) (lf 2214797335) (lf 2214797335)) (node (lf 12819316894) (lf 1080969472141819968) (lf 12819316894) (lf 12819316894)) (node (lf 57731139018789) (lf 7010510420318724866056) (lf 57731139018789) (lf 57731139018789)) (node (lf 837753097467133963) (lf 8191291208715307974694) (lf 837753097467133963) (lf 837753097467133963))) (node (node (lf 12819095707) (lf 117653516124200) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 1130480481410842632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 7231799293808627335180) (lf 62129454063665) (lf 62129454063665)) (lf 1035926879402246196))) (node (node (node (lf 84122371432581) (lf 1035945568885194763) (lf 84122371432581) (lf 84122371432581)) (node (lf 90067113590792198824411146) (lf 8855355988668131672116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237829) (lf 138004682096672) (lf 121510599237829) (lf 121510599237829)) (node (lf 3277079) (lf 8560036930209727168534) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 810731502924365848) (lf 1812127763) (lf 1812127763)) (node (lf 12148162708) (lf 8855473085556978401338) (lf 12148162708) (lf 12148162708)) (node (lf 14832853149) (lf 7453115184498247565320) (lf 14832853149) (lf 14832853149)) (node (lf 3391829) (lf 1044942872669356064) (lf 3391829) (lf 3391829))) (node (node (lf 84122707067016) (lf 837755301054070812) (lf 84122707067016) (lf 84122707067016)) (node (lf 14161584323) (lf 7114358856) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 7453277314084833198088) (lf 57731273498697) (lf 57731273498697)) (node (lf 83571339624459) (lf 8191264189316566958122) (lf 83571339624459) (lf 83571339624459))) (node (node (lf 1335331) (lf 117654858416168) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 1130534357481406472) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 972854491231813644) (lf 2056403) (lf 2056403)) (lf 102263910383674)))) (node (node (node (node (lf 1138821) (lf 112159246352456) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 8486313016404165951532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 778319) (lf 1130494775867523092) (lf 778319) (lf 778319)) (node (lf 2056411) (lf 7674755338759085572108) (lf 2056411) (lf 2056411))) (node (node (lf 95118293082253) (lf 1080987064931844192) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 8486511179185817124916) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571222) (lf 1130507971483648042) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260709) (lf 747682203089240090) (lf 3260709) (lf 3260709))) (node (node (lf 86321931657349) (lf 8486421091800106762264) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405158271601672216) (lf 954868682575216704) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 105785658223678075989245982) (lf 7969669054559328321544) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457383) (lf 7674755351953225105444) (lf 3457383) (lf 3457383))) (node (node (lf 8043618171440365453450) (lf 963864884028997672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 6912860233) (lf 1035944469642133588) (lf 6912860233) (lf 6912860233)) (node (lf 827469) (lf 8560199052099731406856) (lf 827469) (lf 827469)) (node (lf 105562444922920) (lf 7969930293024530235454) (lf 105562444922920) (lf 105562444922920)))) (node (node (node (lf 1409359877) (lf 963882476215304203) (lf 1409359877) (lf 1409359877)) (node (lf 15436406918) (lf 8265123224305089069100) (lf 15436406918) (lf 15436406918)) (node (lf 123709085556881) (lf 1130511268676403222) (lf 123709085556881) (lf 123709085556881)) (node (lf 3318163) (lf 909808493555613716) (lf 3318163) (lf 3318163))) (node (node (lf 9961593105864873607178) (lf 126452897923174) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7449600047) (lf 8043645209526441345082) (lf 7449600047) (lf 7449600047)) (node (lf 14564384981) (lf 1130511271360757822) (lf 14564384981) (lf 14564384981)) (node (lf 3424567) (lf 8781415875692177211418) (lf 3424567) (lf 3424567))) (node (node (lf 10256777031044749778962) (lf 1080947480969642008) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 4362592315) (lf 1008911876761583680) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212121) (lf 999873890375434248) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359103) (lf 7969849215037097885734) (lf 3359103) (lf 3359103))) (node (node (lf 120956816359564) (lf 102263037575208) (lf 120956816359564) (lf 120956816359564)) (node (lf 5973286921) (lf 1080983764853407834) (lf 5973286921) (lf 5973286921)) (node (lf 110621361578709332299202606) (lf 6493920523659648335884) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 963864887317676076))) (node (node (node (lf 13221798021) (lf 116554944118795) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 8855301945472603127860) (lf 7046766629) (lf 7046766629)) (node (lf 14295916691) (lf 1130531060154433562) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 972859988789952534) (lf 3211535) (lf 3211535))) (node (node (lf 5436088337) (lf 954846689523728408) (lf 5436088337) (lf 5436088337)) (node (lf 434227) (lf 918836585679126586) (lf 434227) (lf 434227)) (node (lf 122610379350219) (lf 1130525566220091472) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211591) (lf 1071947978161569824) (lf 3211591) (lf 3211591))) (node (node (lf 18143619751945) (lf 7895981168451274506268) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 963886874261880904) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274535) (lf 7969741112153366380552) (lf 7047274535) (lf 7047274535)) (node (lf 83572212432920) (lf 8560289140584953397286) (lf 83572212432920) (lf 83572212432920))) (node (node (lf 14966841503) (lf 126450682888232) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 137997836353544) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789224625) (lf 6125012663782550487052) (lf 132506789224625) (lf 132506789224625)) (lf 98964502642699))) (node (node (node (lf 83572078723204) (lf 117656200593419) (lf 83572078723204) (lf 83572078723204)) (node (lf 90068884532267569981440010) (lf 8486457135990288580660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990910679573217428) (lf 1130507971080994852) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3244315) (lf 8560081966206000955414) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 837753102030815256) (lf 14161191059) (lf 14161191059)) (node (lf 417815) (lf 1080966173606936634) (lf 417815) (lf 417815)) (node (lf 14832804045) (lf 666607513789169672) (lf 14832804045) (lf 14832804045)) (node (lf 3359063) (lf 1044949469739221024) (lf 3359063) (lf 3359063))) (node (node (lf 118757524668552) (lf 864776898818342940) (lf 118757524668552) (lf 118757524668552)) (node (lf 1017928978064244931) (lf 126452293746760) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108807456308923179341512744) (lf 8781442887394336833544) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 85770967253020) (lf 7969849220534656024624) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 3422904355) (lf 119853881704488) (lf 3422904355) (lf 3422904355)) (node (lf 112713566560397) (lf 137998104789004) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 7231871351402665394188) (lf 1728691) (lf 1728691)) (lf 105562176553024))))) (node (node (node (node (node (lf 155653) (lf 981890277923356683) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 126450683117608) (lf 15235063971) (lf 15235063971)) (node (lf 936861435992506508) (lf 1130507969470382092) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1040503) (lf 7010528436916257636364) (lf 1040503) (lf 1040503))) (node (node (lf 352267) (lf 1035947770391609434) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 8486466143189543338036) (lf 1417261) (lf 1417261)) (node (lf 48934106587159) (lf 1130496976098770982) (lf 48934106587159) (lf 48934106587159)) (node (lf 3440925) (lf 8560145016600784257046) (lf 3440925) (lf 3440925))) (node (node (lf 14161240211) (lf 864774698452910104) (lf 14161240211) (lf 14161240211)) (node (lf 974871) (lf 1008911876090298432) (lf 974871) (lf 974871)) (node (lf 53332690034775) (lf 8559955857719852957704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440987) (lf 7453232293481722200100) (lf 3440987) (lf 3440987))) (node (node (lf 50031738724379) (lf 918820094346887196) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 8043744298613848326220) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181262891) (lf 8191210127429340741640) (lf 7181262891) (lf 7181262891)) (node (lf 981870486713761803) (lf 7969903263730184568880) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1204359) (lf 123154362794056) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 837764097147093036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 53331750412365) (lf 1130514567077117972) (lf 53331750412365) (lf 53331750412365)) (node (lf 1720444884563640414) (lf 7010438369321756573716) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6346382602072256233604) (lf 126450683117579) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 1080962874132430900) (lf 95119165653132) (lf 95119165653132)) (node (lf 53332287348821) (lf 1130525563669954602) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162411) (lf 972862187813208090) (lf 3162411) (lf 3162411))) (node (node (lf 117110136348821) (lf 8486457120597125791768) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814563866) (lf 963875880487796800) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269373598) (lf 6125012661583527231496) (lf 123160269373598) (lf 123160269373598)) (node (lf 3285391) (lf 7453250308979743342630) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 918833285130780712) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229559387750466) (lf 117654858530902) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 69826572574827) (lf 8781587002582412951560) (lf 69826572574827) (lf 69826572574827)) (node (lf 119856096297000) (lf 8560199085085080240196) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 4630618117) (lf 112156897542155) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1080958476085919788) (lf 57727112241189) (lf 57727112241189)) (node (lf 131955422757008) (lf 1130534358420930582) (lf 131955422757008) (lf 131955422757008)) (node (lf 3211529) (lf 7010528441314304147476) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 8456585227) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 864793391492759610) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622493337) (lf 1130531062570352702) (lf 123709622493337) (lf 123709622493337)) (node (lf 3391803) (lf 7674755346455666966554) (lf 3391803) (lf 3391803))) (node (node (lf 963857191877664902) (lf 864776894657396764) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823216705583) (lf 1080969471202197568) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062288) (lf 7231862342004387381256) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506559) (lf 7969876236634862157862) (lf 3506559) (lf 3506559))) (node (node (lf 6375612447) (lf 105559827677224) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 1080987063388291168) (lf 1663051) (lf 1663051)) (node (lf 1966319) (lf 7969660049559096819724) (lf 1966319) (lf 1966319)) (lf 98960878764043))) (node (node (node (lf 40134925950981) (lf 116556688949259) (lf 40134925950981) (lf 40134925950981)) (node (lf 7046766601) (lf 981883680853655604) (lf 7046766601) (lf 7046766601)) (node (lf 8043744303020015894674) (lf 138000520839200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178773) (lf 7453223278585886048278) (lf 3178773) (lf 3178773))) (node (node (lf 11879456905) (lf 83571339755544) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 8265123232001670463546) (lf 12148170899) (lf 12148170899)) (node (lf 9224371956933029675210) (lf 1130534363252768862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195211) (lf 999895880608120864) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233353) (lf 8486313007608072929308) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953567408) (lf 117654858416200) (lf 12953567408) (lf 12953567408)) (node (lf 131407277777063) (lf 7010528434717234380808) (lf 131407277777063) (lf 131407277777063)) (node (lf 981868287690473483) (lf 7674701312056231444522) (lf 981868287690473483) (lf 981868287690473483))) (node (node (lf 53330676293661) (lf 112157300195368) (lf 53330676293661) (lf 53330676293661)) (node (lf 981896882577490058) (lf 1130507969201946632) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 7674539165976971395084) (lf 679987) (lf 679987)) (lf 963872580610506763)))) (node (node (node (node (lf 286731) (lf 105559827677195) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1080990361923141672) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1130525561656688652) (lf 5436465227) (lf 5436465227)) (node (lf 2023639) (lf 7453277316283856453644) (lf 2023639) (lf 2023639))) (node (node (lf 1400971) (lf 119855828156506) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 8265123228703135580212) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376054807) (lf 1130514568285077542) (lf 6376054807) (lf 6376054807)) (node (lf 3211553) (lf 7674755344256643710998) (lf 3211553) (lf 3211553))) (node (node (lf 46732801155093) (lf 954846689523990552) (lf 46732801155093) (lf 46732801155093)) (node (lf 434217) (lf 105561572573248) (lf 434217) (lf 434217)) (node (lf 53332690001951) (lf 6124994647185017716744) (lf 53332690001951) (lf 53332690001951)) (node (lf 3318163) (lf 8560036937906308562980) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 981870487788011548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 116561924366530) (lf 112158642569292) (lf 116561924366530) (lf 116561924366530)) (node (lf 925803) (lf 7674728314962298044424) (lf 925803) (lf 925803)) (node (lf 85770362912779) (lf 7969876249829001691198) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 1335435) (lf 9329000520) (lf 1335435) (lf 1335435)) (node (lf 98967590576260) (lf 94564711465004) (lf 98967590576260) (lf 98967590576260)) (node (lf 62128917192781) (lf 1130488178931875862) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 7010456383720266088468) (lf 3162371) (lf 3162371))) (node (node (lf 139275) (lf 131948912345099) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1035926878798266420) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 1130511270421233712) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309867) (lf 7453232287984164061210) (lf 3309867) (lf 3309867))) (node (node (lf 7822230220957885309074) (lf 8486466127796380549144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015911211163) (lf 981890278594658368) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 8559982879317617229832) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359091) (lf 7453277330577507614758) (lf 3359091) (lf 3359091))) (node (node (lf 86322065875085) (lf 1035926877187244072) (lf 86322065875085) (lf 86322065875085)) (node (lf 5973286981) (lf 1008926170412744794) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574799) (lf 8781695088973470040072) (lf 69826572574799) (lf 69826572574799)) (node (lf 9060565032) (lf 8560289157077627813956) (lf 9060565032) (lf 9060565032)))) (node (node (node (lf 11074084997) (lf 112159246762060) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 7084387492795500675124) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 1130496975293464602) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 7453340371076686266388) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 6346382606463792283672) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 102261292859450) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1130525565414785092) (lf 1794139) (lf 1794139)) (node (lf 3162431) (lf 765703198936973344) (lf 3162431) (lf 3162431))) (node (node (lf 13745439023113) (lf 963856087935942684) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466746) (lf 1035933475868033088) (lf 12886466746) (lf 12886466746)) (node (lf 6913024067) (lf 8781388844198808289288) (lf 6913024067) (lf 6913024067)) (node (lf 83571943735320) (lf 8191264187117543702566) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 4228112407) (lf 105561572507688) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 8456585316) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210993) (lf 5682272791614206427148) (lf 7584210993) (lf 7584210993)) (lf 963869282075574283))) (node (node (node (lf 9740205152083120300036) (lf 1008923970718318603) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 58827831877675) (lf 98963160629300) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522515988) (lf 138002668584992) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162391) (lf 7453232285785140805654) (lf 3162391) (lf 3162391))) (node (node (lf 1204243) (lf 7896017195049270280216) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 981886981804605498) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305051) (lf 5682227753418909384712) (lf 15101305051) (lf 15101305051)) (node (lf 3244369) (lf 936853181466918944) (lf 3244369) (lf 3244369))) (node (node (lf 119307280507029) (lf 8043618171436002656284) (lf 119307280507029) (lf 119307280507029)) (node (lf 5033730115) (lf 119855223881800) (lf 5033730115) (lf 5033730115)) (node (lf 1108013067185963174) (lf 8560054936911655288840) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 1035911486239457304) (lf 8560172049193664806954) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 87046201075363972919820304) (lf 116554944118824) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 1130522262853320712) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 882782497342226444) (lf 2023635) (lf 2023635)) (lf 102261292744715)))) (node (node (node (node (lf 548899) (lf 1080969472745799744) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 810742495758942252) (lf 55528357437477) (lf 55528357437477)) (node (lf 647243) (lf 1130488178797658132) (lf 647243) (lf 647243)) (node (lf 2015448) (lf 7453367388276404027404) (lf 2015448) (lf 2015448))) (node (node (lf 80999653353768227677749252) (lf 123152013983755) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 8855419039062914973748) (lf 3288703013) (lf 3288703013)) (node (lf 135804653068439) (lf 1130531060959739942) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178789) (lf 8560226081394077073430) (lf 3178789) (lf 3178789))) (node (node (lf 99516071190675) (lf 1035911484024619032) (lf 99516071190675) (lf 99516071190675)) (node (lf 335897) (lf 8265096213702441074752) (lf 335897) (lf 335897)) (node (lf 69825364451407) (lf 7231799291609604079624) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440993) (lf 8560081973902582349860) (lf 3440993) (lf 3440993))) (node (node (lf 6862900449933387776138) (lf 810742494416699432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 954875284410613892) (lf 8265105231896812109908) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 925797) (lf 8781532959386884407304) (lf 925797) (lf 925797)) (node (lf 102263909990440) (lf 8191264200311683235902) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 7158066364012550996100) (lf 954875280248963148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253730) (lf 8043744281021662281772) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 101553901350691461298487312) (lf 1130496975025029142) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227907) (lf 747678904554356756) (lf 3227907) (lf 3227907))) (node (node (lf 385055) (lf 126450951569419) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 864793387868880954) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 1130525564072607792) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309873) (lf 7453250302382673575962) (lf 3309873) (lf 3309873))) (node (node (lf 1237015) (lf 8486511163792654336024) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 981890280339488832) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457315920) (lf 909801896485847048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 8781442903887011250214) (lf 3187075) (lf 3187075))) (node (node (lf 120956816408724) (lf 981886979388424232) (lf 120956816408724) (lf 120956816408724)) (node (lf 7047094345) (lf 1035947768177016922) (lf 7047094345) (lf 7047094345)) (node (lf 69826438324271) (lf 6051198665889813790732) (lf 69826438324271) (lf 69826438324271)) (node (lf 9329164328) (lf 8781650092559614853200) (lf 9329164328) (lf 9329164328)))) (node (node (node (lf 13221601413) (lf 981901273039798283) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 7896071253637961613364) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430150867) (lf 1130514567479771162) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 882787994900365334) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 810731499300388888) (lf 3288473609) (lf 3288473609)) (node (lf 131954281685164) (lf 102263037689914) (lf 131954281685164) (lf 131954281685164)) (node (lf 1558297154224209946) (lf 1130525565817438282) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 936839987327189024) (lf 3547567) (lf 3547567))) (node (node (lf 48930482233367) (lf 85769020833820) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 954875276826345544) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (node (lf 864774700399067160) (lf 8560226090190170095654) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 14966579355) (lf 119852807815208) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 1130484879457419272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192074449) (lf 7453160222693544607756) (lf 132507192074449) (lf 132507192074449)) (lf 1035926879670681652))) (node (node (node (lf 684626317392527492) (lf 117654858416139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 7896161325630509187124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237781) (lf 1130494776941264932) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326231) (lf 7453250300183650320406) (lf 3326231) (lf 3326231))) (node (node (lf 10134659219) (lf 8855247886883911794712) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 1035930177333149754) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101305045) (lf 7674476113383164837896) (lf 15101305045) (lf 15101305045)) (node (lf 3424597) (lf 1071964470836232224) (lf 3424597) (lf 3424597))) (node (node (lf 972861642219094152) (lf 8043645193033766928412) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235326147) (lf 131948912345160) (lf 15235326147) (lf 15235326147)) (node (lf 57731273269289) (lf 7674638242969750470664) (lf 57731273269289) (lf 57731273269289)) (node (lf 85771235426332) (lf 7231979457584931782704) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 2617548835) (lf 117656200593448) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301387) (lf 1130484879725854732) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056371) (lf 6125057699778824273932) (lf 2056371) (lf 2056371)) (lf 102263642112058)))) (node (node (node (node (lf 1204357) (lf 116557292929096) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 7084387488397454164012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 909391) (lf 1130496974890811412) (lf 909391) (lf 909391)) (node (lf 2056379) (lf 8191264172823892541452) (lf 2056379) (lf 2056379))) (node (node (lf 112710479126669) (lf 1080987063388209163) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 1008905279691817012) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004270019068054) (lf 1130511270018580522) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3309861) (lf 765696601867157530) (lf 3309861) (lf 3309861))) (node (node (lf 99516339658901) (lf 918817893981454360) (lf 99516339658901) (lf 99516339658901)) (node (lf 1531963) (lf 8043744292016778559552) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 8191029983444245594120) (lf 123710025195679) (lf 123710025195679)) (node (lf 3228009) (lf 8560199067492894195748) (lf 3228009) (lf 3228009))) (node (node (lf 8043618172539877081226) (lf 1008900880973791272) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6912925769) (lf 1080980466318524500) (lf 6912925769) (lf 6912925769)) (node (lf 827437) (lf 8781559980984648679432) (lf 827437) (lf 827437)) (node (lf 9060286504) (lf 8191291221909447508030) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 2483101701) (lf 981896874993221643) (lf 2483101701) (lf 2483101701)) (node (lf 126455045701766) (lf 981879283478380588) (lf 126455045701766) (lf 126455045701766)) (node (lf 132505178579089) (lf 1130514567211335702) (lf 132505178579089) (lf 132505178579089)) (node (lf 3350935) (lf 972858889278324756) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 126452293746699) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8265006138411358617658) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 1130514569895690302) (lf 15101272279) (lf 15101272279)) (node (lf 3211577) (lf 7453277323980437848090) (lf 3211577) (lf 3211577))) (node (node (lf 118207768879251) (lf 1035911485635477528) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823350956091) (lf 8855446067257749012544) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025179345) (lf 1044909887320227848) (lf 123710025179345) (lf 123710025179345)) (node (lf 3383707) (lf 8191210143922015158310) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 105557948629032) (lf 1302559) (lf 1302559)) (node (lf 7047028745) (lf 119855224012890) (lf 7047028745) (lf 7047028745)) (node (lf 110621361574202983892762670) (lf 7010429357724455305228) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1008900880973791243))) (node (node (node (lf 1122439) (lf 1035944471588290644) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 864790092957876276) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698602707) (lf 1130534358689366042) (lf 14698602707) (lf 14698602707)) (node (lf 3244303) (lf 999881586956828694) (lf 3244303) (lf 3244303))) (node (node (lf 5436219409) (lf 963853888912687128) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 918836587021303866) (lf 3959857203) (lf 3959857203)) (node (lf 121510733439179) (lf 1130531063778312272) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227975) (lf 855777391849848864) (lf 3227975) (lf 3227975))) (node (node (lf 2214797333) (lf 8043555121041219354652) (lf 2214797333) (lf 2214797333)) (node (lf 4362477601) (lf 1008922871206674504) (lf 4362477601) (lf 4362477601)) (node (lf 7449927719) (lf 8191102041038283653128) (lf 7449927719) (lf 7449927719)) (node (lf 918817891967762443) (lf 8781650069469870669862) (lf 918817891967762443) (lf 918817891967762443))) (node (node (lf 999903581552459926) (lf 7114129448) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119860459299010) (lf 1130493675550572552) (lf 119860459299010) (lf 119860459299010)) (node (lf 132507124957392) (lf 6272586616372495335436) (lf 132507124957392) (lf 132507124957392)) (lf 864793387331960843))) (node (node (node (lf 83572548509830) (lf 1008926169741606923) (lf 83572548509830) (lf 83572548509830)) (node (lf 94569476931722) (lf 8855392017465150701620) (lf 94569476931722) (lf 94569476931722)) (node (lf 972894631594852500) (lf 1130514568150859812) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277083) (lf 7231979443291280621590) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 864774696171208728) (lf 10403111059) (lf 10403111059)) (node (lf 516135) (lf 918839882200711232) (lf 516135) (lf 516135)) (node (lf 14832803997) (lf 7010429355525432049672) (lf 14832803997) (lf 14832803997)) (node (lf 3424599) (lf 6272640672762163413028) (lf 3424599) (lf 3424599))) (node (node (lf 1269787) (lf 918820090991411228) (lf 1269787) (lf 1269787)) (node (lf 55531042021443) (lf 131948912394312) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175145191) (lf 7231979435594699227144) (lf 16175145191) (lf 16175145191)) (node (lf 85766739034123) (lf 8191210149419573297200) (lf 85766739034123) (lf 85766739034123))) (node (node (lf 6644129827) (lf 123152013983784) (lf 6644129827) (lf 6644129827)) (node (lf 121510062301381) (lf 1130493675819008012) (lf 121510062301381) (lf 121510062301381)) (node (lf 1126035161941164210) (lf 7453232280287582666764) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 918839882200645643))))) (node (node (node (node (node (lf 286725) (lf 1008911878707740736) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 7114358824) (lf 11476983971) (lf 11476983971)) (node (lf 990906280989769868) (lf 1130511268005314572) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974951) (lf 7231889365801174908940) (lf 974951) (lf 974951))) (node (node (lf 614411) (lf 119855827992666) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 963869283418030132) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376071255) (lf 1130500274633703462) (lf 6376071255) (lf 6376071255)) (node (lf 3490077) (lf 7453367393773962166294) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 8855301930079440338968) (lf 1220629) (lf 1220629)) (node (lf 4228177943) (lf 105559827742784) (lf 4228177943) (lf 4228177943)) (node (lf 53332690034767) (lf 5682272789415183171592) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490139) (lf 7674593222366639472676) (lf 3490139) (lf 3490139))) (node (node (lf 50031738740763) (lf 8486457122796149047324) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926681079912863791333380) (lf 981896877409255500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076801067) (lf 8560145008904202862600) (lf 61030076801067) (lf 61030076801067)) (node (lf 1008892084880637963) (lf 8560289146082511536176) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1335431) (lf 123151745351691) (lf 1335431) (lf 1335431)) (node (lf 98967590576290) (lf 864785693569187884) (lf 98967590576290) (lf 98967590576290)) (node (lf 53331750412361) (lf 1130517865612050452) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563640382) (lf 7453160227091591118868) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7526974222789667537028) (lf 7114358795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 98964503035956) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106603593) (lf 1130531061228175402) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195179) (lf 6125057707475405668378) (lf 3195179) (lf 3195179))) (node (node (lf 117110136283269) (lf 954846691000483864) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414162721943142426) (lf 8855401031261475225664) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269340830) (lf 7453178234893030866952) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309935) (lf 8191120071929467584550) (lf 3309935) (lf 3309935))) (node (node (lf 18143888187405) (lf 954862082686615592) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229559387799624) (lf 1080981565830152278) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 62129856929871) (lf 8191327221019652587528) (lf 62129856929871) (lf 62129856929871)) (node (lf 123154362794024) (lf 7969930296323065118788) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 2483200005) (lf 112157300195339) (lf 2483200005) (lf 2483200005)) (node (lf 3288670247) (lf 94566456524844) (lf 3288670247) (lf 3288670247)) (node (lf 1080987069898653840) (lf 137999044313114) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3227913) (lf 7453250299084138692628) (lf 3227913) (lf 3227913))) (node (node (lf 86871083401350) (lf 9329164394) (lf 86871083401350) (lf 86871083401350)) (node (lf 91882494649641645491191824) (lf 918836583665827898) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564368537) (lf 1130534361105285182) (lf 14564368537) (lf 14564368537)) (node (lf 3440955) (lf 7969903251635556663322) (lf 3440955) (lf 3440955))) (node (node (lf 963857191810515078) (lf 85766739132444) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 96114251527134608856825886) (lf 105561572802624) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709823844560) (lf 7453223270889304653832) (lf 123709823844560) (lf 123709823844560)) (node (lf 3539327) (lf 8191237165519779430438) (lf 3539327) (lf 3539327))) (node (node (lf 2080595991) (lf 1035933474257109032) (lf 2080595991) (lf 2080595991)) (node (lf 58829174317131) (lf 123153758896224) (lf 58829174317131) (lf 58829174317131)) (node (lf 16108085478) (lf 8191020978444014092300) (lf 16108085478) (lf 16108085478)) (lf 918833285130780683))) (node (node (node (lf 40134926016521) (lf 981902375571374166) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400875) (lf 1008905279020531764) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 138001460477984) (lf 1744981) (lf 1744981)) (node (lf 3195157) (lf 8560027923010472411158) (lf 3195157) (lf 3195157))) (node (node (lf 14026940553) (lf 6641602569237720039448) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 8486484160886587736122) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 1130534363923857512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260747) (lf 1044931877552914464) (lf 3260747) (lf 3260747))) (node (node (lf 5972959257) (lf 7084387479601361141788) (lf 5972959257) (lf 5972959257)) (node (lf 1581232) (lf 117656200593480) (lf 1581232) (lf 1581232)) (node (lf 131407143526567) (lf 7231889363602151653384) (lf 131407143526567) (lf 131407143526567)) (node (lf 1008889888475185176) (lf 8191210146121038413866) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 53330676293657) (lf 963886874261880872) (lf 53330676293657) (lf 53330676293657)) (node (lf 119860392116362) (lf 1130511267736879112) (lf 119860392116362) (lf 119860392116362)) (node (lf 1666396739890462770) (lf 7969687071156861091852) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981886982408585274)))) (node (node (node (node (lf 548875) (lf 1035933476472012864) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 126452293746728) (lf 15235113123) (lf 15235113123)) (node (lf 663631) (lf 1130531059214909452) (lf 663631) (lf 663631)) (node (lf 16577781975) (lf 8560081960708442816524) (lf 16577781975) (lf 16577781975))) (node (node (lf 1663115) (lf 119855223881739) (lf 1663115) (lf 1663115)) (node (lf 3020251173) (lf 981883681524891700) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215151126) (lf 1130517866820010022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244321) (lf 8191264178321450680342) (lf 3244321) (lf 3244321))) (node (node (lf 46732801187861) (lf 963853888912949272) (lf 46732801187861) (lf 46732801187861)) (node (lf 434201) (lf 7822338327135587500096) (lf 434201) (lf 434201)) (node (lf 69825498701903) (lf 6272568599774962565128) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342687) (lf 8781397866791225835556) (lf 3342687) (lf 3342687))) (node (node (lf 85232590957989897477251082) (lf 981870489130188828) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 954875284410613892) (lf 1035940072937799756) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876645) (lf 7969876220142187741192) (lf 876645) (lf 876645)) (node (lf 98965106622504) (lf 8191237178713918963774) (lf 98965106622504) (lf 98965106622504)))) (node (node (node (lf 1335443) (lf 131950455947336) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 918828888695078956) (lf 2751782947) (lf 2751782947)) (node (lf 62128917192777) (lf 137998775877654) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 7231817312605183361044) (lf 3187075) (lf 3187075))) (node (node (lf 253969) (lf 131950724382820) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1080962874132480052) (lf 7449485359) (lf 7449485359)) (node (lf 48934106505241) (lf 1130514568956166192) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178801) (lf 7969741122048971030554) (lf 3178801) (lf 3178801))) (node (node (lf 7822230218758660702340) (lf 963853891597418520) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126004372998078634) (lf 8486484164185122619456) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690018337) (lf 747672307484590088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3539315) (lf 7969786164642314584102) (lf 3539315) (lf 3539315))) (node (node (lf 121506572230797) (lf 98963160465448) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028805) (lf 8855446081551400173658) (lf 7047028805) (lf 7047028805)) (node (lf 69826572574767) (lf 5534689831825006821388) (lf 69826572574767) (lf 69826572574767)) (node (lf 9329000488) (lf 8781695121958818873412) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 13221568645) (lf 112158642372619) (lf 13221568645) (lf 13221568645)) (node (lf 7046766631) (lf 8264979113515059462196) (lf 7046766631) (lf 7046766631)) (node (lf 6107603027) (lf 1130500273828397082) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 8560262109091584475156) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 7526974227183351070744) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 1035930175722291258) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 1130534361507938372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 855775192826560544) (lf 3244351) (lf 3244351))) (node (node (lf 1677910037) (lf 981870486713860124) (lf 1677910037) (lf 1677910037)) (node (lf 105565935583390) (lf 1080969471202246720) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007363) (lf 6272640657369000624136) (lf 15504007363) (lf 15504007363)) (node (lf 83565568262155) (lf 8560199068592405823526) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 6375858207) (lf 112155286896680) (lf 6375858207) (lf 6375858207)) (node (lf 58829979639883) (lf 126452293779558) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913489) (lf 6051207673089068548108) (lf 62129856913489) (lf 62129856913489)) (lf 981883680853491723))) (node (node (node (lf 9740205152083657170948) (lf 117656804687958) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 32438747488291) (lf 98964502806580) (lf 32438747488291) (lf 32438747488291)) (node (lf 1531272257522401300) (lf 138003608223776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211543) (lf 7969741119849947774998) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 810731502521712664) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1008908579568877626) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853205) (lf 6124949611188743929864) (lf 14832853205) (lf 14832853205)) (node (lf 3342673) (lf 972881979022753824) (lf 3342673) (lf 3342673))) (node (node (lf 119307280507017) (lf 8264979100320919928860) (lf 119307280507017) (lf 119307280507017)) (node (lf 614467) (lf 123152416637000) (lf 614467) (lf 614467)) (node (lf 1108016365720846502) (lf 8781415865796572561416) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080947482513244184) (lf 7674755355251759988778) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 87046201075363972919787536) (lf 116555346772008) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 42336231399437) (lf 1130525561388253192) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 909804095509102604) (lf 2023603) (lf 2023603)) (lf 1035930177937129530)))) (node (node (node (node (lf 9518817198302440800260) (lf 105562176995392) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 55528894308389) (lf 7896017206044386557996) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 137998641659924) (lf 6375989323) (lf 6375989323)) (node (lf 16510681304) (lf 7674728317161321299980) (lf 16510681304) (lf 16510681304))) (node (node (lf 81000833945388945089052676) (lf 1035951068658057312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288702989) (lf 981883683269722164) (lf 3288702989) (lf 3288702989)) (node (lf 1108007568621101266) (lf 1130534359494672422) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195173) (lf 8191327228716233981974) (lf 3195173) (lf 3195173))) (node (node (lf 99516339626131) (lf 83571340017688) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362510377) (lf 8486457142587358347328) (lf 4362510377) (lf 4362510377)) (node (lf 105784551419033653416149022) (lf 7453160220494521352200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490145) (lf 7453340379872779288612) (lf 3490145) (lf 3490145))) (node (node (lf 8043492070650799079562) (lf 94562832187432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 116561924366468) (lf 8486466160781729382484) (lf 116561924366468) (lf 116561924366468)) (node (lf 925773) (lf 7674755336560062316552) (lf 925773) (lf 925773)) (node (lf 105562176487464) (lf 8560199081786545356862) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 1089541) (lf 954875276826345483) (lf 1089541) (lf 1089541)) (node (lf 11208507526) (lf 8265105209906579554348) (lf 11208507526) (lf 11208507526)) (node (lf 101553901350691461298454544) (lf 1130500273559961622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 855765297221861396) (lf 3252619) (lf 3252619))) (node (node (lf 647199) (lf 126453166194790) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 7527136375461634375738) (lf 4228243495) (lf 4228243495)) (node (lf 53332287234073) (lf 1130531061630828592) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326257) (lf 7674611231267590848538) (lf 3326257) (lf 3326257))) (node (node (lf 5838675991) (lf 1008889887871205400) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 1008911876358930496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315872) (lf 936823494652723208) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3219847) (lf 7231979452087373643814) (lf 3219847) (lf 3219847))) (node (node (lf 120956816408716) (lf 1008908577555300392) (lf 120956816408716) (lf 120956816408716)) (node (lf 5436416009) (lf 8855473103149164445786) (lf 5436416009) (lf 5436416009)) (node (lf 110620845065368920025317422) (lf 6124985642184786214924) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 837764098019508268) (lf 8781695136252470034526) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 11074183301) (lf 1008922873824018516) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 864790091213045812) (lf 57727649128485) (lf 57727649128485)) (node (lf 14698586323) (lf 1130517866014703642) (lf 14698586323) (lf 14698586323)) (node (lf 3293453) (lf 909809593067241494) (lf 3293453) (lf 3293453))) (node (node (lf 5435957257) (lf 864774695634141208) (lf 5435957257) (lf 5435957257)) (node (lf 131953275011216) (lf 8043699252721969889338) (lf 131953275011216) (lf 131953275011216)) (node (lf 1558295504352788506) (lf 1130531063375659082) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178821) (lf 972868784883023904) (lf 3178821) (lf 3178821))) (node (node (lf 1677910025) (lf 1080949679992406044) (lf 1677910025) (lf 1677910025)) (node (lf 4362592305) (lf 981896874993221704) (lf 4362592305) (lf 4362592305)) (node (lf 7449944167) (lf 7453232278088559411208) (lf 7449944167) (lf 7449944167)) (node (lf 864774695634010123) (lf 8191327237512327004198) (lf 864774695634010123) (lf 864774695634010123))) (node (node (lf 12819095703) (lf 123151745351720) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385855918090) (lf 1130485978969063432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192074417) (lf 7674521151578461880332) (lf 132507192074417) (lf 132507192074417)) (lf 1080962874132037643))) (node (node (node (lf 684626317392527492) (lf 1080981567373705302) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 8265096207105371308084) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307415701) (lf 1130496975964553252) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162395) (lf 7231916392896497319958) (lf 3162395) (lf 3162395))) (node (node (lf 10403094675) (lf 7084387477402337886232) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 1080966172667363386) (lf 12148048020) (lf 12148048020)) (node (lf 15101305037) (lf 8559919828922833928200) (lf 15101305037) (lf 15101305037)) (node (lf 3490133) (lf 936859778536783904) (lf 3490133) (lf 3490133))) (node (node (lf 118757524684948) (lf 8265006121918684200988) (lf 118757524684948) (lf 118757524684948)) (node (lf 14161633475) (lf 126450951569480) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 7969786148149640167432) (lf 57731139051561) (lf 57731139051561)) (node (lf 810733698323546123) (lf 7453340386469849055280) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 2885984291) (lf 1008926169741606952) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 1130485979237498892) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7231862344203410636812) (lf 1859795) (lf 1859795)) (lf 102263037575179)))) (node (node (node (node (lf 1335429) (lf 117656804573256) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 837764093523214380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7449862223) (lf 1130500273425743892) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 8781559983183671934988) (lf 2056413) (lf 2056413))) (node (node (lf 112711552868493) (lf 123154363039840) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 1008905281033994292) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568621101206) (lf 1130514568553513002) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162407) (lf 855768595756744730) (lf 3162407) (lf 3162407))) (node (node (lf 99516071190661) (lf 8855355973274968883224) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 8265105220901695832128) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099679) (lf 8559964864919107715080) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309929) (lf 8781559996377811468324) (lf 3309929) (lf 3309929))) (node (node (lf 1286173) (lf 1035922479140667432) (lf 1286173) (lf 1286173)) (node (lf 6912925763) (lf 981902373625217110) (lf 6912925763) (lf 6912925763)) (node (lf 630829) (lf 7969930263337716285448) (lf 630829) (lf 630829)) (node (lf 116557292929064) (lf 8560226103384309628990) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 4630585349) (lf 981896878281670732) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 981879285223211052) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353681) (lf 1130517865746268182) (lf 132506252353681) (lf 132506252353681)) (node (lf 3449251) (lf 7453223277486374420500) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 126453166358630) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 8486367067296275890234) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509721) (lf 1130517868430622782) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227961) (lf 8560081968405024210970) (lf 3227961) (lf 3227961))) (node (node (lf 711652314142883974) (lf 83571340296216) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362592303) (lf 1008911878103760960) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961617) (lf 6125057697579801018376) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408255) (lf 8560145025396877279270) (lf 3408255) (lf 3408255))) (node (node (lf 2214846491) (lf 954868679756480552) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 1080983765792981082) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108085478) (lf 7231790286609372577804) (lf 16108085478) (lf 16108085478)) (lf 1035922481355735084))) (node (node (node (lf 1237127) (lf 116555346771979) (lf 1237127) (lf 1237127)) (node (lf 3288670217) (lf 918833285130944564) (lf 3288670217) (lf 3288670217)) (node (lf 14430134467) (lf 137999715434528) (lf 14430134467) (lf 14430134467)) (node (lf 3260687) (lf 1044917583901622294) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 1008889885857480728) (lf 9731940489) (lf 9731940489)) (node (lf 483379) (lf 8043744288718243676218) (lf 483379) (lf 483379)) (node (lf 121510733373595) (lf 1130534362313244752) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260743) (lf 909820588183601184) (lf 3260743) (lf 3260743))) (node (node (lf 1677893641) (lf 774704904525938716) (lf 1677893641) (lf 1677893641)) (node (lf 12953567408) (lf 116555346772040) (lf 12953567408) (lf 12953567408)) (node (lf 108203214782563847118798886) (lf 8560036922513145774088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 954846692946640920) (lf 8781695105466144456742) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 53328528793629) (lf 8456306728) (lf 53328528793629) (lf 53328528793629)) (node (lf 981896882577490058) (lf 1130494775062216712) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507124957360) (lf 7010456379322219577356) (lf 132507124957360) (lf 132507124957360)) (lf 102259413696523))) (node (node (node (lf 1138699) (lf 1008926172627337306) (lf 1138699) (lf 1138699)) (node (lf 102266125508746) (lf 8043744285419708792884) (lf 102266125508746) (lf 102266125508746)) (node (lf 990909030104334484) (lf 1130517866685792292) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467))) (node (node (lf 12013723795) (lf 8043645190834743672856) (lf 12013723795) (lf 12013723795)) (node (lf 516119) (lf 954868679756546112) (lf 516119) (lf 516119)) (node (lf 14832738461) (lf 7453151213295266594824) (lf 14832738461) (lf 14832738461)) (node (lf 3490135) (lf 6494001601647080685604) (lf 3490135) (lf 3490135))) (node (node (lf 50029859676187) (lf 981870486714122268) (lf 50029859676187) (lf 50029859676187)) (node (lf 46734412161093) (lf 8456585288) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108036326) (lf 7453340364479616499720) (lf 16108036326) (lf 16108036326)) (node (lf 918820090991050763) (lf 8560145030894435418160) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 11208532131) (lf 1035951066443415592) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 1130494775330652172) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 7969741114352389636108) (lf 2023543) (lf 2023543)) (lf 954868679756480523))))) (node (node (node (node (node (lf 548869) (lf 1008911876090232843) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 131948912345128) (lf 12013854883) (lf 12013854883)) (node (lf 990904631520952460) (lf 1130514566540247052) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974935) (lf 7453250294686092181516) (lf 974935) (lf 974935))) (node (node (lf 1155211) (lf 119853881704459) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 8855401024664405458996) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845))) (node (node (lf 29139004497941) (lf 864774699795087384) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544167936022) (lf 1035933474257174592) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 69825498701915) (lf 675614713043927048) (lf 69825498701915) (lf 69825498701915)) (node (lf 3539291) (lf 7969741127546529169444) (lf 3539291) (lf 3539291))) (node (node (lf 50031738707987) (lf 8486466129995403804700) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 112157300392012) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 8781505937789120135176) (lf 61030076604459) (lf 61030076604459)) (node (lf 85768618082315) (lf 7453367415764194721854) (lf 85768618082315) (lf 85768618082315)))) (node (node (node (lf 1597575) (lf 9060515912) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 864785694911365164) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192783) (lf 1130525562193559572) (lf 62128917192783) (lf 62128917192783)) (node (lf 1720444884563509310) (lf 7969669061156398088212) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7527046280383705464964) (lf 9329000548) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1035926877456089140) (lf 3288719403) (lf 3288719403)) (node (lf 48934106603545) (lf 1130534359763107882) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244331) (lf 7453223280784909303834) (lf 3244331) (lf 3244331))) (node (node (lf 6641530511650192507012) (lf 8043744270026546003992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015911276715) (lf 963875881829974080) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610177982622) (lf 7674539163777948139528) (lf 122610177982622) (lf 122610177982622)) (node (lf 3342703) (lf 8560054953404329705510) (lf 3342703) (lf 3342703))) (node (node (lf 1279039888305635340) (lf 963869282075574312) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1468229559387799618) (lf 117656200757334) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 62129856929839) (lf 8560289124092278980616) (lf 62129856929839) (lf 62129856929839)) (node (lf 9060515880) (lf 8560226106682844512324) (lf 9060515880) (lf 9060515880)))) (node (node (node (lf 9463472261) (lf 1080976069815566412) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 1080958476085968940) (lf 26940786663433) (lf 26940786663433)) (node (lf 131956429430928) (lf 1130493676758532122) (lf 131956429430928) (lf 131956429430928)) (node (lf 3260681) (lf 7453277320681902964756) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 131949851967499) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 981886979388538938) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15101272217) (lf 1130517868833275972) (lf 15101272217) (lf 15101272217)) (node (lf 3506491) (lf 747687700647411744) (lf 3506491) (lf 3506491))) (node (node (lf 1253401) (lf 918820090991149084) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 1035933474525855808) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483)) (node (lf 9060286475) (lf 7674755353052736733222) (lf 9060286475) (lf 9060286475))) (node (node (lf 4228112411) (lf 105560230330408) (lf 4228112411) (lf 4228112411)) (node (lf 50032947060803) (lf 126450951569508) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958118) (lf 8559955859918876213260) (lf 1958118) (lf 1958118)) (lf 954862082686615563))) (node (node (node (lf 9740061028098951421956) (lf 981902372551442443) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 32438747504683) (lf 98962757976116) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972254741) (lf 138001863180320) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 7010510428015306260502) (lf 3227925) (lf 3227925))) (node (node (lf 14027202705) (lf 774702705502683160) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 981886980462428218) (lf 1482805) (lf 1482805)) (node (lf 9224362949183415074970) (lf 5460866824533992112136) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178833) (lf 882809985133166624) (lf 3178833) (lf 3178833))) (node (node (lf 5972893705) (lf 837755297430192156) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 1008926169741606984) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 7453250292487068925960) (lf 135805726941351) (lf 135805726941351)) (node (lf 1008889885857349643) (lf 8781505956480817807402) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 87045020344130017658339344) (lf 981901273039798312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1679437) (lf 1130514566271811592) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 747674506507845644) (lf 2056439) (lf 2056439)) (lf 981886979388424203)))) (node (node (node (node (lf 286739) (lf 105560230330379) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 131948912394280) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1130534357749841932) (lf 6376005711) (lf 6376005711)) (node (lf 16577798361) (lf 7453340366678639755276) (lf 16577798361) (lf 16577798361))) (node (node (lf 1155085) (lf 119856096591962) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 8486484157588052852788) (lf 3020251149) (lf 3020251149)) (node (lf 119311441748119) (lf 1130522264866586662) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277089) (lf 8781559988681230073878) (lf 3277089) (lf 3277089))) (node (node (lf 83417800140907063963435012) (lf 1008889885857742872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532521) (lf 8265060184905422045248) (lf 532521) (lf 532521)) (node (lf 52232909938767) (lf 6493929528659879837704) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375457) (lf 7453250307880231714852) (lf 3375457) (lf 3375457))) (node (node (lf 85232590957989897410068490) (lf 1035913683316555804) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 112163408068740) (lf 1080976068272013388) (lf 112163408068740) (lf 112163408068740)) (node (lf 876621) (lf 8191237149027105013768) (lf 876621) (lf 876621)) (node (lf 102263641554984) (lf 7674755366246876266558) (lf 102263641554984) (lf 102263641554984)))) (node (node (node (lf 1597587) (lf 9060728904) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 918828889097732140) (lf 3154452519) (lf 3154452519)) (node (lf 101553310987325458780586000) (lf 1130493676490096662) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7453178241490100633620) (lf 3195139) (lf 3195139))) (node (node (lf 385041) (lf 9060728932) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 98964503085108) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332425) (lf 1130517867491098672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211569) (lf 8560036932408750424090) (lf 3211569) (lf 3211569))) (node (node (lf 7822230220957683957892) (lf 8265123213309972791320) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1126004372998078618) (lf 981890278997311552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332689952801) (lf 855758700152094728) (lf 53332689952801) (lf 53332689952801)) (node (lf 3252619) (lf 8191147093527231856678) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 864793387331960872) (lf 121506572181645) (lf 121506572181645)) (node (lf 4899512329) (lf 1008926171754922074) (lf 4899512329) (lf 4899512329)) (node (lf 69826438324327) (lf 5682263784414951669772) (lf 69826438324327) (lf 69826438324327)) (node (lf 131950455947304) (lf 8191291228506517274698) (lf 131950455947304) (lf 131950455947304)))) (node (node (node (lf 10000375941) (lf 963886877550231636) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 864790089333997620) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 1130507970409906202) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7453178242589612261398) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 8486204919017992585240) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607889) (lf 102261695512634) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224275530) (lf 1130517869235929162) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277119) (lf 882796790993436704) (lf 3277119) (lf 3277119))) (node (node (lf 18143619768329) (lf 1008892084880736284) (lf 18143619768329) (lf 18143619768329)) (node (lf 12886466718) (lf 105561572851776) (lf 12886466718) (lf 12886466718)) (node (lf 15504007331) (lf 6494001586253917896712) (lf 15504007331) (lf 15504007331)) (node (lf 810731504870522904) (lf 8781559997477323096102) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 10671579287) (lf 116553870278696) (lf 10671579287) (lf 10671579287)) (node (lf 58829979607107) (lf 131949851967594) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 6272568601973985820684) (lf 62129856716849) (lf 62129856716849)) (lf 98962757812235))) (node (node (node (lf 9740205152083657228297) (lf 1035945571099918422) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 58827831894059) (lf 8486421107193269551156) (lf 58827831894059) (lf 58827831894059)) (node (lf 119311307530389) (lf 138004279394336) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 8191102048734865047574) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 8486313005409049673752) (lf 1812111379) (lf 1812111379)) (node (lf 12148162724) (lf 1035930175990972474) (lf 12148162724) (lf 12148162724)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 3375445) (lf 999903577189629984) (lf 3375445) (lf 3375445))) (node (node (lf 119307280490633) (lf 837755299711893532) (lf 119307280490633) (lf 119307280490633)) (node (lf 13624713411) (lf 123153758814280) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 7231916385199915925512) (lf 1908841) (lf 1908841)) (node (lf 83571944439832) (lf 7969903260431649685546) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 87046201075363972785569808) (lf 1008923970718318632) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 44535388872717) (lf 1130531058946473992) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 936825693675978764) (lf 2056419) (lf 2056419)) (lf 1035930178205564986)))) (node (node (node (node (lf 1106053) (lf 105561572507659) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 810742497637990444) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1130493676355878932) (lf 7449731147) (lf 7449731147)) (node (lf 1900760) (lf 8781532961585907662860) (lf 1900760) (lf 1900760))) (node (node (lf 81000834017446539126980612) (lf 123152416636939) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1008905279289163828) (lf 97318390292645) (lf 97318390292645)) (node (lf 999917878962176150) (lf 1130500274902138922) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227941) (lf 8560289131788860375062) (lf 3227941) (lf 3227941))) (node (node (lf 117110136283283) (lf 918817893578801176) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557105689) (lf 954868681233039424) (lf 3557105689) (lf 3557105689)) (node (lf 105785658228184424664121374) (lf 7674521149379438624776) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 7969849213937586257956) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263818) (lf 954857684640038952) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 6912811075) (lf 116555346903124) (lf 6912811075) (lf 6912811075)) (node (lf 925741) (lf 8191264170624869285896) (lf 925741) (lf 925741)) (node (lf 105557411561483) (lf 8781560010671462629438) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 872488965) (lf 963882479503720524) (lf 872488965) (lf 872488965)) (node (lf 126455045701766) (lf 963864884968865836) (lf 126455045701766) (lf 126455045701766)) (node (lf 132506252353741) (lf 1130507970141470742) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293443) (lf 882786895388737556) (lf 3293443) (lf 3293443))) (node (node (lf 647215) (lf 1080990363466727526) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 7896071256936496496698) (lf 7449468967) (lf 7449468967)) (node (lf 123709622509781) (lf 1130534360165761072) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375413) (lf 8191120065332397817882) (lf 3375413) (lf 3375413))) (node (node (lf 47830836371475) (lf 83569998069784) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 8486511185782886891584) (lf 1564735) (lf 1564735)) (node (lf 1585320401054597152) (lf 972852292208558088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 7453340380972290916390) (lf 3416479) (lf 3416479))) (node (node (lf 990878240020267148) (lf 102261695397928) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047159881) (lf 1035947769519194202) (lf 7047159881) (lf 7047159881)) (node (lf 110621361578709332567638062) (lf 6272559594774731063308) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 94567060275244))) (node (node (node (lf 13221666949) (lf 116557293060180) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 8486367063997741006900) (lf 2751766537) (lf 2751766537)) (node (lf 14295916739) (lf 1130525562596212762) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 936831191234117654) (lf 3162383) (lf 3162383))) (node (node (lf 3288604689) (lf 83567715876888) (lf 3288604689) (lf 3288604689)) (node (lf 131954281685136) (lf 8486421110491804434490) (lf 131954281685136) (lf 131954281685136)) (node (lf 12765570287405265141786) (lf 1130534361910591562) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162439) (lf 1044926379994693664) (lf 3162439) (lf 3162439))) (node (node (lf 5972893719) (lf 85770363011100) (lf 5972893719) (lf 5972893719)) (node (lf 4362592289) (lf 1035940071326974024) (lf 4362592289) (lf 4362592289)) (node (lf 61029942616103) (lf 7674593206973476683784) (lf 61029942616103) (lf 61029942616103)) (node (lf 83571943997464) (lf 8560262118987189125158) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 14966579351) (lf 6711476264) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 1130488177992351752) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507191877809) (lf 693631310576697356) (lf 132507191877809) (lf 132507191877809)) (lf 98965107228724))) (node (node (node (lf 79174032212100) (lf 117656804900950) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532266470469812234) (lf 954862083760619572) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 990910679573217476) (lf 1130500274499485732) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3195163) (lf 7453277321781414592534) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 837753098406936600) (lf 12013707411) (lf 12013707411)) (node (lf 417831) (lf 102263037968442) (lf 417831) (lf 417831)) (node (lf 15101304989) (lf 5534689829625983565832) (lf 15101304989) (lf 15101304989)) (node (lf 3539285) (lf 972888576092618784) (lf 3539285) (lf 3539285))) (node (node (lf 118757524684936) (lf 864776897476165660) (lf 118757524684936) (lf 118757524684936)) (node (lf 15235375299) (lf 1080990361923141704) (lf 15235375299) (lf 15235375299)) (node (lf 62129453998121) (lf 8560081958509419560968) (lf 62129453998121) (lf 62129453998121)) (node (lf 864776894657298443) (lf 7674701315354766327856) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 2886000675) (lf 119853479051304) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849541) (lf 1130488178260787212) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 7453223273088327909388) (lf 1859763) (lf 1859763)) (lf 102263910547514)))) (node (node (node (node (lf 1597573) (lf 119855827861576) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 8043618180232095678508) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712209) (lf 1130507970007253012) (lf 1712209) (lf 1712209)) (node (lf 2048220) (lf 8560226075896518934540) (lf 2048220) (lf 2048220))) (node (node (lf 112710479093893) (lf 123153758814219) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768634470564) (lf 1035926877187637300) (lf 96768634470564) (lf 96768634470564)) (node (lf 1108007568553951382) (lf 1130517867088445482) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227943) (lf 882790193923620890) (lf 3227943) (lf 3227943))) (node (node (lf 117110136316053) (lf 7896161310237346398232) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814629418) (lf 963875880085143616) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269373654) (lf 8781325793804024987656) (lf 123160269373654) (lf 123160269373654)) (node (lf 3506539) (lf 8560289139485441769508) (lf 3506539) (lf 3506539))) (node (node (lf 18143888236565) (lf 94565113888808) (lf 18143888236565) (lf 18143888236565)) (node (lf 1468220762757857346) (lf 981902374967394390) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999)) (node (lf 117656804573224) (lf 8191327250706466537534) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 1409392645) (lf 1008918473160097803) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 1008900881242652716) (lf 2751782949) (lf 2751782949)) (node (lf 131956429430988) (lf 1130525562327777302) (lf 131956429430988) (lf 131956429430988)) (node (lf 3383707) (lf 7453232284685629177876) (lf 3383707) (lf 3383707))) (node (node (lf 1302673) (lf 131948912394251) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 864793390150582330) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384921) (lf 1130522266477199422) (lf 14564384921) (lf 14564384921)) (node (lf 3277113) (lf 7453340374375221149722) (lf 3277113) (lf 3277113))) (node (node (lf 7895918115861830975622) (lf 810733698323644444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523358271) (lf 1035933474257403968) (lf 8523358271) (lf 8523358271)) (node (lf 123709958095064) (lf 6272631650169745866760) (lf 123709958095064) (lf 123709958095064)) (node (lf 3441023) (lf 7453367402570055188518) (lf 3441023) (lf 3441023))) (node (node (lf 2214846487) (lf 963875879145439272) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 123152416669792) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108085478) (lf 7453151215494289850380) (lf 16108085478) (lf 16108085478)) (lf 864790088797028363))) (node (node (node (lf 1368199) (lf 1080980467862077524) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 954862082686779444) (lf 7046832169) (lf 7046832169)) (node (lf 14430134419) (lf 137999849668640) (lf 14430134419) (lf 14430134419)) (node (lf 3293455) (lf 6125057705276382412822) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 83569594925080) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 8265105217603160948794) (lf 12550840499) (lf 12550840499)) (node (lf 122610245066907) (lf 1130534362850115672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293511) (lf 909823886718533664) (lf 3293511) (lf 3293511))) (node (node (lf 5972893717) (lf 774704904928591900) (lf 5972893717) (lf 5972893717)) (node (lf 12953567408) (lf 981902372551442504) (lf 12953567408) (lf 12953567408)) (node (lf 131407277777123) (lf 8781397851398063046664) (lf 131407277777123) (lf 131407277777123)) (node (lf 954846689523597323) (lf 7453277332776530870314) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 35736342732825) (lf 954875276826345512) (lf 35736342732825) (lf 35736342732825)) (node (lf 112163810721930) (lf 1130496974085505032) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507124760752) (lf 7231817308207136849932) (lf 132507124760752) (lf 132507124760752)) (lf 918836583665713163))) (node (node (node (lf 106507) (lf 119853479051275) (lf 106507) (lf 106507)) (node (lf 837764100167843978) (lf 8265105214304626065460) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 990910679573102740) (lf 1130525563267301412) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3375389) (lf 7969849206241004863510) (lf 3375389) (lf 3375389))) (node (node (lf 14161207443) (lf 8265006119719660945432) (lf 14161207443) (lf 14161207443)) (node (lf 319511) (lf 963875879145504832) (lf 319511) (lf 319511)) (node (lf 8265136760400524181660) (lf 7969660047360073564168) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359067) (lf 7010510435711887654948) (lf 3359067) (lf 3359067))) (node (node (lf 32437539397651) (lf 85769021095964) (lf 32437539397651) (lf 32437539397651)) (node (lf 55530505183301) (lf 131949851967560) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960523) (lf 7674701293364533772296) (lf 7449960523) (lf 7449960523)) (node (lf 954848888546885643) (lf 7674728336952530599984) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 11476967587) (lf 123152416636968) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301325) (lf 1130496974353940492) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 8191102043237306908684) (lf 8523800679) (lf 8523800679)) (lf 963875882433953856))))))
set_option maxRecDepth 524288 in
private def p31938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ae24583a6a153156c1d050a78c7e42960168280a147161c1b684cd07ad411e0449046a143012c7e9508fa11e02e284fc04b00ed427604982c10c9e426e39a86aea13301240395097811a031284ac72f0cdd2d265a88b4d0b5e2d224e4c9c71396168c4e450938cde1cbc32d509184ba097c5f7508f8cbe0b14846c6390d65422e00383a0a11302040418c4aa10f1ccc3355085810e06740cf80a3009e305a841c03b01a2053c81fc067017240fc3204fd18c363f42840c7230cf5412e30d80bf146d3f461b2834a84d3186c84041498c3609a40a48087209641ec7e8829f210308141404fd1a0f6017c0a4808704d2186c30c8299194e3f441a881d903a208d46718c5b00620f9466b84cd0b0627e283fc553074d41f61a981e69fa3412c83d805f190205247e8825720c22fc283dcc950c360d440ea82ff188541de154861b20f5412e0a482690506186c14d829d194e32dc04182a7209606ec0ec8ce318e2106406b9077192a091483dd04520f30d4c1a55077a09641ce061902ea0b71ccc34e504b829209a414e86318c3628da314c05b00e505260a480c1209d0526607826920e631c4065807f0c62329c1518629209e030c0ec81d503a2338c6218c5b0342412c0a3814f029241da825c4192096416c05c82af046a325283bcc2917e201547fa46299fa200940628c0f04d231c4016905918b606843188ca7054607f464a82af0062032c825807f0c3207640ea83e519c6310c66b841901e2133431450758e6a19da318cc0f04d241cc63880cb209601fc141861b0c320a5c1408c81003a00b401882050082325482c8c5b0342024c326862d0cea18c41a681d903aa0f946718c4319ae03c4266818a8c6341646408269050617cc1a982ef047e303c0208c710196412c03f861d18b606d40d08093127e193c174863118521a2c093814703cd41ce30d82a1054a41be045906ea0e30a94837c1ff05013f46134861b017e0d34164836487f30f9c30c83f907ea333466e840d06d20ea43728ce30a46149c29484811fa141b639986d68dcb10340e480b90cae196c31686350dce1b6c2178503073d18a60c580b90cee1cd432c42698c524154653808318e2412c82780bf018207640ea81d119c6310c62d841902a240ec07882690196034406c8c0f17e2337402380a707ce0fd41fe8cd7199a13341b5818b07a219ec39186e484d303c4041861b0c32416c05c826704d22bdc0c48ae70cea141c316868903d1416e078905aa0d7020c153835b01ae41aa51dc61b147541ae0f390698172419e81f8688a0cb06cc831c16900e941860238076a0bf186c30c905d8112065a81dd03b0342021c607505b8cae196432d862d0c6218d434486770cde07a40c58503027141660e8863ea0af19ac399864092b3079c087868b0ccb1cd433246298c52413c30c85f10bce07640ea8ce31886127c2458a328c532564314858d1491415630d9053811609f2828c3f507c125664ac904e946b18e435049598c3a18642f885e7017e03040ec81d503a2338c62d8c710a22141c266903b19ae0f8424f8959146a06d41fa8540a09f186c1a8504d8d4202e431c865ea08f186c30c90468457186c13e4225844a0074115504b8376186c30c81bd037e316c62190498112411e07d819aa08b0b04821c0b920831ab481fc7330cad40f606d82c10d5a18b432b840d017140ee0ce819f034230a46079039809e028a81bc61b01860d4281ac61b206702fc1a8503180be40be0fe8234947f016c51f502d8bce1842522c475025928fe30d8077017e28ee0718a3786ca0d32518c04d00ed25760268fc491cf037403b473981c60b5231fc61b0c3218f6044819a8c53257430c8a3b148a0cdc51f86290e721cfc31f863d0dde1bec81684a10976131c2608a3711ce28c46388601089e12340a4846aa05b179c3094a3f8c3228ec52285e70a2228dc25d861292bb186451d8a45147e141c67181d912ba0d42815c4b90c25082610382090bf540a61008032a04f07641a750258de611aa811c60b204312fc309501f8c06189a80ec11b20370b7c17850198de21cdc388411f823e0bc280bc44d08d525760ec895d0a494056277861e92bb140451f83370c36291430186270e7218fc387860b0c26128425f88e7145614d429981e1085225747de8a2ca0271a0c379c7310de51bfe37f873b0cfd40461788055044d403e2bd900d8c121842805c7050e2e1b1a804c6ef200f1cec37f50058dde1be639d86f8a0070b3c06250018c0e12ac7ffc13509193ff62528ffb889611a27fcc3331fef022c0ff827a9feb016c07180729fe7016c03c4ff18d3a3fbe39986ac8667186c1994fed8dba3fae391867084070b7c17742018402080c2fd4fe9811a0f927f3c60b0a3d118e07c84629fcb13d42024fe38c1218527f0c02f06e20dcc09782ed0bf53f7e07981289fbb13d42044fdb8c362bda7ecc57d1faf18243094fd580b6038c03b4fd380b601da7e8c39f085e3f3e36b8fcd8e661b9a24ec113043e00ca1eec08d07b9125e24e85eb092d3f2e2238fc9817e148a7e3cbe7099a2fb27dfc08d06de3efa7e2c05b1f87039403b4fc180b6039403a4fbf87e20f727dec4fd0c3d3eee27a861e88b31cec39c41038206065222bc45708b200ca2d3c5a50b4e02e27d0cfa10ab63cea7dcc20504753ede281844f099d) (ReplayFast.packedGroup 6 0x74c61f84190376186c05c90450cae0a0c399822b0d5a30cc163826b0b924084561422da08e074c61f841903a230dc15a8c2d01a205ec3d581bb0182186430d916d0172195c399864d10222fd401b822d226e304407a8199033a025404983e705060f841158c3b18660fac2c38c3d127a310a116d04710222fd401b81d3187e10640e88c37056a30b406881bb22da02e432c87350c5e195c39986890c8219340bd87ab017e030430c861b00ce08b41e48199033a079c049835305060b421e4d047185a030430c802f01d603d41f28015182230ec1e481a50129204682381d3187e10640e88c37056a30b406881bb22da02e432b87330d12190488a8c11007205640338241185e204484c516d810601fc619911785322fd2058c1d10182186430d8305222e3194068814f00ce190432187330e6a195c335864f22d202c415482af19523264115829905020a0c601802d012606740cc516983a231940a781d3198206ec8b48c1f01da122c09c516b882a02e28b4c1d118ca03440e98cc103764454601807f22cf106405c507d99520c1461a4811833a411c0dd8c2f185a41f44085165a12a19e28b1cfdb157d458638586aaa0df17542df4c778c3631dc8378c96a2bb457462d514983fe45228afc05d03ae124409f515d863a329a8adc3e51959456633083a522af1b443704299810e186c14c827ca2ab17542e150c5a18a02e28a9c73522a3196405c4fcd817210d47e68656a29f034462f514d992e0c74654514b811609a28a4c61b01160a5c13f5137829644da8a3d0eb03cd450e0649142982f00dc01c8c1717e6426460e5145817e0b428a1c09300d245068748650a27f0c7413841978112187430c861b05a202fc06f81970c7e03d40dc513d8e7a1b0e39b86c2a277425434651398e461aa2887c63f01ea411c8878c11226f0564616513583a20d32899c6db074144c6049912f8d561c2c32a50f581be0a741685099810e037c14e90ce8c7318e437646378d5600543858636a043411c0e985c3187e18846214bc58036011c0dc8198953702fc06190988f571eac7ed8a4915230cdc1b04a258c3a17c4512493d8bae170a408c61d017e43d416847aba042186c49e8a9b0696313c40887ab0c3217cc30d83131522240c5e282f095372a6c1b09037209e07440ea8c2b05fe40bc62450f5853a06e254dc5f305de2a6a5e2c1130236066254dc93d15231eac30c85e706260c2c4788a910c2612fc2638a851536113c2889125174f1344557c73d0e031cdc380493d918a18645dd87ab0be6179c30d83130616184c49e8aaf097e131c1788ba70a3e2f14089811b0a06066462b5021861e1eaa609c65f017128ee6279047186d1eae30d89b714221eac19b833b225d1eae30d89b70f5a187430c85f3204228ec622904721f6074482c8197185a305400d81b90f5644c4178873d135a1cdc16d86c306411eae3d588e121ea052c5ec4a3ba04228ec4709133209d28ee89a90210f56051c0ad8161226e411c6098bd7009228ec0395137985643ec60846fd8dfa1c5c3a146f18e6e1bc2899c61913f2284430e81d103b244cc62b513582a22384898873d0e6e1b0c30d89b722222842899c5070a2227fc4f884bd0a7d44c650885e70c2612fc26389f1224a27fa810d02118c944be1b089c6a043313c823861b136e28448888a11186e18644fc85e70d921b4c3a2815111c2407c288902113e144b61f28cbaa257186c1405129850232627edc35322523f6a7f7c6a31fde0b02524c61b2255289625b84789443186c5108a4906762892895cabf22530ce41a08b4e9fb70cfc7ed51278b9216f2892c6010a12189a891c1d506a1448617f8c36a23f32ec20b8cc484570224115511da0a6312a88dc2fb1891446602380dd00b642ba823c1cf208d445604486190c36445288bc0890c32186c01b80391806307c88ac0f503560662889c1d1209d444616e83410641443e0a7814b182944362e985c2a217312c2c38c52947702fc51d51099f8e2f5a883c2bb1fa1441630d834aa2072f7c652814f22030eec03750ff80923fca87ec0dd218543ee07a9058a07302fc0609038a1f343e487d8bf3033e2fda87dc1a50342304a87ccc15188a068c5fc50f781ae2fe2870c7330d450a4614890e117fd43d606e8072a1e7012c7f950f1806e0252877c72f0d3d43b611e824717b50a46148828718e943ae34690e98e5e191286fc24721bd429e30d807d0102020c6248c8303a2429a871d0e30c36186409c848106960d4c0f685290a3e122c64850e381d603c487150e78c321204245852719211b0639d86c0a1cb0dbc20450e3a0b231225a4c0d701a62f625a3cb47169216a45a750e1850a2fea86fc03900cd43762ad8c8aa1b71cd432750d98c3618645de8af904d6061486bd043058543562ad8c48a1a716a42d08bbaa1a30384867c0510145433683290c2a1971cd435250c98b462eda863c1bd034202e404a90c58cae1ccc32650c3810e011c05150c18c362bcc2d18aeea0cb017430e9065217f18740238049036d18ee3708639817218ec330462d8d3a1a8431686390c821b7c84550bd8cb602e231ac0b90cae196c31686350c821b6c845d08b00d542ee05c83a10cb642e639786daa16f0a6c13e50b583ee08ca859c0d918c54146043861920a142c60688c62a15f051c03a50ad86da)) (q (ReplayFast.packedGroup 6 0x188418e8af315da14bc2ad8c8ca26732f429783b5085d0f56040841d2266321c8948cbb099a161c1ea51338c36188418e858115ed27d630c861b13ea319288bc6cd03aa169c05886190c36034406980c901aa31146328c6d18e2318c5fc8c6b0532414463089f598d20c742c384cd15cd1b362d3899b016206ec060861b185630c461f80810d9a10648998c33050207fc617824113ea310c15b855b209a034c0649117186927d64cd80b11856169c61f80c10c32186c8998c33050200c41f28c3b099a30c40ff8c2f048210643668081037618742e385c30aa6463c82682a9186a175c6168c3d0a8214bc4fa504da09a08ca899c99b0b4e30fc20c8c310d9a02c4615808103760abc8998c430b8e170c2a9918b04661a84385865f0172463e06980d5186a175c61e518b848e093c61a9155188144ce4cd8c31055e169c61f84190d9a02c46158081037644cc61d84cd0b0e30b406880b90cb21cd435286e307ab09cc2ce83d4a2671b34060861907ca0d9c1b7855b18720ebc1d086df0e161a8412582328b4f266c0eb8c310b4e08c44cd81d71862169c1238c35049e31048aa80b11856076461b8241185e4524619831d0c36463c8c5913315e5463e2f785e70c3615b4577513383ae266c61885a7048e30d41278c4122aa310c0588c2b03b230dc1208c2f229230cc18e8081056a30b406881bb0182186430d918b0b0e168c2d88af1187602e42ec83e50cb630f41b3872f076a44ca8c5c5ef0bce15b22d3c99b03ae076461b8c2d06ae266c0eb8c310d9a076461b82b50b4e08cc2a985c70ab6310a366c0c10c3607c40fb82811865169e4cd81d703b230dc0588c2b186230b40688081056a06ec350869d0e161ccc32f86ad0d9a41f41b182c7149217242d385c318851b360eb899b185a03440588c2b010230c40ec8c37056a06ec350870b0cbe02e434f872f0d9a1a9c32a85ef0bce462c61981f7063a0d1413c85b11886171c8c6c5c30baa15aa8c5c0b103ae30ac0408c2d01a2030430d827d05320a0c8568bf4968f0adc06980b90cae196c399872f0d5a1a7c16382330b9216842a98b469fe30aa42e385c30aa617241198ff1058d266e17f899aa3130a04630518783b231928b4c28304e1266e4cd8c5ea1c7186430d8339067e2baa853c6190c362ccc1a08ab8933702c40dd80c10c3a186430d80d1029e45a40ec82ff1892324420c91870696266c64a90a719060a0414c914900622ff40da8c7307ca068412b8c8b099a2532853d0a7056602e432b865b0e661cbc344866f21c5266e64880c10c3a186c2e185d50596175c649827d191a15041318c830a5e266c4da826b13fd461e7e89168a30b0a0c81c5183848200ec033516985fe45a28c0c5c70af6170a8bfd0e90d6145de078808122ee06228bec0b1189e03c4040814f01a2030430c80690c821ccc315801522f30d9c1f2836d197544a6060861b03e207dc89450f1876a32f487883af197143c60588c4f01e2020409981db029e03440dd80bf22f204e433587330c9a1a248be81e90a5211041f383fd21e2300a8bec0bf0182067c0d08c1f1806013c8bdc3fd014945e630c84810a3e14ec2448cbea2ef186433c86770e5e1cd4337868b027245d60f49171890214a428f516985fa321a8a7c03b04ae019a856c037215944562a985c6a15b0684049508b994e452464050678b8e32da19ec61d0bce17c4041807f010a31845ff8c9d20a2122c24f8541193e14bc435423b85620a9c65440b1a0ce074c0e880b105fa3302058d067016207440dd80c10c32186c11d914f190e317c0a78419222a422c641822b05020a0c016803103fe06641f28c73033a322c042833d0e6a193c0498bfd053232141ac82ab04a6411219ec6590d1602e419e81e6a11702c420c906703a2321c8a7817b0f5606ec04182b10172196c39786db215a322c2c3908b1929445601b803917fa445460c50ad8162106483380c10c320f941b3836f09160e7c1d78c88847710648a5906703a208ec36b86db0dba1ccc39787230c82196c33890ad007645c46328c9922d203440a782b300ce331412d90ab198545ce15c8ca6a2e30bf483350ada0ce074483982fd18f141fe1ac82c68477419c0e890ad05fa030c060861919760f940188367091641fc11d50ada15a419a845d08b0b8d42b606182392117154c8565067816205ec3d581d303a2411c0dd8c31185a30dc61f914b01a210646198083056202e432b865b0e661cbc32086db22e230ec2c38c4320ce422a8b8c0c3018218641f2803106ce0dbc11d8c390aa645be1d783a0a2db154c11b508b8b8e42ac2a98c410776422a89bc52f086943961a982d6a157158c2e35067a08e02c4618914b186605ec3d580c3018218648178235047230bc018825b07ca310461d85630b0e310a1e4cc6f0baa31c2116cc6122923172058c17b0f56074c0e881bb0182186411683050162319466082470482093c117823101a2053c6548c791986452464c808307920d4c83385c3198a10742c380b91976196c1f2872f06ce1b6c85550678baa17646628cbd083a408629788118172419c0f643c9a292326405f80c10c3a186416b90f50baa1764662858719760f8487283e4845b05ec3d581d1208e186c6168c3701a20ad4116836320fa091c1ac83c90fb60d0440b43c9a08e30b40e88c3706b2) (ReplayFast.packedGroup 6 0x1848488a1b22060a1c03190ab0bc21724058914b211206ec8c49101168e3034209905119a9462650d9103050e0a9c03190ab0bc21724058914b211206ec32086450e661cbc32b86b1017241fc2098c0322ff414465d510380c642ac4cd85c9229601846518ca503b2075c1309155193230cc83f917f2205286e03190ab0bc2266c2e480b1229642240dd8a1b054241448c48ca3194a32740ec82610826455486b518980c642ac2f0914b14360a84828899b0b9202c484481bb054e464c0ec918923220d646298413211d464e03190ab0162452c84481bb0b4e334c20990d6a3230a9c03190ab0bc2452c50d82a120a2266c2e480b1211206ec30c861b06c646241ac831d211e0b1455c8abf0d621abc1e6872f0e6a335432286a504c20eec138800500d5286e031899b0b92452c30d910706c645548c4835914360d04513518980c642ac6608cc303ae09841dd8c370586053c359806f0e1619228b7c359063a286a4cdc4190b9202c4031914b211206ec7e8915504ba266a808c5f303fa4044112515584760aac64c50418172435c32b87330d5a41fc64c828518f12d1e8a58ca5054e266e05c86570e661b36356835b058d169e030909080c702c40dd80c10c3a186c2d386cd03aa018c2e185c9168e266c6248c5f190e324420c808101a202e432b87330d5a41041b18c8506b241fc84782610506324c13e85d319061504646831d0a5e2aea820c99b18be03440588c4901022d1c0dd85a71922106405c86570e661b9c03185c30b9245542eb8c93191a14bc1e084349337018c2d380c10c36266c8208c6d01a2462481d8cb306b23fc40f881f722dd462682080630b4e091c1278cb322aa33828b7c281194541065a380630b8e154c05881bb0182186430d916f208231140688419222e0a0401881f107ca41340428c52a22f422462581f7209941068b78b4700c6171c2a985c3037602048209189222e463606980d518c6175c63551898182186c0f881f72311410603185c70bde179c820856f0ad5445e20c904ca0830344040916f13362d1c03185c30b9206ec20c911701720d6482082c6a2df018c2e1859f048e093c1e4903b196a03442e99117081e32ba88bc0b100c644a4040859f0b860f245a381bb0c72445a894cc4d22aa31621e4c3c918c5445e03185c30b9240ec65a85d3195e14bc856c3b5086940ee2e385ef0bce463263bc31d15c5266e5a380630b8e154c36681d50b4e266c0dd8a3b18ca44a4660808101a210648268247049e32a48aa8cc2968f018c2e186cd03aa169c4cd80b10c3a31dc15a82a9055e28ec6328cc1193232a48aa82990bae330c0da8c030a8232f41278b4698ef018c2e186cd03aa169c058861d1892317c6438c9105620aac6418c8522aa0a648a485d7192606d45fe8c730a82323412d8b47834214bc4a740638d9a0754031822d845a0adc15c8c86845b325415a8cc480c7445c36681d50b4e02c40dd80c10c36018c64a8c5b18e233146718419010202e432b87330c8208b4653828103fe32040b09182845b02c462d80810376106405c86590e6a1a9433b80bf0182186418e81f704e20a0c81d8189031a004400184cd19ae0f841f283e706de431c6668c0f075e41443728cdc80c7445c36681d50b4e02c40318c911982315c1168ca3063a106c1168ca303ee02c462b80810376030430c80b90cb2196c39a872f0d4a1b6c13c858719a60f941b3836f0ab60f568b78cca845b02c462b80810376030430c861b050200c40f881ff07ca31fc6698241082e42b2031d1170d9a07540dd8619083a08b41b18063168e020405c865b0e5e1b6c1ea8c7718be321c6458c850c42464a63bd1952322091c1208c76a32b07541b180c10c32186c0f881f322520a0463b862118c232748c9c359099a2cca8c8c41d037602048564b478d9a07541b1841d016206ec060861b1892313c6228c4d1896188412383590502205c0f88b4680c71b340ea822d06c6107405881bb0106018c6248c4f188a31340fb824706b22d1a116c41d222e02c40dd80c10c3208b43d58c492322422488580b907ca196c86a836706de1cbc62886db22dd464605881bb0182186c1408299229207c45fb8c4700fe462e12090ad8ab64132116c41d222e1b340ea81bb0186030430d80810172195c32d865d0e661cbc39186410db61c2403183d5215a317c6328c6918c208b431084cd0502460c28c802d028e12040a050ad883a445c0dd80810172196c39786db00c60f5432c87350dc61b340ea85ef0bce15b48568c8b099a0db4899c57f07ad42b620e81bb010202e432d872f0d3e195c399864d0182186c2ad90a9050209f414c914903e20a0c1198241215a2fea854c6191932327431084cd176d0f5606086190c360f94018836706de0a0464d91331905018e20e91170376020405c865b0e5e1a7c36d86590e6a1b8c35286570e66193436681d5018218642f785e707aa0f841f2856d07ce0d9c854836f20a2462c031918f810232245fe803d03420252031c0810ab642d41d08063075e431c602518b98be319c899c55b22dd42a606086190d9a075420e81bb010202e432c87350d4a1b8c1ea83e506ce196c39786db2266317c63583b5215144ce2d386cd0c3a1504060861903aa10740dd80810172196439a86a50dc60f541f083e70cae1ccc373861b2266))) (q (q (ReplayFast.packedGroup 6 0x2fc06185ef0bce0b5411c85d90ad145de05880632296422456581bb0792440405c865b0e5e1b6c0619176a2f302e432d872f0db60ebc1b49177874245ce2a98238a2db018c8a580b122bb1eac8858c5aa2b7161c1eb5159817e03048bd51038162018c8a58c4b0376440a4c6c063229631840588c4b037618745ff81b503422634651910383ae30cc0a791770672079a4c6c6190c4213344c65101856245ca878cacb079202c4031914b211206ec06180c10c320f841f283f120a20f9c8788ca719360ae485580b8a1e32b2c0588063229642240dd80c3056202e48558c51180a00dc8638c66a157196c39786db06ce00c41d7916d07412b2e1e48063229602c40dd841b083210345138c5b194e05246718cdd20a233140eb8c0f063a31c462181a107ab053c8bb43c98b4a018c8a580b10376030430e86190c36170c85585d707921064209840d19b2327c62a8cdb199e07640eb83bb07c20f946358cbd187a0dbc18e814f198e10248bb8acb033a154484c8c7c879316942e185d70b92171c2a98063215602c48a590890376030430c83c907aa329466d82b1076a02e4833865b08621cbc1f386db07c20e841b68cd487ab0f242e385530162018c8a580c10c320eec1ea90f107420d9c1b683e518d143c684481bb0db61cbc32d80b9056231821eac0c10376018c8a580b12112171c2a983c90776419c2e185c90c3243c488084350a520f5436d86dd0e5e1c8c32d867101720ac46258ca303ae147c6198481029e03c409c43d58c320e941d0848106da147c1ea5101a1e20eec1e485a50b86175c2e385530162018c8a590890376336464f8c5503ae0c741588c3d0c6a053c12d917718fa06740d09099181143c606081bb00c6452c05890890b8e154c1e483bb20ce16942e185d70b9244dc64f82b104c618d2833c6190dd61bb439786d10db619841d080b906ce0db4158905787ca3272808d089189631541588fcd8a5e3f321e4c5a50b86175c2e3855300c642ac058914b211206ec30e85e70c3617c41e487ab189e312c62c8c5503aa07641dd8c450a82127c6158c5704c614bc245863504de2b7a1e4c5a50b86175c2e3855300c642ac2cf82bb037640446618cdb03aa07641da83c91882419c6705011a02240f482b8c64a0e7055409c5057877606ec0ea8c2d02aa098c078848b00de415c09c503da30e31b2808c3bb0b4a170c2eb85c90b8e154c0dd8619202214040ec8a21197a053c078903d07421b5c36e87330e461b9c338843522e204e281ec007002645f2808c3bb0b8e154c808816104c601bc32087330dae0e841b683d4a0230eec2d285c30bae17242e38553037640f40ea901120cf03c450d503d8182186465e852f086a1bac39786db22f20e82808c5a50b86175c2e48c3d0a5e0584131843500de3fb687486ea9437053c7f645a58b4a286c7e88ca89fdb122c09c8fed0749286e031914b0b4a325c0588c4d0c3a186c18e8a1b083632dc2e190ab0bc232d41dd8413195a414463181b51802259e0d0896698df09d42ce83d2879f0ac418e80110026063c1e78278943702c4031914b2112169464b82b1037602e432d872f0db6030430c8a1b196a0eec63783a106ce0db48ad4c6f8aa615548334a1b8cba1c8c36780b10b4a313403181bb215632dc6318a1b1966075c17e8c349437452c64b82b1063a18841ab8344939309841dd86348b4b286c15589c90b86018c85585e10b8e154c2d280b1229642240dd861b188a3184637831d04c20eec31a841318d241441508bf9050e287250dc9c900c6171c2a990ab0b4a02c48a590890376461c6308c6518de31b415381d50776106461680b9091645624e4c5a51fa2319450d806322963f448aa85a5016242240dd861b18e2106c05c865b188a31841b1872f063a2b0c55f86db0b0e272250dc5a51fa20d5463249c98836030430c85af18d20f941b3836f07420ebc63343d58182186466983e506ce0dbc1ea499b851209ca2d5c0632296326405890890182186401d81f5002a09cc1b385a78b0e44b22d2c35b0b4e018c2e18fd106c6266c4e4914b22aa02c484481bb0c32186c2d585a518b6329c8ae916f15722afc150825d208a40f41e68cdd20a2335a2d2c0b100c6452c84481bb0b4916ae0588063229642240dd8cc50b4b169412e90448b4b16942d58b4e9393170c15f82bd143627246624a1b857a0afc30d89af057a0afc2e180b100c6452c4e4915c9337018c2d38fd106c6452c30d899b06b62d445608b4d04d60d0464c499b80c6452c2d385c31fa245541b180b103760d6c844861b211e2d445608b4d0b62457466245a780c6452c061899b0b4e3f441b19155143640bc14f4a278836104c66b4a1b82c2286a510ccc103ae30da50dc5c90162018c8a59089037618748398a1b2022075c0478037036a44041438a21189e30dc87881a12285288630d835922de28848478a270b62316a880c61d0162023c0da81d700c6452c0dd8c4b193230cc0d0835922ee42161a08978a0e700ec12980670c8a1cbc35882c320fe0a1464c501180c6452c05881bb017e286c0eb8b47185e31e46238bfb210a31d418e9176968f41cc0314a1ba02231fa2d3c99b0162018c8a59089037642ac2f08a1b22060a9c1438161168e076467085a718164404828864119a61ccc20990918cae02e25a3c0632156) (ReplayFast.packedGroup 6 0x198405c45ab863a16962c383cf18dd0f5661f84cd18750f2639786328423440483941db8162018c8a5908903760f2456581db18b6312c4c682b30171076e10883c900c6452c30c861b182e0f5457381db03b232646628c250b0e32ea0edc619182e186c1ea8ae715d63f6c56583c90b4a02c4031914b211206ec2f785e703b616cc0a480b90b5e168c8818ae515d22e7c2b480f10bb22b1c1da8c3c87ab305c7ed8211037616ac33881d9230e0f5461b46719fb62b2c1e480b100c6452c84481bb03b6052460280b9056619c40788c32980b16ac60280f1187116ae7ed8acb079206042d581d90ce2305260bcc171fb6084456583c90162018c8a59089037642ac88180b9214616ce30c85e70be2127c0ed85b30291440e7ed82110b4a02c4031914b211206ec05f86570cb21ccc39a86410d1219dc0c5800301e230dc61681d9187e05840f480690a5214bc1dd8c3d088e176462050ab982e3f6c1088acb079202c4031914b211206ec0c38c05017219c4851c1d920e732641598cc48ce3018c8a580b10376030430c81db02920acc6308c331946122c2668c27193a19c41f2872306ce0dbc36e839f075e326a602c2110376186432b865b0e661cbc344866f180a14040ec91871442053c8ba8c26980b196c397866f0cae1ccc3448fdb042202c40dd861b03b6301461c814f20f2079a61ccfdb1596018c06180c10c3230fc2668c3b07ca42ac1b78c389fb7084456583c90162018c8a59089037604cc0ea8a211932331415980b90cb21cd43718c25214632ea612c0b100c6452c8448acb037608441e48cc519320acc05c80c301821864610c3e521560dbc65c4c17830605fc5cfc5ab03b20f242d5814903aa018c8a586190bce17c424f8c150b670acc6198ca309162e742d98b9e982b16ac0ea85a500c606741088acb0162452c84481bb0172195c32d87330e5e19043378c0503423054613848b1816426463f8257210530565fa81612132453c6174c05837640f4616848b20e516ae0ce821115960f242d280b100c6452c84481bb1932331463282b3033e068405c8c1f1806196484c90390e6a31e4141862f0d4a16aa108cacb079202c4031914b211206ec88080b90422263656583c900c602c406180c10c3245b41f290ab06de3142108c2110162018c8a59089159606ec1e491010172197439187090cae1ccc344898d182a329c64f8c61180a440c65186210a5e145a60ac98d042202c4031914b21122b2c0dd83c9220202e432c87350d4a19dc2d280bf01860c740c48011001e09c4141917707760ed466d82390af60b52602c98d042202c4031914b21122b2c0dd83c9220202e432b87330dce1a240608619193e31841da9103194613342978c9d085e2d1e1f383e0931b02c4031914b21122b2c0dd83c9220202e432c87350d4a19dc05f80c3018206744c68b4721f2301418e9179031e003c077827118420a0c02980a2980b31840cf8c1a968f26340ce82110162018c8a59089159606ec1e491010172196439a86a50cee02fc0608c15063a2d1c0c78c250022003c60282710506028c8bb83b5181130560ce82110162018c8a59089159606ec1e491010172195c39986e70c82169405f80c1193e31841da81a117fe426402780a518ea0f9c01d842f03c201a24c6c19d0162018c8a59089159606ec1e491010172196439a86a50b4a0aec0c18b47184a2634002803b182e31d45fd918504e1263610880b100c6452c8448acb03760f2488080b90cae1ccc320861d131a14a42a081d722663f6c6358c2d182a0ed40a580689fb7067c7ed8c10a267084430e898d0a82075c2948063229602c484483c922022b2c0dd80b90cb21cd43528183168e30940ce86570e661b9c05f80c1180a44cc7ed8c6b17f20ed405290f187ce10ba7edc2110162018c8a59089159606ec1e491010172195c39986890c82053c03481ed076a3f6c66e8581193d2636031914b016242241e49101159606ec05c86590e6a1a940c1865b0e5e2d1c6128181033a19bc30c898d03ae147c24090f122b230b460a9169829604e28acc19f184e3042878c0b100c6452c84481bb2266309c5fc8c6121e23172899cc3317ea30bc878d03903ea45a2613c14f027130960d08c6118ba07d41458270931b0f2456580b100c6452c84481bb220202e41088183168e06040ce86590e6a1a9431783370186030430e86190be2076c4c6819f034230940798c05226643c46138477070e0f94019840503e240e400a828306da09c464e4c2781e617cc177812e984b186c6128c29184e14bc3108aeca26717cc079816b180a0bbc09350f1817e030430c83e1014a301c2668c0a980b018c8a583c922022b2c05890890376030c02b804f22f230124c6c06322960f248808337159602c484481bb0186030430c8c7118c231b48bc89f518ce0dbc1f242118162018c8a59089159606ec1e491010172196439a86e30cae1ccc34490f122da45ec6538c9d06da31844c682112206328c266913284230db432c87350dc618bc32b87330daa190456585a50162018c8a59089017e03040ce819f2132306c63a804f007645640528c9b07ce0ebc1e8838500d606041088014a2f70f24878916d0162018c8a59089159606ec88080b90cb21cd4352831d22fa09c4141917aa2fb018c06181f1046945ee1e480630b4a)) (q (ReplayFast.packedGroup 6 0xc41f25103806e025a5e6c6210132106404081c9066e08b405c865f0e161c942f385ef0ada320c2ad8bcd2147162c2dc5073811a020403186190c36329c13e8281050600c40ff83e319020f9c1fc803b012e303a63ec35506891fde8518099099a335c031861b20e63f6c64e861b063a18843fb87f3018a039c63e50ab99ae17bc2f3861b215541ce04c84cd19ae10640e4808120e6034c0648cad0532301a855c56d21ba2bca851c4cd199e035404c8cd70832072404080630c3641cc64e8fdb19ae0c743109077999e187430d854118d214bc57650738c36022c1348281191607c40ff82b718f6090486e904c84c30bec645409980c618641308099011a0f841f283e706ce0dbc66583af19c2255466c5041a1d21a9a4aac08d0c320f9401389550b85338620680d50b86171c2e4855308623f3c04d409981320984669808100c6170c2eb85d31966193c6708ca320820a9c2e385531283034c20989c8813309846698cd908160264651904104c2334c031861b1282251a82bc40b06da026a4a0c5c70aa6102c06a8081056202e432c865b0e6a1cbc33b86a50db60f3c04dc3b5074102662e185c904c2336406a809b0102018c30d808b04d209f41408c91050600940ff80c518fe0b341208cb3054a0aa486b809902fa2502825cc17198141060de8c6c8163186c1348281192207fc15a80b118fd40f606980c91801309636d869f07420ebc6448cab03ee091c1194ac98dce10c2359c1f704db091c8264261899a072404080630c3609b456485c30b92175c2e9864f0f6a32ec64e8cad19aa0d3406982a704c20d4c16386b30e16197c8b347b58c321ed2564c09b0c3a1864612808d07ca0dbc2a08ac918730ed41d78cc69593186c5698507159130961368c24982f018c82746e5a06e400a136c4cd0136018c30c826d083e170c2e385d70ba6154c32786e50f1e1ed604683e5004e25523c7c0630b86175c32785d30c3632b463e8cd504c21ed43c780c48f6b32b430d87b48dcb0724040898d0c6e329420c80c905562722327c61b01160a040128c3884db0cdc031861d0c3209b413282b10c9e02341f083e50b86171c1f38031004e007c1b3836f0b92031420480c70dc9193e13682b1182d09b626681c901021864136864f011a009c1f247b5810e301c15082870f6931f66568c9d066e186c0708c6906c631be60382a118cf0a1c8b749558c3202344aa83e09873186c045827d050203140ff8c668dcb027406f85e10ac6089c0e4808108321b9463e8c8d18d632bc1209040982f13340e48081199e035420780b90cae196c399872f0dce1b6c2e185c70b92154c602c40f01aa0ed421a85030749286e1cf806912ff12040a3813e8c9f0724602426d8c3632740458269050207c40ff8c388137061404d80630c36251c30d831d0c9e328c01280210501026e04d80630c32170c637808d07c20f9421d8187804e031204dcc6f011a18641f0861d07ca0dbc2048367004e0f9c62e8c1704da061c0c280630b8e03142a980df0136286c4bf8cbd220e32ba50dcc61193e30cc20c83b5143531be60b8c25899a40f260bc4cd0c32186c18e8c17004a0084013828120ad09b60c280630c360174136864f128f0d44660464f8102018c30d831d1946022c134827d18ba0a046488cd303e207fc15a8c7f0482193c6378cd88c9f03542058c2484db017460b84cd030e060c0c2808100c6186420c89472096107c82789f51976032401b808d07c20f941f38367012a1944327872f0e6a18cc32c801504da02e2825c1850306133402e8c170832251c266903d011a18641f0861d07ca0dbc204836707ce017403180c501be026c4bf904b197925fe0c183b50dca09bc4bf503d80c6186c7edc3511975251e02e80630c32251c60a8c9d011a0f842e18955887603124a3c05d00c6187430c8947011a0f8462e83e519320dbc20480c501be412a4a3c08102f6018c30e861b193a32ec667808b04d209f41a680d519160a0c1259077195a0a6416581b5080a25542a0894f0856251a637c5c3018a175c633c0e10549317630d808b050200c430c83e49873333c6458c7b01aa103c15a8241184b171c2a9904c982f0c740c28c05883213340408619180a107c60a8c9d18c2263404683e101a200dc1f390c7055618dc2e14c158bde179c04582690b86171c2e9856a980b1064266808100c6187430c861b03b602341f083e507ce00c41b3836f0812023c60286e505022632372c08101aa0ed43724c058c360aac062828101be325a0edc61b18d2327466780d1011609a414083b5191607fc15a8c7b016302e4120803b0cb643a403540638162076c06980c901aa018c6268bf718aa414449e916c973f338c2458c4296d3302c8288cd89597303c8288cdc93eb330465e8c03099a45fa4c6cca317fe327c2669051193918de64b85d7193d018e0ed80d501920344031914b0c3231845fc8c6b20a231a44c68c710b0e18dc19b903d099a2da403289f88c6f076c06880c917f20354635905118d2018c8a58c61131a31c42c386190c36319431b831d06d62b9c63383c707fa2b6231bc1db01a203245fc80d518d641446348063229631844c68c710b0e02bc0589089018631944fa831d18da075c61680f10c6e40bc62e4637807607d431b8278931b076c068918d0b8519c618e818e8b67) (ReplayFast.packedGroup 6 0x320c0318af58c320db4511c55b131b0e9c134c4810a4d02c604c80b1144e329c0458269192a0cdc11681c7010202e432b87330c8218d465b824700c618644c683b9076a337c66e89f58a76148a4c6c08b0c3601ac01b803b181e42dc64046358cae1ccc3208ca7011609a464a80630c36422c8c18281028e00940168305027a310a058c1c70102018c30c85230a5218d48a585c30b8e1fb42e485630162329436b86db07761ccc39786e70cb610d405c82ab0c6d18d681d87250c6a1fb6209840d193a3054667472585560ad46424635838e020405c865b0e5e1b6c05845b799060c1461942938502091c0f88232816318640318527090202c41b69115074d076e64f853b194102c664e8c1503b5026604c85b7052602c482583e38c6a02040e3831d07c518d606480d516d10f8e67182b30e4a186420d808d0172195c32d87330e5e193432086db0fda0f8c6598635128e33648288c251815251e30d841f0b9e177c57c85af15e918d605c865b0e5e1b6c32c87350d4a18d41d0825300260da463f8271199607f402c8283044d0f8e3928ce308360acc05c86570e66190432d872f0db61fb402f86590e6a1a943738063030e33641f1917301350f8e159808d0c320d9c00983e304f20f9c8ac85a308611fb6671841b00c617bc2f3861b192215b42ad87ed07420e941828007090230fc03487f7828e050a058c0990b6e338c149841b011a0204651826919220adc2ad87f7182e33040e380b08fef263414940b1811a09a46488725016218d41238cb28e4b18641d783b519963efc66c40b1811a018c0588187076a3362149c5b70526034463646cf8aaa2bba2e5cc9119c617bc2f3861b0b7715b42d5c55b15dd0a4e2db8cd300c6186c4a380990b6e338c20b8081038e0ae405c86590e6a19dc35286e30526452c2d58ca28b7309e40078188852702642db8ce3082e02040e382b90172196439a86a519220a4c6518587063a07dc13c42938b6e324404c8ce3082e02040e382b9017216e465982470b96022c15c861b21ae0a0c13f81ff052631fa2dcc08b0cb21cd431786570e6619342db80810c360a6413e828118160a0c0f883c7806e440c04983c70303060400a45b78132018c3fb8bcd0b7616e42db80d1019203544fa87f31fa116de5e680990fee16ec2dc81490566023420c81c90102186405c86570cb6197c399872f0e16193437386db0e4a1b3c7e88ca90b6e30944fa45b7a2de173c51185b68d9f026420c808103922f343fb85bb0b72052415980b90cb61cbc36d86570e661b9c031861b030e1b3c8ba861b22de2bdc511c08d0c320ed451185a12145288e1da808d0c3240ba367c063030e02040e482b30172195c39986890c36060c3678cbd069a1fcc1a9917e8d9f02e432b87330d121b9c32d872f0db61b3c0468619076a288c63e90a3886a10c428183e7073e0d9c1f14c7d8b422df2511c0b90cae1ccc34486e70cb61cbc36d86cf0cbe1c2c39290a28d9f018c0c3861b0a0e45bc65e834d0fe60d4c0f545b98392020418e805f011a018c2dc80c7018916e615882650c321064031861b0172195c32d865d0e661cbc39186e70db61b3c2dc8c7d0c420d1486c90f120a23efc3da82a115f2288c15f8cab075e2b4a878c355195d436630d8af70c32023420c841f0bbe2be42d083b5205f026c1d283670a0643c41f14c7d88320ac405c865d0e461b3c32d872f0db6195c39986e70c9a32dc817916f18f940be0468619159630961438b47220516e620c80b90cbe1c2c392865d0e461b3c02f8c250c420d141a9917300be16e42e482d701be40bc15182d2984b018c0c3841900be33748b980b90cb61cbc36d808d0c32026c1b383e48b771fdc03185bb01a2034c06a916d0fe7061c63545bb979a02643f98149056618643fb808d0832072404080b90cae196c399872f0c9a1b9c8bb917d0b7645ec8288fbf07c20f941f38367184a156c8c78c5e8b77106404081c902920acc05c865f0e161c9432d872f0db6195c39986e721b2156c602858b0b75436620f85df02920acc0408c850b9e2f3c12e90d8a2fb1b6c159808d00c61864283916f22f63efc3da83e107ca009c1b380c5184a10e42d785a9178545de04c8419010207245e687f302920acc05c865b0e5e1b6c32b87330dce179c3fb85ef0ada018c30d818722f645bc8be8af315ee16848bb517d8102072415980b90cae1ccc344818322fa4616031861b190e0d341a98c5f22ff05840f3517d8cbe1c2c39282b30ab6428a0c3c08d0c32061a8bdc0630c3645d61a88cbc8fe702643fb8bcd063a45d4310861b15ee179c2f7856d15e6168457c80630f6a177c310861b15ee179c30c85ef0ada2bcc2d08af90fe60234031861d07c20f9406287b522f30dbc06f8408a2ef156c1da913718bd45d617d8c94830f039c0c383e4a2df0ed404686190a22141c1cf842f06ce0f9c1f14cc586a232625e6cbcd18ba1fda0a4c14919892f365e68c17193145b681e9051195d453e64a8cb7199a091c01e83af00d52f363fb8099131a453c5e651598c362b4a8a7d14b083202040e491010172197c3858725194e188485191338aa608e602f8238a147428c2dd498d811a018c30d80c7019203544c6828120e700940624bcd81320cdc11686190fee023420c81c90102186c05c86570e6619348398bcd0502)))) (q (q (q (ReplayFast.packedGroup 6 0xdb46688cce8cc332f429d8cbe8b5b0f6c0be80990c32018c2938481010216b405c86570cb61ccc39786410db60e7c1b3800706da33440358cad048e322a2d6c1bd030a318c2f785e70c36170c2e3856b0ba626c41238c8c87b705f430c809900c6148c2948527090202c4040840d076a0f6c8a58a1d02923f4464c8ca90566173c21a86eb0dda1cbc36886db0cc20e9405c8185128d0f6e1da840d02fa186404c80630a4614a42938481016202042d6814915b21b940c280b918120f6a372c5e70bde15b45788cca8b5b0ed450e417d8c32026403185230a4e02c4040861b02fa326c2d686e50292289c3ac82b3198a02e47ed858715b5331630d81bd06a2319256dc36d00be1204031861d0cb2196c39a872f0dc61b6c1e9839f074e0f9c1d78553046e007401580311596039c2a28cc7159f12dc1c64759a296186c66246e580c6187430d85c30bae175465e8c6b0a8a336c1a684bd07761b940b087588b5b018c30c80990a46326c058861b1fb602c404c861900c6149c24085230a5205f41da8a1d02921034040861b06da0e7c36b86db0e661cbc373865b086a10bc1f583cb0b5a02e40c28ace8b5b452c15985ad17fe231406f8aca943b10342e185c70b921fce2a98cc882fb02c404c808100c640ec0a4841b15b6333451186db0e5e196c05c81bd02fa1fcc634417d816240ec0a4841b0102018c56d8ccd0132288c36d872f0cb602e40be8185037a1b5c399864d02f6187430d83c3143a16940478037012a0f2c0da896e9447106c30c80630a4e12042918a2306ce0db466890dd16d20e92668c6191fd1333615982b7045a320c646808b01ce328681b80c49447106c30c80630a4e1204291839f074e0ee42ad8a2295b702c481d81490836186404c80630a4614a4293848101020ed456d83db1942156c66682b3017206f462f4ca18132186403185270902148c29480b1207605241da8adb07b6106c2f385ef0ada02041d28ccb0dae06140c1873301721a246504ccd8c32186c86e855b011a0f9464180310501332e20d90c119930e947e7843487b7106c30c86570cb61ccc39786e70db610bc1cf83a507ce0d9c1ed90dc95b70ed4058903b0292106c2f385ef0ada186404c80630a4614a4293848101020db41cf86d70db61ccc39786890dce196c21a842f07962b6c0c281830172328615b918495b7172430d8af70b522b6a505ca091416168c5064c098cb61cbc36d86570e661b9c1da861906da415c1cf855b0902321428f85cf15f12bc62ad894719092b6e30d90c115e12b6615682b719092b5e30e808f07d6101430d8ad915b616bc56b4ad1860a30b2058c0b101a2032406a8bf9010e034c63185a5063a031c0318acb143a41446354acb80be031250ec5ef0bce186c81d856d18d231c462f85870b551696630829917f10fe66048299193d09a633b86a50dc616920c0c59104e102c60c086190132018c134852301620c74158841b081a0fe415f8c9b12cf25541e7c3cf0b850afe046861907ca0dbc031852307c20c7413283370c3640ec56590510a7610dc150836312ce30045688a1d057e2aca600c3b9075e33224b3c61d02f606d430d8cab1802318c1d7896695970bec64643f9811a18641f2836f00c60f84040817b0c3a186c66683f915960ebc63881b512cd060630c809900c609a42918527090202341f2836f06ce0f841f380b10562071c04080b90cae196c399872f0dce1b6c0c04c9b811a18641f2836f004e0f840c380c501be3f720c0c181073e0ee41d78cc90a76331a134c0b1179a09a2647c439018932261828c9497f70d6455f4bcd863a104c2068a270f1e333a2c0c06f21d607b2134c0b1056202040e380b90cb61cbc36d86590e6a1b8c3528677063a0264031861904d21694293852309022da42c0839e96d30ee41da8cd10a76333a2c0c6a50102004c2c0827895f314a421a45a5863a0ac40e380810b490f3e2e385630bc109a605882b10102071c05c86570e661b9c18e809900c618641348cd70b861e3c29185c9199e14a4856426981620ac404081c70172196c39786db0cb21cd4352867701320f3c1348692948b0ee466f426980c618641da8269073d1a4e03186190a4e148c240839f074e0ee42a985c719ba14ec66f41818c320ed41cf9171085d02c60e380990102186430d80b1011a0f9401881810502076e031841b081a329c4aa8c9e8303186404683e50062186c140861900c6148c294808d07ca0dbc1b383e107ce326c0ed83af0dae1b6c399872f0dce196c21780b9193e255488040b18162106c05882b9038e026404080b90cb61cbc36d81810527452c64e914b06da076e03186190a4e148c240839f07720ed40ed418181620ae40e3809915f2060404582b90102071c05c865b0e5e1a7c30d8693191643741498cac8d27020405c836d078e1a4c6424a23991e14ec64646938116196439a862f0cae1ccc34986410102186c13e82810506007401681f103fe31cc01d8253002a019c10c806b01de051c17383b9075e30646478a4519110f1e1b680b90cb61cbc36d80630c32288a0c0c08b0c36452414c827d05020a0c0f880810172196439a862f0cae1ccc32683c70076462c6458bfd06da06021e3c6590e6a18bc32b87330c9a020463d83c717f506060c0809295f30ae404081c70172196c39786db193a) (ReplayFast.packedGroup 6 0x2b744448431168e32ea15ec6e50fee452c10880810172196439a86a50cee195c39986e70c8202640c0841f0bbe18dc1da8063143a0c7415e4a1d8c32329c2e78bbd086a1884294852319451fde20f81810dca177c04c80810bde179c116856d0fee02e40e381490c6232a23fbc5e70bde15b420f85df076a018c30c86570cb61ccc39786410db62ea4240852712fe18c45cf805d0fed18c62e786308fef12040318c95173e091c3fb806e92ff179c2f7856d0c3232a46428cb7196618842ad8bb68dcb0ed420f8181013218641e789d304ba092c64246938102060411d80b90cb61cbc36d86590e6a19dc32b87330c82099404c80630c32186c8a687e5031e03ac008800301e20e7c034897f186919c604080b90cb21cd433b86570e661ab43208099190632641238af100d6154c00185bd031e172419c82c6857b026404086190c36063c5748003001e01ac15e82708c6f186430d914d196e2b9c57586358b462ba2318c619177a2ee42d78bb487af32a41498cb68303018c0c0840d082610641ce8187127a289a1cec61919b2333c64d85228303018c1ce81808527186430d831d0c422baa0c0c0630c360d441eb81812296026404080630c3218dc10880b90cb2196c39a872f0dc61b6c31a86310ce20f8c2918c9b05262da41b68add0d2518c6040818122960f5c31b82110172017c04c80630c32186c318831d15d61fa431080c501ce337231bc2bb0b86171c49e85d50c6e154c65e86e519b60ac41dd90ba8c6b326465e8149030e2b7465d463187ae06048a5809900c6186431a8c9f0c42061c5dd857f19390f5e031839d00c6186c1a881812296026404080630c320ed431883d7042202e432c87350dc619c464c814919822b742918c9b197519c632d872f0db6196439a86e30cee06048a580990102018c30c83e30a4e148c2408c9b073e0a4c008867087c702640408ce319460f8c56e8cd287af0ed40c0914b10fa0f5c660487d876a018c30c85270a4612042948a1c87af026430c861b07ae328a318c1812296017c04c80810c3221f410880b90cb21cd437186311932052456e8cbb011a3082318c65d0e461c2428081812296026430c861b0c6218845758517063a14bc630487d876a06048a580990102170c2e4887d173a319241ec3eb10792e76280826f1f9921f60c085c70aa6170c2e4914b0a020ed420f80990102187430c861b0a8221f41eb8c6090fb1864297913710fa419a56ec36d22b529165dd888f975614245ce48838c32186c5758ae30a122b721cec1c719890a4e32d872f0db60a4a1a1c1c703923302137c41f0c3a14bc2a086190c362b8c5d78bab04de0d0c64c418180c6186c1a8839d030232f4073809900c624f42d6c149190e18642f785e70ab615b44408883018906061ce81812076018c20d8a27030e33720c0c1c7073a02040c0903b045a02e432d872f0db6288c30c80630a4e12042918cdd0a7629142d64181873a02640318619207606046488c8d192a1884073888b111e03120c0c1c7010240ec1168181017131de66c8ca301ce32820c0c22d0132018c30c85ef0bce186c2b681810ab622045d98ae5176e0c7431085a319462b6c5da41818cb21cd435280990102186430d8635063a07dc0c08ae68a33188428c8bb707362daa1cec40d18ee321c1ce809900c6186429385232076120429481490c3217bc2f383b51752156c2b686d7176e2ecc39985a30dce10d2663c7350dc531de206839d207608b463b4ca18116031263bc61900c6149c240903b0102071c05c865b0e5e1b6c5d44c09811a0f825d4c3b50b592bc605c86570e661904035800520992b6e30d808b04fa2b6616680c48a33188428c439d8132020430c85ef0bce10341da903b045a15b41ce8cc1190e05240e4855b01722edc5d986570cb6168c399872f0dce1b6c21a85090b590e7681d822d081a02040e3839d01711b86641829917f90f5e18e8ac6873b10341da903b0cb61cbc36d85ad0cb21cd437186770cae1ccc3738641038e179c2f7856d01321864318839d011a0f841f283e706ce10c4869809a873b107c30e8541076a103404c8081073a026c86e855b07ae324462f85a1226d18c620f861d0a82026430c861b19c631c431a852f18ed0e7604c80810c32001c008836d073a01a40c58c6903c22ea22d6c39f074a0d9c1b68cd121ba335a058cc030532326204cc0630162026406380d1019231945fc808719410f6e031863082fb02e484981388133026430c80630a4e120429180b1010205f41ed85ad0dc205247e8841b1952198463282ad077206f40b180b90cae196c399872f0c821b6c3dac0690eb3001c1cf46e180c602c404085c30b8e1d642a985630bc22554662904f195208ec6618941197516b61ed817d0162026404085ad0292106c5118ad90db61cbc32d80b9037a3f4463245ad87b605f430c809900c6148c4a385ad08261b841d78b69011a0f941b785c30f6a331a370c17d07b6026430c80630a4e1204058894700c617bc2f3861b0b86171c2e485530ad6174c65e8c8d195e1b941a6824707460d4c37049478bde179c2e185c70ad6174c64682a9195d16b61ed817d0132186403185270902148c05885ef0bce186c2d683b90cc20d342e185c706a617242a9856b0ba61b946468caf074e091c370c6e1058e1b4435a46e586ce)) (q (ReplayFast.packedGroup 6 0xf5c06a8a270132316c6248c530ab606021ebc61d0c32186c1eb45b1813245720c3c0990f56018c62a8c5b030e442a21dcc8918850f6e0e58c4318760b362c38c3283b7329c2ad8c82832f0264031861d0c32186c21d893d0132018c30e86190c360f6c0ed893d01320b342e1893d07f210341da903b10fa065a166c61d0c320224043808d17ee101441e8c52832f02640e6914b00be17241fc80631596400c166819718ae404462245a5891645a228cc2b51905076e04c80630c3a186430d81db08770f5c62741db927a0264031861d0c32186c0ed83db98aa0f5e044905f0336008c07a83d70189076e49e83f90b8617242e3855307b60ac404180990c3210341da887d039a02e40ed86570cb61ccc39786e70db630142188c5719a60f9c04483e087f3034406a8c6a87b70264031861d0c32186c81d914b1896022482f819b01ea2b2c1ebc0df03710e761cf82bda0da190215cc09900c6186430d8c4f19320224852819a83b702643d583cb03b507360e581cd187e411c62b41db810a0ed40c080b90aa6195c2df87330b922b220c0c0850c76415a04ccc17073a018c04c818101a6032406a81db057a031c30c82b91806052404390511976161c44280c4878b321c0a486190bde179c2b6855b17650ae630c80630302031c30d8099073a0c743f482b8873b060406990b10302032406885a4857f18642f785e70ab615b44408bb70c4231da15ec6190c3632bc65e8cdd07f20c741498ae70b0e0e720edc06303b624f40c080d501a60f5c654831d0c36026430c80c7207a021c15cc7e50189076e0c080d50192034c04c86190c3632bc65e83f9063a26cc0c080990c32186c0328ac6830306041ed82b90302026430c861b03b60af428c82bf063a2b9c57585b106c631c41ac8ab8857f0ae415e841b02910af60ed82b900c619c415e805f12aa0afc2098cba857f170c03189550132186430d831d0f1e2b9c3f483c5018a10ec56a42bd8ce2193c0ed82b9013205ec031861d0c32104c20c82bd198232ec2918c6520a23efc29d81b5180630040d0897c857b0ae420c8413057a060404c831d0d260afc5e6469384ca186430d8cd320a20a846058287143d19c60ed82bd197a060415c83cf057a104c20c8ccf057e3362327c1811952026431bc3630c6b438c85341db8572060404c81db0a32106c0a4836318e218c61ac90a68a33106c65b41db85720f8c0ed87ec87c731743f643d787ae32ba15cc18107b618dc31882bd0ce2020415c81810a32452c8aa80b90cb21cd437186570e66193404c861907c632f40a48add197602348288c2518050f8e31b8631057a19c404082b9030214648a591550172196c39786db0cb21cd437186a50cee026403186190c360c745738aeb0fd2063c0c68011001e03bc0ce827105060a1c14286350c9e0a4c2d7898d07c5193e6148c0f1902015432746358c3618645758ae70bbe18d466e46378c6219c404082b9030214648a591550172195c39986ad0132329c64c91550c320d7c1aa825d165e2ccc2d182c68c6319c404082b9030214648a591550172196439a86a50cee18c431b85c70aa6158c4e48cc28c6f017c0c080990102018c30c861b063a1fa40c7800f04e20a1c1e789550b8e03143c785530ac603844a08c0c8c63452c2e385530ac627246524519857a19c40408637045a02e432d872f0d3e196439a86a50cee195c39986410572060404c86310a321a4c18e8c870292091c2ad90b48d27179c2f7856d0302026404086190c362b9c57587e9031e0634572800f01de06742d782711852453c141828700ae303c327c0e1014514662f386370bde15b411686710572026404086190c3614646438c990292091c045855b176641345db81f10b4609fc14190d68a33026415e86370bce17bc2b68671010208b405c865d0e461c2432d872f0db618643278c9514461464648464f8132060415e86370c62179c2f7856d00c6193c30c861b194e156c5728341176d18c62f385ef0ada186464685df19ba156c3188bb48c6f18dc338c1c7037a319231bc6370ce2060411d82b90132020430c861b0172196439a86770d4a1a4c643831d0fd2063c0c6800f033a09c41418287050a2ff48688c728d27196c397869f0cae1ccc3568247216a154c2ac85bd0b92174c16390e3198519c60c082bd0132186430d8cbd063a0d7c8718ab88c6f0ae415e81810c6e30544a38c99038e19c41dd910d194918de15c82bd0c36323464f8cbd056a022c13e81c7050618da15cc2b903020f6a1ebc64f192d0ae60c08ca9038e02043fb8cb7057202e432d872f0db6196439a86e3057a32bc04c80630c3222248a58c970d260f5c1dc83e313ea32c2444ccb7144625fa3fbc1811952071c15e8caf0fee452c64b85c30d26174c1dd8cb48fef060465481c701021c9405c86590e6a19dc0c08ca9038e0af465780990102305464b914d0d26063c0c683b9075e03ac07780f1033a32c46558c1d186a05ac02b847502510af620682bc8fe7322c372c305187518de0408099048e438c82242bd83023f4415e4631a1922eca15ec41f03021b942ef83b50132018c30c87f7229618dc15e81c70686052429385230b9e18c424085290fe50af637287f72296084404c8181083e177c31b83b50102186405c86570cb21ccc39a86e70dc60af40a48c990b9e) (ReplayFast.packedGroup 6 0x71c65d8c87193205242c3856d078a156c0c28aee830f061c28b82fb07c9145e8908c8687f30cfc4b243e585fa30c21f0c61b060a310c16685aa870b018c5ee830517a90ae61c28c52830f061c81d82b922b90f5e671861d07ad0ae62f385ef0ada0ae4071861b07ca32ec64381490b5a156c2c383e087cb179c2f7856d01c6017430d831d07ca322c66b855b0fde03121f2c31d0bce17bc2b6861d0c32186c1e385230a4e12442a282bf07ca161c577855b0aaa324a1f2c5e70bde15b430d8c9519be33941db855915990f1e18e861b078e161c57b86210b950f1e2f385ef0ada187467184cd078e0afc1ebc54107ae33721f0caef030641944c7426981b2454c13443d78c32186c18e829315c614bc63843c78c32186c18e829315ca32542ac8ce4857f17642be42b980c617bc2f3861b17ba2f8c5f38bf1063a161c2dd426d999e036463441db997a036463241cd80c62f6406c8be8832f329c2f785e70ada076c8544187993a40ec653841700c62f7c0718c4b00ba061c8448c61032e02e40658bff0397021c0624197994e105c30c865b0e5e1b6c0cb852709020db40ed83a6832f1974391870918c2329c20b8c831932328c31084cd0a2e14bc15f4187830e0ac41578c86830f146464c414b899a0bec6484099899a18d2031cc170132018c30c861b032e313c044819b005e44b404c8197189e186430d808900c6066c011802d029608d4643414b8132065c51d814b037e31920a5c187032e32a404c8a3b189e186430d808900c6066c07a8c1f02960f5c86f86410e6619ac32b82a9010a03ac05c8139082a12042938cc0832f061c04c8063032e073402f914b0476259c13681c10396411c622426d8c320234031861b04da0ae41e343db8b9e10c21e3c09900c618646268c2b2112316c069841b0172196c39786db19a20d9c1b78c51075e0e7c240848b0a4e315a136c09900c6411c626908918b6034c20d80b90cae196c399872f0c821b6c668802f06ce0dbc628803d075e286a0e6c619032e061c04c806304da02b405a81cd0a4e33440e5848106ce0dbc823849118a231346248c01007a091c1ce806a84db061c0cb8619011a018c30d826d0573066c01783e484db1c94136809918b6313462490d50836034c1238cd106de31441d78af10c5a002e005823284db02640318c5d19a200bc1b7863f18a231346249089189600f41d780d3048e01ac32087330cae1a7405c90b5081a154c2ac8c550b7a174c62c41978572061c04c87ab032e452c2d8904707ae0f6c2d886190c360224031819b01ea411c8808a2704da0f1c64e8c3b1846020c01c814b0172195c399864100d22da429143c78c32186c0448063033603ac823910101321eac04282cd0172196c397866f0a4e1204887813884db16c430c861b0112018c0cd80f501d6411c51380990f5609b404280b90cb61cbc33782cd078e161c5cf916918510f1e60d85a519450b361668c4284db327461d8c2319a6020c0a5848b02f908ae6568c970b0e32da0cbc3f9208e072c0c382b9045a0fe430c80630bce411c1eb8a270be2065c2938523093614ec25e910f0c9e0ed45b48cdd191a02141e34197857208b40c383f90112411c1eb86190c36018c0cd80eb01ea289c2b580b90cb61cbc33783e10572061c11683f9208e15ac1eb8a27032e41f4115828304d915ae2f885e7093e17bc2b6808519ae30ec66990dd091621c2136c2470bce17bc2b68671208a435c2ad83392181065e1fc904707ae289c0cb85b70ce232b404181f721ba09b21fcc09922350e1662585830f550ae60c380630c3a186430d82b90112417c0cd802301ea0e141e780c501c206e21c2c2b9030e0e120e5c1cb038230b21ebc0d101a6318a0cbc36d0826021439286190c360224031819b01ea03ac82380b90cae196432d87330e6a1cbc320862f0cde065c1eb83e198623064873916887af186430d808900c6066c07a80eb208e07dc00a8039060a30420cbc6190c360224031819b01ea411c64b8c1b1866065c64143858c32186c0448063033603d4017801b004600b482385ef0bce17c42e385c3018a0a042a9856b018e174c1c285270a46126c51284bd0722443c61c864e870b1c9404c81cd0fe602142098181193e32343598cae8573061c04c8c4d18a60aac04282b90b8e154c2b18c591282070462242b9830e026462680991892091c1b680990f5618642f785e70b8e170c2b585d318aa0ed467083cb13a508ee11d9155192d065e0a590de830f02643d580630c32186c0cb8187189e0524044819b005e169c15c8187832e018c30e8619070a452c1eb81870b62107c04683e107ca45e45654385832e0264031861907f2149c240863b011a0f841f283e7005e0d9c1b7863f18a2316c86a803d075e106c1d386d70e661b541c280990b1a1eaa31dc61900c60fe42938481032e08b41eb863a8c9f186c48a834111ed18ee513809918b6312462985b10ab60db48a483a7188e1b7c0f982410e161a8411943f98bce065c2f7856d045a02640318619039a18ec04683e5005e0d9c1b7863f18a2316c62b90d5075e106c31083a111761b6c397865b017203241fc905117ed18ee0cb80630c760f5c3274671a08e10ea327c5e70bde15b404c806318aa316c6248c570b62039c310855b011622e4062463b832e02640e6822d00c6))) (q (q (ReplayFast.packedGroup 6 0x61c1528ad118bd0a961ac8a49059a15fc64442618c32186c55c8abf099a161c6714091812e0d8c04c8725038e0204031861901222f9c6568cd718d20d6406b826104e2334c1f0826484e3018c5f3805b18d2335c0e380810c3a186430d84190c4202e45998ac30cae060c39989790d1242fc0da81e701ba42ba130cc6900c62f9c02d836304c207aa048c09706c602640488271054a09942d285a786aa31c42bf8a488b4b1c940e3808100c618641ac80d70b4a32545ee83e18836148c83483e08b4b16940e3808101ae105c05c865b0e5e1b6c57a45a581ae0d640e3808100c618645f8852307c21a3c391865d0a2f104c05c43e18a520374023805b215e07b2152c09706c6026415283e1087703741f1c0471fa50f86031861917e22f648848bed06b2188459942a586c618740da82a507c231b2152c359054a0f846058385834215fc4bb42a58c32338c60784cd034225ca138c2fb19090996045861b20e209f2130c08704c108ae031861b17e22f7c5ec8587063a2fea0c3c61b045645348b14099830e186c045828103fe07c404b8099191632b463d8c69047a0d6406b8ff08133025c0c3808b0c3609f414081ff03e2009400e828304ca02fc04c81d707ca01dc0318bdd17b22d2487683591fe1026605f8363004a007439281c70102026403b806317da10541c24099813232ca132c08b0c3609f414081ff054a0094141826507c61c940e3808104e209841c2c06317ba2f645a490ed06b24112138c06317c2098606e80c4830f025c130818700c62f9c05f80c306c631a483081ea830f098405f80c30162075c0c390610709061e04b836304c2171c2e180b103ae18d42a98725038e020430d82a1030e174c2db831d07ca09c462f8c6717f909c613890b504920c14620427183ee1a8434f870b0e5e197c353827904e20f3414390f701710f9683e8c8487af0a840318bdf07ae2f82058c09705f602c2130c09104c107ae64e8cad0c3631ba048c091012e1c940e3808100c6186430d836305f62f746418c8518be016c072831d06b2035c55f8ab9079a133405c8c910cae148c39985290d1207ac0f6819f0342051c60c8bfd009e01d21ebc0630c362f646338bd08487197405c40b187c23242048c24319060c7404b8c850162016c30e86190c360d8c0488c5f01ba011c1ac8ab9099a0f5c64843e1899a18da121c0970162016c392861d0c320d8c04880dd008e090c1ebc5230a4e151425e8074848703740e38081032e0c740fb83d70cb21cd433b86a504e20a0c8618243033a06340c480f107a90f5e1eb8caf18d6336406b916a87af102c05c80db2165090e06e90cc832f18742a08619192e31846518c9f06b213342978b288123025c1b1861d0c3210140da80910a46149c2a28491030d0246150861d0c32186c2a08243063a065c266896b15aa2b8c55c8a1f0122078c5fc42438c3a150464b8bff18c2328c64f83eb06b214bc58740b180c62f740588bde830b06740c440b1863a018c30e86190296148c2938545060a12445ea40978c36061406081bb0162313c6298c49010a0ad4121915d18b6452414c827d0502105c6238bf70506007402083d7012e032c62243d780c62f5c1f58fc518a9090e62482b518a602140dd80c10576186c49e85c7225231542a9840b07c2452414c8281188e2fdc0f8824307ad0f86629893d18aa102c2e38553057644a462481bb07c2036462243e1856a093488b43d7819e41321e4ccbd197618746018405036a0fac0d08980878f007403b43c5946232e2134c58722c508b6266829307ad061e30e861b080a06d42db831d045a0c146468c5f030e2ff2116c61b185a30f40c38bf4832f186c6058c6d19b2061e0d083eb12d1052e30e854100c6186430d910917da2fa45ec852f15c502c60c2814b1976145c643903b0292156c2f385ef0ada187430c81331442319426683c50b0e32640588299034206d44c4414b830a052c64586e52076335c86e85e70bde15b430e861903ae334c31090ab176e0c740c18c9d13220a640da414b830e061481d822d0bce17bc2b68a27010206ec060861b029610ec0cb826522920a6413e8281050607c41348c3118be1b84639836d01e2068402080cb002a0f240494269860a30b46178bf5057e156c0658c41048641320cbc5e70bde15b430d82bf078e320c649831d0b0e1b3a0a5c18503ae0d840a58634830f179c0c2903b0bde15b40c38c8b19ae43743728ccf0c3a075c634854119a614bc3108bc0830f061481d822d0bce17bc2b68a27010206ec0c38197011e0a6421d83c70dc232341348c5e878f0c141f0831d1865065e2f385ef0ada187420281b508760f946468bfd18be0fac56b81a10682260a0c3c185207608b4513808103ae0f1c0cb914906c218d42668c7f19b231b414c81871815065e0cb8ca2830f0fac0678041218d0616031861b030a022c1408025030e160c5eb41878c3606140458281004a018c0c3858317c50f9630e8405060a30f45fa83eb15ae156c1a08b8c830f186c0c2808b050200948a4829904fa0a0c1f28081038e160c513806317ce15ac0c3458381c603122b5c0e701890f961f281848a33122c5c143e58c36022c140802515b6170a1e4c3c90ca1061e0318bdd17d22f6c5e882b500820fac0678097a18a025a0c2c5ef0bce186c0c3903b22ba) (ReplayFast.packedGroup 6 0x8ee041808704f209d40fa8283219e3c0a116c279045744e433d4187848a061a108cf3703370bfc73e4187849635c204cc2fb05fa39aa03bc073222601cc81a90370c360d440c39055018244ac00e8085037607540ec914905320a0c03b806301322f520c3c18700e6186c1a881d5045607aa0c3c19b0f5601cc30d835103b2075430e86190bce17c40da818704222eec4c590f9045a2a6c0b784990a7e223a0c3c0632212061a0cdc0730c360d440ea81eb033608ae0238a3e833701cc30d835103b206ec15d819b1892311462b8c4b22ba2fdc15784192252171c065824d04d1066e30e8073036a084430d835103aa07ac0ec834b206a18640cd858720f624f42e18541059608ac4b5826b12b508ae2f385f121f208b454d822b02de12620cdc19b18c108b663681a1181508ae30c888304d628f451c850914650846039861b06a207640ea83d5099a0bfc64841eb80c62f5417f8bdc83b7012c7fa41cd8092418a0cdc61919062ffc0d0894d047e428463a418780c62f643d5861d0c3206d45e881a1131502660318bd717b244245ed8bd101e201040d080cb0126062c32680918e6619d2039c073013201cc048805b030e02fc03b418780e6024402d80890c3a186430d905f033603d447381b88133411c0318be305fa2f5204bc02f00360e42048c0490112187430c861b178901e60258fd480e702448a582b90122452c844805f00c601cc03c8be3197632a464c80970292161c04c80e500ee01240258047217e0a7c14890f912bd026603c8cbb0122452c64c908900e6025c0a4858718ca32a41b185df197a173c1ad8b4c812f32a463280d7037a018c5f1914b0476104c1b680b90cb61cbc36d83cf0b86171c2e9855319860e841d6895d197101e603983630122452c02f806300f22f9c634827103d501e603983630122017c04b809900f203940c3831d039a01da0cbc1fd044d061e07283632296017c64b8ca718c20d648308c610c3a06d41c28bfe80f302440398363012e452c04c8197063a07340c3805f00ee187430c80bf0a4e148c2a284bd00f1065e2ef8c97194e318464f83590b9e15fc5a64187832e08b418e8cb318da0d641304099812201cc1b18097038e452c11d908900be026407285c30b92174c0c3831d1f86073630e86190c36012402390bf009a43e4203896b12de0f2c4b44187992e31843f68ca501ae02e432b87330d5a41fc12a909f18e902660488073079d025e8a580630c32186c5ef8be117b20f5c18e822b06b22afc55c83cf0b860f2c2e98ab517de0ff455983ad17c901ce048805f00c617bc2f38073012e2f8c04c8097197602448a58c9900e605242c3806317c6038c632805f20c20f2204cc0990bb215a411b801d1f89025e04b806317ce052c0484097812201cc0a580968133038c1b082d6812f018c5f8806322962f7c1b0809880e7024402f8063127a170c2e385c90baa154c0398be31976104c65e81db1986038c1b683b307421b5c39986e708620fa41e24073812201cc2e385530b8617542e4893d2296422430c81c7012e3274667826d19aa0ac420683b30172195c32d87330e5e1b9c36d843522e20e9204bc1c70122171c2a985c30baa24f48a59089012e052e07180b180be0f1c11a409780c62f7c0e68be917de0ac4205836d076642ea039c0912296422402f80630686025c5f18cbb1932319466080e3082a1334039814904222b7437187350cb202e40659061180501ce660841500c62f8c0718c652296017c49e8cbd03b609bc297836d0172196432e87350e461b8c38483d10a2a0fa42458485197230dc65f804d02da01ca04bc0912296186c04b8c6919a6327418e80b119ae18841b08357158502c60318be701c6334c634805f0c3a18642f3861b0be224f42a08ccf20ee14bc571851115be125424f816d00e6012402390bf21f225b204bc0912296025c1b080b118da328c18e835704c102c626680b1063a0a4c130835718e102c630c8ca718c218841ab8b32812f02448a585e7127a025c071836105ae1754308409780c62f7c18e814a812302446248c53010a025c6278725189a1eac30d8363188a07041ac80d7030e457462d808b082e02e432b87330d5a02c4132904520fe0a0c2d0827f03e24132058cc5b189a313c2ef8c550b9e02c20c3cc4f0f56061c1e68630830f02140c380d703820d6430d908f050644740318bd700b60a1c5fb827181ba4182134c553222d09960318bd701ca08f48508c4681230244643809719520aa465d80810c3231940de80d704d2052488f80b90cae1ccc34486ad04ca0d6c12282c70b92173c65e8fcb0a5219840b281ec84cb31940de80811952035c64382a9223e02e432b87330d5a05241b18cbb00c62f8c30c8cc1099a09c407290a104ca31e40f9835b209a0b1c2d08b2e84e333040a48c651952187430c85df197a150429785cf175909a66548c6501ae06f464382a901020d6c122851701ae0aa432b87330d5a061c163426580c62f8c02d823d00ee012c63c41878b92170a058c61b15820d045a840998c360c7413440918132025c3928363012202c46458cad18d20d6406b827119a6075c37240b18122030404b83630132186c05881d7030e09f4132829b054a169c63142a5850618d439281c701020f941ac80d714920f342bf8c95190208f4822418786c6)) (q (ReplayFast.packedGroup 6 0x3b4406b81f91aaa0bac06b81bd054e020c1ad81610cea3c0c028865b05061a1401e8f3f030a067405180e11e8e0ed403786410c8e19242db84e5211a1a1e0f68427058d06160b0835b01ae0a9c0f3868d0d22423416385c9030a43a40374185876a0612342c0d7054e020c03383430c82191c324819d0b6e139484680a303da0b1c07084271e8d196e1538083058209b435880050b7b43a4033450f837a067c01c8342830b3d1c0708184890707d401d82732082019a0fcced101ae01d40fc82eb9bf606841ad8287054e020c32d800504d907ee02081f5012644bc13941f99da2035c0de808701ba02e40a3835b0d0a04140b781691e9239ac07881f9050643f40ce81e70d1641d4287818a83f303c406b835b0cea06f41538083058209b435881f903f642542de81390606120c24a83190d6e0baa342ced106b6011c06e80d7037a0a9c71f819f03ce1a4484682c10d030a0c87e81b38366029a287c0d706b6079c346909500b604e4835850f0cfb3d2c33dc1d9018919de141819d21f919d6041828503ea09b2338c25d1aa90dc61b983710bf519be1ff861e8cd707d41748273043216ec3534275851e09d2333c1a30cb919862d585328cbf0b1c2cb82c08cbb03bc116426d854e09b213ac2b104e9196e03f909c8cb3015c7f04657809218a20c0c4130301193e0df9082893b047424e422d856208b2322c083227d18ee2079136867b140419e463780fe450a31ac1bf184d026e206809a8c67018c884463180c63f1a0c4c081031109de041827684e7020c139418b8102062a0c7c081031d024e03f809287a702141e9418d810206321e8c08507a1025603f809484f3020c13c41cd80ba0732317c7310df518ae39886b88bcb1cdc34040158e5e00522e5c72f0e3516f639786bc8b771cbc34b45b98e5e199a2dbc7332121105e39984168b631b4c36445ad8da61a1a2d5c7170e29169e38b87048b4b1c5c37a45a18e2e1a122c0c7290e31125639d84948aff1b4439345698da21c3228bc6d10dd9144e385871c89d31c2c34d44e78e461afa272c7230d1d109639a842489c71cd434a44bd8e5a179224ac72b0bc900563198014884b18bc00a44178c5600521a1c0d1068505660de80d302b2091c01c819f06850ae60de82b8880f182c81543e581ca111a054c0870151029e04380a6846b017c11a43df811a0f7a11bc05f046d0a06045828084f7022c13d427f811609fa197c61b065d0f8630c84e487af186427343d58c32138a09ec05d0279050e02e8142828b01740a2407b80b601ea052c0870149028e04380a2828301740a0413f80ba04fa19ac61b06690cc630d8330865b186c19641038112040a0cac0890329064e0448192833302240cc43cf8c3213a203bc3c300ed0f3607290a08793017c7dc43c780c62fc21e2c06317d90e160318bea868b018c5f442cd80c62f9a155c06317c90a4e0318be084df018c5ef426b80c62f72132c06317a509860318be28423018c5f740b9808e03743144075842202e479b8f751d7e3d84154808103ee3ba406b80751c1e0a1c122835b04d901d67ba8ee901ae3afc0de8f6103ee0204154808700ea35f4123826b1c96013c132814702d63e441ad826d050608ec7c780e104c2028c322819d0e5e1a340f3426d9fde09ca132c0f3009e091c06b81f70552017409e80bf03ae3e4c1368283207206740b080d704ca1904399865722cd09b60fb82a904e61a9439a82cc84d7035c0fb8081055205641354075810e3dd477480d71d7e06f47b081f701020aa406e804700ea051c0b48e4b06b6067c0f3868f0e461aa413982832186029c0d9c4fd036501d602380dd00e909ae86f86410e661a8c4cd40b984d602e414982ab04da3aac6928de11d663a84123807f050e07dc139826f04e109b617d826c8687451c033426d81020aac7918d551da237ec18e80d3034200dc143826c817302e414942b9810203bc0cf8188817302e417d8f22847714c41df8580830b0ff422140b984d608440c282fb028e0aac6aa8eab1da2034c0e3831d06b20ae471f816b1e9202e405f81d71e9614b40f6868f04fa1c8c0ce86a9047502e612e82ab01a6071c18e835901060d0c13c800f000a019c32086450e661cbc32b86750d961a3405c818f068a07b426585130a52148c7a5434384ba1a9439a86af051209c20c2c2fb01060aac02e8d551d563b4406981c7063a0d6415c8e3f01e604f405f81d71e960b3439a86770d4a09e411d800f03090b3632c9166857305640cf82a584fa079a14cc0d321bd09ae135829385f63caa135c21105f609aa03ac05d00e90a4614881a1033e36fa148cded034638e213ac083063a09e4355870b0caa08b4001809284e30aac06b8359058108b604181c7063a08b40c4426b85563c8c7558083038e0c7476880d704e237ec14381a104ea1aac38586550cfa09aa138c35901ae0c740e382ab00ba037402382710506430c0ce827d215e079a13ec0830d1e1a2c39187350d5219dc2dc427185560c7406b835901ba071c041805d04ea1a9439a868b0d5e0b0418981cd03ce067c71f426fa1361a92136d13104e909ae0498003031109a60d08ed084230264108426581a601bc13082730d4a1cd432c868b0d5e02e40f482c30a5210942e484471f1d09860698067007a3e1c03780870506029c1fe83b51f1d) (q (ReplayFast.packedGroup 6 0xba607183e284cf0d1c06240b785e208a204cceab1e463b4404c8dfb00ea02dc16041f980561dcc08d8228816f032c0d081bd03ea010414580930ca2194c2dd84e504320c240f3409980ea3aac7918ed101323cdc645804703f202dc05780d91e8e099c146c3ff0c3d099e64585691e06011c0718e3f008a1a0433541b383b215aa05bcc8b0ad23c0c04381bd01c6016c05b81b3051a07d4077804505d206143318669012213a415c8267043115a602380e30a2b4264243c29d1f7a029a0d9c0b7010e06f4071805b03660a3671f816902de39ac7a480f10da219f20d9c045051a19aa05bc087037a038c02d819d033e43f484c8e3f05063c0c0b4816f03ea39ac7a480f1036602dc33e80f1037a121c29681390cda19cc865856904ee060c28a41b384e61a9c84a8139090e19f20acc129026203dc177409985620c741ab80991bf6068406582a4813307e42de8099008e0c7407782b9036608b433c8f0303e200142dc81588b7b067c04cce3f02d20262152c1bd05490b0603c8f0283f3038c0fc41b383ea0ac40778045045a19dc3354159821e0a74173822280eb056475d8075036635c40b08ede8367051c0d980c71dbe056c32b8e468367051c7958f5f055e4464160407582b23aec7af8f2b055e01d40d98d71030e0bfc73b81d51dbe06f406885bd1c1600dc0d080670db60d0a2dec0d1037a075415786b701c23e0435e86e11c8e3e0c079816b02790dc60798144836705647958f5f055e3aec76f81b3047e3c4402583cd1f023f4c7f980dd1c16068420680d9037a02042db868903d20bfc2988e7702da3e0a0d9c1591dbe016c7958f5f00ea0bfc73b81d50366031c06581cb1c1506ce7958ebb05fe39dc76f82af06e205a4723819f0b7a382c0d8865503663f4a32ac16d1f0603947c083b1128916f60ea869286e33cac75d82af01720b0670581b31fe50a6686d868a836701240258e471e22068c0fd4185808a0ba4087415980ea06cc0c28158852b359c0b08edc8513015423a828786e20e420c2c1471dba056c0a88e450d3e39ca0acc185036609147598edd037a0d6c1438d6702b2381c11dc03703420d0a0acc2a90102091406b81bd06b60bfc73981591c8a08ec7b68111051108ee079823b1ede05ac8af8f71081e4082144c0d701c20a240ce81e706861a4401e908d1ed20b041fe86aa8513038405180a505060ff41608f690d6200f42de42879dba3acc1438eb31dba035c154824506b606f40d081e70d22423414a82c0850f381c154824506b60bfc73981bd01ae02e40b48e45033e079c348908d0cbd09b61198013074107be04a859d012504460408035009e014402980671c8a3c3c7b4864301de07cc174866509c61094088837b04390776049810f0b7219420d9c185010607dc0d98287019a0774122868483bb06140fb81b3050e033404181dd048a09b41ad8ea083bb06140fb82a903660a1c13986a909ca033436481bd03420d6c0f341b3830a0a246f082450366051c32a8161017234920d9c185051209146f081f7010601d437d80d706b619d41368ea70506014434381bb016a06fc72781b31a4a0a6437680e11d8607bc0ce81dd01521a741f3816b1d8a0efc0378fed085d1bb662986ec83df03cc09e816b1d8a14c41df81ef21d601ba14cc687037607dc1548e2f05321c3632090e10e1709e4384c31b06a106ce33a8ea700a203740d9870582d218a20d9c08304da0a0c87e86751d4e014406e81b28d0f035c122835b0cea3a9c02881f7010609b41418c530e0a34943848e2f0dea02fc0708ec30d0e0ed4037470981ae0aa401c8299068619043238649033a16dc272908d014607b416380e1084e3b0a382c08700b6037417f8e4f03aa031237dcea105130614364824506b6035c0fb8083051209b237ac04f0ddb028c372c1af0c3d1b8e1df853100de43ac0f4468781ae020c154868683f70a2c0fd46d789f211e20c2ceab030a3c8a35ec0390a1e0d4c06a82af0dae019a1ffc0e1035e0ffc05246878c82191c32485b70d7a139484683530d0d1b8611d83bf06a61b5c03746db86a61b5e35e86408da716dc2d9864122ae1b4a32ac6551d411b5610082268da71d6403546d18a5a121c0f4913b02711b3e2db8ac8897b16c425e46cb89021482364c185048a195235fc3cd1bed1aae14180a68cab06140fb82a700ea195406986ab1bda0a1c01b82730d4e43a435080668d7b07dc87086b984f20c6c1a446ab8caa01d435586a182ba38e40a381550d411aae32a80d3030a07dc15380750d560bfc72a81d50d72038477a869d02d63bdc1df806f0c82438413c831b146d1ae617f8e550d6f021c359c1d500ba0312357c1d5027908ae0c4822b04f11aae32a818503ee0a9c71c82990c82438414482728d4b051c0fc4685862209b232ac655019a1a146f646a386d20e8234bc1690d391a5617f8e8a8cab06140fb82a700ea1a146f68d33050e09cc8b086550d2e1a5417f86a19caa1a7e0ea869d81e604f234bcded05221a5c71c469b85fe374a34bc03f01251a560b486708d0b061403a8d330d0a1a4e06e868f80b6072a342c1d50ce30bfc72a465b85fe0bae61d861e83f3011c31441859da2061433882511e06012c0fc814721e507e61ad80d7037a0a9c0fc8dfb0342079c34590db21960a1c049800504e507e606e8fd2830b) (ReplayFast.packedGroup 6 0xa3c139417f821e037c04382ff0d66393a087c24b021e06f40dd82af03ee05fc6f680370e1a019a0bfc10f01be021c3598274821f092c087818d017e07dc157817f0e1506360fb82af02fe09cc13c831b22460a0c34d867104760d4c168410f8496021c06f82af031a190435981f721c209cc14182790636191c27280630ce2071c087827c838f037c02780a3033a079c1a983490dca40e20c6c24b2306037c0318067006a145404386b30685023e04782690131023e0078099055e020c03a808f01be039c0e3818d1c1e3ba47c780370342092c17f810f0dc6019c73e8e4b1f221904079816b22be16dc2078f92812b00dc1de83ef00d2450404a418d838e0abc0fb831d04f2092c0bf408f801e026412581c700ea026400782af03ee020c047817f04f20c74707803700ce1904321864720b616dc86d84e5216a3ba40d0809503d20f9c29484231f1e11142eb85d91f2e155c7ca417f855e020c0c6408f80ea026400782af03f205fc774810f011e392a087c0ef0a1e00e40cf80670c861994184810e83f30abc0fb8083063a09e40c6c6a7219643a4877915100de0e6485a417f85060a742418f14811f018c37a400f813201d4007808f1a4a05fc17f818d1c9d072e0ea834e831b0754071805b039a03147178ea1010e37840d881a50ee505fe11f80791d4d023e04780bf01c6037c0738cf11a6636540d081bd02fe0d4c206818c82ff0abc38482a4811f0abc0fb8083011e0bfc68a805d03aa34cc0de81f9049a36640e58cf1034205fc0f3835305a20b5c14185d50bb209cc6cd8d95219610448a8417f81061a2c34490cb02fe16da0fcc08f1a660abc17f8d1503aa01740e58cf1034207ec0628d45003207e41e042eb89ee187a0bfc27305060b542ea85d91b3610446ca408f855e05fc04782eb0a0a07ec1f181cd062a06f403c8ec8862b0abc0fd8079055e020c7648e3d049a03bc01f8f1b062a024c14182d505a217542ec83531e3a3c640f3841120d115ae0e685698362254a1f1c1d500b60f8a282c1d5011e1a5c14843e5803618a2175c2af05d607ec1f24487818a108600c8fd287cb01e41a141f98ee607e40d8434385fe398a175c1a10ce109f617f8e2482ff05fc175827d05d6075402d834307c703141e0816903621dca1e0c0290d5d0dee1a9834e8687073414842eb83aa1a3a0bfc17f0d3509f611f80791bed05fe043827500b60abc0fb808302fe0bfc72a80c504fa304c121916109ca09e40f3831b20f109f60ec8e8d083a103c74786950bae0f9422184f505d505fe0238275055e07dc041819d02fe0294347828303b209cc865915105fe30ec746840f0cde1a5213ac1bd038a39520c6c2af03ee020c60991610d71003e04c82af03ee020c03a818d01c6037c0738d251afa34cc67881c71b2a0c740d0827d045609e400781e90006432c3269151084602520c6c099031a09a617d8ebe8337139c34c418d813207dc03a818d033609a413a8d7c84d30abc0fd826900f23c52134c2af03f607dc333830506860dec0b481db0ad23b220cdc08f03420a446998ee9060a073472a418d81320abc0fb808304d2071c0cd8d7d19e234cc18e8305010e09f413c8d1503d21aa4865805d210245440c685051b2e075c062419b8336383c2b48dec8337026403a804703361c140e382fb1dd2011c15781f71c9603bc1e0868104e50f0635386a90b7213940c281e71e2a0d4c87a419b85f6066a1bdc5691c710d0e2b48e5484d301d404c82af03ee020c0e382691afa33c418e808704f2432c8a883051a2a017406281d71b2e103c20e8d95127a366a134c269008e0bec774819f1c9609de382819a84d3383c1488049060a1c146e941c7838e06f4774417f833a43f40518d33009e067c67e409980ea3aac79180991aaa05fc6fd803704d23b441a183c104ee039c7a383b5051e18da13bc2b31e9e032401b827706f50f0603a8eab013235540bf8dfb1da206f413480c9006e02041e080e71e8e0ed403486410c86191c2db90db09ca025421181e887833c8c03a8eab013235540bf8dfb04d2032476881bd006e02041e086410c86191c2db90db09ca02540f483e70a52108c2208f4687830d0c0de8269019200dc040837b1e9e0b4414180930c9a106c2db4343837a09a4064803701020d4c1a181e70d1a1a2c272826321d2436c7a680690126025414183c104860acc7a785d505aa0ed40738f4687830f9c2108f4701ce1764221437b80d20b5c2ea85d71e9a0f047a342778c86436c147809282ff02646aa8c8b00ea037c0bf82571e064264028848683131764223417f80ea037c04380991aaa3aac6458f231da203440bf82771e6e062401d80391e0638fc3729098831303440de834300ce0d4c3208647210e024427281e90d6639ac07886350312062c281831b1e9607641a442c189f2187a13bc00f0c82019c00180050459003e18e82b101224384160800f04f105fe06880df010206740cf90991c7e3c0c02781f50076028c05280670506190432190e109c609dc10d818302fe105c645861f09f213bc20089e706f63cfa160c31d038e062204cc0751e46038c04c83e31bf63aac76881bd034215ac16043158ca2194c2dc84e5021e0c540f3456b81960104145825903f6024c7a682b30ca63d3c27285d521ca079a2b4c2b1063a0d5c15243e380ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2615b82328d8b01347f946bf841208d235ec4cd031d1ae622e86b786ee17ea093c0f7003a0b8409346af817a02ec1b7805700651aae2c7858d17111aa602f8237005603120d3c6ff034d1a9e30d861e8d4b131430946a18bf20bba34dc5871e651a6617e8efe8d2f042433846959e820bfc74346938d2637541f48dd08d270fac1f68e868d1f3a0417f8f3a8d17174c22346878182023404485eb0a4a0f3a342c0c10d030d441b0467d89760ae233ac087011219d233cc0c1011a19de1a880728ceb13dc0da46738962405a338c44b094e11aa336c607026a129c084848d200a11aa335c03700cd157e2af85fa82ff104c0bf46638cc6164c2c688c08cc7229c2c588ac8cbf198c32f8e35034637a2331c6631d3919a603c83648ccf141c26846659d823bb40d08e108cc738ac0d28ddc8cbf067c0d08dba8cbb068c6f8465b8052030409e9023028908364f589df06fe273a105c20b041a17ea32ac1fd046d09062ad83a481e303c40be4219848207cc10c4653823a0bd2328c5ff0c49193614b863783fe09fa2f2c5e51aee092c79845e584be091412e8d5c8b7b017424b45bb80b20a1a2dcc56b10320e04420456b87060df4413456987d60fa46de40ab81560e7a087c40d076a043c1d24557876a0e92049d1410125152e07680f11b5d1456080863c8a1f347c2c38d1484e70a9c0fa828504e5141620d85550741137e00e8fd289af173c16344bd839e03ec0a2434983a20cac1a440a781be029a241c4fd014206e2228c45106c911de263861688a306cc2a2444595220f8a21ec2fd1cd9108e22584a308d50f8e22583e2882f128c28491250a6a0ffe2d5874287c7128c892846b0de61cfa1e0c4f70a7d0e6608d82f0872f17b4178439589e6187a1c5c4f308ed04c607a8192825704c400d812a86f71794388434395224492192c619063b13c430f431588aa11da116c22d11450ba61c5801f07290b6e1fa843e857b038405342b98c16184a152c5070a690a66276845508f10a5616f83328523144426b428f86760c8a146c6190c3d09f637986c484f31bc428482778e2214ca13ac50709a509a6040808503d2113481287028477178c192422d8b1a22ca115c10d0351088e165836483f70b7c19641f985b60c920fbc08100fe078c0d341ef887a03120f4c44d09a9002e36f90b9146a002c85e41c78036088a0c6c4ef07ad062e0f382990125014e02980a4830b30247f4836f1fb905fe1b683bb02230e84087c2bd00d502b627b81b881570af40344047808e029204cc1cf01f6064a047c4df020501d608082df0325018e0718045809a3f4a01cc13d028a12440bc4015844a089c17082f0801f01d40078015052a051c0718edd02b6195c7224015801e051c00a8039008a0344047815505f6395434f8ee8808b00e400a800f028e011404c80631a65026601c80c7001e051c32b4045808a031c0a3807a807300e40078099001e005401c816105f63ba204cc1610d41024620c840d1f5d023e0ae81611c7100e600a800f028e00e4699804500c7018c088406d89f6187a031c1510d3e3452022cd3302b633f201cc07501c6005400781470cae00e4750815b1c5d00e60a381db01c60abc3528291007207ec71e815b1d9100e66df815b1bd9005600780151aaa0584768401580ea003c0a380e30cae003c71f815b1da1003e00780150072359c0688edc8073005400780ab015a02bc04c80751dba00e406c8f6d0196381c0238c9d051900e676e8eb31c8a01e4077819f1e1e07cc022808f0cc6024482d84170572062c228823f03e608cc2a582dd05f60c0425e831e802b003c08780d11d42003c08780c901a237b4007810f01aa03440318015009e0a3477a4015801e043c04c8015010e034406386b30ce10056007810f01a202640fb80ab015a02bc03a8ee91c720c74077803904f208ac353819d21d243bc00a90991d92090403683972169043e007810f1a4a06146f080cb1d41043e0078099021e06340f4817f0092031c38281c683d306340f482cd009e34cc06c828d1b2907a602780c70e0a013c33880d90d2a0ffc32d418d831a05fc063829103d215ac0e341e983d207bc065823f0d7d07be11f83cd1d9107a60f480cb01b238620f4cded019e3bd20e3c69b019619c20c6c0c7010e061417f86b31a29061602380c71fa5043e0078099021e0bec0e3417f99e2032c699410f8132003c0878111018e013c17d8276821f02640fb800f015602bc0638075021e05fc0c682fb1c963ba407780d91f1e01e478a823f008e07dc022866b030a0a0c33180a7082e0ff41b48f86831b0634077822d038f383c0658ee8831b38e40658dbe82ff35f432e8cfc821f0bec087411185f635f2087ce4b033e3ba2007c09900ea003c087817f0496071c0888e07006e019c32190db03dd04460c68e45193a1b9408841c79d66067408881e91c0d04460c68e4504963acc64e80df0222426405180a51e1e0a0c0f9803b2306190c27182ff043239cc17380f3058204ba0c6ceb304960bfc73981d51dba0dec287410f801e026403a8d67021e359c07181c703f207340c641f99d66381c2b481e983423b720e3c2e91acd063617f8e72821f08fc087417f801e026417d8f60821f01e4787408f81de0612007c09900ea003c047810f02fe37841258037055e07dc033864121c2) (ReplayFast.packedGroup 6 0x16c24b8d910752368231cc05d00b6344c1d48d16892f0ecc24b44338c7210ca36ec5f90bda127a345c2af216901de03b82cc87db36541f68cf28b7316e4419837f10ad15ae36e90b91fd642f40048138892f0eb46c5439d837e36b21c9c037207d03c60e280f083130e4c2b586f5073a0e4c24b81890d160c3c4028753085a12fc40987ff0e1b15ec37dc39b10191a2e37a839d092e06243a587a5097e1a2c392879e8deb0e4c3fc86e3861e1e6a2b5c31106261e521cec72f073a15ac0aa873707260e740a3871b018601742928e5a8223004c00281108ad7016c371856b1a711b8e39b8393073a051c38d456b8e5218421cec7370726125c061805f00ba0d3c41787f90eae0cfc25f85250d1d0e4e1ce849703120e4c25c84c50eae1bd439b857b0e190e4e1ce81890dc6184430487290e6a15ac414871701aa1bec2e4873500be009c00b840d0e321cac7ac826300de192c28b843107ce0e4a395c05d0ab20bfc74b47199f5615647a2456b8e6a206c41486fb0b92103438b80d5007a01a432585170ad610c238bc05f00b61cec6ad46e383120e7402f805b004e005c1c886e30e561d7438b87570ed21db41c08d530af61c62395c39d0312125c371878d004e005c1c880c300b612fc395857b105a217c45484290702211c155861f09de14841da8d8e8e57125c25f872b104e22841cd886c8e571b8c395882d0446166c3db472b892e12fc371872b04461ed42cd839b0f711ed62cd87bc8f1b125c3b28823113212fc2bd88690e9f0e6c44a46e383121b8c399c59311211b8e21686e28e5722dc1cd88748e2f0ed43ab43bd80ba016c38b439d83120ef402f805d00b61e3424b839d09721cac3da881c8e57125c1ce84b90e6606243a7842d0e561ed609a87b48e5721d42bd872a8f6b125c25c80c300ba016c2928d1a8e9f0c4c3d2439d873a1d3c013801707220c4c3cd805d00b61e743d383810f1f0bfc689468b8af61a2a3accd1302a234c23a7c189077b0ed43ac439d8312017c02e874f09021e3c1ce81550ee639a21cec03d077a0354189806b081a0da41ce478f80be016c02e878d9a1605446964773804e005c1c8475986261e6a3a7c497028e132239dc05d00b60bfc68d47338e6e1cca39ac05b0e691cde0c4805b0c221ca439ac3b50766369a399c05f00ba1ccc30886090e5220a473785591d2d1cce09a881d0e5f182c3084727821611b237ac765085a1db224bc49700be017437a8e9505fe3d52345c79b085a1eba24bc05d0d161e9437a84970f3e12a43cd468b8312017c02e86f5092e1a2c1d887271cdd1a2e02e849704961a2c1d8881c8e5b1cb4305872e88a7182c22947318e62128c257881c8e63208c25288688e5b1cc439784530e591cc63b2872f0eae114c257875c8e5f1cbc3988869096a2072398c4ab095a208a397c7650eae12a43b0445380ba114c24d472d8e5a12cc25888228e5b215425a881a8e571e7c118886e8e53030c30585248e331c643a5468b80ba016c6d284891a350626345805f00ba016c37a81891a360bfc6ad41898d1606243094727891220720c4c68b0dea017424b86090c2e06243cf879b0e4b0e6c3d44189817a017c125825d1ea2062479746f581860ae429246e582ae341a345c6e50dea1a2a38bc7050e2e056c38ec15119ed1c5e02e870500b61c3e683814d19f11c160b0815d02aa388237ac0c30dea148a376c619017a1bb237ac619017a1bb437f468b8d16016c1e286e5017a1c5c02e805b0de91a2e37281470992182c308805d093e017c2fa870f017a1bfc34584470bb215b41b287050496017402d8d1b02a234e2387c05f00ba016c6ad81551cdd1bee02f85530b8a1bec7ac85551eb51bee2ac855b1f691bd674881551b3d1b9637d84a100be017401380170dca12fc25c87650ede1d5c3ae85ff0a661c3c22c86270e961da41c8823107020bf473446e58df61c74061805f00b6149439286e51ea2356c2ec8f2f04ba1bd2372c71d0df6030c29287250e4e1a2c2ec85530e1a1314372472780b6367c12586f48e4b154c05e805f088e17147a8855b1f651bee38e87250ed615ec37d47258e3a030c26284bf0a4a02f402f805d004e005c39284470af620a442d88a107220e047a282ff1d111c9602f805d0dc11c7638e900d018612fc29284a100be0174392834f0d1e1ca4395860507361c9a395c82f067e1fe2394c80d067e22e2392c4bf09421844304872506c11c9e061852500be21dc434886f0a661c3c22c86230ab615547ac4725866e1c9c394839b10ee1c94434472991721c9444a4727905e208c392c5fd0e471984313471d89421d943b7872306c20cdc38e47238eca1dbc2508753067e1c7680f86618cc21d0a38dc8230eae07943fc471984621daa168c29705a11c5e16084408e2b13b430f470d8ed61d5c1cd87608e171c2c3a5830b0e9d1c2e18683130f191c1601380170722017c3d2879b0f3a1e9c3d4879507020794779855b1d9d1bfe02e805b0dfe345c0a88d348dff05840aa8e568df71db42c987688deb1e7c1cd879a8ddb405422046e5804e005c1c8805b0dca1bb442d88a10f520e04122824b1add1bb602d855b07361e7c122824b1af11b9602d879b10520914125855b1af11b8e2c988268dc33d4417f8e908d1702f434546db8c8e1b741da87b48c5b18b411946d183e6)) (q (ReplayFast.packedGroup 6 0xe361c686128deb1ccc0c4860b102a14243ff438d8c161ccc1c687c9031214243eb438d8eca182c399818910d2183c432873310460e343d245b9875e3e9a1c6c05b071a13bc37686f50b720ed424b8fa690cb1ccc44585090a0e2192434c0c300b60c34442876f8ede14243b04823903a142441747658c161d923d2c6770c3d1d9639981890c121d9445c882f073621da3b2c6770a12141c38a88648e9f0bf417d8e6e8e671e9418987652046208c43487330c121d3a399c3130eca408c4348733104618442bd874e8e671ccc44c4a2783b21a9c1a844d7855a135a36dc60b14910c562808a26815713b418a4003829e1b6c1da8feb0c6a004400180aa94bb05ac5184a4989761852523c2e305e1057e261815e8bb7171c2ed4a4385020a8a520c507203d0d561aa8f7906b63bb205ec0bd088128f68838292912b183444a4a3b8112022c1994a2f811a28ba51cc11b037128de149910700e528ce05f84409463073c07d813c838f00b40e34a2f86de00ca516c139001216da513c41501212896018802d20b2288e668807286eb0dd41ee4a2188fa287e2fc82f0943b02fc29340f1891603c24eacd73075e3dfa4e7c9cf07c627524dcc9b90672272a4f3c0ff0bf526be05f834c92630454019492f85c20b8c019492783ae05da485c48b1a39227619f8341135d189e214853686470cec313913d0645222e44e888b0a0621da430c861094621da43ac875121629ca42fc11b05e90d5e19d885f06450d561aa83571dc123e619c88f890e3249c4978511125112ae43884aa925b24c4281892c8e7f1cfc1aa835b1ddd1cfe7bd83571dc518ae315873e8bcb1794131825f049a353a4b6cfbd0c3e13c41ee4667867e199a0c2c1851fc9133e74383b51a250f2e303844f079614444f3896d099d286e05f834e93eb17b430949e78a22113c7ff491f889e247a4efc4c70c2511e627d8478939318342fd87b78a9a1eda4d9c059071e1bf601882268bc71bf424644d18bc6134229ac15b0a69199e2838667155e407a48fc607123d266e30186071741247e09a891f09a12646300844f0a222e9c3134855955e215204fc09f0e6d263e8078a8e92d725ac2c585910b1a290a493c5070a12249a4b9c30912e5263645d859c923f25b4246490b8952297a255c91f16b212ac48544b389662d84253890e9317181c24644b3894a12cc494491f895212d448f4279895e09e47fe49898c22185c30584c88fe70df47fe4673821619ca333c44d0ccd055e0ab87f29307111c2044981885610b452e497f85be048c178497d92fa2a542818a8892fb14242838a7c8a5b449455843318112022c198452b8a563e6c2988eee8a5714b42958eea92f33bb47cc852f1f3d06de0448087036d25ce186830b11a925be2b7900c91cf140c4738fb692db18bc381496b92d6165c2c98a4092d72f242cd8a4692d3013c06f80a292cf13b422a805900aa11f2234c4af070211a2311c5af0bfe188a4b2cbcb0b322e42450c58d0b1e2e2a302c48b1b89144e28986de8b57142431142d985b2181424a45a58b56169422585091141257e37c82fd0919256e25f860b0c2925568018364928f17b430846b786ea1ada2cec9470b3a166c2cc8a2e8b3b29042ce8b86929b13ac30f49478b1e16342c88a2c8bbb171c2ee49458b1a1f3a4a0c10d04d124f645f858d11552456304856c91ef18342b648e78e0209da460cb7b0b262dc245dc4fd0d4d22de27a84370a8122ce80581e8915b0a040188fe88b5317fc2d4862291530d3c19748a78b4616bc5bb48a38c1208d42b64871896221c2450c469075214ca44ac45f0bf5224622681e9201211a2447c5110d1d22261f9861e910b18b40bb45898a9216bc2c44883821a108a440c3811ff919462d4865090fb12bc2518afe90eb12bc2518a6090e312bc251890c851b13bc146485fa27a189242bc8571542162c55148578b261634556403983ae00e236dc0d50db5135e06d84d6821f0354087418181aa060224bc3bb092d1af60e486bc843300ec10c424188360902336c44b0cd90a462278290812b033c04a46458562191231dc0d90c750cf6099833c8317102c0c5478d83a61e32394c1d30e511a1e305868690ab0cfc80f483d81020214629808318ba312a419c6190c360664017905d1fd2074403946778c36030c01386191fd219da229c4b908a5023e0e9808e8cf3186c33c482d80b20e3a414c55b022107e6040808303f120662b78610900b034c08847f785be0cba316c14306e205e2138c28504e10446088862c8e33076429146ab8d561c642ca8593170d1c663558bc90b322e3a355c58b0d55197638c865d1d451fce3828d19029a33fa0afc4f308f1055e382815702be33da3f6c0e70a851fa63f48c7d16f11fa62d485a316e91f9607182d687070ccc14b8ff881bb0e0c1c089cc812700dc049404781ba011a3dec04901e605a409447b983fe089a3dbc54f0065062e1b583e907a102be05980af03420a2c020818a8f6b0ccc1a840938192024c033479b82c20344033478d89c2148a104c209046d1db68b2818e8e77038c03d46c98ab61b2239bc4fd037118e602e8639075e0ed4743473589f211f2395c3a91b3d1ca627081948a7b14f430f4725837e035c0be471b8196062a38cc1a5033e37921c6c027002e13bc238838c8e2f34c41d48d348deb) (ReplayFast.packedGroup 6 0x15a46de80e301b20db420583c307421b6485c8cc70dd6062c2178431099614a42e482d70e320d821e1c41f0786018c201856901c6154c8508fd3139a36cc00e823f046e36d218ec0630ad20364205852f085e1bac85c831d091612146d68dc302da1cea1e8c40b06da42e41d0855301b2021430283d11b8a070c2db86e70c7617242e789478b8a37221e8d0b9063a12041e881bf085706f46d684bd1b5d0f46302840b06da42e41d08553063a120406c80850b6e454434486ad198e251c6d990f3214210d405f852906b619542908db5099609141e8842b058d251e3028085081603642db86ad06da42e41d0855306b6094454d82c7224e3722365c9470a521b1403d8dbd017e0ea40c5831d09961b2a4a3c40b0dce1b146de8569075210ba2bcc0850766371c1d48dbd00c636e43028db101b210340e185b70af1181615382a9055a36dc6da8dc9040a2b222bccdb10a5e070c1d48dbd00c636e402680d90d1210d47f945558aa6449a21ac14706b607b206dcdb904a6036c15685cf07920b0c1428db684e709cc21a45138cf61812285c0d500d50d9e06d85d1086909ce1da841b0136415c1d282731b7e142c1b38dc48a0b15546de8551075a14142898578925b06ec0e181bf1b8a36b429d84910a4900162db904d0c8200143cd4815847a091c6d98ce70e420f346e04721848a173c06d82b70ab6106c49686c90d621c8440a82c28d93156c20d90b921de0e8400986c8925b24b4673804b07623fcc6e1816d0b6924b606d82b7048e20a61da8828905b44346e340d781ae36c239bc3e707bd1b3e0e18db08b6b0bfc6d64317837e06f46d68daf0e6e0c5a1b3c5cf01b610341b383a121721bac21a85290f1a16ca1b3cbf306ce0f7c80a8fe88b6736bc2bfc1bd1b6109ce1b48dbd001a0d9c15685cf01b610342d98c130d9e15fc8b083e70b1e16d42a9855b1b6a20b46d982730b970f246db418d84be173c15680db031a0b0c2aa840d0b961c8440a45cb8b9e0ab406d818d058615541d985cb0b3615e20c6c3b3081a1ac435a90b90a2e14141ed836706da0f9c1ef8dbe82f707540bd8143027a124400d8dc307620ee46e08fc119cd05ee0bd818d19ce05b46e183b1075637044ae8dbc831b075403083b9075e0ed46e18dbd1b82124429d80390a42006c01780ff071e0fc40c645619b8e0084062455f8ac2157a483c9071b1a0ed47d2490787520ebc6ce48f980aa04a246acabd06722bca467c33f15791b9647c890682cf059c69b81551cb1059e0b386e491930d0455d48c582c2055472948bd8832020c15980f08dd3103429883b108690f4e1f484310b0e1ba466383d2916b092c037443187d210c2447c8d311b2043446447f1883a193a3f7c36f072105f60be856b00220e7a3a7c74f1e16098c69e474f84ae09646ae468f8e9e1a3a3d9c33303a20cb23d1c8cf130a042c4b147998f321e863d081e503c2250a3d0c9c103be253a3ccc8dd11aa078c46441938202064a38ecae106722c9a387c59914511c16382871d0e1d1e4e1da83a91b21197626384bf0a3d0f5e00e8031072106de09184fb036d0cd6226810908d50cc632e8ae4860b0a543424021860a0304198808b011215bc1a786110bda182c1eb833504c603042938029028a0d3c01080bb15b61e643d987930f461e8419c888e86631a14060856f0116022419889470f691a1e0d18de6860b1084182465b8c2e05bc1cbc3970c2115466d985511b790f5e04680890bd61a1c27583d6884302ec210430592de15bc18286108a1f143c68643058bda00ac11b80c1011602243da8335060a22d446287f10ab20d046a843058cb600ac11b808b0b8e0c1449689350ab222f41a087ee926b35342c38d5e925b358c2c38d86860b00ac11b808d1afa34541828d54852b022c044829487ab00bc230818d156a0f52151c2a301be0292472c59b13250ff62cd88e480a70ff4029487190e224b449a4a9b81b62a6a57bc6bf0ad92bd611a820705dd2bc617082ee95df116c1ba41c5838a06f468347158c321c522f1c44b0c02449428484a30bc511fe261847e9447288c1b7807288fb13ec23e4aeb834a067c6ec4abd96960d0455e4829883620a2574cae904be09641268efc95d32ba411f82511e612ba678982451e152b9e57381a3033e37aa573cddf034a3a7a56fcadf1b692b966e18e31034238ea571ce2d034238da56fce29034238ca56ec02f028920ae2c3882a95b703140158234958700ec5614ad7807601a256ac15102c2059468c4ad187720eec7264ac98ac608da563c4cb03292b0e1298066958300dc0344a9580362a5255cc2dd06412ad60e98192955b075c0a1471d82b61c1438e4aa1810602046ed4a9b855a410c26b4a95805e0e3a52fc0e306c9292617d8e5e92f3039403d452b8a5625e244cc2050469222e0798a9b027904b6024812c90ef002c1d08869801a004c82648158b2e16442da480581e60502218c40b08611f5e4a382ee8f9324bc019811305e11d062f682ee8b0316043a0476f855220121edc0db07b50c76209836d073d0c5e07d8728825f1f5c18e818910ca1ccc3e4838d025e1dbc18b879e825f19dc0118017025d0c761de831c8faf0c7439981890a120c343eb431d83121d941c688150cee008c00b8865025f131418e812e902b1d9402e805b02e11d96399876f0311))) (q (q (ReplayFast.packedGroup 6 0x13400685b70d1207b40a3813c82cb36c4014852f0a62107c6e2404d9b620d6c0c58dbf0052052c6de804d06de1034302806b02ca42e41cf81e7890205120b2c20b005201ac34686eb217a07b42178825028e05941f3813f159e370a0a5c02900d6052c0b6813c82970ea46d8840d0c0a082c6e1853102ca0d6c0a581ed1b6a1a3434882450d92423443b82c70aaa37220a5c3a9029507260df8489041d052e6d8835b0576052c128818082970d944dd410f9b62062c6df810f2172052c6dc81e71b7a07242a983c3031d079e02d8029009a28bc0fe83f1031d072620683a90d45043e0e48db1031636fc087868d1b6205b46d681bf028e10341058029055a0d6c21a90bd03ce14bc040819d058a37120e4cdb1031636fc206873b0d8a3fcc0f78db91b7a007c85c83a90dd61cdc1ed418f9b6207246da87210ab636cc36890ef0d62063a0e4c18d1b8e36c40c58dbf011a173c156805b081a082c03581c90d62423485c81ef02da36b40df835b18261ec44aa879683df10343628ff31b7a00741d48369046e154c1d041c99b62063e1ad84d682c700ec0b18db082f7158c354417380ba16d20a7c61f088613d422340ff829e03fc0468172829f017c2c140ff840a36c467382ff1b6a053c07f878d02e7104c6df40ff80d6152c6d7870901fd053e6d88ce7029e04cc035853b191e07bc6e181730b8a159c2b18ad1082612244868dbf15de126a07fc0b50a4a1c6424084cb0eda18d2075c55b102a002e0058869074d00a60148dad0856160a014cdb101fe372420d80fb1b5e06f407d8daf010209ec014802300d603140638243210205ec6df84df1b7603ac0178351063610c40c7417b81fe37242158db50ab605ea07fc4df1b7603fc07d802f0b8e154c0bd8dbf0a0a3fa426c8a2682f7093c014802300d6031406384df1b7610ac6da80fb1b5e09ec0758413039237142bf817b10ed072604081c9048642041a8831b0d79093e014806b085636d42898dc9102a36e42b4824e8a2703f407f802917e610ac6da82491b8e157c2e285d5048a36e2127c24b19cd09260358249049e36e42b48ce68a0b3fa41ef84ef07c1137e215848785f636d2218c4cb1fd109ee13d842b805a08d213dc023005200b40358db5056e0aa41578dc91b7236dc13d8ad90b8510960df8db082c703440b18068884301ac2a984210d5236d2210c5530ab6251a20ec06b084215a2159cdb1031636fc046806b056636e40718acb0baa36d4207c55b1b910ace2a982b307870f0c1f8c2511b650f0e32a82451b690ace6d883c30aa60acc6d990f302da19541e4c5831b590ace30285c90aa6103410582b31b6e171c6e4855b079236d21e8c08d06db01ac06242b381060a1486b42b181ca09c602d806b090d083e2b5839e841703646d841ff83fe0a5c13d406b80d6082c6d6406b80d636d40ea82fb1b75082e035858283e3082c14040b1817e111a035c06b0162339a035cdb102c2096c0358db101a2075c6e281cf1b5e07546dd820f037602fc03386410c9243a4870908d046a22640f881fd1b6e36cc13884310c8a36e420e840f05060b546e485d71b81096e01d8181a06236ca035c235017e00747e98db11b5a339c10780d1029e06046e4823503fa36cc01d80670c82421c10281bb03a201ac2a581388303083c0c040b1817e02c2107c235003a02fc7e98ce7046a07f4107420782ca36c20c0c0bf046a22640fe8db71b66020c15982050302137c673420585fa36ea0c0c1d91b621fc46e24137840a36dc04181fd1b6636b412d848b1b8a076424081f10aa601840358dc9083606041038dbf026e37040738db11b72094c3274207840a081c0ec8a1d09c21ed20c0c02b20e504de1b6803b20ae060436c8137084901ae1028db703fa36cc0158025056201ac28942b1840a36dc0fe8db3090200ac012848b091237146e1867b03b21ab41e880e884b708146db81fd1b6600ac012851304ab0acc6e482a71b7201ac356421b83aa0512107c2571b6507d62b185c482ff36f41b48504821f052c6dc40b385fa36b2035c0830ac6371c06380bf017601ac67380e50ad237046d88db9081a1744153828504aa435c16181c30d6a371428b83c30dd2370a035c1f5041e158c6e38553018e00ec1dd825b00d605fc32086430c9236fc05984e3211a36e4153828504360b0c2a885d106de37041f883de8167039c6e0840d1b62039c6e080c7017e00ec2a9808317e60ed4087850b0902191c272842b01660ac41598dbb1b9215942b386e71b5a053c2458dc5204e14941a9852903d91b9e0a280fd13cd10ae327842b0b6d1b2e073840d1b811ab60738dc1081a36c40718ce7029e06fc04180e71b82031c05f83b50006122c56b84811b8a190432585b70a2e0acc6e485c50b922be4292463b8792154c2b183a50776371a2c1c2ff1b6915e637586e7212a28b22b4c05b0b0510c604182b121790f4629d8524858b1ca46d7418b8816021406c818b07520ec42bc8dbd1b86371402680631b7218141e190bd0b6e454485c86890d5a331c3658435085a0d6c16382c5048a09441418db5032e36ca1e1c1bb037e06f46d68daf02da124407d813e831703642058085031636e430283d10dd642f40e181bf037a37146d68daf01f60f0c374841f9b8605b48af43c38b92173c18ec5c31b91062e18e8dc500c6) (ReplayFast.packedGroup 6 0xe2439a404d89e61512022c0451cb6055469c404582c2054468d402981ce111a009cad502cd00460ec8524801b0bbc17a80f7009e06bc05284f90251002e372833f068223d2004c4cd0a31001e1fa82bd003e0f7a000c00d1b6a00046d68009000e40c46d9825502a5002600580011b5a0024206841b083237046e480ff1b89002e005800d1b6a00440008dad000e031c0048ce7046a08e48188db304a636e40738dc11b6204dc0014011800236b40048ce702aa00046d68425001600346da8011000e031c0048ce704b640fa008c02900d62fcc0418085010236dc6df8daf065618f426e861e801b00042da400b9b7602cc000c001001a36d2000c00b20da001c00080e71b82052c240800919ce0ed42068241074a37242a9855920de371a006c00b20da001c00080e71b82052c240800919ce08e42a986cb0aad002e0a58bf3001636d411c860d001a370c24786be801b001c0048ce70002002c6da864101ce37041df81630301002e320800919ce092c00380011b62039c6e080c70012339c1da816100dd00066dc80111b6a0aa40048ce7048e052c24080010c8241b482d800b001a026c11980130745003600480e9000d002e00086411b7200446da82a9029612040048ce7076a0ee46e08dc3013612440068dc4800300246738db9002236d4123814b0902001c06380011b8a12446e183b9040e01ba000c2a90012339c12384190d9e001c063800919ce002c04d8dc1076a0002008c02900d6004409e40018da6000409c4011828e36e400380c70012339c008864115860602008d06d029636e4240800919ce00446e28419008a0ab41538dc90c7636da022d133001b10648368007018e0e9c00686cf0b6d004600480290071001e014806b000e02d40264007800e36d40228dc1013600246738011048e0aa406d80d702220ee46e1892d1b61036e014806b009b01340f380da8137156c04d40db809a017406d841307a236fa06dc0451b8200440038db505520024673824701ae002c075809b8ab220b46e4404d800e0f22022c011000e36d4154800919ce091c06b806b076a10340228db70116031402e8dad084a1d1c2db86d30c8204d40374045808a36ec02684251b5a1acc04485b2809b001c6da8083081a002467383b500220aa412380d7005201ac2db86d30c8212040378147026a04fc6d64045890e001e02f80110012339c03590971b7e09740038dc100be01ac65080c51b6e00844168dc90b0e1eb2003c05f00d61584008800919ce01142a985631b920ab42e7804d04ba035c0048ce7027200d4003803b013636cc36f81fd211a089c14182c2809b173c206800919ce0ed406b86410c9641b428b8272808b004415d86551b6600246738253007604e4324908d01b6372406b81f50b92172c153804c802336e40088dc717e601142ec814e808b01140358dc102e636fc0bd8db7011632845658db50012339c82b91570c960ed410583bd116905ee0b98dbf0012339c6e083b50022371c035817d1b6a05ec565882b1b9105f6022800919ce415c36f8a3504961a2a0b9cdc102e601ac0468acb1b6a05f418e417380d602345658db51b8200446e3800919ce17540b98dc882fb00246738173856e092c0048ce7041620a209cc3b50a1501160228db50022371c09c842082cb175416b41398baa103a087c4e90c9101162a9806b0d510046008805f02e636d2008c02106d9002613880091b8e038c6dc825f027201146e480111b6a159c2b280091b8e038c6dc80e51b820ecc206855300d62fcc0878dad02ca0d9c37590b9074a1204373410f827200446da80e51b82038c6dc80c70aa600246e38db1021e0a9c0a9c8991b6d043e0df83b3081a043c83685b7001a0e82087c5d10d9900460048dc701ca37041d9840d01c636e406381390aa600846d882490552043c00841398012371c0108db1047236d42ac8271018e038c07282491b72370400882a9081a0ecc087c165073a21da026c285058501160e080091b8e06346dc80e30b9a01e40228db304b205fa008c2a9081a0ecc2ac83670dd642e4877826c801336c40268dad02a20ac46e08db1031636fc0268dad005201ac00484810916371400880811b5e1ca427080ad0a4100460048db1009a36b41588dc1041610746dc8605081a06fc85e90b9021e004446b81ef21e636d411e8db2802310746dc8605009a36b46d881bf05623704105840d0b6e1a24004848b1b8a12040358010821f0ac46e0820b081a01346d68db1037e10746dc86050b6e1a242458dc5090201ac1d48dbd0d8a004621a85290a4900266d8804d1b5a0ac46e0820b083a36e4302840d037e15ac004872500220e9c2a982390b05002620e8db90c0a01346d682b11b8210346d881bf041615ac0a98dc3021e3724004800d0272083c1d390950752154c2e0868d1b7a0acc3628dc50a5e10d20a9c40d037e054c1d88489039200340be410f883a36e430282b11b82082c6d8804d1b5a06fc20885cf021e370c0a986e9091215e2087c2b11b82043c6da8815031d07260a983b10391013602681c185623702026c14b1b6200a40358bf3009a070c0e081bd1b8a36ec6d78493031636fc18b84e107ba18f419486b8809b013420e8db8829700a40358144809b052c6de804d0762370c0b686c4809b36c41ad840d02ca1814105802900d6)) (q (ReplayFast.packedGroup 6 0x27e220bc5f305d510460288055037106ce1b0853f03661512207c0bf05a90fe646b813913990fc628d854087df00c400f822687db05d40bb80491f890136261804c87d702fc29243e983c6252a08bc125022d0f6e09985e2822f045c01943d984520bba0c1c45d073d054e1a08a410a0e060c0a943d58c322532061c28d01850f0608d82f50446012c0bc42558382141c2888b608317028427e81b4825f19d40c583c0804f04bc01340f784aa03dc5594255867209521e4c47305e1069e0d384d4827304e40aa802380460fb41f483ef19e1085e10b89a0877f16344ed4217842e26521d2c1d5093d0e8e2fa856c835f04fc1794017802e06ba0c5c01703150e8600b87b6873f005c4e4438d802e1f221c4c017145d099e00b826686db005c497434d802e2b6219ac0170cf506ce00b81b284fb005c8014229802e1272062c017018900ce00b80328313005c22b414f8b322422097c58d0b262dea061c59b0e1d02f612e8d5280bf0c2c534405d8b36284a02dc183066a09f455c402796e6162c5b84025802e04844984023829e33ba00bc025002e0bd4011817309820e841a6402580460e8438540238312140400b83a305de0e940974017871a009c00b867d0ec20c4c3cf40178452009c1c6836d00ba008c00b87330312140406183890ee6016c305849f074a11241788105025202f431c802500be0f2423583bf02a20e7c3b443c98eba0c4c3ce43bf86da1bc4388839f0c4e210202fc229071a008c01380c30712005c0c485010ee6016c1d282f1025219dc7de4025802e017c0128223044d02f633b8fbd0179016e0c4805b0992065437688648713114c1df83890ec1030e0c485010e66009c02e881d0c16127c22d881f0a0e20ba013c05d0186016c00980c3004e1204260873303120efc1c48822818712041c68765004e19dc1ca40278186120401340c38452017c1c680c307920d8416f835087a30ebc7a0402783121ccc43288230dda009c00b8391091618e21c6c3a103121ccc8118865071a14244578599051a212a1c6d02307420624432886d0b320a3441b436d89420db439981890a0216f41c683d1023e21842848731109d0f46250872c86db128430985ed06da1c2c1e4c2f10f4a13cc1a643bd9a3a058472e4285850a2924730438980ba016c00983bd08ea0e241d486fe878705540a88d3a877f19dc16080bc873f0e7c2cc8846825f017c061812f04061a021d3c25704963c221d2c05d0db908a600b802504510e7612e839c874704bc811870a8743131c1b6439f8b26165442043298246287c23e405f8652017c1cf857b0dc60c3c18887a90e960e6c811879e873f0ca418787a70b261eba1b6c05d00b605da1a6c6770046005c175812880bf030c1a78329073e0db41a683bb00be017402d8d5105fe34421b6c05f00ba016c1b682fd05f60eec685439f904e0e7c417833f0c2e18442f6860b103a0c2418887c10eae0e6426284c70ef20e8440d439f8c2e18442f686090c160e7c43788b9067e0c2418887d10ed60e6426284c70f12216c1d0c73303c6105a1cfc57106da0d321cec2451aad0e4e1228d408713017402d8375918a1d62194c8090652164c409436d80be01741b3c2fd05f639c21a6c05f00ba09ce1398f3c86531fe4194867d0ffe0d3430486fa869b0ca433e87ff0ff21c3430843298ff21bd430986110af620343ca83130ea60e6c25f87fe840b08142dc8da08643016400a431d80f205c218dcf27049635aa08fc11f0bda1a9218bc59114550ab64be82ad15150c1e7d483a91f610b1603f80851bc10b0e060829506990af6041807f010a381a078c08101e1068e01f81a282731a4c09c8dd307de3a2a15dc62b060d0ace12b879a8563242c6d341c5838a34840df8d04832707441948192849f0ed43b74249849e09244b842ad953a144453f42a78a0e140c5b2428585fe1a6213dcfad1ed6161c7d1427385fe3a0a138d01b0695012e025801483bb07541b09144834703bc0d181dc84db074c31f825b805e334212ac33f15a5094e1ba849a849f0fe4124c3392109090e064866a848302e43628979081108f607e821a83e317b42f985f903e10406080819884670d04892420f8682407a106c20d170a10a45d7420d8a1210a45c1417d8bfe05f2105c4a50b49081e30085aa840b0ecc3c941fd87b20f52059c4f5016507d60b7865683df0324560416982d2222a0f3c07f154107260e7904880a7038402940f1883203c20e0cb5f16d614245b341af80aa40a20cac90707720ec41d58d8a831f1424391418d90ae063c0c689ac831f403c5539023150a0e6c535418d862623c20c5c4f708a20d820c0c61908aa259c36a417f80fe03241c9417d8a9216bc2ae417b895612cc5ad8921095a2e4a0b9c9f505dd035e2608616816b035c05a4167836a06e487d861e80071034001416389222ab20a9c73d0d861c042688320829f362c1f58d8882731a4c74240dd81ba04e44f0414b86260c3c47d4043806e01040218d42827f007401681288273083406e837d13ad04de02b828681bb037410641118f460444084810d11dd0446491810714f103fe20484ef1fd2100a07bc33906822c2a075c0f5032903a6171814081b713e44b284f91141035e126874e816b1d3c125823f1a9102ce2f3861e814b00b400d8226813734ec2978da680d7) (ReplayFast.packedGroup 6 0x2cc17785ed0c2215f405982ef0bda03c2059c0c1016603e430885ed085503e606080b30c1e10ac2be80f18bee17cc2fc85c315ed02ce07888c10182132407c86110bce02cc174855c81f30884307857d20620d8407c839106e6115a07cc0c1044203e416f901b025203d42984103926e166448d40f9818204c4078857d206208842488365213203e438288d1124a238449b84350702092c3c740f9818204c424880f1099204a401780f906a2170c0ec89150a0a17bc7dd853d02060a1e470813913c5040e2b383130046246a060c0c105ea04140788103098e09de1b0833709c1040e1b0833701e2131c08284a109be164c13b8bbe81d71bf41c840c181e2230406082e901d603c42638611051a40c432e85e70bda187c17883fb020a05ac1b0833709be164c2598ba30aee153c15840eb8182015c078857d05d20e44018802f044e040c14680eb0be60bb4140831d054103ae1c8836f098e182414387ab0cba18c452283c48183030407884c70c2217b4178810506c20d9419b80eb040a1382060c96b0afa0304081c6090442186c80d829505be044c1b083d9074217ec1b2834708c2040c1c140c1a062131c06086190c3a0d847e88537213201dc204c409181103062be903104420302266c4cd14890c761b0821b0639030630480c105e217dc22b40c182260d841a885c30a2e03041d0453b875e3d0a29bc0b106a102be0578d3c8a43150c2758a1c83bb11440ee835c87e3381470985871c2d087617a804914be3f4a0eec17703ba2212078c1f301e208741b286170c22179c2f682ef13120bc402a812901ea14f480685bf070618442f682ef0c9a40341788055025200bc4c486550c2e12840f9836106a202cc1f8839107ba08140cb84e389c614da10ec35303e603c430885ed05de0bc402a8105201a19542df81470a360d841b28337213203ac10e8521040a1fbc0ff853b0766152a29bc53b049a157a290c5bf0a42158c6d5824d1abd087619b8055020a16fc173821d0a923fdc29b454f84c6092c1da8f528a930b9c14b8537840a0e441b7854909c600dc29b44e384c6092c18d8f5d0b0e3d3210ec5bf0a42158c131824b1eb903ae21f80b106a203ac1c141f389ba19a42aa40f181e215f20cdc25d04ae092c77e404184ae092c7638df31e0a3c0475281a1012900ee01d804306de157c0cd81f3047e0c6435d84e3043a01042a7419b9a8a352c2c38d3e808715942b58043054e07cc11f821d03360c62153cd470752350a01dc55106de0a9c29b80370076373417f8df28aa3159c29b8037007615422b5c56b1aad133e2b380dd099e019a1e5c56701ba231429b419793ba27444e989cd0796235a078c5c3032d02be0788d231a9a33b40578d2c84ab0ed47824197832e0952153c25704963c3477d85871e05095617785ed0bee17e42f98af6838309540e082a716dd15fe17885718be6187a267c155099d065e2be81970b8615c22bcc58d122d15c681886090c26132448a85ef1f761aaa200c5991271065e1b08365047a0474089857d080202ec16483a1032e170c48a456b8752354a200c5c306ca08f408984010af9144e2c5851288030b541109031122a198c1d0423d85e208f40b84187830e35e42c38d6085430ba430f84010541159e12583d1876a0f422b2ccef075233ca078cced1aae033c078456393ba273c4e845619e421a6c79540f19a16348c0788d5a8a431fa4290455f926a3552075c28d01d50a2e6b2828b1a85157629e82048ab303440f644978a760eb42ac4205892e08121c3c151070d15666b28d930b0e36222abc155075e133a004cd951a4e002468b40678632139c3238067048603541d78e148a6f0c6427386470f36090c29b405780ae016417a455582e605bc17a4551807a37d22a7cce905fe33b22a5cda31b2a161c6b4454987760ed470f453b9b3235ac2c38daa8a6f0ed46f7438785fe34b21a2c34507520aaa035c475070e01aa26ed0ff21e60bd2093d031046a0bbc09382f4883f0a5416f901b09ba17dc2a6841e8a630e0c1b24521914e2dfa28dc365098e05cc03c84528a330fec30f45178ada2bdc81886a08a271634503450b85de0bc402a8fde89d327b41188b9889c32d8c5ae8b7d07c62db226fcbc3174a2e6c1f18bce84ef408c21685930d562e5c5d1828d08462ec4378850304ed137623785fa8927124c17a44d986ca0d84207835089af02cc3084185886e061221cc0a308721512268c3410ca1022e045808701760b5c150406b80d60bc2259ca050b26283a1b6c36d05dd12b62148a70895703f4178406b8bf201aa1f8c4eb07e1000e0688002881710dc7ee42b380760aca0fec4ef03f90b1604082c4864f0c9c0f843d388160f4a24eccd112d9126e09182f10be601b2249c05702b112464028a4702810e8e2f583a289133eac1d78da6890f18342fb856c88fb17dc2f684578b8615b220fc54f083d045e223840280d70b8408b806b06d911560ec835088231044053c29d014d114e1b08451910a07540bb41e183c214da1ecc2df07b2406a221c8cf11a910d656f8aeb0d0e3a62098c19303a204c417840d981b210ca218c1dd06c2076424f442f85de0bd4090836c804b0db401282f088570bbc17880a511f106be17081ae884b00bc1c6442186da107e08b82f0883b2274312441b942227fc4db895302a6)))) (q (q (q (ReplayFast.packedGroup 6 0x641b28023053a037c16a40238012005c27e816706c100760db806b0651005e0048017003a0d9427b82f5082202b200ec0090242005c1b0836509ee006405381668033105c17740178012003c00a849b0991005630b8fd9001b00340048057201e0054174839106ca3ef4018836f046e01da00ac015024615fa00ac4fb09fa0ba2006c015001a0024007900f065213241b283610472028c5138540802b0034004800f065204bc0bd83850c3d0036004800f09f613dc264800c801f046c057400d8c2e00340b98009078213dc27e84f102420d841b28223059e1764113802b0a3e06540e080690d660112004c00f023e1374004400d93ea0bc2004c00f001213cc006857105dd003600680ff001e002400a806700b213cc4d98439002d005607f8009001a003c00a801906be28f41ca401987de102c00c871507b9006681880770729005e38a8184802b42641b2400980120bbc2f9800f058200342ce400981fe403c2e4800d001e047c00486170c26179c2f684910caa0fbc16082f1024a0e3c05487b901563f9c1ee8101032a070400b83f88013003c04a80ff001a040400780670c1e060425080090a3e07041e2801507de0f1416083dd201e172408f8227024a01442488655203618dc00c8017802e17541b24017802e356c0118da90ab62d5a00bc24b002d00660cb8286802f3d147a88f4b1eb63c941b480d507a50026033860f068a002400ac01d040211bc00a40098c1e06041f78067068a0b041ee80a5201e047c1a982e7044e006409280510922195480d8a21018218dc0cc801706ca17542e480db001206ec13e40178182155c2b380168013147c15e80350aca008c01d83150012033c2198507041904062ec836481ff00344b540f981760b5206cc0c1048a159c4ea83a91add019e02c847500290036007806705de0b841018a43001a0a7c193835c801b0bbc2f9811f0592003430f40678446019c2be8617001e025681686110c3e17b41e44067801e019c04a8221043e0234210836f031213041c5409580ce003c10f8221011a10841b783650596426416480950e2a302204ac4f91305019e1b2800f0c12184c033847508e215fa033d099001e0b2c16486090c2613042238715043e08d403b861f083e11cc1788101001e047c248851f0e0a21c43708067012a092c20d858d11bd025620180231a5234e4680819f1199019e21a8d5b1e8a02546ff40178632139c32380670486005a064c3ab1aa5031617f8d16816714f430b405b9b4e092c7ac4043821e086201ac72b1b1d005e01e82ff1ba1003e00784dd002e1f5c07c8017001e02cc1a982e709220d941b082ef04060bd424985d50bb2414c09385f30326056430f801f006a013c0b983370b92128426485390a5213d427583dd008601a409c8ac512f62d4c02d8b54808703041e587170046010a00bc00f21e6005a034c14f1221005e00b82f10bda184400b82f10166406c1b0819306ca426400784910e0a088c2ec80c500d211542a1406985e217cc1b2861f1f7614a42ec85d50bf20d84193903120361c1411185c906a60b9c29c8351002a0c8408181bb003e15e42828023026201a412588d6818b13240bd833111a2164446540178166003c17682230855003e0f980170fae005c0078396815f08f41b0400f802e003c30b40a3886e14f430c8c0900ed003e28d816b01660d8419b8365059e088c7fb8105002e184480685e70caa003c2b184e10bb6187c2eb84e300cb0fcc220400f81660d941678361001e074403240899aba0bfc68e406581120312007c0b306ca005c80686550c22179c84c836104463fdc1768055028e3fe43da800f01d60812007c3610b8e11541a982e70c3e28cc27783f307f601940518497001e106c05785750ae62f1a057c489099a34aa051c24b08360ebc1dd827a80cb03fc03284971ab613346aa406580ca0c64273864704860eec700406584c60c6c03284891ce222f47ae401783e6005a034c0691da23b3c76c8de71da63b2c1b580c907a501a606885590d1a43a40f78069007a37e2021c03b038a0af417f8d151a2e346c20a80d88083032c408403b855e0adc6b64017828e02cc1a982e70a3615ec00b82ef04060bd40b985f90be617b417182e10d0a041408e836102d60824019822306ca0cdc1938193059e17542ec80a3007613841a9804105d207f4021827713e20e6c504404386a6115420d80af04ae0952020c0c109d215442b28043054e0e0411f828b133d00ee19b81050076158c22a804105d20dbc0fe81c1074e09dc2af4041808209de125823f05fe3422020c041015d00ee2c6803a802f005c1b240ff9d520ebc691401781660b2c052831d01660b2c28d80ff020a01540758277059601541138031005602942ec81950c1e0ad4668861f002e136c23142b585964264201859c830f0914125818684bb157c12e856083bb0ee41d88d5681ff02cc07f822303b90ac61588245049635d2158cd5904ba3cb2150c53b1ab1087610e82ff05f639fa10ec43d1e7103fe1b280f901fe029418e41d9855e0adc15a8f6681ff02cc07c903100aa05ac11380eb0f720d9401885d50bb242641a982e701fe0f7c098858d062d04c60608131099e00dc01e83f082630bfc28740f9844602ce059821d0cd202ca078c3c3077903061e8856a816702cc7ec86168167) (ReplayFast.packedGroup 6 0xd61f3809301ae0ba401a80cd0b322442066c0cd0bc21cec10240cd8c22179c0594035806a024e36d809300120c3418989a10126002480680cc81a70e6c53c40cd86260c344d5839b00ed024e308860906220c4c4df89c50736024a05cca530736295a049c9bb0622235a037c0b901e9014602883b3077635fa021c0cb019a3b9201ec8f30336088c1fe88ec8067073c10a81870396084c6c082091dda0584019811b022a089c10e40338396073c10a81870066084c6c04033839608240e78215030e3ce40218f790552034c1aa8eed13961e5c4a1821d060202647608665037a00cc32086470c9216dc272908d03da0b1c28684270e4500ce030879b00de00f47c580530065010e10a81cf030e072c17382091e723bb4021821d030e072c70880990cca024c15c8283228a0dc2021d09912d23c5c1418043056508561048213042e08240e58213042a073c10c811b022a002c00982278572050210cc2b104920bec6ac825702c23c1c005909902ee37f404c81a11d59084e0e582090425085e76a824b1a6d085679c824b1b01084e0b4821c839f406c0e587f7039e072c104821c839f073c15c83708397072c1a5901b1436084c0e681d5057218b2109c1cb0696084c1018a1b214205da109ca1b0696072c10182112036015410486290d3e004c15881238246237a108c2d10151072e50d81cb00930ae47e9807b00360124106c21b02e9081e4d583091389072e0e58177040d08267eb8238840f004c4b9819a840327a4103820100122c4a103c30b14e9080618789e883e717b44ef41ef9292269408388d883d710b447341e189e611fa0c2c3b9030902a616f80a8838b00dc01f8d0282931424330820680ef01dc185831311d501de4d3830d11b5017e1b38272805f132c28f401f803e00c40e2805f029208d40178077146d00be13585ef0bce186c00f802f00620e241558345075a08442ec85d3147a0f1c2b682610ab60d8c2214149806208d400f81c500be00bc018814900ee0e2415583450756039c2238385098e12ec0a081ea8293007c0e2826b0b860a4c12283c704d617bc2f3856d0ab6282a02fc0270bce206400f81c5042215ec30d801f038a00c411b826b03c205244ec8b79068209841a5800900bd052630d81e10462276c4ee85af0682171c0a441e1936208c456641c58c3610ec7e980e5206600620e0c30d0616235a0dcc4c713be185c304857c836f06e40db8a6083730c2c4e841b793a200241878afe835f286c16b419b91a60c3c4744199849a098c6a841978612269a037c0d100dd04b61e680790bbd03d60dc81b501ea04b20c9c07b1fe602fc00d813c8287050c0a080bf07c9063e4c69052829f053c10b4181875a0602039c34b00e5062605f82d6830f22744dc4185876235fa0c1c899015106061dd8d3082f71adc1ee41398272270a0b3c16b0c2505661529019202d055e284853307fe16a20a8c2451f09053e10a8213142505361058743068504fe5488990827326f41c089ba826f28541cd8a188263141c4f941298252066c1c98d3c8253094411f82571a9d049e21680ee824b10a413c41238b1a238208cc38106fe2c3204fc119013d0486172832e823b151c16c4117885a0782087c58d031900ee01d8a428207166c50a41018b3229ba07fc24701fd0016125800481ff103412740ef8c02063a027ca1d0fd900ee0278281007503ae27583e081b708dc32a8af081ab039c22040cf861e23f2060d0130d2d00065738ae30001019e033833f119102be2788514815b28c445481d5065d02ae7fb80a9865a1ecc1a740a7814e33ec0b08e34814f05740ad8d2e814b02940ad81511c45029671a814d1ca1005e05283ab002d02966bd83b91f15028e4938884812b05040ab405980b20e6c221408d9ca20bfc76640878bda0e62035c5eb0bd20de2034c6090b8d019e57683391679016638e8341067e2ada02bc057076e0eac1d88fa680af0c1c1d683b31f4901466c283b51f390116263817280770a8c14f40358b2a1002019cf99076a3602012c02502c2054468840259ca20554697402394621a7c1974017875e3602006c04905e900260f98009001a17cc39782ef002e40c401182230af9008e2f7918111ed005e00686790bce17c40118009002e0d92011c00d0c361362006c02304460c14006800900461cbc012802f003e11742be839f05be182c1b283610d020b2419a83a4804b10bc10f82210049008e006801d9f7a1672006c0090cfa003200cc61d0c3201cc5118408801b0024811800d0be60bc4177805500120d948188077080e096c094400d80320024006860b0afa1842006c0090c16101c811801d006a0a3401d82f105de04dc09f8221006600342a68fe900460d9201dc0090c1617e435f85c3090d00d6203902308560b7c26c4033810e023405d81168057061c12e40298a2612ca011d0990052100a00ec019003a0d9400484072046008c16f901b00aa04a407a8382804740c4004860b0c22101c811857d0c3e13fc22d8023093e1474340402388fa142a00ec0090c16184400c857d05de17dc8118407035e170c45140198012182c203902306ca0b2c21583050bf2005e165843104f900560778958801f0164075400d912a060c01940098012003433482f480130034004811b21fd0036004800d002a005c007801d0992)) (q (ReplayFast.packedGroup 6 0x131442988212046219c0a6888c81af00042629023028e1284040808500fe041c38385ad0b6204bc0fc8125026a2144448822b01ae22ec3c04135800213140408135027e218a09ac44f2046000426281070e0e16c40fc81250b5a1c0c379808100fe08ac09a822d073604fc4184135a01e009c23487f30f0e22ec421412f820e1c0c37987cb0f861f1c22784690f9d049608387030de61f843ee844d08d21faa083c081010a07a47db88508203012443d889f0002128400481cb020221ac25c902304021d9c0858268820300042508081010a1444148891f0e061d9c37984c5104a080444088928093020403f800100920024080810703961d9c81184c510d6209410086a7064a13bc3c2883f0456404c3f941078202012400481070d4e0c94277812f0e921e2c3be90230f0204943bd412f89e213b43bf41078d4e1c542778107025e20d42cc8858825f0004250808100fe043411586830de611b421180d781ae408c08bc1ef0eb5035e06b8838820f1f643e387c5007a408c3e581250f85040600480d08093002408380490b2a0a343ef4049820e020403f812f064a04040e581170eea408c01e87c3021201241bd81a88203020403f81f90d8e16841158595020104be0838001025e04d40a7858b10b9053e0fc85b10e8a12e40a788c30b1a22c20a7c58b046621ca09ac0010f8e12e408b412f8b16225a08bc7d904321f2a083c117020d049e44b858d1125045e146811184461672083c8bf0b1e0a344244103928a0632080c28d0ef903ae16f818281a30c3418989a9061a043a051ca590b262952039c61b00e5017627984b70a7d012625a81168003034400480a3057200045408223020500060688009014600044d4822311c9000600480a3036e034400480a300023f5c02481cb0446089411c80eb00ba12a41188f070736053a068c00901a2164c051800105722a04075c39b0409034600480a30193043c55140a3861a070204ac2fb030901de15083b90191013e2548126800300047eb804f0b360c2c501404f9fae013c4ce82230051013e185800080930ae407580a3042a13ac1b08a1d0091011e1858a0c80033f5c0048a9f00123f5c08080091fae000453c81ed0c2500067eb82b9000200245414001801200047eb8aab008e0ae47eb86130bd600045558077012a1f4c07580a301a20ae402740eb9fae185c2a182bf06c902564b18465007a04ac09a866d094e389c28085090a2212f40e580eb151d01de000812f008f11140e540018002184c2f6810505e23f5c02380771552164c54f40778002184c2f6810505e23f5c0238a9f0b36088c50c40478486025400086130bda041417885e71fae04447de809500023f5c0238b8102162462023c0950002184c2f6810505e23f5c088812f008e0c34491893b1266049448940478002184c2f6810505e217ac7eb82b91506011c5ca8479130e041c106892a808f184c2f6810505e20ae411e40018c2617b408282f105720004023807713ca0c2c5394077808e184c2f6810505e20ae41068076829729ec2c98a76808f011c1cd8212808f184c2f6810505e2000404a814b05720c2c189803d008e080443a8179087605d425e8330808f06740828fd70572011a04ac10504ae184c2f5847b0dae0ae41068a950d8a0254091414b8296000430985ed020a0bc412a8257127e0c34106812284af041430985ed05e20c2c189820d007909564b0830b1291052e00086130bda041417885eb08f2090c0a581b71349052e186830b11b100060a5810b00020c2c12188e28297000430985ed020a0bc415c8a89073629b2031c5931549000630985ed020a0bc40a5825b000206dc15c8256808f05e40ba84bd04a9000609786130bda041417882b9127e0424091817902ea085c25e84f506ca011c031833108ce000212dc14b020a042c18582b90246095e0bc8217009f13ac1b08365009e012212ac231042e13d402382390869052e30985ed020a0bc415c814b047b08f41274251819a0632127c10f1501091e5438593150108f608581c1848607020a5c23d0216052c121c2b906c2114c1b280e30091052e1cd814a847b112c30985ed020a0bc40e584a30a1208f401e90010c5e1c4c29a423d820a08f2106c6130bd61b5c23d8a950572083211ec361066e0f6c0ba420d841a0d8211bc9c712a6078c4ff42358b262402113c313061e241205ec0bd1ade092c79440bd848a02f210cc5c9004e10b4254834101dd07be1be814a83830c2c091414b829623ec00481c10079052e1a9814b024506ce0f78109021624fa0c0c009007905260c08148832705b40c9412586fa0492068c1b306c9010603f8040800b0344002415582aa0e1a10bc67d042b131c2a2853f01463f141f6801b03ae0512109c3bf040906660cc8d8504963cf2102c209040a299a104c00913ae0c3c58242058616275a0f6c5e70581073e23882e88397043c54b41b7862600f20cdd0a1040505f60be8a4d136a00241878aba82fb0c2c4da41499de20ebc69d41158b46052201ec8ed0b2600f207ac6710e4e035e1be81b6819b188c2c0817c812700d4049830d201a24cc48786110c160e6c4944093812600d480686110c1629fc54c839b14c9024e01a809311ba0c3c00488fe812700d418883130012270201ac09301ae00d426b8909122e0ba42c980cd1239) (ReplayFast.packedGroup 6 0xc2c26381cb004e091c303804d0a06113c250804f154611a437784590df2123417e852c809f181c281844f085a164c29987130c5e123417e804f1549017681184c7201a197402e823900a5017618582ac80a70174126823f00a63c7a02ecf5904b2098c12f8f091ab601e4797404d86160174546800900990176189830b009a0604185804d0012298c8118a7d0b262a4c1cd898e809b0c3c580830f00da013459885931655013618980cf061e403c309804d097e0172036c30f16021824026860b061e01761cd8b1a80a7016c7ac807902a101361878b2c809302ec16b401d86ee15b2003c30f0145000e029800300920204042807f000e0074446878b102e227c026886303d2113438381a70b5a077c11581a90ee21f6408281f305e10136003801d113e000c3c58049102e014c4468081010a01fc2038879089e13540d3870703be16b43b881a9020a013200ec007024e014c0408085003a1c7c2d3805d00da134c280858d0b1e162c45588b7108501b6029858d10fd01760408085110e07a414884d310ba21cc280805c803b0214041801d0b161624036893c803b000c08088a50b323eec422400780a6000c024801d0eee1e2c0038782803b0124039801d00de205a00ec05300e60204042807d03ee19fc8038275003901f602980490102021403f87bf100609d438385ad04561ff44078003020201242c782c10ff501ce02980490102021403f807300fa200c13a87070b5a06a4082901b02a61f6a03ec07300a6020404281f70cfe401c13a887f0b1a221a039c05300920204042807f111a205c0fb81e30cfe069c803812f0892113422784d305be218c43c85010c1612e435280ad0931014e0298073108a166445240738b1e1634421405389de040a026c4f3009a130c0f0815f00a63efc29f808f0589000e0248107000501be18487d8800f0cfc003401d86121f32003c081010a09d45578a408007001c001898c800f001c00180730039001e04080070a0201f403787db222244f4107406f80fa001c280808101060304037407d800601f4003878d113e1fd440b808106960ce47fb8e9d03ca1dc4184885f0fb101f6003878d0102020c03e88170fea0d2c19c8eb080fb001c3c6807d0fb60204041834b06823ac203ec0070f1a0204041834b067e3ac2036d00f0459001e04180e1000e01f4085806c80fb020c070800700fa1f6c1a5833f1ec901f6041800701c20d2c1a08f6480db0d2c7b24007824e0384036822d000e01fc041900f0696380c16d8edb0a5e3d8a003c0e1000e028403e406d81c2001c03e80a1000e03d403681ab01c2020c1a58edb1c86056c8118755061e048a07ac00701c201f403f808301420d2c70140a1867e0d043ed407d81ea1fd440b807f010644d419c8e0280db000c036807d0142042443c40f5835a03d430f4109873620c2050c081010614242ff87e306ae2002036c0e1000e04241a5812501063b6c0508f630a5e01b2084c07f0106049489a8e0281c3000c13f80310939001e001818f000d01b6001806c800f02040418eb701c2001a036c7bb0b36224a003c08301023ae4003889f0c420d2c75840078102020c0f38003000e01b475a40e18102020c75b859f03ce000c04080831d3601f42978eb501430fd4070844080fb02040418807113e05f43dd83570bfe08b48078597113501b62978e9a8007045c192807d00da042416281c90006021403f8e1b0142182c203849f08be18f45198ded1c3214bc09a889e814301b403f8085021201f416291351c1e0c940e48dd30006028470d411780da021403f8109180e3ef2084c00300fa0c94036810903ce01fc0418bff226a380c7de808300fe079c0e48dcf1c122ffc08b80a189160282092c6210217205c19c87f4821301f419288ac80070c94036808100fe3f9c08480bf03a6075c162818b036206d46eb8dcb0a3e120412981f500ca33ac0018de282130c94291407d917601f41928c0880fb01b403f8085058a020c703832b1c1e0644192807d0a46042470d834d027e382c6f683591006141c403410980fe02142e185231c3a386c31081248143200443c833b0fc501b6084883d01420204042806d064a04fc085883f0ff620ec13a850710a9042e2cc88930216202a09fc84d0b3222c209ac081010a020c403887b02fa0804459828e824b0494426412f8102020c360812f1006223414787e6825f1b048038081010a020c13a84d504761fd2092c595118d045e0e4860b0dba05ea085c08110b2199c43f4109835a040e081861e820f0bac081c83d144a186c14080f5907a411c04280831866327419e826d1945035e068803c8183180c191406f8fb60c3c3c840498092000426384c10012030427b806f010a020c175826f18ba0b32060c0490002002426384a101ae0404060803d0eea187c08484eb04d21f32060c101000212ec26384a11f7603d40604101906620f207ac3d501ea1d244a0876281eb020403f810b04d203d43c186f70b5a08aa060c08100fe1df43ad8839018208aa06bc0490002131c260800901a21d7a024c0490202002406b81070206045c068830b0e99045e00084a1010a1f1c25c87cb0f860e6c116900f03d61f52081c103010a02040f487070b621c0c3798001094222441348673021a07e43a887491176045a083c0d701a21d8a06bc0d70002))) (q (q (ReplayFast.packedGroup 6 0x6c0228313061e003c1138a31027a05043fb81890cfa002c47f80bf008a009c03d80b1085a0e747bb400f802a0114010800f0afa1824013808b007e007c00e8203002e406a00ec021001e0114045803f003e00542be8609004e047c00d830f0062005c178803705d2170c00e8487028a02fc0c481f1214202f40158119168100de0078021008a009c00a857d0c1200fc00f80170906003c0108045004e00542be8609003e005c17881b90072006c04c81fd007605b41e68fd308763f2401b403b861e013401d8609008a05e425f81450312170c0f8801d005500ee59c8abf169e054c4bb40178042047c0b4816b0236196400b4031808a022c01f8031002a217c17a82ef148600ec0b4809d025206240b28487028900fe01c836d043e0e3201cc2210ca5003e007816b002a01147ec400f8042011416982f5023e006c01c8179097e131c0a28027001e02c406c40398042012c17a4037861e00dc32f852b12e900de17d8435049100861b08007808a0c2c003401b82660c4c187830b01fa03cc00d82f3007a04ec01b802106c2296c5258a5313be1a941a08049039500861858015008a0c3c010403781f6048200dc0f301fa006c01680b6804317f430786090002296452b8a5b149608c426882dd06820aea00ac0450042093412282fb006e00fc00a819900f23df200ac0450042093401b803f05fe091400a85e51cf205a401c84ab038d00e600a8021049a091417f8e7903aa04f44ad821a802b0114010824d006e0bfc12582d3081e03e416a8569018e037c0738d1d19ea005434e816b00010056010824b049a34ec189830f0616340c0e281a5007234ac0de801480730084126824b1b4234ec17f8d1d045e0c4c18780fb0072016c04d81c30832010201fcae90e7202d201bc02105fe08fc126804506260c2c01b8ae9016a39940b487e505ea00f40b68000806f0a0c01082ff05f609141268313061600dc14b829b0bca3df473c8e0d02d2010c72481a31d7a0d941a4403780420bfc17d823106260c3c1858037007e00f452b895b08ee3f8c52d8a5303961314024c5e314a100fe01b802105fe0914126803f00de09c42f281691cf100fe01082fb048a093402f81991efa05a40ed82f102da17b430a40378012008417f824b048a093401b8e7900f2347201bc36103aa0c4c185803d0c22256c1a885ed097a0cca010c02106c200fa010c03f004201842f2874f04c60114189830f06163b5c308805900a63d4c07382d5050601cc14e8e01006e0122039c02104c601842f2803f0c220c2c02c80531ea6039c2f686811476099a029c60b00a63b5a02cc09308ee00240e540538a5214bc0088f58809306ec0e8871b03423aba01fc02100c217940228189069e0084030874f0bca011416981890092098c189830b00be066403b803d004201840cc826300be1794022818905a601243a78313061e0c2c4ad847700ee294c29281cb14b614247ac402186260c3c18580211aba00fc029803d12b611dc52d8a53039614247ac851f0022017c0b4816d1eae0a642518a5080a700fc0108d5d00a60164518895b0979016601f80211aba0c4c757805902d23b5c80d8e410696067c79e800b049205b4043861480b300fc0108d5d00a7017c1a58a1b033500fe00480211aba0c4c187830b007a10ec7008001032605bc7388ed71c8206fc07680cb034a00fc4ac402180420114187830b00b201f402c825900a6080c574834b01c60a140e682f480a70164022830f21e6256c23b8027214215dc1f58b2516a22cec284805280431d3c2f2807303320bf4685805900420114189830f06160b4c0c4807700fb29642bb8a4e80ef0a5c10f82210152002c4ad8add071901ce2f28045035e0166022830b201a009c00485730aee2aa2022c07f00120c4c022830f12021634481404580fe02042f680450c2e01f480780810c16011403f805901b6179202cc07f047202d403780730332016407b406f8696286c1084059847201fc03980590331011603f8077008a0204307806f010a179c08f900f00fe0c3c06d8fbb02320ba40ca85d9017901de040860f00fe17b430582f1006601bc1cc811f201e0c3c06d82ef00ee42843de8a1b07d61a3c2428b11095e2c7203bc07f010217b480780db0c1e182c178803300de179c08f84510c3e005c17483fb011d005e03b82fb002d023e04a81dc80df0204307807f0bda182c08f830f15fa023c581887d00dd023e042830f0102179c2cc8fbb15f5021603f8209061e403c59f80810c160c3c1cd8b1e810301fc807830f0c2612fc0408209163e0e6c59f40818c2612fc250807f023e277c807830f01022cdc5a58b21162a2c1c284820b0c06112c44087430dde257c80f40818c2612fc18780810107163459140818462277c308856f061e0e6c5818b0b0a120334584407f86260c2c01e830f00fe293c8079023017101fe189830b007a013c8079023044601fc2cd8137018501fe1028a9f07362a0203ec16f05e101ce10181ff03f5011602283cd098e19f40b990a10a42085a037c03305e101b6275821680bb1314000404f8002131c262805d204615bc250804d0616013c127900f0616072c281806d14da29a4118825080db140c227830b01a601b41cd8a9e80db181c18584690dde116437c839b091a0bf48928aaa809f0c2c262814b2046) (ReplayFast.packedGroup 6 0xde00b802303ae00b48078015023e12f400480210312001c09c80dd0e7e003401ac04d008a170c1d140238046005a016c017000e004409188050059008e0a28371148d005e00a80070046048c08f8009002200840218e67006a00f40028171020a046c00b899b05ee00da01ec007004600f40914043806a001c011812306060be401b803d894200140bb40378042001c0118123023e0024008800b000a05c4082811b002e27bc500817d0402112c23586ef08b21b0424a841d063e161411b4017806e005c1f183e900a1005e00b81e3129100de4e581e312ad00d6008808c80470044011403383a21a02017c009005d00860088020806300c403e80811b01008600280090042277c263800b0696001c2f3811f1f760ba406e80319f16010c6bd4021804200be005834a805b02940a180a6804319f4010802d05e203a4052402d804219f44028023800a009200ed023005e001c00682f5000a002404c800b06961a843a086bf02ce1a3a006c00d026227ba006c5030a222802002c00501ca0032002c4dd0876001442f811b214200740d84005800a0036850800d1fa50016811800480270024005834b00ce197c003894e800b02fc00283eb00f601dc10b4005800a047c00485430026008c10080070066016c4f740238012002c1a5809a8027001403880bf017605d40a2802d0849001621d8009000a02fc32d860f02de131c1f582f1098e05bc0c9811f08760024005834b0bf201d435f80110cbe1a3c003894b1292253c4ab848b0bc5004600580090095002e00482df0022004c01882ef2036002c21d90ff2142047c089816f017e039402b88a9158e0f5c35780948017002c01a80368017406c00882df0012185c011800a806b00c4008861b006a1844444806b1f760b7c177901b0026001c14a80090f3208a40554035806a00c201bc03100220184045803587f61a9a018c0110062256c00880310db600d4009800700d100c601a8011203600c40378037001605bc30b4037a03605ac01b400b80220024075800b007a01fc17f803f1d2501fe01f8f52807b004400480eb0111002e00480eb007a002c0628d5680df004c003801100d30b7c00480ad09ba048c3cc80f1010a021a018c011006100d6008861b0166004421f900f0121004e003901d0246137416f8009015a0044078801300fe0dd2009c2df05de004c305897f0c3616ea009c007203a048c26e82df001202b44bf8011002600d4264402382d602b2008c02300d2004430940238022406c16f8023204600de80d816905be008c25e803680d301bc16f801105de3f64034812d02ed020e2e385de80df004400384dd0026048a008c61b05be0bbc80d860f0512001c0048011015a1374091831106ea027403784c1027101be003812302c2002407584dd02aa0b7c05682ef0f3225fc05140118c360b7c177901b0c1e0a2400480eb098a05bc0b580a10152004401f869480230024075861b05be0bbc80d860f051205bc0b589df098a028405484bf028e02bc7348ecf05fa3cd403780111e523d141ad8082815f0b7c17780070c36002417f82fb1ca639ec50d806f0022110473a8e890cde0aa40e1841902fe3742054cd1305fe354a050d01b02d605bc16f82ef000e002407580a905fe0bf40408d2d1aa201bc0508d4e81530b7c177800901d60204051c0070012341c68582fb1a2201bc68780a186b604e204ec00901d602040aa8d068137012c29540398072449204cc61b000e44140c38260812b01342024093807e34ba048c5db01aa1772024c049011f131c00040558012001c02a408b810a3be4043c03d1a69021601f800b1a75020e245805080bb0174024400b8766002a040c3af001501fe1d6800a80fb0eac005407b8996149a022c3e1008901e61e7804480ef13ac02240738c320112036c42d0015018e4cc859113e101860a4800a80af015c00540058c36001202fc4130121016e252800a80b30e6c00540558366223a029cf7306b63b9a028c083163d013e003812306222702026c4ef0089012e0038186809300240134045808a001c2c689f8808b001c4fb40438772002a020c007005100fe1da800a807b0eec005403b8702002a01cc2fd131500de22887f6806311dc01a402b8622005a013c00701a2048a010c0070245006602881990425005e00389bc8017001c1094005935e0062001c0030009001e003800b002b40c457a400786160114064830b00c6001c189830b007a013c0368045004e001c189830b039610b4000801b0942091c007c1150319002e189830b001e006c189830b002a00f4007800b00da013a005c00b06260c2c00a803d001e0a34027400b861600540e58045001e002c19b80010942008412380ef002e2ac2010c0450616009c4c084ac802b0024007c04506260c3c0078235044d003e02285c3001e001c00582c30696080c80d805502260e8448a400b808a0054010800b098a3f62005c04506c20c3c0058b430b1a2d32005c361008a009c01081b9002a15f4187800b163208042168fd7094212fc5888115162d002e1b08045004206e4187800b0b262cd2005c361008a009c010800b061e164c21684af168a087425f8b1f022a2d02010c361008a089c189830f0469007605f8399203a02bc51c401ba046060200bc30b00c5003e00a80450af9002e01080090042)) (q (ReplayFast.packedGroup 4 0x55a008c00301ad002627a8008801b000c087400980060174095861f04820022005c00301a2006a004c05d00aa0992002c6a70c3e1154019807319a218ca001c007000600148118122800b0024005834b0006101c00380110042051c015804f0962005400687a11dda001469780a7004a057452e848f01e604f40b18159012602fc022807900ca3baa006c0090006101c005834b0022003400280990025005600383111395004e0038fbd0c3e073c06e8d7b02c23b9a006c2b9000700bc016811f002e12f40998009000e004401080050132000c011803102d6004c5198fbd0cde0032009c003000a00440098d7b007e3e22009c035002a00140088019005a005c001803102d60bd40048099023e12f409980070026037487a8fbd0019004e041857c801b0044010865f0026252c4ab85e31291000e016811f002e000c04b8144800700d4004800501320054016811f002e001c0088021017e06ec0eb803705d200f400c808302ca187c02683f7001a007402f81ff1e76360c7d08eef03b2000a01ec11f0a320ba201bc035000a00540088021016215f400c4035802a00b408f8017097a002400380110042154c80780050046075c0588189006e00f41748035001a3cec6c18f7b01fe3e6a01ec009000e00440108ee700a63e247c6852f1381) (q (ReplayFast.packedGroup 3 0x4250801300b2011a009c6f908b2142401c400f800e017404780110012000425089fd001e0804225846b0dde04744fd400d80120004250800c8023001c8078028801f0124002800900ba0804086894e801b3fec441803b12a1002e4cb859b13d500160208003022213f47de802706c2027c0024009800e002400189a30b3226a2004c0090022027c1b084fd1f7a001600f8a3f0009002600680030026403c551800d00160004250800315022a9400481cb00da003a009c015001a002c00084a100062a0454f8aa5002600240e54015802a00340018223154500260478008802b00340018a17000616440c6401380da) (ReplayFast.packedGroup 2 0x48003000e009c25f80050052403c02c80008013000c7eb8001057201640024001800e0002002c005001100060008206801300040284005800e065a000c003004e001c01480072046000411180628003001c02e80010052088c0054001801e001c002800d0dde112c00780110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31938 : (runProg 6 (evenMask 217) (s31938,get4 s31938 0) p31938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h35 h46 h54 h64 h80 h84 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u99 := (R u35 Z1765 35)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s31938 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4435,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R (R Z5177 u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,Z6060,Z1968,Z1968⟩,⟨(R u57 Z3030 57),Z6969,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4630,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5384 u114 114),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2189,Z6400,Z2189,Z2189⟩,⟨Z3452,Z7262,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z430 65),(R Z4832 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u27 Z1350 27) 28),(R Z5590 u100 100),(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨Z2401,Z6745,Z2401,Z2401⟩,⟨Z3735,Z7493,Z3735,Z3735⟩⟩,⟨⟨Z606,(R Z5008 u117 117),Z606,Z606⟩,⟨Z1726,Z5712,Z1726,Z1726⟩,⟨(R u54 Z2723 54),Z6852,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4087,Z7718,Z4087,Z4087⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4483 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R Z5231 u117 117),Z907,Z907⟩,⟨Z2031,Z6140,Z2031,Z2031⟩,⟨Z3231,(R Z7038 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z293,(R Z4674 u114 114),Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5404 u114 114) u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨Z3505,(R Z7301 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z483,Z4861,Z483,Z483⟩,⟨(R (R Z1470 u30 30) u61 61),Z5620,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u103 103),(R Z6764 u80 80),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3821,Z7567,Z3821,Z3821⟩⟩,⟨⟨Z654,(R (R Z5076 u84 84) u100 100),Z654,Z654⟩,⟨(R u35 (R Z1788 u3 3) 35),(R Z5801 u127 127),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2826,Z6876,Z2826,Z2826⟩,⟨(R Z4156 u84 84),Z7795,(R Z4156 u84 84),(R Z4156 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4530 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R Z5299 u114 114) u117 117),Z973,Z973⟩,⟨(R (R Z2078 u100 100) u103 103),Z6228,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R Z4712 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,Z5518,Z1203,Z1203⟩,⟨(R u124 Z2280 124),Z6592,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3589,Z7366,Z3589,Z3589⟩⟩,⟨⟨(R Z543 u91 91),(R Z4907 u84 84),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u27 Z1566 27),(R (R Z5639 u114 114) u117 117),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6795,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3884,Z7607,Z3884,Z3884⟩⟩,⟨⟨(R u7 Z713 7),(R Z5120 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1837,(R Z5846 u127 127),Z1837,Z1837⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6896,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4586 u127 127),Z141,Z141⟩,⟨Z989,(R Z5354 u100 100),Z989,Z989⟩,⟨(R u121 Z2126 121),(R Z6304 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3390,Z7206,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4764 u84 84) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),(R Z5558 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z6704,Z2336,Z2336⟩,⟨Z3651,(R Z7440 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u28 Z563 28),Z4942,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5673 u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2644,Z6818,Z2644,Z2644⟩,⟨Z4014,Z7654,Z4014,Z4014⟩⟩,⟨⟨Z771,(R (R Z5142 u84 84) u114 114),Z771,Z771⟩,⟨(R (R Z1921 u103 103) u117 117),Z5988,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6926,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4446 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z5183 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1976 u118 118),Z6084,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6979,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4640,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5389 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u35 Z2198 35),Z6420,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3469,Z7269,Z3469,Z3469⟩⟩,⟨⟨Z453,(R Z4838 u100 100),Z453,Z453⟩,⟨(R u28 (R u27 Z1395 27) 28),(R (R Z5594 u100 100) u117 117),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2407,Z6750,Z2407,Z2407⟩,⟨Z3754,Z7498,Z3754,Z3754⟩⟩,⟨⟨Z620,Z5031,Z620,Z620⟩,⟨Z1756,(R Z5740 u114 114),Z1756,Z1756⟩,⟨(R Z2745 u61 61),Z6857,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4102,Z7771,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4494 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z5247 u100 100),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z2041,Z6168,Z2041,Z2041⟩,⟨(R (R Z3235 u61 61) u64 64),Z7055,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z298,(R Z4682 u114 114),Z298,Z298⟩,⟨(R u7 Z1135 7),Z5409,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2247,Z6500,Z2247,Z2247⟩,⟨Z3522,Z7324,Z3522,Z3522⟩⟩,⟨⟨Z488,Z4869,Z488,Z488⟩,⟨Z1485,Z5625,Z1485,Z1485⟩,⟨Z2454,Z6776,Z2454,Z2454⟩,⟨Z3830,Z7580,Z3830,Z3830⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5082 u84 84) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u35 Z1819 35),Z5818,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2830,Z6882,Z2830,Z2830⟩,⟨(R Z4170 u84 84),Z7813,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R (R Z5309 u117 117) u127 127),Z977,Z977⟩,⟨Z2083,Z6244,Z2083,Z2083⟩,⟨Z3357,Z7126,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),(R Z4733 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R Z5525 u100 100),Z1222,Z1222⟩,⟨(R Z2290 u100 100),Z6616,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3596,(R Z7405 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z547,(R Z4911 u84 84),Z547,Z547⟩,⟨(R (R Z1600 u87 87) u91 91),Z5644,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u57 Z2518 57),Z6804,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3975,Z7619,Z3975,Z3975⟩⟩,⟨⟨(R u7 Z720 7),(R Z5124 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1877,(R (R Z5857 u114 114) u117 117),Z1877,Z1877⟩,⟨Z2878,Z6900,Z2878,Z2878⟩,Z4278⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4594,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1027,(R Z5358 u100 100),Z1027,Z1027⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6328 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3418,Z7219,Z3418,Z3418⟩⟩,⟨⟨(R Z386 u80 80),Z4786,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1302 28),Z5563,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2347,Z6714,Z2347,Z2347⟩,⟨Z3690,(R Z7455 u80 80),Z3690,Z3690⟩⟩,⟨⟨Z574,Z4968,Z574,Z574⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5683 u100 100) u117 117),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R Z2660 u99 99),Z6824,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨(R Z4026 u114 114),Z7661,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨Z780,(R Z5150 u84 84),Z780,Z780⟩,⟨Z1925,Z6012,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6937 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4456 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,(R (R (R Z5189 u84 84) u117 117) u127 127),Z868,Z868⟩,⟨(R u7 Z1987 7),Z6104,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7005,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z267,(R Z4650 u114 114),Z267,Z267⟩,⟨Z1088,(R Z5393 u117 117),Z1088,Z1088⟩,⟨Z2222,Z6440,Z2222,Z2222⟩,⟨Z3473,Z7284,Z3473,Z3473⟩⟩,⟨⟨Z464,(R (R Z4843 u100 100) u114 114),Z464,Z464⟩,⟨(R u28 (R u27 Z1400 27) 28),Z5608,(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨Z2413,Z6755,Z2413,Z2413⟩,⟨Z3759,Z7516,Z3759,Z3759⟩⟩,⟨⟨Z628,(R Z5050 u127 127),Z628,Z628⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5749 u117 117) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6861,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R Z4135 u84 84),Z7783,(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4511 u100 100) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z926 27),(R Z5271 u114 114),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z2053,Z6184,Z2053,Z2053⟩,⟨Z3320,Z7064,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4691 u114 114) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z5416 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2255,Z6520,Z2255,Z2255⟩,⟨Z3547,Z7334,Z3547,Z3547⟩⟩,⟨⟨Z492,(R Z4882 u127 127),Z492,Z492⟩,⟨(R Z1497 u94 94),Z5629,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2472,(R Z6785 u80 80),Z2472,Z2472⟩,⟨Z3861,Z7586,Z3861,Z3861⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5103 u84 84) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u35 Z1823 35),(R (R Z5824 u114 114) u117 117),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2839,(R Z6886 u80 80),Z2839,Z2839⟩,⟨(R Z4179 u84 84),Z7844,(R Z4179 u84 84),(R Z4179 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4555,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z981 28),Z5342,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2100 57),Z6264,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3375,(R Z7193 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R Z4747 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5529 u100 100),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6660,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,(R Z7417 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4915 u84 84) u114 114),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5651 u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2576,Z6809,Z2576,Z2576⟩,⟨Z3995,Z7624,Z3995,Z3995⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5129 u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z5956,Z1893,Z1893⟩,⟨Z2897,Z6909,Z2897,Z2897⟩,Z4294⟩⟩,⟨⟨⟨Z178,Z4603,Z178,Z178⟩,⟨Z1044,Z5370,Z1044,Z1044⟩,⟨Z2173,(R Z6348 u80 80),Z2173,Z2173⟩,⟨Z3427,Z7225,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),(R Z4795 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5578,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z6725,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3708,(R Z7466 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z4978 u127 127),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u65 Z1694 65),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6833,Z2669,Z2669⟩,⟨(R Z4047 u127 127),Z7675,(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩,⟨⟨Z811,(R (R Z5161 u84 84) u117 117),Z811,Z811⟩,⟨Z1951,Z6028,Z1951,Z1951⟩,⟨(R u121 Z2959 121),(R Z6942 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4470 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,Z5203,Z885,Z885⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6120,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7022,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z287,Z4662,Z287,Z287⟩,⟨Z1105,Z5398,Z1105,Z1105⟩,⟨Z2238,Z6460,Z2238,Z2238⟩,⟨Z3493,(R Z7294 u80 80),Z3493,Z3493⟩⟩,⟨⟨Z477,Z4854,Z477,Z477⟩,⟨(R (R u28 Z1420 28) u60 60),(R Z5616 u127 127),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨Z2427,Z6760,Z2427,Z2427⟩,⟨Z3789,Z7552,Z3789,Z3789⟩⟩,⟨⟨Z650,(R Z5064 u84 84),Z650,Z650⟩,⟨(R u35 Z1771 35),(R Z5779 u117 117),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6872,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4140 u84 84),Z7787,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4519,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5285,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2071,Z6204,Z2071,Z2071⟩,⟨Z3326,(R Z7076 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4706 u127 127),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1149 7),Z5513,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u124 Z2271 124),Z6572,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3575,Z7342,Z3575,Z3575⟩⟩,⟨⟨(R Z515 u3 3),(R Z4891 u114 114),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u27 Z1554 27),(R Z5634 u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2481,(R Z6790 u80 80),Z2481,Z2481⟩,⟨Z3880,Z7601,Z3880,Z3880⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5114 u84 84) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u35 Z1827 35),(R Z5832 u117 117),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2850,Z6890,Z2850,Z2850⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4567 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z985 28),Z5349,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2119 121),Z6288,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z7198 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z343 7),(R Z4758 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5538 u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2323,Z6680,Z2323,Z2323⟩,⟨Z3644,(R Z7422 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z557,Z4928,Z557,Z557⟩,⟨Z1614,(R Z5663 u100 100),Z1614,Z1614⟩,⟨(R u35 Z2623 35),Z6814,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨(R Z4004 u100 100),Z7630,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5133 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R Z5972 u80 80),Z1902,Z1902⟩,⟨Z2923,Z6919,Z2923,Z2923⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4619 u127 127),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1049,Z5377,Z1049,Z1049⟩,⟨(R Z2185 u122 122),Z6368,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3445,Z7246,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),(R Z4825 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5585 u127 127),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u126 Z2391 126),(R Z6733 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3716,(R Z7481 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z4990 u127 127),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R Z1706 u99 99),(R (R Z5701 u100 100) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2689,Z6838,Z2689,Z2689⟩,⟨(R Z4074 u100 100),Z7701,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5168 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1957,(R Z6044 u80 80),Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z6963,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4422 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5178 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1973 u118 118),Z6068,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6973,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4632,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5385,Z1076,Z1076⟩,⟨Z2193,Z6404,Z2193,Z2193⟩,⟨Z3454,Z7263,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z431 65),(R Z4834 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u27 Z1351 27) 28),(R Z5591 u100 100),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2402,Z6746,Z2402,Z2402⟩,⟨Z3737,Z7495,Z3737,Z3737⟩⟩,⟨⟨Z609,(R Z5011 u127 127),Z609,Z609⟩,⟨Z1729,Z5717,Z1729,Z1729⟩,⟨(R u54 Z2729 54),Z6853,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4091,Z7719,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4486 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z911 u84 84),(R Z5234 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2032,Z6148,Z2032,Z2032⟩,⟨(R (R Z3232 u61 61) u64 64),Z7044,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z294,(R Z4675 u114 114),Z294,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5405 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2243,Z6484,Z2243,Z2243⟩,⟨Z3517,(R Z7303 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z485,Z4863,Z485,Z485⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5621 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6766,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3823,Z7572,Z3823,Z3823⟩⟩,⟨⟨Z657,(R Z5077 u84 84),Z657,Z657⟩,⟨(R u35 (R Z1789 u3 3) 35),(R (R Z5803 u114 114) u117 117),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨Z2827,Z6877,Z2827,Z2827⟩,⟨(R Z4160 u84 84),Z7806,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4531 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,(R Z5300 u114 114),Z974,Z974⟩,⟨(R (R Z2079 u100 100) u103 103),Z6232,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3352,Z7109,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4719 u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,(R Z5520 u127 127),Z1205,Z1205⟩,⟨Z2281,Z6596,Z2281,Z2281⟩,⟨Z3591,Z7383,Z3591,Z3591⟩⟩,⟨⟨(R Z544 u91 91),(R Z4908 u84 84),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1568,(R Z5640 u114 114),Z1568,Z1568⟩,⟨(R (R Z2505 u80 80) u128 128),Z6798,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3885,Z7608,Z3885,Z3885⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5121 u84 84) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R Z5847 u117 117),Z1871,Z1871⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6897,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨Z157,(R Z4587 u127 127),Z157,Z157⟩,⟨(R u28 Z990 28),(R Z5355 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2131,(R Z6308 u80 80),Z2131,Z2131⟩,⟨Z3412,Z7209,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4767 u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5559,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2342,Z6708,Z2342,Z2342⟩,⟨Z3663,(R Z7441 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z564,Z4947,Z564,Z564⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5676 u100 100) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2646,Z6820,Z2646,Z2646⟩,⟨Z4019,Z7655,Z4019,Z4019⟩⟩,⟨⟨Z774,(R (R Z5144 u84 84) u117 117),Z774,Z774⟩,⟨(R Z1922 u117 117),Z5996,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),Z6927,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4447 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5184 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z6092,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6986,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4646 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5390,Z1082,Z1082⟩,⟨(R u35 Z2207 35),Z6428,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3470,Z7278,Z3470,Z3470⟩⟩,⟨⟨Z456,(R Z4839 u100 100),Z456,Z456⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z5597 u100 100) u127 127),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2408,Z6751,Z2408,Z2408⟩,⟨Z3756,Z7499,Z3756,Z3756⟩⟩,⟨⟨Z621,(R Z5032 u117 117),Z621,Z621⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5742 u114 114) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6858,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R Z4119 u127 127),Z7772,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4500 u100 100) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R (R Z5252 u100 100) u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z2044,Z6172,Z2044,Z2044⟩,⟨Z3317,Z7059,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z302 7),(R Z4683 u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z5411 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,Z6504,Z2249,Z2249⟩,⟨Z3524,Z7326,Z3524,Z3524⟩⟩,⟨⟨Z489,Z4871,Z489,Z489⟩,⟨Z1487,(R Z5626 u114 114),Z1487,Z1487⟩,⟨Z2459,Z6777,Z2459,Z2459⟩,⟨Z3833,Z7582,Z3833,Z3833⟩⟩,⟨⟨Z683,(R Z5083 u84 84),Z683,Z683⟩,⟨(R u35 Z1820 35),(R Z5819 u117 117),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2833,Z6883,Z2833,Z2833⟩,⟨(R (R Z4174 u84 84) u117 117),Z7815,(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4550 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z978 28),Z5327,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2086 57),Z6248,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7139,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),Z4734,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,(R (R Z5526 u100 100) u114 114),Z1223,Z1223⟩,⟨Z2295,Z6620,Z2295,Z2295⟩,⟨Z3606,(R Z7411 u80 80),Z3606,Z3606⟩⟩,⟨⟨Z548,(R Z4912 u84 84),Z548,Z548⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R Z5646 u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u57 Z2521 57),Z6805,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R Z3978 u84 84),Z7620,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5126 u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R (R (R Z5859 u114 114) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u54 Z2882 54),Z6901,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4279⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4595,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1032,(R (R Z5359 u100 100) u117 117),Z1032,Z1032⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6332 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩,⟨⟨Z387,Z4790,Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5565 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z6715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3691,(R Z7456 u80 80),Z3691,Z3691⟩⟩,⟨⟨Z576,Z4971,Z576,Z576⟩,⟨(R u1 Z1666 1),(R (R Z5686 u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2663 u99 99),Z6827,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z4030,Z7665,Z4030,Z4030⟩⟩,⟨⟨Z782,(R (R Z5151 u84 84) u114 114),Z782,Z782⟩,⟨Z1928,Z6016,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6938 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4399 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4458,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z877,(R Z5196 u100 100),Z877,Z877⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6108,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7010,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z268,(R Z4651 u114 114),Z268,Z268⟩,⟨(R u54 Z1089 54),Z5394,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2234,Z6444,Z2234,Z2234⟩,⟨Z3488,Z7285,Z3488,Z3488⟩⟩,⟨⟨Z469,(R Z4844 u100 100),Z469,Z469⟩,⟨(R u28 (R u27 Z1402 27) 28),Z5610,(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨Z2415,Z6756,Z2415,Z2415⟩,⟨Z3760,Z7520,Z3760,Z3760⟩⟩,⟨⟨Z646,(R Z5057 u84 84),Z646,Z646⟩,⟨(R Z1763 u114 114),Z5754,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6862,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R Z4136 u84 84),Z7784,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4514,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u3 3),Z5277,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2054,Z6188,Z2054,Z2054⟩,⟨Z3321,(R Z7069 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z314 7),(R Z4695 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5509 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,Z6524,Z2257,Z2257⟩,⟨Z3550,Z7337,Z3550,Z3550⟩⟩,⟨⟨Z493,Z4884,Z493,Z493⟩,⟨(R Z1498 u94 94),(R Z5631 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6787 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3866,Z7587,Z3866,Z3866⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5107 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u35 Z1824 35),(R Z5828 u117 117),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2840,Z6887,Z2840,Z2840⟩,⟨(R (R Z4188 u84 84) u127 127),Z7847,(R (R Z4188 u84 84) u127 127),(R (R Z4188 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4559,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z5343,Z982,Z982⟩,⟨(R u121 Z2112 121),Z6272,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,(R Z7194 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),(R Z4752 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5531 u100 100) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6664,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3620,(R Z7418 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z553,(R (R Z4917 u84 84) u117 117),Z553,Z553⟩,⟨Z1606,(R Z5653 u100 100),Z1606,Z1606⟩,⟨Z2613,Z6810,Z2613,Z2613⟩,⟨Z3998,Z7625,Z3998,Z3998⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5130 u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,Z5960,Z1894,Z1894⟩,⟨Z2910,Z6911,Z2910,Z2910⟩,Z4296⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4607 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1046,Z5373,Z1046,Z1046⟩,⟨Z2175,Z6352,Z2175,Z2175⟩,⟨Z3430,Z7232,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z415 65),Z4796,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5580 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 Z2386 126),Z6726,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3710,(R Z7467 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R Z594 u80 80),Z4983,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1695 65),(R (R Z5695 u100 100) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2676,Z6834,Z2676,Z2676⟩,⟨(R Z4052 u84 84),Z7697,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5164 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1952,Z6032,Z1952,Z1952⟩,⟨(R u121 Z2960 121),Z6946,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4474 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,Z5222,Z887,Z887⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6124,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7024,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z288,Z4663,Z288,Z288⟩,⟨Z1108,(R Z5399 u117 117),Z1108,Z1108⟩,⟨(R Z2239 u99 99),Z6464,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3495,(R Z7295 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z478,(R Z4855 u117 117),Z478,Z478⟩,⟨Z1447,Z5617,Z1447,Z1447⟩,⟨Z2431,Z6761,Z2431,Z2431⟩,⟨Z3795,Z7555,Z3795,Z3795⟩⟩,⟨⟨Z651,(R Z5066 u84 84),Z651,Z651⟩,⟨(R u35 Z1773 35),(R Z5783 u117 117),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6873,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R (R Z4142 u84 84) u100 100),Z7788,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4523,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5286 u114 114),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2072,Z6212,Z2072,Z2072⟩,⟨Z3328,(R Z7078 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),(R Z4707 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5514,Z1182,Z1182⟩,⟨(R u124 Z2274 124),Z6580,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3582,Z7347,Z3582,Z3582⟩⟩,⟨⟨Z523,(R Z4897 u127 127),Z523,Z523⟩,⟨Z1557,Z5635,Z1557,Z1557⟩,⟨Z2485,(R Z6791 u80 80),Z2485,Z2485⟩,⟨Z3881,Z7602,Z3881,Z3881⟩⟩,⟨⟨Z705,(R (R Z5115 u84 84) u100 100),Z705,Z705⟩,⟨(R u35 Z1828 35),(R (R Z5834 u117 117) u127 127),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2851,Z6892,Z2851,Z2851⟩,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R Z5351 u127 127),Z986,Z986⟩,⟨(R u121 Z2121 121),Z6292,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3385,(R Z7199 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z344 7),(R Z4759 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R Z5541 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2326,Z6684,Z2326,Z2326⟩,⟨Z3645,(R Z7425 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u28 Z558 28),Z4929,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1623 28),(R Z5665 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u35 Z2632 35),Z6815,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z4007,Z7631,Z4007,Z4007⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1918 u103 103) u117 117),Z5976,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6920,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4371⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4623,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5379,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2186 u122 122),Z6380,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3446,Z7257,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),(R Z4826 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5587 u100 100),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u126 Z2393 126),Z6739,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3719,Z7489,Z3719,Z3719⟩⟩,⟨⟨Z599,(R Z4991 u100 100),Z599,Z599⟩,⟨Z1720,(R (R Z5702 u100 100) u117 117),Z1720,Z1720⟩,⟨(R u124 Z2697 124),Z6848,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨(R Z4075 u100 100),Z7702,(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5172 u84 84) u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1961,Z6048,Z1961,Z1961⟩,⟨(R (R u121 Z2964 121) u122 122),Z6965,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4442,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1974 u118 118),Z6072,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6974,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4634 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5386 u117 117),Z1077,Z1077⟩,⟨(R u35 Z2194 35),Z6408,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3456,Z7266,Z3456,Z3456⟩⟩,⟨⟨Z440,Z4835,Z440,Z440⟩,⟨(R u27 Z1358 27),(R (R Z5592 u100 100) u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2403,Z6748,Z2403,Z2403⟩,⟨Z3739,Z7496,Z3739,Z3739⟩⟩,⟨⟨Z615,Z5016,Z615,Z615⟩,⟨Z1735,(R Z5731 u127 127),Z1735,Z1735⟩,⟨Z2732,Z6854,Z2732,Z2732⟩,⟨Z4095,Z7730,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4487 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5243 u117 117),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z2035,Z6152,Z2035,Z2035⟩,⟨(R (R Z3233 u61 61) u64 64),Z7047,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4679 u114 114) u117 117),Z295,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5407 u114 114) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2244,Z6488,Z2244,Z2244⟩,⟨Z3519,Z7307,Z3519,Z3519⟩⟩,⟨⟨Z486,(R Z4864 u117 117),Z486,Z486⟩,⟨(R (R Z1472 u30 30) u61 61),Z5622,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6773,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3824,Z7575,Z3824,Z3824⟩⟩,⟨⟨Z663,(R Z5078 u84 84),Z663,Z663⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5811 u117 117),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2828,Z6878,Z2828,Z2828⟩,⟨(R Z4162 u84 84),Z7808,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4539 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z975 28),(R (R Z5302 u114 114) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2080 u103 103),(R Z6236 u80 80),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4720 u117 117) u127 127),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1206,(R Z5521 u100 100),Z1206,Z1206⟩,⟨(R u124 Z2284 124),Z6600,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3593,Z7384,Z3593,Z3593⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4909 u84 84) u100 100),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1577,(R (R Z5642 u114 114) u127 127),Z1577,Z1577⟩,⟨(R (R Z2506 u80 80) u128 128),Z6800,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3886,Z7609,Z3886,Z3886⟩⟩,⟨⟨(R u7 Z716 7),(R Z5122 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1874,(R (R Z5849 u117 117) u127 127),Z1874,Z1874⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6898,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4271⟩⟩,⟨⟨⟨Z160,Z4590,Z160,Z160⟩,⟨Z1023,(R Z5356 u100 100),Z1023,Z1023⟩,⟨Z2136,(R Z6316 u80 80),Z2136,Z2136⟩,⟨Z3413,Z7213,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z367 71),Z4768,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5561,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z6712,Z2344,Z2344⟩,⟨Z3666,(R Z7442 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u28 Z565 28),Z4966,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5679 u100 100) u127 127),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2652,Z6821,Z2652,Z2652⟩,⟨Z4022,Z7657,Z4022,Z4022⟩⟩,⟨⟨Z777,(R Z5148 u84 84),Z777,Z777⟩,⟨(R (R Z1923 u103 103) u117 117),Z6000,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6928,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4450,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5186 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6096,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u121 Z3058 121),Z6990,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4647 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1083 54),(R Z5391 u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2212,Z6432,Z2212,Z2212⟩,⟨Z3471,Z7280,Z3471,Z3471⟩⟩,⟨⟨Z459,(R Z4840 u100 100),Z459,Z459⟩,⟨(R u28 (R u27 Z1397 27) 28),Z5598,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2409,Z6752,Z2409,Z2409⟩,⟨Z3757,Z7500,Z3757,Z3757⟩⟩,⟨⟨Z623,(R Z5035 u127 127),Z623,Z623⟩,⟨(R Z1760 u100 100),(R Z5746 u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6859,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4126 u84 84),Z7773,(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4502 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z919 27),(R Z5262 u114 114),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z2047,(R Z6176 u80 80),Z2047,Z2047⟩,⟨Z3318,Z7060,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z304 7),(R Z4684 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5412 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2251,Z6512,Z2251,Z2251⟩,⟨Z3545,Z7328,Z3545,Z3545⟩⟩,⟨⟨Z490,(R Z4875 u127 127),Z490,Z490⟩,⟨(R Z1495 u94 94),Z5627,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2461,(R Z6780 u80 80),Z2461,Z2461⟩,⟨Z3841,Z7584,Z3841,Z3841⟩⟩,⟨⟨Z687,(R (R Z5084 u84 84) u117 117),Z687,Z687⟩,⟨(R u35 Z1821 35),Z5820,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2834,Z6884,Z2834,Z2834⟩,⟨(R (R Z4176 u84 84) u117 117),Z7817,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4551 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z979 28),Z5333,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u57 Z2089 57),Z6252,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z7168,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),Z4740,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R Z5527 u100 100),Z1224,Z1224⟩,⟨Z2310,Z6628,Z2310,Z2310⟩,⟨Z3609,(R Z7414 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u28 Z549 28),(R Z4913 u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5647 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2547 121),Z6806,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3979 u84 84),Z7621,(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5127 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1885,(R (R Z5865 u117 117) u127 127),Z1885,Z1885⟩,⟨Z2884,Z6903,Z2884,Z2884⟩,Z4283⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z4598 u114 114),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1034,(R (R Z5362 u100 100) u127 127),Z1034,Z1034⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6340 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3424,Z7223,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),(R Z4793 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5571 u127 127),Z1322,Z1322⟩,⟨(R u126 Z2380 126),Z6718,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3696,(R Z7457 u80 80),Z3696,Z3696⟩⟩,⟨⟨Z581,Z4972,Z581,Z581⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5689 u100 100) u117 117),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R Z2665 u99 99),Z6828,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z4038,Z7673,Z4038,Z4038⟩⟩,⟨⟨Z783,(R (R Z5153 u84 84) u117 117),Z783,Z783⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z6940 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4466 u127 127),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z879,Z5199,Z879,Z879⟩,⟨(R u7 Z1992 7),(R Z6112 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7011,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z269,Z4654,Z269,Z269⟩,⟨(R u54 Z1092 54),(R Z5396 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z2236 u99 99),Z6448,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3489,Z7287,Z3489,Z3489⟩⟩,⟨⟨Z472,(R (R Z4848 u100 100) u127 127),Z472,Z472⟩,⟨(R u28 Z1405 28),Z5612,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2423,Z6758,Z2423,Z2423⟩,⟨Z3762,Z7533,Z3762,Z3762⟩⟩,⟨⟨Z647,(R (R Z5061 u84 84) u100 100),Z647,Z647⟩,⟨(R (R Z1764 u100 100) u114 114),Z5756,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6869,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R Z4138 u84 84),Z7785,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨Z35,Z4515,Z35,Z35⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5278,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2055,Z6192,Z2055,Z2055⟩,⟨Z3322,(R Z7073 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z315 7),(R Z4696 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),Z5510,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2260,Z6528,Z2260,Z2260⟩,⟨Z3551,Z7338,Z3551,Z3551⟩⟩,⟨⟨(R u27 Z503 27),(R Z4888 u127 127),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1499,(R Z5632 u114 114),Z1499,Z1499⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6788 u80 80),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3868,Z7597,Z3868,Z3868⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5108 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u35 Z1825 35),Z5829,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2848,Z6888,Z2848,Z2848⟩,⟨Z4200,Z7852,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4562,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,(R Z5346 u114 114),Z983,Z983⟩,⟨(R u121 Z2115 121),Z6276,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3378,(R Z7196 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z341 7),(R Z4755 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5534,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6668,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3632,(R Z7419 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u28 Z554 28),(R Z4918 u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1611 28),(R Z5655 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u35 Z2619 35),Z6812,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3999,Z7627,Z3999,Z3999⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5131 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1895,Z5964,Z1895,Z1895⟩,⟨Z2911,Z6912,Z2911,Z2911⟩,Z4303⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4610,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1047,Z5375,Z1047,Z1047⟩,⟨Z2177,Z6356,Z2177,Z2177⟩,⟨Z3441,Z7240,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z418 65),Z4813,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5581 u117 117),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2388 126),Z6729,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3713,(R Z7474 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z4984,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1703 65),(R (R Z5698 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,Z6835,Z2682,Z2682⟩,⟨Z4059,Z7699,Z4059,Z4059⟩⟩,⟨⟨(R u1 Z817 1),(R Z5165 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,Z6036,Z1954,Z1954⟩,⟨(R u121 Z2961 121),Z6951,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4478 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z888,(R Z5223 u100 100),Z888,Z888⟩,⟨(R u7 Z1997 7),Z6128,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),Z7026,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z289,(R Z4670 u127 127),Z289,Z289⟩,⟨Z1114,(R Z5402 u127 127),Z1114,Z1114⟩,⟨(R Z2240 u99 99),Z6472,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3498,(R Z7298 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z480,Z4856,Z480,Z480⟩,⟨Z1461,Z5618,Z1461,Z1461⟩,⟨Z2440,Z6762,Z2440,Z2440⟩,⟨Z3799,Z7556,Z3799,Z3799⟩⟩,⟨⟨Z652,(R Z5068 u84 84),Z652,Z652⟩,⟨(R u35 Z1779 35),(R Z5792 u117 117),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6874,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4150 u84 84),Z7789,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5291 u127 127),Z971,Z971⟩,⟨Z2076,Z6216,Z2076,Z2076⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),(R Z4708 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,Z5516,Z1195,Z1195⟩,⟨Z2275,Z6584,Z2275,Z2275⟩,⟨Z3583,Z7351,Z3583,Z3583⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4900 u117 117) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u27 Z1558 27),(R Z5637 u127 127),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2491,Z6793,Z2491,Z2491⟩,⟨Z3882,Z7603,Z3882,Z3882⟩⟩,⟨⟨(R u7 Z707 7),(R Z5117 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R Z5836 u127 127),Z1831,Z1831⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6893,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4234⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z987 28),(R Z5352 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2123 121),(R Z6296 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3386,(R Z7200 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),(R Z4761 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5551,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2330,Z6688,Z2330,Z2330⟩,⟨Z3647,(R Z7428 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u28 Z560 28),(R Z4931 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5668 u100 100) u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2635,Z6816,Z2635,Z2635⟩,⟨Z4010,Z7632,Z4010,Z4010⟩⟩,⟨⟨Z762,(R (R (R Z5137 u84 84) u100 100) u127 127),Z762,Z762⟩,⟨(R Z1919 u103 103),Z5980,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6923,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R Z4375 u100 100)⟩⟩,⟨⟨⟨Z194,Z4624,Z194,Z194⟩,⟨(R (R Z1073 u87 87) u117 117),Z5382,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z2187 u122 122),Z6384,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z427 65),Z4830,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5588 u100 100),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u126 Z2394 126),Z6742,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3722,Z7490,Z3722,Z3722⟩⟩,⟨⟨Z603,(R Z4994 u100 100),Z603,Z603⟩,⟨Z1723,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1723,Z1723⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6850,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z4079,Z7703,Z4079,Z4079⟩⟩,⟨⟨(R u65 Z840 65),(R Z5173 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,Z6052,Z1963,Z1963⟩,⟨Z3018,Z6967,Z3018,Z3018⟩,Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4443,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R (R Z5180 u84 84) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1975 u118 118),Z6080,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6976,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4635 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5387,Z1079,Z1079⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,⟨Z3458,Z7267,Z3458,Z3458⟩⟩,⟨⟨Z452,(R Z4837 u127 127),Z452,Z452⟩,⟨(R u27 Z1367 27),(R Z5593 u100 100),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2404,(R Z6749 u80 80),Z2404,Z2404⟩,⟨Z3741,Z7497,Z3741,Z3741⟩⟩,⟨⟨Z618,Z5024,Z618,Z618⟩,⟨Z1743,(R (R Z5739 u114 114) u117 117),Z1743,Z1743⟩,⟨Z2735,Z6855,Z2735,Z2735⟩,⟨(R Z4099 u114 114),Z7770,(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4490 u100 100) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5246 u127 127),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2038,Z6160,Z2038,Z2038⟩,⟨(R (R Z3234 u61 61) u64 64),Z7049,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4680 u114 114) u117 117),Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z5408 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2246,Z6492,Z2246,Z2246⟩,⟨Z3521,Z7314,Z3521,Z3521⟩⟩,⟨⟨Z487,Z4868,Z487,Z487⟩,⟨Z1484,(R Z5624 u127 127),Z1484,Z1484⟩,⟨(R (R Z2453 u103 103) u127 127),Z6774,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3825,Z7576,Z3825,Z3825⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5079 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z5813 u117 117) u127 127),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2829,Z6881,Z2829,Z2829⟩,⟨(R (R Z4166 u84 84) u114 114),Z7810,(R (R Z4166 u84 84) u114 114),(R (R Z4166 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,(R Z5307 u117 117),Z976,Z976⟩,⟨(R (R Z2081 u100 100) u103 103),Z6240,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3355,Z7122,Z3355,Z3355⟩⟩,⟨⟨Z334,(R Z4727 u127 127),Z334,Z334⟩,⟨Z1207,(R Z5524 u100 100),Z1207,Z1207⟩,⟨(R u124 Z2287 124),Z6612,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3595,(R Z7398 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z546,(R Z4910 u84 84),Z546,Z546⟩,⟨Z1582,(R Z5643 u117 117),Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z6801,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z3927 u100 100),Z7618,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5123 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1876,(R (R Z5853 u114 114) u117 117),Z1876,Z1876⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6899,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4275⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4591,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1025,(R (R Z5357 u100 100) u114 114),Z1025,Z1025⟩,⟨Z2151,(R Z6320 u80 80),Z2151,Z2151⟩,⟨Z3415,Z7218,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z370 71),(R Z4778 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R Z5562 u117 117),Z1288,Z1288⟩,⟨Z2346,Z6713,Z2346,Z2346⟩,⟨Z3689,(R Z7453 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u28 Z566 28),(R Z4967 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1659,(R Z5680 u100 100),Z1659,Z1659⟩,⟨Z2657,Z6823,Z2657,Z2657⟩,⟨Z4023,Z7659,Z4023,Z4023⟩⟩,⟨⟨Z779,(R Z5149 u84 84),Z779,Z779⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R Z6933 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4455 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5187 u84 84) u117 117),Z864,Z864⟩,⟨(R u7 Z1986 7),Z6100,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u124 Z3105 124),Z7003,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z247,(R Z4648 u127 127),Z247,Z247⟩,⟨(R u54 Z1086 54),Z5392,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2219,Z6436,Z2219,Z2219⟩,⟨Z3472,Z7282,Z3472,Z3472⟩⟩,⟨⟨Z461,(R Z4842 u100 100),Z461,Z461⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5601,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2412,Z6753,Z2412,Z2412⟩,⟨Z3758,Z7506,Z3758,Z3758⟩⟩,⟨⟨Z625,(R Z5047 u117 117),Z625,Z625⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5747 u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6860,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R Z4134 u84 84),Z7782,(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4510 u100 100) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z922 27),(R Z5264 u117 117),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z2052,Z6180,Z2052,Z2052⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4690 u114 114) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5414 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2253,Z6516,Z2253,Z2253⟩,⟨Z3546,Z7330,Z3546,Z3546⟩⟩,⟨⟨Z491,Z4876,Z491,Z491⟩,⟨(R Z1496 u94 94),(R Z5628 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2463,(R Z6784 u80 80),Z2463,Z2463⟩,⟨Z3854,Z7585,Z3854,Z3854⟩⟩,⟨⟨Z696,(R Z5102 u84 84),Z696,Z696⟩,⟨(R u35 Z1822 35),(R Z5822 u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2836,Z6885,Z2836,Z2836⟩,⟨(R Z4178 u84 84),Z7834,(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4554,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5340 u100 100),Z980,Z980⟩,⟨(R u57 Z2095 57),Z6260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z338 7),Z4746,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1228,(R (R Z5528 u100 100) u117 117),Z1228,Z1228⟩,⟨(R (R Z2316 u46 46) u61 61),Z6656,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3610,(R Z7415 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z551,(R Z4914 u84 84),Z551,Z551⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R Z5649 u117 117) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2548 121),Z6807,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3986,Z7622,Z3986,Z3986⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5128 u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1888,(R (R Z5870 u117 117) u127 127),Z1888,Z1888⟩,⟨Z2888,Z6905,Z2888,Z2888⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4602,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨Z1038,Z5368,Z1038,Z1038⟩,⟨Z2166,(R Z6344 u80 80),Z2166,Z2166⟩,⟨Z3425,Z7224,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),Z4794,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5577 u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3707,(R Z7458 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z587,(R Z4975 u117 117),Z587,Z587⟩,⟨(R u65 Z1692 65),(R (R Z5692 u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6831,Z2666,Z2666⟩,⟨(R Z4046 u127 127),Z7674,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨Z784,(R Z5158 u84 84),Z784,Z784⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨(R u121 Z2958 121),(R Z6941 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4467 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z5202 u114 114),Z882,Z882⟩,⟨(R u7 Z1993 7),Z6116,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7015,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z270,(R Z4659 u117 117),Z270,Z270⟩,⟨Z1103,(R Z5397 u114 114),Z1103,Z1103⟩,⟨(R Z2237 u99 99),Z6452,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3491,Z7290,Z3491,Z3491⟩⟩,⟨⟨Z476,(R Z4853 u114 114),Z476,Z476⟩,⟨(R u28 Z1408 28),(R Z5613 u117 117),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2425,Z6759,Z2425,Z2425⟩,⟨Z3763,Z7535,Z3763,Z3763⟩⟩,⟨⟨Z649,(R Z5063 u84 84),Z649,Z649⟩,⟨(R u35 Z1768 35),(R (R Z5775 u114 114) u117 117),(R u35 Z1768 35),(R u35 Z1768 35)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6871,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4139 u84 84),Z7786,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4518,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5279 u114 114),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2070,Z6200,Z2070,Z2070⟩,⟨Z3325,(R Z7074 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z316 7),Z4698,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),Z5512,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2269,Z6532,Z2269,Z2269⟩,⟨Z3563,Z7340,Z3563,Z3563⟩⟩,⟨⟨Z506,(R (R Z4890 u114 114) u117 117),Z506,Z506⟩,⟨Z1553,Z5633,Z1553,Z1553⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6789 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3875,Z7599,Z3875,Z3875⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5111 u84 84) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u35 Z1826 35),(R Z5831 u127 127),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2849,Z6889,Z2849,Z2849⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4566 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),Z5347,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2117 121),Z6284,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,(R Z7197 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4756 u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5537,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2321 u61 61),Z6672,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3642,(R Z7421 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4920 u84 84) u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1612 28),(R Z5658 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2620,Z6813,Z2620,Z2620⟩,⟨(R Z4002 u100 100),Z7628,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5132 u84 84) u100 100) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z5968,Z1897,Z1897⟩,⟨Z2914,(R Z6917 u80 80),Z2914,Z2914⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4618 u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1048,(R Z5376 u114 114),Z1048,Z1048⟩,⟨(R Z2183 u122 122),Z6360,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3443,Z7242,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R Z4814 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R (R Z5583 u117 117) u127 127),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R u126 Z2390 126),Z6731,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3715,(R Z7475 u80 80),Z3715,Z3715⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z4987 u117 117),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1704 65),(R Z5699 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2685,Z6837,Z2685,Z2685⟩,⟨Z4071,Z7700,Z4071,Z4071⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5166 u84 84) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1955,Z6040,Z1955,Z1955⟩,⟨(R u121 Z2962 121),Z6953,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4482 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z5227,Z895,Z895⟩,⟨Z2030,Z6136,Z2030,Z2030⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z7029,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z291,(R Z4671 u127 127),Z291,Z291⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5403 u114 114),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z2241 u99 99),Z6476,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3501,(R Z7299 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z482,Z4859,Z482,Z482⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5619 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6763,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3808,Z7564,Z3808,Z3808⟩⟩,⟨⟨Z653,(R (R Z5069 u84 84) u117 117),Z653,Z653⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z5795 u127 127),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨Z2825,Z6875,Z2825,Z2825⟩,⟨(R Z4154 u84 84),Z7791,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4527,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z972 28),(R Z5292 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6224,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z320 71),(R Z4711 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,(R Z5517 u117 117),Z1197,Z1197⟩,⟨(R u124 Z2278 124),Z6588,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3585,Z7364,Z3585,Z3585⟩⟩,⟨⟨Z541,(R Z4905 u84 84),Z541,Z541⟩,⟨(R u27 Z1560 27),(R Z5638 u114 114),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6794,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3883,Z7606,Z3883,Z3883⟩⟩,⟨⟨(R u7 Z710 7),(R Z5118 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,(R (R Z5839 u114 114) u117 117),Z1836,Z1836⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6895,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z4263⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4578,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z988 28),(R Z5353 u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 Z2125 121),(R Z6300 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3388,Z7202,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4762 u84 84) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1268 121),Z5552,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2334,Z6700,Z2334,Z2334⟩,⟨Z3649,(R Z7438 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u28 Z562 28),(R Z4933 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5672 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2640,Z6817,Z2640,Z2640⟩,⟨Z4011,Z7637,Z4011,Z4011⟩⟩,⟨⟨Z770,(R Z5138 u84 84),Z770,Z770⟩,⟨(R (R Z1920 u103 103) u117 117),Z5984,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6924,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4627 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1074 u117 117),Z5383,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2188 u122 122),Z6392,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3451,Z7261,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z428 65),Z4831,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5589 u100 100),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2396,Z6744,Z2396,Z2396⟩,⟨Z3733,Z7492,Z3733,Z3733⟩⟩,⟨⟨Z605,(R (R Z4998 u100 100) u117 117),Z605,Z605⟩,⟨Z1724,(R (R Z5706 u100 100) u127 127),Z1724,Z1724⟩,⟨(R u54 Z2722 54),Z6851,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4083,Z7707,Z4083,Z4083⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5174 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1965,Z6056,Z1965,Z1965⟩,⟨(R u57 Z3029 57),Z6968,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31938 ok31938)
