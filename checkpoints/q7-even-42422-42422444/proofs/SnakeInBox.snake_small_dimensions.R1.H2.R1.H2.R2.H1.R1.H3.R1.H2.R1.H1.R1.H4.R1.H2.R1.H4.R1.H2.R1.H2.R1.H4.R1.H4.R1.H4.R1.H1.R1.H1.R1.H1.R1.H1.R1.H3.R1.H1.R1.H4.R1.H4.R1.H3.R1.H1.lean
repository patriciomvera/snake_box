import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s35367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 1008922875233304660) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 118761215451216) (lf 15235342531) (lf 15235342531)) (node (lf 130857655943338) (lf 828753601236353050) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 79791760605864921497911300) (lf 128652189450280) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 128650914381864) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (node (lf 208915397443676) (lf 972874287675736102) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5436219409) (lf 9329115222) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 8634058111277509328950) (lf 106114751783085) (lf 106114751783085)) (node (lf 15034163412) (lf 7674521151578461880332) (lf 15034163412) (lf 15034163412)) (node (lf 3326235) (lf 999907981276201030) (lf 3326235) (lf 3326235))) (node (node (lf 1270031589404983306) (lf 1053958868151468056) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 104466222563482) (lf 981901275053113428) (lf 104466222563482) (lf 104466222563482)) (node (lf 1008928926708908190) (lf 7453367392674450538516) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369))) (node (node (node (lf 1204359) (lf 94567060045848) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 1053965468576858208) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 5534689829625983565832) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718383) (lf 972874287273082912) (lf 17114718383) (lf 17114718383))) (node (node (lf 1400971) (lf 100060390408199) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786292772) (lf 1053936877918814252) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 999900281473581064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203706269886) (lf 7674737338654227218470) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5570207763) (lf 9060679782) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 8265096213702441074752) (lf 1466515) (lf 1466515)) (node (lf 122610379350171) (lf 7305703363693911605260) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195179) (lf 972891881472655422) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230805) (lf 139646433427480) (lf 121506572230805) (lf 121506572230805)) (node (lf 96114251527134608588390430) (lf 1053965465221333078) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025179345) (lf 8191048005539336503318) (lf 123710025179345) (lf 123710025179345)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 139647037456408) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 1144008871808172072) (lf 11611185285) (lf 11611185285)) (node (lf 1477220814650114056) (lf 6051207670890045292552) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 679987) (lf 1071975469308297248) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 105557948629003) (lf 385035) (lf 385035)) (node (lf 846773498580123788) (lf 8634058105779951190060) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839151123) (lf 8781541966586139164680) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 7674737340853250474026) (lf 3227913) (lf 3227913))) (node (node (lf 5704425477) (lf 128653330300952) (lf 5704425477) (lf 5704425477)) (node (lf 105015777091751) (lf 981901273039798344) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 1071975467966119948) (lf 761941) (lf 761941)) (node (lf 3473717) (lf 972891882009526342) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 954857689472204844) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 123153356210272) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925347) (lf 972867689532129302) (lf 1925347) (lf 1925347)) (lf 3391851))) (node (node (node (lf 73735) (lf 10470088824) (lf 73735) (lf 73735)) (node (lf 100066766635142) (lf 116556286296104) (lf 100066766635142) (lf 100066766635142)) (node (lf 5033730061) (lf 828750301493461000) (lf 5033730061) (lf 5033730061)) (node (lf 8523800631) (lf 999900283352629284) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 8053653515) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 981884780365283382) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 7010429357724455305228) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195157) (lf 972886382974910512) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 1053942375476805656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1053965465221333064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 7674584206371291693076) (lf 69825498701855) (lf 69825498701855)) (lf 3211591)) (node (node (lf 12819095707) (lf 954868684588482624) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118384) (lf 118757188919316) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400238163494748198) (lf 1071957876451164182) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 1008894837821505680) (lf 1144030864054665300) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 892973) (lf 972886381498515482) (lf 892973) (lf 892973))) (node (node (lf 79174032212100) (lf 819749693805658123) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772016811) (lf 8264961094718503436332) (lf 15772016811) (lf 15772016811)) (node (lf 7449731143) (lf 828755799051681800) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 909828290939273254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14026940557) (lf 119853613269003) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 1008906380142968886) (lf 12953460909) (lf 12953460909)) (node (lf 1835225) (lf 7305604284502109274124) (lf 1835225) (lf 1835225)) (node (lf 3277089) (lf 1071967774337515594) (lf 3277089) (lf 3277089))) (node (node (lf 10537361555) (lf 8053768216) (lf 10537361555) (lf 10537361555)) (node (lf 1581245) (lf 1008922872817385556) (lf 1581245) (lf 1581245)) (node (lf 1144036915530023070) (lf 7674737328758622568468) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391829))) (node (node (node (lf 1335435) (lf 4832034827) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 10469965926) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 6124985639985762959368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958097) (lf 118759605141536) (lf 1958097) (lf 1958097))) (node (node (lf 9887652990688889487364) (lf 954863182198259723) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223433) (lf 7674701293364533772296) (lf 6510223433) (lf 6510223433)) (node (lf 3227907) (lf 8191291208715307974694) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 139646433280011) (lf 10134659219) (lf 10134659219)) (node (lf 20669825044) (lf 9371900858127027437632) (lf 20669825044) (lf 20669825044)) (node (lf 122610245001371) (lf 891813890684928012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326251) (lf 7453376426261984362564) (lf 3326251) (lf 3326251))) (node (node (lf 103914654638229) (lf 10469572648) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575583) (lf 139646433280086) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961569) (lf 828750302432985110) (lf 123709890961569) (lf 123709890961569)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 100066027552779) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 1053942375476805672) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181295691) (lf 7231799291609604079624) (lf 7181295691) (lf 7181295691)) (node (lf 2023603) (lf 828755800930730020) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 1008911878707740736) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 8634085127377715462188) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 8191291192222633558024) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 909828291610361904) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 119852807553048) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 1144030862041055304) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 7674521155976508391444) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 1071975471858434118) (lf 3522871) (lf 3522871))) (node (node (lf 6375612447) (lf 94568469807148) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 128650914381926) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 972868789043773462) (lf 15772442787) (lf 15772442787)) (lf 3162479))) (node (node (node (lf 1122439) (lf 94567060045864) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 6845808680) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787917) (lf 7453205256490795139080) (lf 6241787917) (lf 6241787917)) (node (lf 17114783927) (lf 972881984123027492) (lf 17114783927) (lf 17114783927))) (node (node (lf 1695919) (lf 981901276059746388) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1144014369366540342) (lf 16040452267) (lf 16040452267)) (node (lf 972894631594852500) (lf 7674512144379207122956) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227927) (lf 1071975470382039088) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 981890277923356696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 139646433280072) (lf 12886417590) (lf 12886417590)) (node (lf 105784551419033653416149022) (lf 7674593213570546450452) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342663)) (node (node (lf 14966841503) (lf 105563586232384) (lf 14966841503) (lf 14966841503)) (node (lf 869298094524989600) (lf 101165808181280) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61030076801067) (lf 7453367393773962166294) (lf 61030076801067) (lf 61030076801067)) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 548883) (lf 548883)) (node (lf 1008911880453062800) (lf 10469965910) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5704818693) (lf 6272523563778688778248) (lf 5704818693) (lf 5704818693)) (node (lf 13503516619794991923246) (lf 7231871362397781671968) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9664798852) (lf 94567060389932) (lf 9664798852) (lf 9664798852)) (node (lf 26941055131685) (lf 864785692227010604) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 7674638242969750470664) (lf 14966989007) (lf 14966989007)) (node (lf 14093884496544365527102) (lf 1071957877524906022) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879587985) (lf 1144034161180262490) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1053942376416755766) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 972867688861040652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 130856380727406) (lf 3227943) (lf 3227943))) (node (node (lf 14698143899) (lf 119854821228568) (lf 14698143899) (lf 14698143899)) (node (lf 12953559197) (lf 1144030862041202772) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 7674755343157132083220) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539285))) (node (node (node (lf 1597603) (lf 119855827861528) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 139648446742648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 7231790284410349322248) (lf 113263053914246) (lf 113263053914246)) (node (lf 15973613744) (lf 7674728328156437577760) (lf 15973613744) (lf 15973613744))) (node (node (lf 6346382602072256233604) (lf 1008906381149601846) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 981879282807259180) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 7453367386077380771848) (lf 15101206673) (lf 15101206673)) (node (lf 3350935) (lf 972874287944171562) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 139646433427467) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 8265123235300205346880) (lf 34638307581975) (lf 34638307581975)) (node (lf 990912328639266970) (lf 999900281742016524) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178801) (lf 972891881875308612) (lf 3178801) (lf 3178801))) (node (node (lf 103914386137229) (lf 123155772080168) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117039) (lf 8634085152666482901082) (lf 140200686117039) (lf 140200686117039)) (node (lf 1013431976714764448) (lf 7674566193072293806102) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 116558702633044) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 5771952168) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 8191029983444245594120) (lf 129207314768067) (lf 129207314768067)) (node (lf 135255098540210) (lf 7453277329477995986980) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187975) (lf 9060401224) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 94566053888044) (lf 3154468903) (lf 3154468903)) (node (lf 1531274456545771588) (lf 5534689831825006821388) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3293453) (lf 1071957878195994672) (lf 3293453) (lf 3293453))) (node (node (lf 954848892909928580) (lf 8053391384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 128649974693960) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 828750302298767380) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 999917878491463760) (lf 3309887) (lf 3309887))) (node (node (lf 4228112407) (lf 864791194482769974) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 630578722877046792) (lf 106115691421873) (lf 106115691421873)) (node (lf 15168209060) (lf 7305703369191469744150) (lf 15168209060) (lf 15168209060)) (lf 3309935))) (node (node (node (lf 1122313) (lf 4832165899) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508168) (lf 1053962166686400552) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12249124504285802479628) (lf 6272631650169745866760) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 25233924214) (lf 972886382169604132) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731789) (lf 116556286296075) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 954863184614424630) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 5903633720499123699724) (lf 52232641470487) (lf 52232641470487)) (node (lf 3424537) (lf 909834889216999492) (lf 3424537) (lf 3424537))) (node (node (lf 819742003734659206) (lf 116553870278680) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819341483) (lf 981901273039814740) (lf 12819341483) (lf 12819341483)) (node (lf 123710025195727) (lf 7305703368091958116372) (lf 123710025195727) (lf 123710025195727)) (lf 3490121)) (node (node (lf 10625612834976808763408) (lf 119857237147720) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5570617411) (lf 101166479269930) (lf 5570617411) (lf 5570617411)) (node (lf 109412288176133265261412394) (lf 7674737329858134196246) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 9060532235) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 1053962170041974874) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 7305541231908302716936) (lf 1630279) (lf 1630279)) (node (lf 17114718443) (lf 8191102054232423186464) (lf 17114718443) (lf 17114718443))) (node (node (lf 352267) (lf 1053936880133685292) (lf 352267) (lf 352267)) (node (lf 59926403964941) (lf 94563771940908) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 891813890416492552) (lf 16040714443) (lf 16040714443)) (node (lf 140203773386943) (lf 7305793449980110340134) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 123154362990688) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 1008911876090298432) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357895706) (lf 828755799320117260) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3375401) (lf 972885284402790462) (lf 3375401) (lf 3375401))) (node (node (lf 88521223397517) (lf 1144037459110920216) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956079) (lf 119853613269078) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401323032608) (lf 999917874464931860) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 128652189450264) (lf 1409359877) (lf 1409359877)) (node (lf 3020234789) (lf 94563771711528) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 972858892499451912) (lf 40136939708425) (lf 40136939708425)) (node (lf 974899) (lf 972886381901168672) (lf 974899) (lf 974899))) (node (node (lf 774704907278172292) (lf 100063611633675) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 94566053756972) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 7453376393276635529224) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 118759605223466) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 10469572632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1008911877701107776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 972886380558991372) (lf 6241869909) (lf 6241869909)) (node (lf 3309873) (lf 1071975471724216388) (lf 3309873) (lf 3309873))) (node (node (lf 8117414157133615939732) (lf 139648446742568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325167) (lf 119854821326938) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 6493992586751244533782) (lf 1859683) (lf 1859683)) (lf 3408231))) (node (node (node (lf 11074183301) (lf 119857237549146) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 139646433034280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173196812426) (lf 7674539163777948139528) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147479) (lf 891813892295540772) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 6845693963) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 7822284278442500816950) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 6124985642184786214924) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260687) (lf 972885283463266352) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 1053936877918584856) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 119853613269064) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034719) (lf 972865490374623252) (lf 53332690034719) (lf 53332690034719)) (lf 3440961)) (node (node (lf 10805829783) (lf 100066027946038) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 936823497538797576) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 891813891356016662) (lf 61029808136231) (lf 61029808136231)) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 119855827861544) (lf 40133852274697) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 123153356161064) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 7674584199774221926408) (lf 5436465227) (lf 5436465227)) (node (lf 1007707) (lf 1071975469576732708) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 9060532310) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 100062403936310) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104422856248672326) (lf 828744804203675660) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195163) (lf 1071964475802632260) (lf 3195163) (lf 3195163))) (node (node (lf 18143619751945) (lf 6845693976) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819259547) (lf 116556286312532) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862815) (lf 118759605043220) (lf 140202833862815) (lf 140202833862815)) (lf 3391821)) (node (node (lf 106113677910173) (lf 10469965896) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 122058139721822) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962027) (lf 972891878788300822) (lf 131407411962027) (lf 131407411962027)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 116558702362708) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 130856380227694) (lf 14161633475) (lf 14161633475)) (node (lf 129207784521898) (lf 891813891624452122) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 79791760605869319544422404) (lf 9060679720) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129204227498147) (lf 139646433427496) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 7674593206973476683784) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 855785095410728998) (lf 1810621) (lf 1810621))) (node (node (lf 9731940489) (lf 139647037456470) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 981884782378696758) (lf 11879702701) (lf 11879702701)) (node (lf 15034163412) (lf 972859992279531532) (lf 15034163412) (lf 15034163412)) (node (lf 3178785) (lf 1071965575314260038) (lf 3178785) (lf 3178785))) (node (node (lf 1270064574955216906) (lf 116556286296088) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 104466222497946) (lf 9371927890719907987540) (lf 104466222497946) (lf 104466222497946)) (node (lf 1144037465621479582) (lf 7674728321559367811092) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3293521))) (node (node (node (lf 1335431) (lf 100064618266648) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 123155772276832) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 5682263782215928414216) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485263) (lf 882806692772347936) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1663115) (lf 100064618414134) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292748) (lf 94566053642284) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 1071957875511640072) (lf 1712209) (lf 1712209)) (node (lf 3162371) (lf 972886382303821862) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 8053899275) (lf 1812127763) (lf 1812127763)) (node (lf 20669939748) (lf 954868680964603968) (lf 20669939748) (lf 20669939748)) (node (lf 121510733373595) (lf 972874285930905612) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 999917877283504190) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186381) (lf 94568469332008) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732696719070564040734) (lf 123153356161110) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025179297) (lf 6051252714582900473878) (lf 123710025179297) (lf 123710025179297)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 10470088744) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 100060390408232) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477224663142154248) (lf 6124994647185017716744) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13651140118577370775602) (lf 828753601907441700) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647179) (lf 954868679756480523) (lf 647179) (lf 647179)) (node (lf 846771849111306380) (lf 981879284820557868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698586323) (lf 7674755336560062316552) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 855785096081817648) (lf 3260681) (lf 3260681))) (node (node (lf 10182981044251920580612) (lf 10469965848) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 116555078336584) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 828744804740546580) (lf 15101305051) (lf 15101305051)) (node (lf 3522869) (lf 8191291226307494019142) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 94568469676076) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1053965466160939104) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 828753600967917590) (lf 1859779) (lf 1859779)) (lf 3441003))) (node (node (node (lf 188423) (lf 10469965835) (lf 188423) (lf 188423)) (node (lf 100067236438150) (lf 1144030862041055272) (lf 100067236438150) (lf 100067236438150)) (node (lf 6241738765) (lf 7010483398720960593928) (lf 6241738765) (lf 6241738765)) (node (lf 7986798679) (lf 1071957877390688292) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 9329115208) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1008906378532159542) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 7231790286609372577804) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277077) (lf 8191246178216592326704) (lf 3277077) (lf 3277077))) (node (node (lf 84023517438318590189256710) (lf 100063611633688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 123153356161096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 828753600833699860) (lf 52232909938767) (lf 52232909938767)) (lf 3227975)) (node (node (lf 14966579355) (lf 105563585953856) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 101165137092630) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400242012120989734) (lf 7305766419586253045782) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 1008911880453079196) (lf 119857237147734) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4899512387) (lf 5903588682303826657288) (lf 4899512387) (lf 4899512387)) (node (lf 1957999) (lf 999917874867585050) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 864785690750451723) (lf 79174032212100) (lf 79174032212100)) (node (lf 15771984035) (lf 8633895976193365557292) (lf 15771984035) (lf 15771984035)) (node (lf 7449862223) (lf 828759097586614280) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529118) (lf 936849888703545382) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805715081) (lf 119854821228551) (lf 10805715081) (lf 10805715081)) (node (lf 11879686289) (lf 9371954895824997842998) (lf 11879686289) (lf 11879686289)) (node (lf 15034163412) (lf 7453178237092054122508) (lf 15034163412) (lf 15034163412)) (node (lf 3326241) (lf 118761215950928) (lf 3326241) (lf 3326241))) (node (node (lf 120407060603027) (lf 139646433148952) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548461) (lf 9371954912317672259668) (lf 1548461) (lf 1548461)) (node (lf 1843297) (lf 972886381095862292) (lf 1843297) (lf 1843297)) (lf 3424597))) (node (node (node (lf 1597579) (lf 116557292929048) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 139648446742630) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 6493920521460625080328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958065) (lf 999900283084193824) (lf 1958065) (lf 1958065))) (node (node (lf 95117487743109) (lf 100064618528822) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511147) (lf 8634031084182186917932) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 972881982243979272) (lf 53331750363153) (lf 53331750363153)) (node (lf 3252619) (lf 999917875672891430) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 128650914381835) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 981890277923536960) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 909828289194442764) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391789) (lf 972886384317087812) (lf 3391789) (lf 3391789))) (node (node (lf 121506840682645) (lf 116558702215208) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114341567) (lf 128650914381910) (lf 17114341567) (lf 17114341567)) (node (lf 123709890896033) (lf 7010483406417541988374) (lf 123709890896033) (lf 123709890896033)) (lf 3342687))) (node (node (node (lf 9463472261) (lf 105563585773579) (lf 9463472261) (lf 9463472261)) (node (lf 56628003282983) (lf 100063611633704) (lf 56628003282983) (lf 56628003282983)) (node (lf 7181393995) (lf 7305586267904576503816) (lf 7181393995) (lf 7181393995)) (node (lf 1859795) (lf 972870989006585892) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 105562176946240) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1008900882584829996) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8781587002582412951560) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 936849889374634032) (lf 3195149) (lf 3195149))) (node (node (lf 954848892909928580) (lf 123151745089560) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 119852807929928) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 972859992816402452) (lf 15101304989) (lf 15101304989)) (node (lf 3162431) (lf 8781650087062056714310) (lf 3162431) (lf 3162431))) (node (node (lf 2080595991) (lf 1053936881274535980) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 1144042956669141094) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859781) (lf 6494019608349008805910) (lf 1859781) (lf 1859781)) (lf 3244399))) (node (node (node (lf 1237127) (lf 100064618266664) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 8053768232) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315529741) (lf 7674566185375712411656) (lf 7315529741) (lf 7315529741)) (node (lf 17047675062) (lf 8191210142822503530532) (lf 17047675062) (lf 17047675062))) (node (node (lf 7600842271574581133446) (lf 1008922873824018516) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 8265096208204882935862) (lf 12819226791) (lf 12819226791)) (node (lf 990909030104334484) (lf 972858892767887372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3277079) (lf 891817192172601406) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 1008911876090232856) (lf 86871553228934) (lf 86871553228934)) (node (lf 1515702) (lf 128650914381896) (lf 1515702) (lf 1515702)) (node (lf 105785658228184424664121374) (lf 972868788909555732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408201)) (node (node (lf 1318945) (lf 1144019868938387520) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 118757994225696) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 7674728322658879438870) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)))) (node (node (node (node (lf 548899) (lf 100064618266635) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 139648446742614) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 6493884492663606050824) (lf 14295802051) (lf 14295802051)) (node (lf 13503584176538449985582) (lf 7305658338692754096160) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1138699) (lf 981879282806915083) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 8043645201829859950636) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 972874285662470152) (lf 16040730831) (lf 16040730831)) (node (lf 140204310388959) (lf 7305766428382346068006) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14027071633) (lf 123154362843232) (lf 14027071633) (lf 14027071633)) (node (lf 450611) (lf 1144014369366933558) (lf 450611) (lf 450611)) (node (lf 50033349713947) (lf 828753600296828940) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260711) (lf 1071978769453793374) (lf 3260711) (lf 3260711))) (node (node (lf 14698111123) (lf 1144034160575987736) (lf 14698111123) (lf 14698111123)) (node (lf 12684992669) (lf 1053958869091172436) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348640) (lf 972891878654083092) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 123154362794008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 864785690750451752) (lf 1351717) (lf 1351717)) (node (lf 13356253318) (lf 7305577260705321746440) (lf 13356253318) (lf 13356253318)) (node (lf 1007735) (lf 972885282389524512) (lf 1007735) (lf 1007735))) (node (node (lf 702640716170477700) (lf 100064618659894) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460059277) (lf 1008900880974135340) (lf 103915460059277) (lf 103915460059277)) (node (lf 123159329751184) (lf 7674728314962298044424) (lf 123159329751184) (lf 123159329751184)) (node (lf 3416479) (lf 882806693443436586) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 10469310488) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161703) (lf 8634058116775067467840) (lf 65425170161703) (lf 65425170161703)) (node (lf 999919527894007962) (lf 972881982512414732) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211569) (lf 8191291225207982391364) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 10469818408) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 1008926171352268890) (lf 12819292335) (lf 12819292335)) (node (lf 1013431976714698912) (lf 972865490508840982) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 116558702665812) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 123151745351720) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 5903651732698609958920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 7674638258362913259556) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 119855827861576) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1144008871808647212) (lf 4228243499) (lf 4228243499)) (node (lf 1531274456545771540) (lf 5682263784414951669772) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 3162383) (lf 7305766433879904206896) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747780) (lf 139646432772120) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802505322663) (lf 8053768264) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 7231844334202947633172) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326271) (lf 1071975472529522768) (lf 3326271) (lf 3326271))) (node (node (lf 6375596055) (lf 100066027700278) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 666607519896076296) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029808365639) (lf 7674638250666331865110) (lf 61029808365639) (lf 61029808365639)) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 9328721960) (lf 22541666164741) (lf 22541666164741)) (node (lf 1333091880732491784) (lf 119854821228584) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12249124504285399777292) (lf 6493992579054663139336) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 3080313) (lf 972891879727824932) (lf 3080313) (lf 3080313))) (node (node (lf 3288473613) (lf 1144030862645379156) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 9371900852629469298742) (lf 26941189365801) (lf 26941189365801)) (node (lf 47834326425623) (lf 6051207673089068548108) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 936856486981271620) (lf 3490073) (lf 3490073))) (node (node (lf 18143619768341) (lf 5771952152) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819341467) (lf 1008922871206690900) (lf 12819341467) (lf 12819341467)) (node (lf 140202833862875) (lf 972874286467776532) (lf 140202833862875) (lf 140202833862875)) (lf 3195211)) (node (node (lf 10625756950164884619280) (lf 123155772080200) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 6644359235) (lf 104465953677374) (lf 6644359235) (lf 6644359235)) (node (lf 109412288167125515646877738) (lf 972886381230080022) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 139647037456395) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 119857237393498) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 7453115184498247565320) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040943823) (lf 828759099197227040) (lf 16040943823) (lf 16040943823))) (node (node (lf 614411) (lf 94566053412875) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 981879282807144492) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 909828288926007304) (lf 14966972615) (lf 14966972615)) (node (lf 140204243271902) (lf 7674728331454972461094) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1543675923) (lf 123153356161035) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 105561169920064) (lf 12282388643) (lf 12282388643)) (node (lf 104576584816600607743361050) (lf 7453250294686092181516) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424553) (lf 7674737351848366751806) (lf 3424553) (lf 3424553))) (node (node (lf 103914654638235) (lf 8053899288) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956063) (lf 1053962166686400598) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025212121) (lf 5903651740395191353366) (lf 123710025212121) (lf 123710025212121)) (lf 3359067))) (node (node (node (lf 2483101701) (lf 9060679704) (lf 2483101701) (lf 2483101701)) (node (lf 2751766533) (lf 981879282806915112) (lf 2751766533) (lf 2751766533)) (node (lf 44535120453641) (lf 8191020976244990836744) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007699) (lf 8191246169420499304480) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 100064887242806) (lf 253969) (lf 253969)) (node (lf 103915460010125) (lf 1144008871808516140) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933443) (lf 7674737322161552801800) (lf 5704933443) (lf 5704933443)) (node (lf 3383707) (lf 999900283755282474) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 116558702215192) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1053947873035337792) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761947) (lf 8191264172823892541452) (lf 761947) (lf 761947)) (node (lf 3375413) (lf 7674755370644922777670) (lf 3375413) (lf 3375413))) (node (node (lf 8117414157133615939724) (lf 819749700650844204) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 1053962167626055770) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 828752501456273430) (lf 7181492323) (lf 7181492323)) (lf 3424615))) (node (node (node (lf 13221666949) (lf 123155772399712) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360931) (lf 981901273039798312) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634058124478159274122) (lf 6051252706886319079432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 909828290805055524) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 128651921014856) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 8633941017687197483062) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530389) (lf 6272559594774731063308) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293455) (lf 8191237171017337569328) (lf 3293455) (lf 3293455))) (node (node (lf 30238650343447) (lf 94566053412888) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 1053962166686400584) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001999) (lf 8191075026037589147668) (lf 53332690001999) (lf 53332690001999)) (lf 3522881)) (node (node (lf 12819112095) (lf 1053942378832674870) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171361) (lf 118756383612936) (lf 106115557171361) (lf 106115557171361)) (node (lf 65427854647335) (lf 936849887629803542) (lf 65427854647335) (lf 65427854647335)) (lf 3424627))) (node (node (node (lf 40134926082057) (lf 123154362794024) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 1144037459110920232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 972867688592605192) (lf 5436465223) (lf 5436465223)) (node (lf 1007725) (lf 828755801064947750) (lf 1007725) (lf 1007725))) (node (node (lf 5435957257) (lf 6845808651) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 100063611895862) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672278) (lf 7231799293808627335180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244315) (lf 909835988728627270) (lf 3244315) (lf 3244315))) (node (node (lf 1261025489527685128) (lf 128649974579224) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819194011) (lf 1144030862041071700) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612367) (lf 7305766418486741418004) (lf 140202699612367) (lf 140202699612367)) (lf 3457357)) (node (node (lf 123705863954589) (lf 139648446742600) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 118760007491646) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 8191291199919214952470) (lf 131407411765419) (lf 131407411765419)) (lf 3473789))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 1053958871507091540) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 5460866824533992112136) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 118759605092378) (lf 893035) (lf 893035))) (node (node (lf 79791760605869320014209030) (lf 8053391371) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 819749695013699628) (lf 15772000427) (lf 15772000427)) (node (lf 7449731147) (lf 972868788104249352) (lf 7449731147) (lf 7449731147)) (node (lf 1802428) (lf 882806693175001126) (lf 1802428) (lf 1802428))) (node (node (lf 10805715085) (lf 139646433148939) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 9371927874227233570870) (lf 12953460911) (lf 12953460911)) (node (lf 15034163412) (lf 6125012663782550487052) (lf 15034163412) (lf 15034163412)) (node (lf 3211553) (lf 936859785516154954) (lf 3211553) (lf 3211553))) (node (node (lf 10404368998033136959498) (lf 119852807929880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103366039781530) (lf 1008922871609426004) (lf 103366039781530) (lf 103366039781530)) (node (lf 9371954918371161129118) (lf 972885281584218132) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342673))) (node (node (node (lf 1597575) (lf 105562176487448) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 1144037461124431968) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 5903624711100845686792) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203773485231) (lf 891813892027105312) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155085) (lf 100060390408203) (lf 1155085) (lf 1155085)) (node (lf 11068532857727317475340) (lf 1144008871808401452) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465225) (lf 7231979435594699227144) (lf 5436465225) (lf 5436465225)) (node (lf 3187075) (lf 8191246172719034187814) (lf 3187075) (lf 3187075))) (node (node (lf 3422740499) (lf 9329115238) (lf 3422740499) (lf 3422740499)) (node (lf 20669939732) (lf 8634031095177303195712) (lf 20669939732) (lf 20669939732)) (node (lf 122610245066955) (lf 855785093665898508) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 1071975471321563198) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 100066027552808) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575607) (lf 1144037459110920278) (lf 12953575607) (lf 12953575607)) (node (lf 123710025113761) (lf 6125039690877872898070) (lf 123710025113761) (lf 123710025113761)) (lf 3244383))) (node (node (node (lf 2483200005) (lf 94568469331979) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1008906378532012072) (lf 1368103) (lf 1368103)) (node (lf 1477224663142137864) (lf 6493929528659879837704) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2023651) (lf 7305658340891777351716) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 105562176667712) (lf 385031) (lf 385031)) (node (lf 846773498580074636) (lf 9371927868729675431980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916739) (lf 972888579313844232) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 882806693846089776) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 139648446742552) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 1053958868151468104) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853205) (lf 7231799298206673846292) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 8781587036667273412678) (lf 3359031) (lf 3359031))) (node (node (lf 2214846487) (lf 981879287236476972) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 9371999954911015813216) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859747) (lf 7305658333195195957270) (lf 1859747) (lf 1859747)) (lf 3457387))) (node (node (node (lf 319495) (lf 10470121592) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 119852807929896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315529797) (lf 7231844327605877866504) (lf 7315529797) (lf 7315529797)) (node (lf 7986798647) (lf 7305766427282834440228) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 139647037456456) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1053942375476953142) (lf 11745452199) (lf 11745452199)) (node (lf 990910679573217476) (lf 7305577262904345001996) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162391) (lf 972891880533131312) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279848181766) (lf 105557948629016) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12886417590) (lf 1144037459110920264) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451415) (lf 7231871355800711905300) (lf 69825364451415) (lf 69825364451415)) (lf 3260743)) (node (node (lf 12819095703) (lf 105563586084928) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 118757323137046) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925227) (lf 8191210135125922136086) (lf 1925227) (lf 1925227)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 9059893259) (lf 548875) (lf 548875)) (node (lf 8265006124671624773776) (lf 123155772080214) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5704818755) (lf 6051162634893771505672) (lf 5704818755) (lf 5704818755)) (node (lf 69826438324327) (lf 7305649331493499338784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9195012228) (lf 94567060275244) (lf 9195012228) (lf 9195012228)) (node (lf 8633859947400709554314) (lf 819749698234925100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 7231916385199915925512) (lf 14027448523) (lf 14027448523)) (node (lf 14093884496544902529086) (lf 118759605190694) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879456905) (lf 119855828107354) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 100063612026934) (lf 12953460881) (lf 12953460881)) (node (lf 1794139) (lf 8781343810401557757964) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 999913478834339920) (lf 3162407) (lf 3162407))) (node (node (lf 14698127515) (lf 1008926169741606936) (lf 14698127515) (lf 14698127515)) (node (lf 1548445) (lf 1053958868151615572) (lf 1548445) (lf 1548445)) (node (lf 53332690051105) (lf 8191246162823429537812) (lf 53332690051105) (lf 53332690051105)) (lf 3473749))) (node (node (node (lf 1335443) (lf 9060401176) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 128653330415722) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 828743704423596040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040730801) (lf 972881983854592032) (lf 16040730801) (lf 16040730801))) (node (node (lf 95118293082253) (lf 981884783385329718) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 954857687056285740) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 8191210127429340741640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3260675) (lf 1071975469710950438) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 128652189565034) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 1008911876090413120) (lf 34638307680295) (lf 34638307680295)) (node (lf 999920078253867162) (lf 936849886958714892) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457325) (lf 8191246189211708604484) (lf 3457325) (lf 3457325))) (node (node (lf 103914654638221) (lf 10469687336) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372703) (lf 1144042956669141078) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622460577) (lf 7231844335302459260950) (lf 123709622460577) (lf 123709622460577)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 10470088776) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 1053947873035026472) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 7674521149379438624776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 828759099465662500) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 105561169854475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 9371954890327439704108) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 999917873659625480) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 118759605272624) (lf 3244301) (lf 3244301))) (node (node (lf 116558702747794) (lf 6845431832) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642841239) (lf 123151745466440) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 8191029990041315360788) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 8191291228506517274698) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 94568469954604) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 139646433427558) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859749) (lf 828755799991205910) (lf 1859749) (lf 1859749)) (lf 3260783))) (node (node (node (lf 1368199) (lf 100059182333963) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 1008926169741606952) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285802479684) (lf 972865489569316872) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 25233924214) (lf 7453376408669798318116) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 116557293076564) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 954863183406465078) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573102740) (lf 8191020978444014092300) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293463) (lf 118760007991358) (lf 3293463) (lf 3293463))) (node (node (lf 100065692762246) (lf 1053947873035026456) (lf 100065692762246) (lf 100065692762246)) (node (lf 12886417590) (lf 1144042956669141064) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424395685918) (lf 828759098391920660) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3424585)) (node (node (lf 53330676293657) (lf 116558702215240) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 101166210834470) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609034) (lf 972885281718435862) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1008926173768187994) (lf 2617548835) (lf 2617548835)) (node (lf 14295801989) (lf 828739306377019400) (lf 14295801989) (lf 14295801989)) (node (lf 13503584176538181550126) (lf 7674593220167616217120) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 106507) (lf 1008900883591462956) (lf 106507) (lf 106507)) (node (lf 59926672416811) (lf 864785693300752428) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893198023) (lf 855785093397463048) (lf 13893198023) (lf 13893198023)) (node (lf 140204310388927) (lf 972881984257245222) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14027202705) (lf 123152148201483) (lf 14027202705) (lf 14027202705)) (node (lf 417827) (lf 105558888218688) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961290) (lf 7305658327697637818380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3309863) (lf 7305793463174249873470) (lf 3309863) (lf 3309863))) (node (node (lf 8043492070650799079562) (lf 1053965465221333016) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 9371999948313946046548) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 8191291198819703324692) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424599))) (node (node (node (lf 1089541) (lf 9060532248) (lf 1089541) (lf 1089541)) (node (lf 2751766563) (lf 94562832187432) (lf 2751766563) (lf 2751766563)) (node (lf 13826056326) (lf 7453151213295266594824) (lf 13826056326) (lf 13826056326)) (node (lf 974947) (lf 8191237162221244547104) (lf 974947) (lf 974947))) (node (node (lf 774698310208405636) (lf 100062403674123) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 94564845797420) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 972885280778911752) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 891813892698193962) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 94568469331992) (lf 12013756563) (lf 12013756563)) (node (lf 65424633159703) (lf 981890279936835648) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 7674728317161321299980) (lf 1810525) (lf 1810525)) (node (lf 3244337) (lf 8781587035567761784900) (lf 3244337) (lf 3244337))) (node (node (lf 6936696433977169445004) (lf 128653330300968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819292319) (lf 9371954915616207143002) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976446263456) (lf 8191075027137100775446) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 10470088790) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 128649974579240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 7231817306008113594376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8523817079) (lf 972874287541518372) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 123154362794056) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1053936878858616876) (lf 7449468971) (lf 7449468971)) (node (lf 12544200348022960848916) (lf 5903624713299868942348) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211535) (lf 7305793455477668479024) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 864785690750451736) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 139646433149000) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 7305631310497920057364) (lf 53332690034767) (lf 53332690034767)) (lf 3350935)) (node (node (lf 6375858207) (lf 954863187030343734) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 675614719150833672) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365607) (lf 972874286601994262) (lf 61029808365607) (lf 61029808365607)) (lf 3482023))) (node (node (node (lf 40133852209157) (lf 116557292929064) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 1144034160575987752) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802430476) (lf 828752500516749320) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1040507) (lf 8191291207615796346916) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 119855827861590) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 981884780365398070) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641372183) (lf 6272568601973985820684) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522841) (lf 118760410644548) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 119852807815192) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684976283) (lf 116555078352980) (lf 12684976283) (lf 12684976283)) (node (lf 123710025195679) (lf 891813891221798932) (lf 123710025195679) (lf 123710025195679)) (lf 3260747)) (node (node (lf 10625756967207516225552) (lf 10469818440) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 108864000188486) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176132714901618730) (lf 8191246163922941165590) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 10470088728) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 1144034162589548634) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 7674476113383164837896) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040943791) (lf 7231916398394055458848) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155211) (lf 94567329103916) (lf 1155211) (lf 1155211)) (node (lf 59926403915789) (lf 1008900880974020652) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 936849886690279432) (lf 16040714439) (lf 16040714439)) (node (lf 140204243271870) (lf 972885282792177702) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812111379) (lf 1144037459715145824) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 954868679890862144) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825607806998102042) (lf 972870987395973132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457321) (lf 972886383914434622) (lf 3457321) (lf 3457321))) (node (node (lf 121506840682651) (lf 128650914381848) (lf 121506840682651) (lf 121506840682651)) (node (lf 11732417495893667069982) (lf 119854821228630) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025212113) (lf 7305604289999667413014) (lf 123710025212113) (lf 123710025212113)) (lf 3391835))) (node (node (node (lf 4630585349) (lf 8053260299) (lf 4630585349) (lf 4630585349)) (node (lf 3020201989) (lf 1008900880973791272) (lf 3020201989) (lf 3020201989)) (node (lf 44535120437257) (lf 8781316786604770230280) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007667) (lf 972891879459389472) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 1144014369970962486) (lf 385041) (lf 385041)) (node (lf 846773498580123812) (lf 8265123224305089069100) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5704933395) (lf 972886380290555912) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 7674728333653995716650) (lf 3178761) (lf 3178761))) (node (node (lf 5704425491) (lf 10469687320) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091763) (lf 105561170165824) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321749) (lf 972891878117212172) (lf 6510321749) (lf 6510321749)) (node (lf 3391797) (lf 972888583474593862) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 864785696924631084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551833775) (lf 9371999951612480929882) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181459523) (lf 7305649325995941199894) (lf 7181459523) (lf 7181459523)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 10469818379) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 1008922871206674472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436432453) (lf 6125039683181291503624) (lf 5436432453) (lf 5436432453)) (node (lf 8523800679) (lf 936849888569327652) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 8053653511) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 864791192066850870) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 6493920523659648335884) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326223) (lf 7453376415266868084784) (lf 3326223) (lf 3326223))) (node (node (lf 47830836387863) (lf 100060390408216) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 119854821228616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 6493992585651732906004) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 14966595743) (lf 100066028093494) (lf 14966595743) (lf 14966595743)) (node (lf 106115557105825) (lf 666609718919331852) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012121219142) (lf 118759605059606) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506547))) (node (node (node (lf 79790579942186610048679940) (lf 9060532264) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745468587) (lf 8053899304) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 828753600028393480) (lf 6376005711) (lf 6376005711)) (node (lf 1007709) (lf 828759099599880230) (lf 1007709) (lf 1007709))) (node (node (lf 3288604689) (lf 9060679766) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419007622332438) (lf 7305586270103599759372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277083) (lf 936857586492899398) (lf 3277083) (lf 3277083))) (node (node (lf 1261025489527668744) (lf 8053653528) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12013887643) (lf 8265123246295321624660) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612319) (lf 7674701299961603538964) (lf 140202699612319) (lf 140202699612319)) (lf 3490125)) (node (node (lf 123708011454623) (lf 116558702231636) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 999906877670932548) (lf 13624729795) (lf 13624729795)) (node (lf 130857656139978) (lf 999917874599149590) (lf 130857656139978) (lf 130857656139978)) (lf 3506557))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 116558702510164) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 5534653800828964536328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742765) (lf 972885281986871322) (lf 7315742765) (lf 7315742765))) (node (node (lf 79174032212100) (lf 9329115176) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452195) (lf 8043600165833586163756) (lf 11745452195) (lf 11745452195)) (node (lf 6375989319) (lf 6494019600652427411464) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 891813892429758502) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 119855827959898) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1008906378935009334) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777876) (lf 6272586616372495335436) (lf 1777876) (lf 1777876)) (node (lf 3244321) (lf 118760813297738) (lf 3244321) (lf 3244321))) (node (node (lf 10671595675) (lf 123151745466392) (lf 10671595675) (lf 10671595675)) (node (lf 104465551409306) (lf 8634085149367948017748) (lf 104465551409306) (lf 104465551409306)) (node (lf 1144037465621381278) (lf 7453376399873705295892) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3375445))) (node (node (node (lf 1204363) (lf 9060286488) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 128653330301030) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 6051198663690790535176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144045712696787118) (lf 936849888300892192) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3020038157) (lf 954863185621057590) (lf 3020038157) (lf 3020038157)) (node (lf 11068532859376786243596) (lf 8043735273822407524396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 7305766411889671651336) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195139) (lf 972891879862042662) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 139647037456486) (lf 5570224147) (lf 5570224147)) (node (lf 169328146415636) (lf 954868682172563520) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245066907) (lf 882806691430170636) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 8781650082664010203198) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 105563585773608) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 8053899350) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 6493974572352735019030) (lf 123709890961617) (lf 123709890961617)) (lf 3277151))) (node (node (node (lf 4630683653) (lf 100066028216374) (lf 4630683653) (lf 4630683653)) (node (lf 56627600613411) (lf 100062403674152) (lf 56627600613411) (lf 56627600613411)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 972868789983297572) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 981890277923356683) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1008900881376870444) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 972891877848776712) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 891813893100847152) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670533) (lf 116553870016536) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107859607) (lf 116556286296136) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 7305586274501646270484) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 999917877820375110) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 1008900885000749100) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1144037459111116896) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 7674593214670058078230) (lf 15772442819) (lf 15772442819)) (lf 3506539))) (node (node (node (lf 581639) (lf 139648446816382) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 123151745466408) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436383245) (lf 7305631303900850290696) (lf 5436383245) (lf 5436383245)) (node (lf 7986667575) (lf 7674701308757696561188) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695903) (lf 116557292945492) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 100063611781174) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217428) (lf 7453151215494289850380) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3211543) (lf 999917876343980080) (lf 3211543) (lf 3211543))) (node (node (lf 84023517546408279781031942) (lf 105558888153112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12886417590) (lf 8053899336) (lf 12886417590) (lf 12886417590)) (node (lf 69825364418639) (lf 7305658332095684329492) (lf 69825364418639) (lf 69825364418639)) (lf 3293511)) (node (node (lf 14966579351) (lf 1053947876390813760) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 101165405528090) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030211084363) (lf 7305793441184017317910) (lf 61030211084363) (lf 61030211084363)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 10470088715) (lf 286739) (lf 286739)) (node (lf 1008911880453079184) (lf 128653330301014) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5704851525) (lf 6124949611188743929864) (lf 5704851525) (lf 5704851525)) (node (lf 69826438324271) (lf 828753601639006240) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9664798854) (lf 954857684640038923) (lf 9664798854) (lf 9664798854)) (node (lf 1417261) (lf 864785691287486508) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 7305703361494888349704) (lf 14027448519) (lf 14027448519)) (node (lf 14093884496544902398014) (lf 999900283486847014) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14026940553) (lf 119854821228555) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 1144014369366786102) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133398212635) (lf 7305631306099873546252) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211559) (lf 122060287705182) (lf 3211559) (lf 3211559))) (node (node (lf 10671579283) (lf 1053962166686400536) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 116556286443604) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 8781541973183208931348) (lf 53332689952801) (lf 53332689952801)) (lf 3490133))) (node (node (node (lf 1597587) (lf 5771558923) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 1144042958682570858) (lf 15235113123) (lf 15235113123)) (node (lf 113263053914246) (lf 7010429355525432049672) (lf 113263053914246) (lf 113263053914246)) (node (lf 1712305) (lf 7305793446681575456800) (lf 1712305) (lf 1712305))) (node (node (lf 95118293049477) (lf 981884780365135883) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 9371900847131911159852) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206735) (lf 7305793433487435923464) (lf 15101206735) (lf 15101206735)) (node (lf 3318163) (lf 828759099868315690) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 139647037456504) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 105561170034752) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253801626) (lf 118759604977676) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522861) (lf 8781541999571487998020) (lf 3522861) (lf 3522861))) (node (node (lf 121506840682637) (lf 119857237147688) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117047) (lf 139646433427542) (lf 140200686117047) (lf 140200686117047)) (node (lf 1013431976714764496) (lf 7305631311597431685142) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408225))) (node (node (node (lf 11074084997) (lf 10470121544) (lf 11074084997) (lf 11074084997)) (node (lf 30239724199971) (lf 1144019866924613672) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314800843) (lf 972859992011096072) (lf 129207314800843) (lf 129207314800843)) (node (lf 1728691) (lf 7305703376888051138596) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1144019867529101376) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1053936877919060012) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1071975467697684488) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 999900284157935664) (lf 3260685) (lf 3260685))) (node (node (lf 116558232961156) (lf 128649974317080) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617327796375) (lf 6845808712) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197329564) (lf 7305604288900155785236) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277119) (lf 999917878088810570) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 1144008873822109740) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 1144042956669255786) (lf 106115691421881) (lf 106115691421881)) (node (lf 1613989) (lf 828759098526138390) (lf 1613989) (lf 1613989)) (lf 3285391))) (node (node (node (lf 1630343) (lf 9060286504) (lf 1630343) (lf 1630343)) (node (lf 1333091880732508196) (lf 119853613269032) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12249052440094292082700) (lf 8191075019440519381000) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 25233924214) (lf 7674737337554715590692) (lf 25233924214) (lf 25233924214))) (node (node (lf 1140957193) (lf 116555078336523) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 8634031089679745056822) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 8781316788803793485836) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326231) (lf 891820490707484740) (lf 3326231) (lf 3326231))) (node (node (lf 100066162565254) (lf 105561169854488) (lf 100066162565254) (lf 100066162565254)) (node (lf 1573049) (lf 139646433427528) (lf 1573049) (lf 1573049)) (node (lf 105785658223678075989245982) (lf 7231916391796985692180) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457353)) (node (node (lf 53330676293649) (lf 10469687368) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 118758396878886) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609002) (lf 8191237156723686408214) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 123154362793995) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 119857237246042) (lf 2885984291) (lf 2885984291)) (node (lf 116561454579844) (lf 7231754255613330292744) (lf 116561454579844) (lf 116561454579844)) (node (lf 110621361574202983892762670) (lf 972868789714862112) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 221195) (lf 94564845453323) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8633941012189639344172) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 882806691161735176) (lf 14966972619) (lf 14966972619)) (node (lf 140204310257855) (lf 8191210143922015158310) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7674638256168252833928) (lf 123153356161031) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 417811) (lf 981890277923422272) (lf 417811) (lf 417811)) (node (lf 104576584825608357357961242) (lf 972868788372684812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326247) (lf 7674728344649111994430) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397525) (lf 123153356161048) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 1144030862041350228) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457250336) (lf 8781587009179482718228) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473751))) (node (node (node (lf 872488965) (lf 128651921014808) (lf 872488965) (lf 872488965)) (node (lf 3020202019) (lf 954857684640038952) (lf 3020202019) (lf 3020202019)) (node (lf 44535120453701) (lf 7674512142180183867400) (lf 44535120453701) (lf 44535120453701)) (node (lf 974931) (lf 7674737335355692335136) (lf 974931) (lf 974931))) (node (node (lf 774704907479523466) (lf 100064618807350) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 1053936877918928940) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 8191237149027105013768) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 936849888971980842) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 100066027552792) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1008911876493148224) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 7674737324360576057356) (lf 6510321755) (lf 6510321755)) (node (lf 3260721) (lf 999917877686157380) (lf 3260721) (lf 3260721))) (node (node (lf 8117288054694580748428) (lf 10469965864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325175) (lf 1053962166686498906) (lf 17114325175) (lf 17114325175)) (node (lf 1013430876934635680) (lf 6272631657866327261206) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359079))) (node (node (node (lf 13221601413) (lf 119857237516378) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 8053653544) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053962173398212746) (lf 7305604282303086018568) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121147495) (lf 855785095276511268) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 9060532296) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 9371999926323713490988) (lf 4228243495) (lf 4228243495)) (node (lf 1531274456545656852) (lf 6051198665889813790732) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 3244303) (lf 7674728336952530599984) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673875) (lf 94562832187416) (lf 30238247673875) (lf 30238247673875)) (node (lf 135801968320663) (lf 1008926169741606984) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 7674566191972782178324) (lf 69825498701915) (lf 69825498701915)) (lf 3408193)) (node (node (lf 10805829787) (lf 1008906382558887990) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 891787501265010696) (lf 106115691323553) (lf 106115691323553)) (node (lf 56631493189671) (lf 882806692101259286) (lf 56631493189671) (lf 56631493189671)) (lf 3359091))) (node (node (node (lf 40134925950981) (lf 9060401192) (lf 40134925950981) (lf 40134925950981)) (node (lf 10994466657705893576714) (lf 123152148201512) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 999917875538673700) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 123154362794070) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 1008906378532274230) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 6493929530858903093260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162395) (lf 999906881764573252) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 123151745351704) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819259563) (lf 1053958868151484500) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862863) (lf 936849887495585812) (lf 140202833862863) (lf 140202833862863)) (lf 3342667)) (node (node (lf 87046201075363972919787536) (lf 128653330301000) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 14497022075) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962059) (lf 7674755344256643710998) (lf 131407411962059) (lf 131407411962059)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 9060024344) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 123155772129376) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 972854494452875272) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718415) (lf 7305703374689027883040) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269899) (lf 864791193073483830) (lf 1269899) (lf 1269899)) (node (lf 11068262641749675245580) (lf 94564845682732) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 118759604944904) (lf 16040845519) (lf 16040845519)) (node (lf 140204243140798) (lf 8191237165519779430438) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 3422724115) (lf 128649974824971) (lf 3422724115) (lf 3422724115)) (node (lf 1466531) (lf 8043735284817523802176) (lf 1466531) (lf 1466531)) (node (lf 122610379350219) (lf 828759097855049740) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162411) (lf 8191246185913173721150) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 1144042956669141016) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732696719620923834398) (lf 1144034160575987798) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123710025212065) (lf 7674539171474529533974) (lf 123710025212065) (lf 123710025212065)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 9329115160) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 94566053412904) (lf 11611185315) (lf 11611185315)) (node (lf 1477224663142154308) (lf 5903633718300100444168) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 811091) (lf 999917875270238240) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 105562176553024) (lf 647185) (lf 647185)) (node (lf 792728653582860428) (lf 981879283612598316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 8191246156226359771144) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 972885283060613162) (lf 3211529) (lf 3211529))) (node (node (lf 5704458261) (lf 10469818392) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957927) (lf 1053947873974894656) (lf 101717107957927) (lf 101717107957927)) (node (lf 794717) (lf 999917873928060940) (lf 794717) (lf 794717)) (node (lf 3424565) (lf 8191264204709729747014) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615890572) (lf 94568469561388) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140200551833759) (lf 1144034160576233562) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181459491) (lf 7674584207470803320854) (lf 7181459491) (lf 7181459491)) (lf 3359083))) (node (node (node (lf 1105927) (lf 128653330300939) (lf 1105927) (lf 1105927)) (node (lf 95668720124038) (lf 1053958868151468072) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436432397) (lf 6493974564656153624584) (lf 5436432397) (lf 5436432397)) (node (lf 8523800663) (lf 118759605174308) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302663) (lf 9060679752) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 100061330079798) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 828743704692031500) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178773) (lf 7674737344151785357360) (lf 3178773) (lf 3178773))) (node (node (lf 47832447000599) (lf 1008906378532012056) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 1144034160575987784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690001951) (lf 7305649324896429572116) (lf 53332690001951) (lf 53332690001951)) (lf 3162439)) (node (node (lf 10671579287) (lf 105563585839168) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 936830094608564244) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219110) (lf 999900282413105174) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 9328967720) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 139646433280040) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 7231871349203642138632) (lf 7449747535) (lf 7449747535)) (node (lf 893021) (lf 7305703377987562766374) (lf 893021) (lf 893021))) (node (node (lf 5436088337) (lf 8053768203) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 981884781170737206) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12618104422856248573974) (lf 7453160222693544607756) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293467) (lf 118760544862278) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 139646433034264) (lf 1269787) (lf 1269787)) (node (lf 104466222563498) (lf 8634058127770183745620) (lf 104466222563498) (lf 104466222563498)) (node (lf 1144037465621479630) (lf 7305793440084505690132) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178833)) (node (node (lf 106113677893777) (lf 981901277469032532) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161600707) (lf 118760544362566) (lf 14161600707) (lf 14161600707)) (node (lf 130857656139946) (lf 1071975468637208598) (lf 130857656139946) (lf 130857656139946)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p35367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1852864c47900c20fbc86450cb80c2432621d84288daf1b5c066501ba0360332863c0a30932115a36bc6d70d820202862c5ad09651b7636e80cca187138428550c180c205dc0b150bf8bd611327c5c58f1f151aae03086aaa11b05dc84646d38da6033285ed01504a91f663fb87d90c8542ee2c584aca1730fd42708416a16f01640a450b580c209a401d807ca1670c241f250b18d821cd2857c17701ee09ac1658714a15b0f1417f50218b1e12b238ac061209a1ea438a8253001e0014810504d80c21b14376904c8e1b1c3412b474f8f9e1d3a855c28f061d40a600a80cd20521a9a393c7a90e4d42a609490a682db01ac0b650a780d6079c0b550a1839a025c85050a380d604a485150a580d6428e0ec816a8ed31d543b450a1873a06043a887a90dfd427e02a82b1213b088412146d58daa0332815c0cd2056060284dc3df06dd3e2e06684ad1f161b4a84cd06503e105a603581e502d1425e03080ef015201fc84ac6c10d99424e29b84bf0aa6145a13bc09904ed424683c826f0e3a1fa2847c2f70799423603080f7038a07c40b086e90e0d1c963e78724811301a40268088a1171c9c3d486d0a113041c15b830ea10f1f943ac5085928204fc50250838cde420634087e30fee1fd238ec7d50e3941fe035812902d941f625c85391ff51ade35b878ea0f73f042c950798caa19ba83bc8050f3b1fdc3ce50759f7e099c19147238dd21c8a839cfef0b251f963f387e4a0e31b6c06647898fee1e22837c17306491a3e32f855d0d1d1ace3598680a01704148054801900620047f9506d892603aa390c0cd20521c8238fc7ef0e3d41ae027808ca0d301a4087808ea0cf08642ec82588e231f7c38850658e0e1b063ef86c082df01ac0b7505380ca09ac829506387860bfa830c063019a41040b3505f822616b4107505d8146115a82dcff10cdd416604e80b4a08f1c8482382faa0a700e403e46cb8fe21b2a807d00f05f53dce32186811ee61f5a81fc6bb0d1d40e63f887208e1b40fc38846b180ca414a357c769019a1ac436e46a58e1a1c5435286af0d7a1d9c81c47638dae0332355c0cd0da61b5c35286ab0d7a1d8c81cd0390101415e3ef8762a0ab1c543d48766a0a7086412a505187de13d4216504f824640f2826c07d00060582825c04f1f19412605482f90d96411e3f88732810f01340435045814612340755043a082033281ed03d01991ba63ef86e8a0831ba481fc7df0dad40f636c8fa302c140ee06686db05fa1ce63578738a073001c214500b813a069c80546e58fde1b9281bc063007603dc0bb903580fa4036066900d0d7940ce3e786fca0630274059501da03a1c32817c1cb02c140b63f7870c8df31fc437c475f8fde1d7a815c6f920531fc436a50278e0607ca80dd01b0db54096069830ea047040c04346eb8dd61f3c389502182c201f480fc6e5203b1fbc35e46e18fe21b827cdc0a31f35406e12990198d5e1c5280bc8050f831fdc3e050158e2a033435786daa0270864129501185f2403e0668731201b1fbc369500b80a602c212ec06d05d6087c12e500989c2053a803c06d05d6087c12f4f679ece19b2802c06f07ea10ca801c01f0062090a800c0511f053ffe32e8f698d1a1aee40086bb0fe71fcc34047498caa3da235cc6b90e913ff6114822b0ca13fee2698ff98f1e19c435bc6b70fd53fde29f8fde9feb195c3364ff38caa3f827f8c7e30e7b1fdc39e4fef8f621ad635a87e50cd93fb63f286b50eb20f1a7f5c663084613e27f4c22500653f9e330868e9fcb07b41e4474590061d127f1c5910f121fdc3d74fe18cea1a3a7cfc3250e7f1a047cf873e9fbf12a42c847db8fb6190a3c5c7e70f151bce35b86f29fbb01ec62747878f0e1e6e401879a9fb71e6c40187e09fb304441874fd78c861e7c3f387da9fab13e43c3879390061e4a7e9c38107060c7c1464fd18fce1cfa7e7c3e51f9b0c3418280ea9f9708bc174828c9f93199c0af84fa9f8f0e443424fc585ca0a327e1c66d0b223f063f287e70f613efe3308397066d3ef625b84d09f77006c01784169f73088c11083849f6f0e041c28fb581420884173828c9f670eac1c0408d80d20232096c12d02913e261fe8f889f630bec7d7c70d0fde1cc27d6c38b07093eae06980d70b011d2e3f7874a9f530e3c3424fa781ae039c104442f80de10ba044c10b01113e963b28fa38f9e1baa7d0c0dd01c600ca7cfc7e70ff1089611182250ca13e760378495085d3e6e24b845a9f3301a408980889f2f127c0754f9583ba16027c9c1d904113e460858f8c8423034406f820c84170844069820a9f1f01a4086808a9f1b01a40454f8b8fde1dfa7c4c0a3092a114a7c3c5ab0d093e162ce86849f03028c1fb8f808b07123c218c06f07ea10c22bfc58301ce15fa7c1c069021e02227c0c48d08a53dfe247842e9efb1a041e387f50fee1d5a359c7f90d6a1cfc3fa86b30fc63c9a7bdc3930d093de629d8679089618147bbc5151eeb1a043cd8f7390061fca7b8c6790c0a112c2f84f6f8cf214ec30482a10d021cb43ea87fa9edb19e429d844b0a353dae29b85169ed319bc3468f678fc23d9640188009ec719643384f61826e06527afc65b0ce13d7626284c700653c9e338863906453c7e7938f1f0bb23a5a7adc22705ca09927acc5370cf2154c25f85149eaf12a47aac423087d) (ReplayFast.packedGroup 6 0x5aa88bc5c9222d464628685809e9b12442c34f3b9e9a11f42438f3a9e9b3d3423d8f3ea31f0ae4342518d8a9a1a12200c6690d350ffe20083ff0ca1462e04c82d320551c8604c82d30e4146260d79030a30f0f743425185835a1a128c1c14f0a9a06ea8c0cf9103b2006c0b5517f8e4609ea8bec61f0d3545ee10a90b5203b4074129517988fa1b4a8bbc06b03ca03aa8bac5a5041d45ce1ec8684a2e30cac0b7516f8d8e1e14256516d8c3218028afc3c1071a457a87cc06b21f145ae0728206a2d30b543b15167802e40c28b2c05320614566083805522b1458e0e68180a2c30f048afc319070945761d480eaa2b70b840f490eea2b30adc82c4f9783d23e5a8abc3eb084d455630d80eaa2a71b2c3824f9785de3e5a8a8c49b0869453e2e08602a29b1b840a1514b83ca41228a4d06503e5451e1fa9145893610ba860c03701de430285cc05b2171450e191873d0eae0f1a8a0c6eb04b144fe7d18014a27b123c25942bb85761a1289dc6d30dba1af43b480812273001c213513789ea059a813c6d3204d44d67dc8242a267008c121513180aa40c2897c49d08610d961958364a25b0fac214512b87aa0d92894c04b2061449e02a8105057644960d680b0a2471a6417783c0a08f041482c47998592411a321c7990c8544860f2816ea2030154878c1092061434609181c30d9244140c050cb82124162860c0a9211609e285fc11304110fee0d681af0d090fe61fd83f90ca142f60e786d2a05f01f480f902e816701540595047a08e09e2857c53b0f6942b60268f8ca12f1fe43d98590a0cf0b2c133903781e6010414d9036a0a3044c2595049825205aa81fc40f09a10d8602981a701650d661ac864906c140de04a9048a043019485e470d80ca1c327f3c675207d1abe24086ae8d4b019c3524f6b838a40da37ec2d30df9200e23e90208fff0b3485647fd813642fa3fdc2d721a11fde03390668feb120c82847f1812a425a3f7c1c52201022e037808a8fcf01bc87847df838a43023edc1c5215d1f5623d90ca8fa7016412147498cea1d223e8c6751fcd0206030808080fb018403e408380c2020a03fc06100fd021603080848beb19dc2fa45f18cee17c22f9c6770be517be33b85ee8bdb19dc2f6451d8cf2147228cc6790a31145633c85148303025c0c0425380ca094a13cc09904f1061604b81848853019c21440a9812a02a2213c067084d10b6033842c8857019c2154183812e060a12cc06504b10956032825484af019412b416780c6059a0b1c06302c50596031816482c3018c0b0427b813209ea226c09b08991a2e33a868a8a3719e428d45178cf2145a3e7c6791ed51a3633a868c8d2319d4348408780d6021a3e4c7e70fb51eee3f387ba8f2b1f9c3ca476d8fce1db23a3c7e70e8d1c6e3f3871a8de31f9c37847b58fee1fd23bcc7f70ef11cae3fb872a8d531f7c35446d38fde1b4a351c7ef0d451d763f787c88eb71d743ad47438eba1d0a397c75d0e5d1bd63ae86f48f671ed43d947a38f6a1e8a3ccc7b50f311e3e3da878e8efb1ed43be47718f6a1dc23e2c7d50f891ef63ea87bc8ef71f543bd476f8faa1dba356c8030d591efe40187be8f6f200c3db47558eaa1f4a3d5c7550f551e163aa87848f531ea43e847a78f9e1e9a384c7cf0e111a9e3f886a68d031ffc34047f98ffa1a023fac7f50d011f763fd86808faf1fe434046438fba190a356c7d70c85005635680148d531aa400a46a78d4e0052351c6a30029426607b80612131447e0e682d30739404e0329012a05f048c031902ea233070c88c50e3891e438a849c67921251a3e33a868e9f9702847e54fc581423f12096c05902593dfe0378f7e88a7028c22940b9813a02e222ac0a308a91166051845884cb01b4132426180da0982131c06d04c50a36050828c82e301ac0b8408f80d2023a058c09d016102de04e80b682d701ac0b54f61813e3d820cac09f032910ce0378432886b01bc21a4f9d87fa3e7288ec10f2095414e0288f909eb701b47ad46f781fa070c0bc90530d7a1fbc37b9118a237170c2035099a13201f288cc097023a060288bc5c700651cb63ea872ca22b09ac856511381f2414a888c38f057906de0ec816e836b06dc34181b4a21f0b3407e83c505f11bf604c81cd0dfa0602886c26705f502ce04e8105016502d604e828f0169442e0ee85a304111bf637e827aa213168c0ee8586a20f3e9c2c347258c321a8237ec7250df91d463d487508eef1d543bb51058fde1bda881c09501e60a6c02080a8a203046c0b98160a1ff027c0f190eea1fb087c87dc2ed04bf01b412f50f983b203aa87bc0d301ae1622390c72104f51b6617486268a2703942c4450f8a26143c7b940cd8db20332811c04b00d2408a87ac04f1f2143ce0278f8ea1e3045424780eaa1df0454876c49101d502460288090a1d703ac013816a8dc71f3c37150e981324182873c75f0d791abe030809b0d5e4322872c6f90ec1115e0518456a1c701b421a50bf87de42fa5cdcbbd176215745cd470d8e1a0332809c2d12025438608a90dca1bf1d843b9c7f10ee5437605082dd01d5436e18580eaa0830334820816288b7028c22d50d980da0b7c07550d1839a025c86850d7878a277a86ac4910b111c561988714a1a7127c2c450d18246433e198906088af123422b46db819a1b6c866c7a90fa2)) (q (ReplayFast.packedGroup 6 0x16ca950c669075e1a7a94fc1db242d4a762f690170d1509fe2e0827f0bfd4a6e3ee877b08e94a6629b85570a294a5e02b80b89df33be465184391e054a5663e8e8508723a1a949ce7b1d1217ac74845958aa21652948c45d1d094a3e3c984faa51b19942dd8f72a5170a6c68c4cfba516340422e8cfaa517117c2308deaa51300a41325287881e248a942c5810d4149e62a192789133028c0508898a507416c19248998c0a453c44c5281871e02740508309058149fe1898324a4ef0e4404e809f24ed49f63d49070a4f7182484152798146027c2b9852ea4ef152c10181baa4eb14fc3eb527388961452938c4b909a549a6051809f0a8a49a2937c4d324db0c94935c7430f21460e04e80270032027c8c181b4a4d3130c29852678972155c7bc52658cb60ce4931c6710d721fb2930c5570a2d248e49184d0a4bf1a0c1f4525d8c3218c292dc2e524b3089c12f501fa03e058292bc2df24a1495631a863f09f13ffe33a86070c1a3ffa929c22d045e1942928c21f04bd493e86583932061437e24083ef085a437c226524d80ca0854351524b82220f7c1875249890a0fbc2ec842ca48f1764215524582464102921c09b09061b4a920c0f301fa302a91fc107055a416291ec5e5051948ee32e868ca47304440ed80eaa46f044491ac1dd01d548ce77a843d1e1548c624e8434a45f0b742fe828ca45b0f7c1ea8ed2a457048c0e580630daa1d8c83086a70e22109412c480190021f82914d21701d6027c1c2522788be11746715225a1023d7a8d2d1a5084d488e089810519d1488602c814ea1170864054908b04ed487e0e581230301487684a80a8a4371ecc3fc52198bd6184a90bc0a105ce03aa90ac11b0246334a820c0632081484e02e8032a4230b2410b829104f1483e0ef812f02e1410e0e2904302c948362f7839504ea0dfa905c37922bd48261f181ab0d09481e1d2920586320dfa901c24d1d05480625b84d290171ecc40551d98a921a120a6c153003605328e3c2e70781470626184e4a1b70ff4217507580ae0fdc20b4f7186261d0c19149238f1e1fe248ac313072e41d41e3451d8a3a248a477c5370b2523662a284c309cd17c626184ea8a3b3dc43f1879d238e3dc43f1879d0ef214742f888ef122a103c46c4929831a06f248ac51d1ee21f8c3bc879d0be223bc29e809b012a2452484c233064517c62f88929012e026c04a853f23b24794484854509d6102448ac8d9095211ba47dc40f0f16134242ec7dd0f8a17ca28ec9150a3a1504477451d90ba147448484c3122a14d409d85f1125219541c6818d0a5a154447d8f630fc61f8439e8f65238247cc7f0451d827617c4494809701363dc43f1873d0f3a0c94320851d0aca23ea48ad0db122a21748ffc54b23b947f63208324a3f70a147d651f98b8217f28fbc20307c547ce1ca8380a3db151c8f951e78f1215743d785909fdf19547f78598a1b704ec2f889290caa025c04d866d0fc61f8439e879d1eca436c28c8fe112120e5442e838d031a0e048e0c3110649436e86d88ef0f3a47642f889290aa2155c4848545238214b28f2c5570a31476604b809b096a130c28d8908a1b704ec86d84d3096e23ea86dc5f1125219547fc4f75812e026c8de84b90f3e1e2c2694f718be241e4494491f8b8a170c0194897898614aa2f8cf71123e476448a88971212150c2b991e70be214b48f686a09ee3476448a88971212150c2b991e70e4a1864296869b0c8a0dec2ff4897a3ca1e843e28f71112d22d618190da912f476448a91f70af2479433c8819012614ec45a91f90c8a1a147ba86050c12247c44b85ff04fe0aac8df8630a3f31a748ec89150aee15e48f287a10e5a2064049809501320ee48df80eb0c620c2c17891f8916b476448a85770af247943d0872d0f3e1f9440c8093012a02642ce863105e222d434e82e101d60c2c8fcc8970c120a8a8fbd1e50f421f143cf91f71ee3026430586191ee2247a8fbc7e50d3622d633488b51ebe248a2f8d1e50f421f142f88607112e47d61c58684a3cf47943d087c50c8e1a1434d86190be2247c30391e6a37b14e48de51f3831a14b28f8c6210c3e03ac0fd84b10b6547be31080eaa3db0dcc34251eb8cb219c48f4d087079107ee10081fb01d547968ec91c7922a47948e351e78716225a8f2c097013614d42a1854923c947668ec86050c12247c44b85c10c3247828f2c909237a23ba8f1c3950791478614285fea3b3476429a91c6a3b347648e3d1c70d09477e34086330ce147761c68684a3b70a141bf51d9812e026c04a885d0a9a151c4778909237a1e843bd8471095223628ebc3ab23a147563bd87a0a3a70c2431851d18c321a728e7c2e9239b088414651cb83d60f928e4c6970701471e1c6885ca38b424c8e1c6b50f3d47060c6885ca37f124425880ea8be3026c04c860b0c3217c448f51bd8972146a8ddc0650ece415c80c91b98ec6002c12a51b78136121436951b5813a041407551b38036090a8a9c1f122a602a28d8c0572061439e21490e7010146be0ee811321d93e9603184f50fea3e940b351ad859a0f141ce51ab859a0f148388751073946a62a581bea34f00f421c8429234b439c03f51a39dc23b6621c8ed8a343149c7b0519f8152454c0f9519d821a02428cdc1c7213146660e8833102c1465e35e8080a32b015c82c519383ca) (q (ReplayFast.packedGroup 6 0x176e0e280cd20e21c2480c85da97a701a40368c29042a173c61345db838a0964195815f06da0f0c0fb421d843a086c356412580d22f4c0368c2900d6308402f881511fa4ae461782d706621d8c830905700220494093842d0bb6175c6654c2f80d230bc61e52b98bb20b643b19057085a00441f983f120c20cd41978ccb8cda1ab43f04c798b4630e2617cc2f0e921a64481404981c60344034858b09524dbc02484b3186d01262c5936f095201bc034804925da32ea378c021002e1a141c88148809312a49b7804900d2008400b802325da31e4663922109be05247bd87d280934dbc25480490b2e1ec43f286f102fa2f66339883a8093038c068936f09660122389c673088a030e3b887ea809312a40348cc700d212a46648c9d218632cc28583eb0092137c38980c31922203e34283d906dd030e0358069189a07140368c83042a2f6413380fd0186055a389c069012a025c60e8c59033e203a0abc2cb00be1b5483892e50d4e40642ed85d7024a049c12986ad02ae1f84336883a818701b40348c83059601ac62681c501c6037c02f80c3091210842408ccb04aa330c38787130d4e1d3c0918c590a524ae42c2537b8042005c9bcc68502924dde1c8836ea6df1424254936f0ce61f8c3f587ed0e7a1ecc3ad859726ee08cc194537781c60344036937309663d4a9bac7730e1d3d4e07b806d00d637e47538f511ce605dc0e2803b042a01f484c86bd078640b47a983c726e30b5c38a4f5380da3a9c0358df905961f6c12a832b1ea538f60368ea7059609a40358df901be03440bb8e3d0412083c0d383c3206e34f29b7d36f087212a4036892126e24ddc2e79374a6ef3cc43148f38a6eb220c9b9d37304d209b4753862f1d014dce7238e7304d618bc72a537181c6034403685d909663a9a9b7c4a900de01b47a08ea30c5e3b84135888300de01b47518f410c5e3b840358df30ce61f8c3f5873d0f66165c9b6c7db065e0c929b5c4b31e814da634c8840a6cf1cf4194536581be034410753639dfa4d8621c8ef2a5ef393497b535f836202c2978c06f00da3a1c31792f0816b02d417d516781a2459a9aec6410c7213e29a9c83b105a196433987e30fc21cf43c983250c8213e29a4c1771c5d4d0e037806b1b5e05d46aa53338caa1a2a922c269103d406e2848cbc8db70f5410744a7886e10ec03484a70a1232d2253d35d0a02129a255c1cb2489129e9ae85cf0876129c2558069268631ec36d93329033038406f935e8db701a40368c8500d6313c343934920361a6499b88ed1032248436d8673038a1fac3d99352a03701b40348c85042a01ac627805f19561a740e8833105ae18ac64982671022406a9aec43b01c6037c03485092686327c999858111b21514342934925fe4d7236dc06d00d2321402f8ccf266e0b6436d535d8042005c9ae8148a69301b40348c8500d6313c33486930d2e4cdc9a48caaa6bf0f3c1e0535d87220da29adc7e30e7a0c8a9acc0df01a2083c990535785b20b2c651862b19154d569a58c98a6a714f42c950e780260014873530d871a4c329a8c38f06120fa29a7c069192d4d36037934d087610f46bf534d80de01a4619843718614c86035806926414cbe29b8fe690eb4cbc43a415782b6055c814534b887610f47775349866222ca9a3c43b1e014d1609f84d690d70cc4435534380de01a49a0cccd08763d1a99fd0b50d7a094436951438626450a8d3c3eb234d4cf6037806d00d2320499dce4504da39fa99cc26704d2324a99bc06f00d2333c2ec8cbca66b42c417d4f5381be01bc0358df91e820cc42ec8f2122463d4a999c0e301be161a998c06d00d601a46428dc902ee385a997c8ed049a229a996c26710f94cae211887ca65318bc773532780d23332992c8f91156093443b5321a63e4c84616806b00d24c8e0b98c46a64301ac98f806918c14c7e98f817702f2350a98fcd5102ea36a298ec2590dd6059a98dc021002e053a98cc1751bb54c5e0bb8e2aa62b037c0689313841e0e441044d5b82ea05dc6ad531180d601a46288c6f02e630ea987c13f11cd4c362a3818d03714c2e0bb81791a914c26342854d082d4c1e154830ea60b0eac981c38907c94aae955881ca603151c34252ff80da01ac1db92fd86320d8a97dc06f00d601a46ec8c9902ee389297cc835104e108c41652f780da01a463e8e7d04da390a726c26b04d2393297ac26b103d4bce0378069193209a472c52f180de01a464c826b1d8d1e5e3b78796a5df198c3218feaa5db038c975c0d109654ba609f9200a5cf1b0c3b2843b084e001c03f51ad838e46b2972c2cb20411a963528254a5c70a34970c31925bf0e2c1c052dd83be05aa96dc21525b30b6412a52d780a2023296ac01f004a00ac0188f5d09d14b4e7d0842ea5a3127421752cf81ce035c10752cd81ae035434c8626a5970fdc22952c98cd21a72963c2cf01e61d8a962c51103094b0e0e5812302cd4b0603181d320e14afe2028650a57b14a47c452bb85a2096295cc6870d3232a41e2839ea56f09e439487550c2149f693e8610a56b105402c85d0a3d347a433952b3893217dc2028454a5631f143d0473b8f7e1cea957c16b06c54ab61c48380a40f0e2490352ab827e2142875c06b21d54aa6036825f005203aa953c3890d094a96304846c809b0134046526f8c6e18e493752a38a96) (ReplayFast.packedGroup 6 0x34436d85da834f38840378bd30aa201ac7a08ee11be610f423e826b05963cac2e78e710b5e069c71c858f102e3daa710c55100da01ac21c843b1e623a9c6fc8ee50b9e4cb473985af1c7931e6024855100d64bb463c93791a9531e6024933109ea210c63c92ed26d638847188d72a6d7154403693791ad54cc602492ed0aa201bc9bc8d8aa65b121c02f81d309ea205475fc0f904d60b2c36990410d7a000c03e4e3184d621da63cd2ed009231e4710c55126f131e6024806f00d601a46198c2109ea30f6034806d185201bc619862918f230f2703c68507b616c2421c8430c5e33160378cc51b1610ec6c94cc580d230e2421c0490aa2008c3428cc511ee16bc9be93371086176c092484380da01ac421843b1bf24dcc27a887690870f6407080d100de2f4c7388269061e0e4c4214cc58aa2038c06893370b6212ca63cc5d911f123de037932d1dfe1c5621d8f0a8bb701ac0348c6d198e313c2c784f511ed04960378069197901260928c790bb633149b6843b08721c54024862f26d51c567188f370b3a3cc2024c12518f2176c3428049266e16da024c12518f2176c662936d0d0a10e4036806b266e16c40248e331dea37b474e8ed901ee05dc0e287db04d60b2c38a832b1e32206434c837306e23ce47038ebf0912176404b8e1784324082024c1250bb63314342806d00d601246ea8dc90b9e09ac6e0842126ba340c14d88688843008400b83930291012609285db198a4cdc024806d08423a0471085cf01ee05dc0e28d611ca9108609285db198a4cdc024806d01f2108470b93310b9e0714723803b04da21f68a4807c8843176c662936d04d60b2c31485cf10fa204421085d91c823dac73c536d824a31e42ed8cc526da01bc7a0843d26de3caa9c0c2d10d614df615a87d2a6db33142ed806b00de37cc63c937d0b4a38e40bb80f700da3a8c024936d1e5600f49c0807d04d618bc8d1538180d601bc6f985a51c7207140bb80f700da3a8c07180e101be017c01286bd0d861c240fb83c30c5e3b8416587db078a0cac78e83c1224615cc7a491b708a63cf29b6c5db00d601bc6f98c79198a4df42d28e3900da3a8c2518409087e1dac39e862f26da3b828bdc26922f54dfe178826b26794df60378f46a6f34da42d85329a6523d42662c5db18f204940378069198a32f40348cc7086e4dbc65a4801900241e29b7ce3126d716dc9b4c685266f008400b81a902914cb60348c9e998b31e42ed932701c616942ce806f00da01ac034805f004a32f46278c8518da07149af8c1f012a03c49968cb50c5e18a46499337199e0b2c24486dd0eaa18442f2845508c23312996c06900da32142e7862f0c5231ec649933726594d7e068801718454d76068801726bd4d4e3888254a693099c972531ba0b649fa718c025002e138c20b45db98f2049403485db1c6216842d3937b194138c62ed812500d238c498d8cc9086e2ff465b531b824a31e42ed8e310b364c6c21b806926f62ff464b4d978042005c6cb46f181c20344378830ea63731e42cd81250bb601a4010801726f2327292ad25519854bfe0c6927186320e0292ac4611839402692a85dc9def14e49384edb8cd24bfa718c0690bb601bc0928c9918f232fc2cd937a8bb731e4037806d00d6176c21e84391c623d0c7508df10b4638dc07b8177038a20ec41686590cda1f8c3f0873d1eca1e4c9ae84f9097e20c42b988411fc20b5c38a8269064d38c6037806b0b4216b46fa8e3b02ee4d4a2edc12518f201242ed859b1bf7008400b8def8d0a365e1c681489b2b389c21d8e249ab738bc21d8e308bb7176c6ad843b17fa35a679985ad1c69356e0378f2d17fb138498d45db80de008400b85db20123cb22edc0f71ab601b4035805f087635a498d84e1105a203441d8def17fa3bdc74f8423083e1964279866d0fc208742ed82cb1b1b18bc76d4d7d804a005c20b4d6981ee01b40358f331bf63aa40e285cf1cea35868a490b49ab7008400b900900de01ac6ad843b1e5a379c2d193489ab7356c7998deb0b4605dc7184d5b8b4216b46f781771c69355e1348e5c98f331e40248d4d9226108c47b48958726225263cc50900de01a465e8c7901c603440378f2b087a4daa63cc04918f204920d3c0df01a201bc104820f034e0f0c8338d389a931cf493f4c79804a005c20b84e117a601bc0348cbd17bf173c5ef8e7097a701bc0368ea2824b0124037806d00d204946b38c3317a636249a68c790b9e2f7c6af4c79824a01bc0348c3317a636246c58d8d00d6351c2d18c3b9aaa05dc61ac06f00d230cc9a6806d1ace173c9228d5e97a701bc0928d8d17a616846c54c23a49e1a125e9c049024a01a40378c3300da359c3178c2f1ae10496092804917a64bb46114c2f84d621ea611c4390876360c61185cf1ac1308e0368d6917bf09a443d4bd3824a10ec024806b17a6308c6c985a31aae03dc9858bdf00da35a46bb806b1a92017c416880d1076108c27984f7083e19b43f0821d0bb60b6416b8d971afa1d249b44c2380d616842d28d4b1ab205dc97c4bd380d636646ca8d4d0b5a356c97c412580d230ec02481250a1230e2092c06900da30a40358c21185a038c02f8c79184a071461c85a1186e4d3423d80ff024a108c5e98c2f0bb6026c04b8c3518464ae629492ca985f01a40368c2905b20b2c61e862b1855)))) (q (q (ReplayFast.packedGroup 6 0x308698a806900de038c06f847d08f232fc65c85850a3e1a125ebc687078124860378069197a01ac625811b102a080c1b7481580da01bc0348c8100d6312c06f80d12216081c1048cbf07be0f542d681d3191e329c65d82cb02020cc423e881520c10496034806f024a32f2415c8d9082d175634284f1804a005c2a48416824b01a403786f1009201ac6258c99024a05cc63385a9065d049637881250b5201bc0348c99065f1a141ed836e824b1bc41978549009201a403786f10b16319c0928cbb01fe1a14034806f00d6312c0e2811b00da32040f987070e0a1ba437c9199194e0dcc88c8c56866b0e2c058432f905601bc0348025002e105c2078cae824b0124034806f00d6312c3788c2518ce128c2c5806d19022f5c3178629191e3304610832f066a04942d08443197e1dac3b784f10fb21fa42ea866d12413096034806f0b5a32f2610c06900de01ac625805f02e6071407e87ef183b1ba4448c70703e521f632584ea9043181c84140c38cda030c22046f180d201bc80d442180de01a40d3cc6518d610dc6334049834e0124284417d983a10dc60b40498de205f40d3804900de01a44108891084232bc6338c330b5a32ec1b08467183110866158069084230c49b48c64884301a461085ad084218bc62f442180d201ac61085ad187e13d46128c2b0d0a3594210887c984310dc615806918424da46354c15812a0b2c07986dc91232084378817d034e01bc0348c99192e318421b85ad1939208641086f102fa069c024806f00d207244488c99192e121c21b83eb193a169c61b8c7926be305263cc06900be025407893570db930de034806f193201ac62384f5090e1da421685d90c52328a448c6f102fa069c0378069185622446fd8c32884310849ae4891834e05f437888911857008400b85a70a92152c0a58c20985301ac0348c49184f10dc62648918de201244488684984301a49a68c3697bf169c342489180d601a44488c2126ee35c2448c8910d06005c01182431f520dba448c4f50aa207ac34185b301a2005c92781eb0d0616cc43e862f00d2365c615487d90fa0e2c448487d80d20e346b88c2705363012410c6f102fa069c037806d00d2008400b8c81185231fc21b8c830b4e37ba378c1a700de01b40358bdf1abe10f443e8e871ace371475085091ade16b470981770d0a35bc036806f084235949ae86f11042391468a829b1cfd21f66af803d17be069c024806f18f235fc2c585a70b5a35540e48d471aea1a1443e8d718042005c0a4487d80d601bc6ec80f7002e008c1c9887d04864bca6a3c0f70b4e162c037806b26f6351c3178d7104d621f26aac06f0042005c6f78d549aff038c9758c799abe10f45ef81a700de3bf46c48d651cde09a463c4d7b86621f6a43ec17710f935be010801709be052c2a5850a98f301ac0378df1103e05dc71b93370d0a16a463c4d658042005c011814f06de1f4c26f8fa89abf2f7c0be81a7009201bc6bf8d5f0a12359471793370b521a126b2c06f1afe15440f5850709be16ca6afd2ed02fa2f7c037806b1bce069c2d68e2f02ee128c21f876f10761fa43394d4589ea20b25efc43b087205f40d3804917be351428384df26f5351621d843902fa069c07180d100de01ac9b18dd71abe12cc0bb85ad1c452f7e0358d4509ea2f7a6afc43b087205f4024806f00da01ac9b18dd71d0a4cb46a9c62f1d892f7e243806d00d6017c6c18d451aca4bb40e985ad0b4e18bc9af8d531ade338c0bb80951d7d05f65ef817d187b4be403d932b10ed05f60d38509002e0094034841709c213745ef80490aa201ac61084f5187a05f42d94c3580d601a40e481d3187d2ff633988fc8deb03840689173231e0c3a0bec1eb105a23f40be86f50fda19ca5efcbdf034e01240378e3917fa362461a858b0b1e35546a7c50b262a30ee26e8684986b01bc0348c331b1e01ac6a381d308fa03ec0368d6700be30d46c387630e22173c6af8269042a3dac1298d5506560cc41b483d51af530d60378069186601ac6a38c3b0a1a01bc0348c331b1e01ac6a381d308fa03ec02f8d4f0ec61b7438887ab186a15a2998c3db0336081a61ac06f00d230cc0358d4700da359c61a85cf00f6057c6af821504a5353e068806f002e025404b8ce51a9e38f60cc90309b1f01b40378d6705960b646b8862b1b1d361e071806f01364b2c6c34bfd97fa069a71ccbdf034e4bb45fe85a700de01a434285ad00d630cc6a38d5502ee4ddc40e4e3181be0084710c38d03292f7e012801717be105a6bbc74306512f7e5ef81a7009201bc03584e11aea350c27a8d771aa2362e2d692ec9aef01ac6a18069185a05dc4164cc5985a35d421d8d7697bf069c5ef8bfd1aed2f7e5ef8069034e10ec5fe8c2c97bf069c0378bfd1ae9176e012801709ba105a0d3c1a7004a008400b85db0a96152420b815117bd1ade20786b709a1176e97685da97bf01bc03488439872362c21c8d848bb7069c024806f198a210c63c85db024a2f4c7a08e39087a163c5ef8f2a8bb7210c63c806d00d6176c21c843b1e623a9c6fc85cf09ea39cc134887698f3037c06881ab0411210e01080170a9615240a541a780921544036806b00d2210c63c88f7198a069c09284871926331c6278c8502020b2c21b84f5196a20542e792c118f6406410a826704a60cc465585af01be) (ReplayFast.packedGroup 6 0x377c0e481f2866b012440686bd0dca01e408d83351c560f2e0e984f502c50cd6024811b0d7a1b9435f803900f201b402f87df0fde071420d84f5083e1a9c747824f849e1b4a092c079087201b4742843b1de61b1439c86bd0eba40b4070806f00d2008c314862f1df23b1424485d9059e09ac17d86b10c220a3c91e8eb280f3038c068806f024a0cd403c84a507964d2c8628efc87971294024806b00de01e46ec812502ea01b474383351b163bf407d83cb0d7a42d42e78e58879701e4092804900d601bc6ec817502360cd42528d8b1dfa03ec1e585a31e02074c23e85630b5244143428373243e380a2b1c06b00de37640368e8700be0d6477582d70662204c81e43cb80f201bc19a806b1bb212946c58efd00da3a1c25489190ac60f2c1ca833106b222c21e5c06f1d8e07ac77583d711920f2c84386728ac704940378079066a12946c58efd095201b46178e86894b01bc77f8079866a01bc84d80791dc201e42b18049024a00e4252817502362f4c88986bf0dc21b7e01280170dbe105a415c025002e20ac7c044a580de01ac6f940b581a2005c8c48c2280f3158c0248125066a426c01c806f00d6173c61284a502ea01e46e88dbd18ae378c6328cfd22ce02d40cc811d1b393196035806f00da05d46e280390d9b08541659037102a0f0c366871106cb0d9412940b580d601bc0368dc50596034400b916718ca1bfc39c80b498cb01ac037819922c6367262bc06b00de01b46e285cf1b7a085416583d522560cac129870f0d9620542058cfc902b0a6c05444a5824a012419a909b00de158c2e78c25007201ac40a80fb00fa1af437284a525ea374408d9199245a3b4c9b2912b0b460cac77181d302c1129603785cf213600e4036806b1b8a39fc08d806b00de01b46e280fb101a017c612807d0d7a1b9462b8e93059a074425286d298af01ac037806d1b8a0f5489593650656168c0b081d31d492056092833500de362c84d806d1d424bd476f4563866a0494024806f0ac62054284812500de012419a8563102a037c06885a90d0a0f6c1c682069863080c9554563a5da16942d58d8b1c0e426c037806d00d6017c61891a301f237cc75181750236444c16586bd0dca44148cc8f1d25da3e1c2d283731e8e38240e780970da6058c2b18184986316b49b248159e5610f47a0440b81be03449b282070b52461219ac125009201bc03683351c4a384c40a8e1f0816205c15b8e0d04d2034400b903100de038c37a854b096621ec2548e36902f034400b9058881701bc0358daf023601b4709813b268600e402f8025002e343c04a80ef102e1b34054828f1842383485a82150d7e1a9c370840b028638bc2678416902f01bc68780ef00da384c09d93430d8242d470685cf0c5e38bc21e8e36902b012419a812500de01ac6d7811b02764d0c0368e1322261afc37080390286133c6be840f1c5d0cd60248125007201bc036806b02f2205419a8817018e07140e38dc51be2374421e911304d6379c35e86bf205a1b846be84cf0286003c08f825324ca20ea40bc125009205e4037806d00d6205c7508df11dbe444c62b8f40902f0494024817901ee00e4037806d087a12a40f987070d8201f461288172226173c74c481780de173c76a46df899e050a19acc3118ce1b7c19a86e38a961a1236fcc650952049421e8c67186201240bc80f700be32bc0e286df07a607cc38386e906ca1fba36fcc3118ce0494632843d19760124657811b02f203dc01c813b01c201bc63c83c3102e133c2a68143037e1b7c37190890dca1b0c8cc90b51cc9205e024812518ca10f46188c67197632bc08d81c502f203dc037805f004a005c31584171e2a3cbc34282d7066211fc2a5903d0952205a65dc06f00da009400b93091d3132be037806b004a005c9848de698f305e401c806f038a423484c833104d23c542e78e6498cb2054092804918f201b40378ea10c563d1416c8c6498f301bc7a04c67824a01240bc881c98cb01ac0378df100da3a840bc80f70072005c0118c57216a39bc121828f056e0aa469b908b1d81315e0e2811b02f203dc01c86bf0d861b84384814303e6133c2c58500986f176c3424c33a2260b2c8064c31824a01240bc838d103930ae254885a866b2054092804902f201bc77e84a91065068e068801703460cd240ac06f00d620540e281c3038e36746f18373102a0714035806f039237d4092804902f204ec976859d26be06fc40e481581c6034440a84b2984b4dfc037933d124309a47274815824a012440a892102f220742a5935e924304940248179027624848d4881c92430494024817901ee00e438386c100fa1c14365806f0d062484054828f25e23064610937f267a42d47274c21802e44ca60cc0e101a245cc187492180de01b468a91130c5e348240ac58b024a01240bc80f703e51bc62a18684824b01bc034804900d63264625811b024a32f440a8c6702e607140b186e90e0e1bc44908cbb0b4e30840788c189843162c034806f00d6312c0e2817303e530669af8c189243162c034806f00d6312c0e2811b02e6058c374870701fe07ca40ac06f00d232f40358c4b0236038c0688921102a12cc65d4815a6ca0f0c034806f00d6312c1ea8ca703a201b464083df191e0b2c19881670dda1d441d08687102a040461090610ff6025462b81991831)) (q (ReplayFast.packedGroup 6 0x50a127c1431b16050c284804902fa05d440680790872055c0a1806d00be162c2d0824f01ee0ae474f841f0ba90ae6024817d02ea351403c424f80da017c71a8e1103a6121c27a862f1d7e38720bec1570286012403c813b049e05cc0be8508833310dc664417d80d2141c2a484eb09860ae421085a3033210dc65b84f511ea10dc07180d100d2009400b84531962117c288817d1c7a31520ccc5a301c6037c03480250042332465984f511ea114c661851108c231640be819903290ae60718069004a16b42d08c6f09ea23d43428e3118a614442298c6882af01242048157057205cc41d8713187a01e215cc143009201e405a8157057215b497c42b98286055c03c80491b16173c40c803902ea20cc15c8fc117b120ce0ba806d0b4620b427a8ea9248a39d240cc1431b16055c204807900d211143b787e91a9e168c66484f517f9133e29c84b909a10ae608d88330a16165c26782b9079515b608d813b01c60344034817518d604943178c0b18be4904259806900da3174165809500be162c5ef85a12622074c24384f5182a41843d5832b066215b463186871031158e25c856290f73d9c345415780f201240ab817325f10cbe10a934882af050c284832f00f221ec0a185a309e201e421d804900d223dc2e78157008a303247bd1670406102a0abc143004a005c20b84d9016a01e423d843b00da01a42e789130d0a14ac40783db1c62102c6048c1b181e2f446068c13012e072c1f7821504ce04040ab487b89e210ec0688069002e302c82c8f7b20610cbe03c843b028602d40348d7d10f60cbc22f8c68865f1374197487b90f6050c05a8d7d09b2137447b85a31227009407180df01a2114c29693310d0923de0a180791afa009407184dd087601a422985cf18b601e421d806900da317410a80f5009200fc052809508f6128c05a813b0b66203c2a885290ae6317c0da8c5305962184433906724560e5c40048c99fda19ca458d21b0b3122462d0919090f701e42548d4c905714a40ca47ef838a03f4820475d84861742370c097012a026403486df18120dd460846df81a2005c92746b181e2454a2edc61507a62f5a2eac1c5023630741e58d8c883f071407b811b222609ac16586bd0d821b9481687df0846107c8dc45638f12134219ac4cd0ca1050e19a8079028610ec21c85631e6213c4036804902ea02d407085b70baa3b94342881f24960ad49b945d580da3a9c0ba92f48ac701240a18175105a01240a1817500f21754406843900da017c20f85631d3a18bc7198ed901ee0714619456380f20cd4024811b028605d42ea8d450ac604947c2813b02ea176c71888d9071a4aaa2edc13b036a20722b1c0790872012409d8f37105604942b145d5866a01e40a1804902ea046c09d85a50baa20ac092882d09ea158a2eac3350b4a01240a1817500f210e40368e9d1e6e18bc9968ed88ac701e421d8049007201b47558d3f1e9e4ca404a83ef22261af492685cf1ced0cd619a81430092129e0ba883a894b09ac441433581c603442598079028610ec21c8f3100da3a9c19a84f509ee19b43f587ed0f661d6c2e78e7304d221ec0368ea71ce609a47a98596866b01240a1817510590ae68a686e68287050c127d2f900f1050e0348079009204ec06f80d102e631b40a18cb5086e331c127820f0b5616942768ccd09ea4c3a127c13b25da16ac2768c30828701a4024817318da037c0688025002e050c104931526110926323864f06c5050e02480b500d205cc63684f102860f6c342414389e201a4024817318da037c06891dd040d02d60248069016a050c1248175193d09260a1806b1bb9050e024813b016a4c84034807900d6050c623843b1b164c620a1c049027602d4990807900d205d4124814309ea32842d18508849301a4024813b016a4c8403c934f086e362c64e4143816a012409d932101be03440a19359040e13c48ee4143804a005c124841709ba050a124c0b5009204ec990820310a9050e05a804902764c8498a8684816b01a405a804900d6311c08d824f193a01e421b8c9704921b9c3708025002e105c26785cf18ea01140a14249849202d40348079049e327447b804900d6311c08d806d18fa466464a83cb1942168c25389191002247434c8ca30bb2244a124c0b500d2093c64e807908f601240358c4700be318440681c501fe12a415c86e90fde409c034806d18fa092440f42b980d201ac62381c51121093e07180d1096601a403580b5188e01e44168c9f09ea1684650412581c6034400b84b3249e175205ac12501ee03e407780790876093c7658d1f016a386a127c62f024a03dc077807908760344037801711ee4d8c6968d950bb61a1415c9124824b01e421d806f00da049412793631d1642d42e78e5c849f01240928079087201b41278e852226354a127c0490072049403e862f0b9e4bda092c6bf024a093c0248079087601ac6ed811b0dc200e436f424f824a093c07180d100d60cd48628ddc866b038c06890c500f24bb42d28d451e1d093e35e86e50d7e012401c8079027601b4035805f101a129419a8e291bba3a3441587ef038a046c783848107de093a252c04900d6203435e86e50d7e01e421d803900da017c7138ddb1d161fbc0e2811b02c6106c20f824f849e1a9a19ac0e301a212cc361870900d6162c2d083351b52) (q (ReplayFast.packedGroup 6 0x9d46d58275088e369a6d5cd211451369e30286771a4231445154da58a8647d2660c48d1981368e26581930a5936861d586850d3e148c6cfc649181d36761db8d9b8cd21a7a690c6051a41365e30290829b2b151c8fa4d8f832a458247bc8f70d3d363618c83b506fd362e7d6837f03c2065246ac04911a93626189935a9b0f18a434d4d05812e025428e925b0bb234126bfc79d1eb1355668a8670980f028c7ae84e509ce0fdc0a28032974b18345d24b3d814600cc0a48c0691bf012446f48bf809222fa46dc04911b52b7659a8b3d16722cbc56e84b91aa935f632c90828c6b18d48414d71827e0c926b2c0251ac935be09f907c9ad319041914d678cc20e5c3464d6581c6116a633c6770b7619746334bd78fe621743cd8bd69abf077c09781949aab3d6418985bb1fad315633887e30e7a1e2462a4d538466353e20485d09a9b4d6c3394d47874a4b8a35ac6550d6a1f0a5d0c56517412e962b284231e952c2e126833a94f72e9453d8b65161626640af8fdc9a8b155c2ae8b709a6f04fc4a24d218b76217268ad3670fc5343e25c92989a0712e494c865523851e1e25c91bd0f0e1342680c60d0e9133f65df8bcd16de2ebc21185531e8d33c62ab880099871a7c32492de98f331e41e64b3ba466327a599cb25167e2ccc59d91bd1fb63fd23d6c79b0f59330624c8630995f0c4c9464c6798ce32ba65dc4230bb932be2dd860d0be9325611085d081c303840194c798d6a1d62635c2410ba131a67e8832498cf1f243e14c6583ae03aa631c7d71fa249fa62fc0632085217633b885c909b01244264c5d8256054262dc6d90c6131660eb820c98af35646c9858f1b3131568fe84d298a719d4628c655210531368408672988b03c48cf4c43839a462a390c1cd0e41205607e8814988303ec9734c3f812a4b1a61ec10105fd30de0e98fa487470b4c1d146af81f61aba61ac53d25d130ce0e792c4986312249234c2f85c248e2615c53723c930a61698276900703fc40147ff81fa1ffa3fec4810ff91fde16a87f68feb019c3fa47f1806e1fc25e9c54717a5220e2a28882903f08a440f42b983c60ae2415c1e31055309609792dc984707a48914c1d8a7a480260cc109249d305629c8f74981f0e247d94c0b83c64682604c5f91f95301e1fb84ea97fb007400f8bdf851a03a422a4bd98bb21a925ebc63f0a352f4e0c6852e97a30634490c52d0c9e0e1248cc0d501ae0a3401884549227127c17480ea91ef19241bf489589d604ec1944883831a11ba43dc21f04c921de18c835a90d3470c7ac485b875e4b22419c2df04c5207e19f82609033087c1304817821202da407c291221d1a9687386a4901b127c0f486990b091c4e10c92ba8deb01640a846f38c122a9a370d31f193d1b7e2a484e68d9b0e141548fb6883700dc20d45d5842a0b5c129456d820644a2278c54308df130c29644218caa21ea20fc3c107120e1220ec2271f89106e077921d00f9102e99d826b12410d3e085808e8573125c2948584849f0444103820f061e068e2a58f7a82fb028c0358357069e3ff43288405006505ee14282bc82af19143258ffd02870b7c12f41259f52081a05ac10d011d01e629f846e80bf176496c404981c6034403580790286017c0ab843b1bf212cc035805f00da050c03c8049016a055c6e4843b1bf218bc6ea826b024a37f42d28db302f2207a092c06b02ae10e46f684f10aa216c40ab806b087637e421c8ded09e21544703806d1b9218bc6ea826b024a340c06f80d11f0e173c6e0829b040e0e4c434415780d601a4627405f828605ec02f807925da30dc0ab417b80be050c03c80e301a205ec2048439096630a20bdc0b500be01ac034814300f2012407180d102f631240be84b3189905f6034814300d602d425485cf1882068c622824f180e05f440b424f89520a6c44a8c2a83471a0c60c817d8726216a0bdd3150d0601ac09d806d007210ec97681571b8e173c6df82691b624c2c07b90b50d7a1afc365817b1ba61bd460c8d01051e02a20bdd02d00d601b46e382150596095420e88151a02068c6cf8097023a493202fc14300f201240bd817d17be16842d6806b00be093c0e181c7039236841b98de4849f01ac6da81cf03aa366c1b98daa80bf10e401c85a10b5a01ac036805f049e36b46d28db5024a18bc2438cf11b4e025407782cb0daa1b2c2e788151b45093e0bc92f882fb05ec035806902862f7c36f86e1180e01ac034814302f601e42d685a118a230d42438c3f009200fc078806900d601b4621805f0c5e311416586d50d9620540548c41051e30820bdc14302fa01ac034807902ae05ec2e78c4082f701ac0a1806902fa313405a807902ae13c4024880f188a040423d806d1886017c022821504ce207c441881110ee0b2c211841b0cb24b9412a866d0e1e1f843f586a70f261bcc090817b039213ea0bec0790286055c278806b016a012409d8039087605f46d8930b028601e4035843b016a093c4078dd2849f050c0358079087601b497a8dc682fb01ac27885cf1b7e203c6e980f900d601b46e382690d0a0f6c20586cd1a01055e0358c29087210ec6f5414380f201bc0a1815702fa10e421d824f0842107c6ad85a3057235a220fc421028602d403c817d087210ec0ab824f00da3a6c024817500be107c15c8ed71e66166c40744218a12) (ReplayFast.packedGroup 6 0x332e690854523e92e3629f8a2296672f1c5ef8bc092cf14fc51247bb8f861eec2ef49098a8a130c02e805909d510062ab879f100e30ac125cff302fe47ca03cc07908b2289c03c824b12122dfc29d845907ee101482e8499091a111c8e985d117262e3411986570cde1f8c39e879d1b560c8c5778641080214545ca89670aae2e1a593c2f71ef92c7e29d8b82921301e458e89088d6f1adc1464b1da0ba1164246849923a6289a56ccaa70a6e2aa2484c24b12122ccc593824b1b3a2b641898b230b7619dc03c865b163e2c7425f8cca966724246ce824b00f2417422c849922fa10141fb86a10ca617441ca823319820bc48a18af119820bc4549cfed0cdd242603c824b088e11645138a9316662e045cb8b89171e155c3028908966719dc6b390790fc618148578b329acf19dc5c18b8b172214dc2f44d3585e218c264ac319070d2ede25f8b7896672df45c18add8a7e314a4b3ca931ba524265ef90171be9092e03c8447049624244b38dd3071647d482e845901ce12648be8cc1005e10141fb86a10c92194c17885d1072a0aa4366896b02fe2ccc1e387570eb21e743f2866f17862eac7ac8bba92cf092c484807912ce374c1c591f520ba11642a580e722fa3304017840507ee19240ca86cd0ba125ae341854b032a0e124b4c4b71739259e12589090cee092c6ce8079088e417422c8d2101ce12648be8cc1005e007c20283f7071647d435086490ca60bc42e8854f072a05c41b390f30a0208cc366814f02fe06745db8add0cda1b843f1896b12ce35fc4b44bb78a82450c4648ae71606103c3c3490980f20eac86386a0849701e46b3824a91f704fc6aa424b80f2092c6ed46b78b8a3252125c079121236b4223828f20ba11642468cc1080a0fdc17885d121e6375c11982b705521adc5dd8bb114e22edc5ad9091081e12a4123824b19663af48608d348d6f12e447d8bc316c21adc83c48fb8972343c681879f11f62daa6ebcdad177a2f3c5e58b6d09721adc7fa4dad8a7214f45d8490980f224246b3cddb1527115c1c591f50a96417422c80e901ce375a410cd03104219545498abf0b76183433887e30fc21f047b285f51ace1a3413a8a87072a4812484c67700f2111c6f189091bde2ecc29c86050fe636b45e04def80f2417422c848d09320fdc9338dee9beb183432e868a9bdf2ee45ae860d081e12a479a4de38cee01e46f18def16de2efc302840f1be712e44914def80f2378c33b8459080a0fdc2e882330c0a1aca6f6c31319953796660905c921315044844de38a7214f45da46b9827e1ae26edca2708b1375e24c802f080a0fdc8e98d8f0ba20aa466040b1820a02c26c7c1951b1d374e5138cc308b5363e6c783829ba3339427a8cec9b8f15743454dc18472297a2eec4230bb936fe0c883bb0a5a191c34f45dd8ce21fa43de85dc9b7b07ac8f14db1862619943564cbb8b76183465d48218cea20826d7c11122d60c3a6d6c7bf17bd362609f89389a0336247af48218caa2082117cfcd239501e603c822f1a0234865138d209b43151c8ee4d0187123682117c079045e14d451392a71a41217602a80b8845f08bc5e8807910ba28bc4e586090cea3144516485d80f208bc5e884470cee289c22a885d146228a43028d4690bb19dc6618389254e148c1c183951a02181c42e4d01939e34044e44dab86260c8a5e8c547071a2f426d3c403257d36966bb86809a8f1f743e28bde9a43330c22a49098cee2422513c031003e289a661c0e901ae2ff25efc5bb0c1a17b2117c07917be08ba62dcf710d0131561c48319074a0e025fec30f19812f7e016802f17bd08be5fe822f0062289e20283f70eb908be22a8fa1045e280611089e3882e174248ac5410a7e280203ccd9500f2150429f8da5140101e603c8d95140a281c33b8a030bd3181432b908280f30e2c03c8d9518b617a46d08d9d23ea098c1b38523070a0c44324864d22fa11541fb85d10466353451489dd136e27e4126840f1d0917a66ca85e9122a369451049158bd236546d2867714462894484c6551b2d1ae69378c548bd30e2c6ca8079144e17a45168a2f13ce26d432a86710fc61f843f6873d0e8a1d6c35c891513b51ae651686550ce21f847b2838b06320dfc1ca868f141d17a61c580791b2a289c35c89eb13d2195433887e11eca24244e88367062617a44f14c5b81aa03a418184550582007c81845e99eca195433b84b70aba1ab499985e91d75289e1848cc1057a0b0402a903101aa042431391d292130e2c18c837f072a1a3c4f146b98cee242451889b70c0a1a043f9875b0e861ae47b28a27122a2772513c38b06320dfc1ca868f1421242633b860510bb420c31ac6550cb2284a03cc2751b2a0e2c2238da5121236848fa852300f2316c50240798c6a28b431a8cc3072a0e2c2238a2713ce195c33887e30fda1cf43bc87890eb60f1c17880788c6b09d42238dab04ea111c33b86050c6a2172484cd951212281413a844718b7348450149099b2a369c5168da71b4a0a0413e8d95071647d42918a2f1442289c32a89090612351c62d89db03d60c4c83c89b507ca1f8412683950e8a0cda484ca2f0caa279c33887e30fda1cf43bc87890eb6242417883c7072a0e5c97189da9213111c03cca2113ee103c254807909a2029432089090589316e6608c5b09463fba6d3cd95088e))))) (q (q (q (ReplayFast.packedGroup 6 0x103c267458d95920c7c2c687c50f9e2e0c6288b808f9f1f143e78b931cfe2e5a3e7cac9244a2bbc73f8af28f8b18243028aaa8b1b0c7c5c48b8b0b1a314a2b1c44b1a1d0a1e207879e837f06fc6fc85631d82384c71c838d050e37cc0bf87f90f461ecc3ae8d9d0aa21f147ef8b5c8f8b12e43e7475d9f662ecc7b68bc2850f37e42b18e131c720c641c6875d10421f146fd801d00620a1c20b86b691b706e482381bc8f8b3b043fc87a30f1e05fc3e28b5d081e3ef45ce48219c723b043fc87a306320e141bf817f072a2e143e2c8db237a112c5e7475d9c2638e476087f30f7e2ecc5e1844b1665158e7608e131c720e345c08b891726112c3e28b971be6378c6ed41bf837e20842a08c55030e06246eb875d19e2158a701c01d0062105a678c17f1cde296c32a8cf08ac731540c381891bae158a3aec8d30a8231540c381891bae314c3ae4821837e31540c381891042375e903841d0cd238c2410c1bf18aa37e40bf920704ea0c7c1c683191bae20847374dd7863e314c7e28b831bae2e520dfc38d037e37cc0c38e029c67103c3c348eb8f121ed433c863b0cee23ac2684bb18cf219dc5d84e03876e36749648def8c3e16026ebc44b17ad158e564854118990c7e29f853b16f906fe18f84090ac606fa2f3d0830c6e248a2b1c54115921bcc2a08c5320f2296c2b187e2837f37e418c838d037e2b242f386f39cde31322f3c65518a641e4379858d0fc21f942ab84011eca1a2c2f38609155506fe6fc8319037d37062258d02959319dc701475d8a822ed4346879e863f0c6418f875d071a00746fd817f1591359e75e87431d760c8a678d1c311b52c8e2a88df4959315045648e6f1bae2b6633b8c4c9593150462990790fc61e7446988db14b7181471948db89724982469c6050c122b223aecdf9071a00746fd817f0eba06fc410c65520f2314c3f187e10fca1bcc39e879d1eca16342ab84010a2e1a2c32085e706463704555458d8c0a2e1a0dfc75d20f21f8c39e872b15b219fc1c68f7d0b1a0ca41ca813b06fe06fc13a80a505491d766b38b94837f14d458f8ad91bde06fc83c81eb0fda1d6c8478a5a8d1b103c5b243eda6b2209a18fc38d06323d4c3468541063e17142e18ef911b6235402488e511a6112c410431f871a0c647a9868d0a8237e43ae85d1006208cc22c83ed063d23ae2078b5a87db084c018832b0afe14042198f710ca60d541a2866d0fc61e246a68ddd1e0e3c3c77f8ef50c820c5c03181d301360fb427a84d302ce050489f468d9bf23f1434685c50b863be446d88e711d614fc3028d7c8d1b37e41c685d1063e0e54591858d0de633c4737458d96463f14339868d0fc61f843da8f65163e16347f94fd7899e134429e8afc9f8b19e433b8b7e995f196c32b8aec97233b045848bc11f6632bc5e1431fa13a090c18f837e970b2efc5dd8ac31ffe2ee2594c3130cb60cda591cfc517162e143068b868d1b2e44339868d0fda1d6c1e48b25164618345944f7d95b208e452dca5b0a6e29725c8cb8917022e5c5c98aad1efa2e3a346c68d0caa195c5c8468d8ce21f843f68f650eb61a345948a63155e3f2e17b83c69f8b1d245c54fb3976612e45c44fa597662e2429c84d49efb14dc7ff48278092209a7bacbb30f0f14e43c34f71805a133473a4f679dc60dfa7a9c09f005237ea7a7cddd1d1a327c6bc8eed066205d44af4f4b9bba3a3464f8ecd1c5235ec7764b0f8caa196c32b8b0e9e8b05ac1ac47ad8a6e16443d685189e8714242724f35892e161a762c38d1d8a0e040ed81b89e670e041c180a11dc53cbe04f80a107053c8e08391949df30e347718033031237ea716ce2d1e42163c7914ee3863e0c840194e959c5a3c8c74a8cab03923582754c383070202843248ea89da7367c74f4325864a3b4c7e8863324e93b661d583e29da70c949418fd11c263b043eb4ec5837206f4082820e9d8319e433b8bba960319e433b8b009d7b1fb48ef4ebb8c7a18e48414eb385ba0a32754c3ab1fa60e0c752c2e90d3930261bf8c090ca13a7e1d5869e9d270fdc22a4e7f88961f1273ac31f0b8a1942737c6050c122b5a732c4a925493976031904e9c8b16ec306920d247538e6302860915a938d60ff83e49c6718245604b2b8aba2caa718c3a506324aba717c2390645378e0bf827517ad1f762b293328f8b14dc33b87f30f361f743e2855718564a640bf863f0c6e17cc7f382751bc5389e09d92829c3f15742104e1d8a762bf270dc2250485380e33a8679177937ce18c83b70701376e18c83b706fd359611c8daa8f3f19e46f944f989f21e543cf4c6998d218cc31e928299933ccc7a184391991345609d8ccb9a2a19ca59ec079199635946ed854908b200c4017801f0806477459e4ddb999641746ed917d0c9201e46fc845920ba0fdc202802f093212340738195144e380c7d64ddb9996116400f80311aca01e46ed854d0a12301a709c53b0a7e2eca6edcccb20ba12642468ddb23a6039c22c802f01d20e2c6c783f7080a380a708c36b07c5376e6658dda9c1b041c3184e098aca155c5d14e07944614dc50d4e038ba20aa43184dfb870a0e04173828c9bf315348ee4def8a7e14ec5984ba98cae19645d44de3872a0e0a6e9c0e7032936b6326837e9997332c03c8d7f8a8a4a9a35ac6b517bd332e665807898d3420c3eb863918d1) (ReplayFast.packedGroup 6 0x3eb41c1831924160d9c0e0850b1d723a3477f8f111e0e3c2c64f82d51d4937b602b841707ea00c41c686e3204618ac34290fb057a151c0d981af034a1b64073849f0a02228496f83f909ae0d147148f0f039237b2450c3771141393652b84a914f12e563028b94991700e403f4c75991631d47268e4284df08e41374f6986be3d4e09986509e6b394c3184f27961e420a75ec31b1e4d2286280836f1d7a264c4508f0e9ca7035406b8626959b2b2c2ab8ac2958b2b3456285531575322e7298c8a9e4f0c740194ef9892212ca77bc04910dd3afe0328ebe9d9f15342618531033e2362762c1ed1a8b14fc6a24ec19d1e32847678ddf0fb638aa6a2c4a90b31261e6a289869d7b0dbc53f8ebb9d1a397c1348c9e9d533c2c7838e8d1dda3bfc64f8f111c0a0b642ec81cd0d5d3a962ec86ae9cff12cc31840a78c0a029a729c26d04ce31f248ec91d1222154c4814a7f9506298c53f8a7512a604fc32b907c9c6312fc2b28fea9c2334bc783845f1e1533f667e8bc69bdb3b346bc8e8d1c523c3c72f8c9f1e1605e407e858f1ac137ae5b9867316de2efc5cb8637178d2dce3f187eb0f121ecc46e84cf16923f7c5c548dd976a23742c8441b993e106c69749939dda3b341e28e28930f2dcc2b28b7c914b22944c68565130d262e4c985531315322e73e8e4d19152c66165917a9143228458c480780b6053a3a3c747100d379e18e835a9bc7151c2954dd7849a3efa59bc66b0ca12cc62ab8b811baa2d72596c2190e412c6658c8b31166e2cb42b284231e0137562548dd49b1b29e41268bc09aa70dbc7a249218cde41e45d446f78726170414285ff1aa61bdc0c6854712420e0c177869903d2457a37bcd530b820a142ff860309320e4c22983f70ba236340d1862b06ce20648fa82c10a9a06940d781b3204614047668c9f1c523a3470286f71af137562078f309b1b00941428393063236341bf83b3245218ac05682c09ae30e5c3a44d539ae20a142e086030bfe12640518453004a0a141c98d531b820e0c0c3861d01d537061d3915c9ae3151c7d44d53872602b418382c0963f150458f4c499bd6312421d8de69a1f14ec3eb4cf1831a14c2628c53b13212ede1b783589763035406983c0973f392473185eb1cb52e4e25784b124512e46587866c970b197c7b44b7b8a7615045c04b338772188434e4b2b8aee1a82582c54b23e21a6a580c4b9176d2bf61dc8ea506fd1d763ae8f6295671594559424b8aca092a28bc7850e15092e3f187e10f3a3d9412585168ebb1f8c3f087eb0f121e4c3d9875c95db19645768c0e95e71f843f58f650f663fcc2c9839503d63842576c17f23892ba694787e095c707b40af8da88eaf1cac3ab4ab18aae264252dc101059e403a4c2c65b1bd9248e13a82a0922f4754236490b819a1e9c2b448eb8a7629b2470c3131ae11f2618986670f9110364708553131610345bd48e1973e2e0c61a899291bb12a45af48b182ea3752452c5570aba2612450c5571655208633c867715811f6612685de8f9f125c2c047bfa56217b23d7c4a9212d1e7e0c68ec487ff0ffc217458d862616323c7c65923891e3607384b28ef704cc0b6475da40213ec0b985928e87125c82e463fa3ce3ef231bc40f09523f8c267460f95ea2ac46b28a648bdf190471745bf84720bdc72945bd91b6015c0de458d827e49b477b456386820dfa2accf350a61135e1c291c7070112f60188f70802b368400a44738f6a2014345447187563aa2224c49708a910462078fbc881b04fc77b4181871a060219cc2211d650c7e1898338850f192434e41bf8a820c7a00ac1bf002906060c3819d1f9d029e25c844b081e12a4268846d0ef61e3200acdf9002a029c14385410d0e104471c8ec10f6a1fe434087af0efa1e3c3a1818116ba2c0c5dd890b121e2b0c20784a91246135c7de88b10b2211b425d84bd02820724224856f08e21e920c0ce390d021d0c3fc87a30f1e12e4269879f027a0504207840d15ce238446e8aa316d63de47b6855903021bec238c6a9046e36aa208c5410822296c47587e31ebe2c0457087f9081e1e3c7eb86372105104633c8471097219e4475879f0ff21a0491287e30822103c206878f0f461d0c45288a115ca2a142698f6d1ef204f42ac81810df63c9c11b86a888e31d7432d85be864b196c239428791a615045c88bb111a61f3a053cdf9014e1f141438b47155a12a45c0831f1f8a1fe45c9844b0efa11c40528af106261a043a188b103d636ac192829702762f5c0bf81b4850f1f1418f8fc50f6a1f8c9128ff515d9029e3e2831f1f8a2e249128aea802b37e41c6858d0a82005456485bd1c721fe434087f30efa1e3c3d987430f7e0a1c5ae8b031776242c4878ac3177e103c25483131246135c94d859108da18fc25d84bd0282029c2418561064608dc14b86a90bde183c3b142878ff21e8c1438b6f0ac62daa2decac90b7a39bc52d86550b7e1d763048605151516fe25c83130ce21f8c39e87890fb20c8c26785b91aa516f656492250b7a314c58245bda44a1e7c2078ae91b822b9200ac38d1bf21634469801488e73fe426740158a822b243fc877d0f1e1e8c4108b0916c62f1c48d89171f662ecc5e1875d0626103c3308f791ee6112c2398fa5039e16fc2de803f027a0604819801490432b243e7c5410ff21e3c9128ae315fa)) (q (ReplayFast.packedGroup 6 0xb7418780d708ca4272307c60918a5119600f8453056f18ac8fc425d8b82174431591f90bfe0fdc16e845303ff035c187418187221b8c0c081a18a9a4a9a0c0d2a70342060487a819d0a8e14d41c8819f18aa22840ff828f0dee0c246f282c107c209d41ca825d0a16183c3a982b71dae1192307c50b0c1e327c7468ecd04d629fa307c749193e38147468d2f1d9a3c1c400806101de09ac04b81cf05b2120c80741ff872206040ce81a11f7207e40ff8547033e00541218c4f0032005c307828901d6184e30d8cc123f1183e28583df07ae0e0c84e805d0c5e34bc78584671de9103606a80e91cfd100601691b283030e440c0830926a20f941d2836a856f2f0c584831312e906be5ce844b175506062858535002a17042f28547034208cc1c883c3033e460c6278275213a088400b805d00b206d40bf837b06fa0f940c082f10c5e18ac23b922f088e0ae40d7840d08020ada206cb8b176a1a343c344018ce638b446e87e303aa1e743098a7b0c1e3ce20d7c50b080206bc5988f511a7e119c79b44018caa41e43f1879d080210348de89870a3110365be88fb1319100683c87e50caa19d4200927b081929ee8de8f6f155d183e5af840f170506be5c48bb3035e1e1a206caa71baa2a6a0d0c1a1254d0ab61fb803283570fdc66084528343067c1c88bcf0a6a151c0d081ff03560674450808f03f2005462a85c1189e1744050925b05123eec0b8860f0a1647e47c485c10ba210241568a7b16322e443f18b730f121032307c08f0c3618ac43780ea855b1704627925b0ba2142c8fc8f89144e3e042298631092e0f5c7a7850b0c1e0ab46f18c6c8c1f41e43f18af30e7a15742ab860e8f5b11642e183f70ba106860cf8391179e06841f183e90a8e00542e08c4f0ba20a2c1bd862b245e06d4513805b13c51d4e5cb8acd178d158600e803113c506862a38535033e0e445e783c3002a17942e085d10812313c92d836b18aa0e940bf81a107ca4674317862b23f2111c51382b9082e114c01a847706d6142c2b087530a1638b453f8deb03aa184c73c8ccf04d23ab22b0c3190ac21eb44b8834b0ca212d45a387e320f235825a3c7890f3a134428d8b7c92e325c46ac8c3902ee352a3d6c31918ae25c41a58651096a32b45c085570f0e1eb42548b46970304fc5c04cada0f21f8c3f287790f1210042688b411cca2a9a2b0c5611a6632b40ea81c71c7d32b665686891a7e333473b8e3f1d56340c7a84cad9cf2333c7208ead195a3502699cd331cd23c8407a8e948ac338b42b08ccd1cee38fc7558269233515862b086891cf2333c7208ead04d242623a9cb8b0f0e2ed2309c2db073e184c3aa87529ac33dd45c44d0381ea3582656c0f11ac131b6636855716ba29cc11c84a91ccd31b66568e6b1d2e3c7c1348a7c98cf046c0b14c4f8b8217fc301861b17a7289c2294bcf86120b124b8c971189e05e46d9497182e605d463641af9712103c5b1419f833e0e4495381af12e24d441f48f231d812cee1bb8b3695bb120c79d4acd979e2dbc0538bbe92eb3ecc5e08bb30896319a4b8c19f254e0694450cc5506d5135e1b59350855b2b0c5568acd0559119653088a1150109e62f582788577100c22941b189d6191c32784c71eba087c0d6c35f23260d6a0cfc465033e153426b81b109d606b432585d0836306c437141ad80aa11940d6819f0a9a135c27584c30576432c2d990f720b118de2a68f4288cb067c8c6819f0a9a135c0d8850909d90fb67048b9d0aba2eca15bcb6f172e38cc5df42ad8c6e2a8a0cfc19f09ae3b040d791f4833f135c76080ad071a1b8c0cf84b31df244f4342848d0a0206940d98bd320460dbc77a8c9f1c523bfc7838d791c0a3c3c21c851102f225d20cfc4d71d821bdc1c686e3033e174432685c30b8a14040579023013a0adc46f803303123eb4156925b06de2cec193cc7514ad0ade057838d0dc6408c04e836f1dea3c2c59d82b7036647d215bce29193e0fb46bc803302f22c044bf897712e225d422e8d02833f135c760838d0dc61404811819f06de3bd464f8e291e162cec6bc817912ee25f44bf846515b9067e15b82b12046067c1938fad0ce60c641b38819193e2cec7668e8d04d6295a193c7e30e7a0ac4119813b033e3eb418883269daf327c766826b1d193b061c686e3002a17042e8805504863ee40d28684835b06b43714eb985d6097a752c2ef0c4d12ae27a84aa8f43041c79a429f8f421cb414f4c9188a247e25a4cc911dae10e476f48dd8fc61e2475287eb0f661e740df88dd0b22145425c84a916913a965da8b8b0d1a133a580c547160137b67768de39e1e1a247884b018996062c5808cfd889214c2580c5471bc614b422a818b1f4125a6580896917012c662bf8cfc914329cc0538a5689af0e348c684d690df012463a886e8dc3377464f8ecd1d1a1f6c71444d7871a1b8c6f680150b8241d4301925b23f2186c02b9023213e18ac342843120b2151c0d981af034a105c06980ed0b0a0dbc45083f909ae0e04195850106aa1b847468c9f1cbe2c647664ded80ae105c37b80ad071a1b8c81185cf1bda1a1431784b31df2151c0d981af034a0af4073836f24b60fd463a88a107f24b7c26b8355065614047608a7f0dc22292450d25b114137b602b841707ea00c483a838d0dc6408c6f68631060648fc342825f034a) (q (ReplayFast.packedGroup 6 0x161c3ae83691bbe4c5c650475d873e037c041806d004220041ca8d5287e70e7c34388d50c8e038c06f881d106a20b42c3883723da20c21cfc083073e0fcc1b4875d26b220b23aec39f07e6194c09d931b11550fce3348902873f020c06880df041e235432980e300de01b40358069073e19a449388cf0b0e206c42081ed009236d470c8e3b18de31e40ac842502ea09ac07c8e0519950e7e1cf808301a2037c10788d501c60da41f988cf0b0e2104356c1ed1c550fce329808301a2037c107864907e6208c189881d250604ec2ebc5470f3d0fce1b486490042005c990814907e61a5c0c6855b871a0e021cfc08301a2037c10788d50ca6038c2c0839f0cd20da41f9c06f00da01ac0348bf91bbe3c047478ca11c5613cc0bb88351046175c4c2439f919e2104488867103da14dc83d408391aa237c041839f0ab60fcc4818911108212fc7b1878f0fc205fc3c98fc918aa22f21f9c3f30ab6038c06f839f0b0e020c46a88df0eba1424356475d8eba200421082db0786194c335832b10a2068442b48519ec61f843c984bf0f1e13ec0ac90a08ebb19243ae8830906f194c322867108421f8c305860d0f3a20dc7ac84470bf91d76400878f072a05fc95646ad80de01b47558f471cae23e22ccc06d00d63aac1988dfc8abf17ec22a455b9afe0fce07180df073e161c04188d511be0fcc037806d00d601a40108017029e14147558dfd199a3d1c6cc81751cae20d21f9c653120623cc25b853d0eba21021cfc08311be23541cf86930ca619a433887eb0f6614fc2c884a307e634048e98049111a08e477b43f38952228a1cfc08311be194c32488d501be008476983ab0d420e7c0ca83f3254e15344748aed11cd0fce1d583890a7a19c43f587b30b2607ac31583e4873f3b4c04188d511be194c32392a723da14d42a285230ce21f8c3f587890f6616444288855002e03448188fbd08ce117469d408391aa237c04183f3073d13be02488d087e715441f984ef10aa21d40af882689df192406f8021032a303a1f9c66907224c041f988ab0aa622b21f9c65307224c041f9882d11ea35bc0d088e687e7154c0af8830873f0e7c46a855d123a154432384ee8107154446a8647010624741f9855d09df47b443343f381060e7e48e85510c8e09468f688548107237c3298669010622ac189932524c60cea041c6690d0e235446f86530abe154c2ad80831166241c1898f6324ca1f8c3f0873d0e8a0cec12884b71afe23b2128c3c304a20b5c3c9804909fa1ab41f984290eca1d3c1cf425185ae01ac0348bd506460e7c134821526a61d32041c8d50abe237c34383c30ca601ac03484ef0ce21f843f587450f261ecc27e842310f20c4c19d92650bae093412889850cfa2f54941839f00721d343608083010205e407d859890f3194c33486710fc21e4c27e8423114521d6334864723da211a277c8d50aa619a4037806d00d612dc2778dc510f235fc43a487980de01ac0368dc50cd222b412688789caf17642104e4b90020cc4574cae91ec538ce07b81f120ca01fa48ec8d5123a15742ab88f49c5b41ec7fa4e119d0e13d47474e0998fa176464c4e05807649348cb4deb8c3247e26f1c38b23b521f643e85d09b5b47841428dac902b00fc40a4c3d859e30f21d1c1cd074534fe0b98d3e95bb154456e4cf18a8e33c20bdc38b02f537562a291c09b67019499f450f8cf2143a6b0c063207935661c892089a97071c8d54d418bb2492482a82569a7f07146334c41887a00f403f47df82ee310421d8fa30fbe004400191a49a67013c7f4480ba3fe0052183c59110163f82180c307060203aa681cd0323ba276a656c5431959052e02d8fbb029534be2118efe882315042084d2580b6105a691c11320d9347630f91ee9a23187c0754d038a96276a661c2e3246d32b62b985b298db0e2476c4c579af2327c0ba8ddc989f155c3e84bc39d9a397c69790671d192ef63068f108c7f14f431f4bb59e1e13d477f4bb3868a194226acbad178a154c5de425d82064162070c0db01c1067e37c86be830f12e426a41818a7e35f203cc0790a9a2eca03ccbb30a9606042a3825d033e1bdc03c81870a160dbc20dcf071a5e118477a418784ba1bdc0c0819f0b9e3eec403854700f20dbc1c9828f05860b1413e830b011e496c7dd854b030e06d412792cf08ca189c92d854b0a16061c0da824f259e076c2188ea8830f152c285819d030e0dec7a2920f16e6106a5d9d1f504b92e5e2e2856080f31d0c03c4b9180660624799441b993e397c20d82691d192e2e1858f349713157484b4b83869619425c0c61d0c2618c25bec65720b52dce98f8c61264630b2220c07b08812d1e2118bae9663104c26284ea9633330c74945bf895216fa579c6891cad2b3630487d6955f027c0508384954f150429f8b8894ff07fc318478d8f1a3c6253dceaf25163922156c0a3055926360f4838092eb25d47588d23052e39524c3c1eb036925d64ba8291053634724bacd110526392a494ce771a7e0a6c77348fba6e6111246ec38d1251228606780db061d1e3679b86891e711e1e513845483ff03a40ff425d84ba4772309c2dd05c617fa232c0d30f19097612e854b002a151c3098bd30a9a47e43148465033e140470847539d86349414d8e568d1b0394812446583020dba12ec1810a8e152c00a825d189e) (ReplayFast.packedGroup 6 0x36a61c58d9905023d9a6ccc03303263cca6b7c5c1005e0a1419091e1229e3eb424c819308a5352605080a3229d31ae20a8c6a9a770a141c5817b19870b0c083903098df496c0ab85fe98c314a47ca4c35a1620bfa10dc21504360c8a60ec18d18a930268e9801497b30a149034bd78d7a01f25eac0fb18812bb6110859895c704fc503499982e2262e0168264914b22944c589988fb319943ec498d86fa302c604492f87264632201c4030a4a116a493c35b06be07947b4816a923b0eac1f04911893e330a486c1e3131907d62c781f4920f00c40148023003a0e347b342f990ae09b417c49038a8a1a1247ec6590aa63f0a47cc5430a96065247ac68305810976025825c91e7016c27248ef9f7a12dc7ea48ed897e49ca474c29b01e63ec2473c54d09d523562448bd8919f03bc04048cb838e03fc36e48c5891e10d245ec6770a6e2f5a45bc5af022616c2459d28901d5215e01d8856915b00ec03f48ab993e05dc6ee48a784c6097c1a48ffc913f00dc054488d8246061243cc497257121d638286f9223121ae32c866d1fe238ba433c497259521862a485a103ce139c263816a85f342c417c485784da01f242ac549254d214601b807e908f12347494841888e14aa41dc1e702dd20de04c80971a0d05ce0b98cde906b02641648291202120c674383311dd520b650f893f03da2792412c9d71362093450f400d801a004c810482393d628940f68944903b055c92b85d090370fdc22448138916185a3b2c33b0eca018c89f48058a8615cc296479f85da098a3c7c0f9266a0202345c6570c1a1a2a3b5c64b0a5a14c420284488ecb0cdc19d81d102c51d7624b84528daf330430d85fc8d5b1ef4404468f871e42ca2ccc05d055916460358f33025e00ca29ec0610dad13ee7fe826089df06140cf807e87ff207c21783ff00620d2413044d3821e01a40f490ec8983028417280ea894f12041f78426894b04740e1818488df074c89b439d821e09462d08ef8842317042ff40e38c3217fa06fc54508dd020e3c4876a804b13bc1ce8083004a057c41d83130a12199c19580e301be0344107836904223c3c2c09283103a04ec9864083804a0e74284808300da0eac128839f9d1a0cc4776439d8a120094195806b06d637720f7d26b1839056607c8080804b012404188d501be0344036806b00d200942a8839f041e129428284a70982204c1b4889f116e4c8497d81ed1ec6196409d84e11b52318470781ef18f2355471181590739130676d8082894b129476d8369113e07b4714439f804a037c07185810106235476d8823116e3d8c3f18789186a229c42385451f8d009604180251d3e020c25388d5073e07b476d889e873f0e7c06880df041e129c26084f506de4bea260c0d101be083c035836f1b51129e2528082873f020c1cf84a59db6208a1cfc083004a037c068806b073e3c3c9938dfd02ee38fc10783d50d3d0e7e04185051db6211c2a68fc711aa037c0688369113e083c356439d84da0fac70240838a12020a128c32b06d5020e04180e301be161c46a806f00da01ac1ce8675073e195483c87e11eca09442ae868f264e3d1c7558dfd1b32166416b84f31cae046c0e8817502c208748a04251873e0e7483c87e30f12235404180e301be161c252891d11b2239c29e882d027e134c25a8250894b0124037806d00d601a47a38eab1bfa33346cc84211002395c244842b023607440ba87651f46058a1cfc39d0106038c06f858711fa2354035855d264e37f42538d98873b020c48188d500d601a4420897103d624bc7b187e30fd61e243d98c3511e6236448e88ef1221020e041804911c9020e0108017029e038c06f8587004a020c48e839d11fa0e7c45584a502763fcc6a48804894b0e7c2cc88aa873f01b40358801072a4bf21cec083123a038c06f8587073a038c06f8587264e0344036806b1e1e20ec7558dfd02ee38fc10783df094a3b9a1cec021002e052432f88d500da3aac0358dfd00de3d1c2798e4b264e0e740bb80f7038a20c432f880105ae13021cec65f11aa01b4755806b1bfa01bc7a384f31c96037c0688e3f041e065c1e18e0b0396048c1cf81850dfe20043a882d707390e7e32f853720e5020e07180df0b0e130c010801723da0522012c083004a232c2c8839f0cd213ea2cbc6490c8e06348f6838d239113ee45b88d501be034403584fa873f020c012839f01c6037c2c388cb11aa034441d820f03da0dbc7154591804a23f21cfc025073e23f227dc83b041e0da4571439f804a191c46a8553121a15448f68860842301bc0358eff09ea3772012c083004a23140418025104a0e7c46a86530aba233c334889f06d20c4c7139358804b0e7c46a8025042220c42a9882c84230e7c01282110ca6235433887ed0eb6020c06f80d100da01ac03481ed1fca083c1e6836918c2383c6d4826b10d50846334891c804b020c03580690042005c01285450a8e0544108881d0a0a25c2012c39f0c8e154401288d503da47b440e4025873e194c46a86710fda1d6c1e486470aa214ac071802508aa13ec323855123d913ee1ca85510e4a219c2ae8854898319c43f587b30fc21e4c3f1879d0a6e12fc3c78f590b2213ec04b84791cb907be3f6875b0fd61ecc0f7859702020f321f9c11b098213ea1cfc08307e60e7c34380d101be083c071806b00d2)))) (q (q (ReplayFast.packedGroup 6 0x1e9c6779011043e089c66b8cdb007601f435e86c50dca1ce4011880f19c1008e0e081e1004648540b147a7980a3efc3d3803b207a335a3d3c17707fe413c07b81c10f4e01f4004901e8f4f13c403083ff038203dc827902f206a334c16d81e119c10ffe0728fb9180a0ffc2788cef24a21e9a82ac0fd204b18bc66e4fb981a6039481243ff83820394602925124b6098c66b87a719b60cac1368fb919de026416a8cdd19a2337c1a0862f07fe33a466a8fc501f6075c90a8d60a023039412f480f901e40423d3ccd704da4042278cceb09e2415466a44f181ca05dc6688cdf09e205b466c44f181ce3efc0bb8cd101ee070403081e519c20b6c0ef8cd3012e03343d390710f52079c676868920b6204c2f28ced19a6070407385090a0e162c278856b0a22417467350678a9213aa82dc5d920c941567df81d903ae07740ed8cd119a633b4670905519b2416c07387fb09ea419621a8ce482db0d1c0b64fbf891212147df505582ee3354031905520b703e407d904719b910ae27a842aa0ab076c67082db03ba33b4344848b03ae334c04b81c101ca03343a7826324b60cac1d18cdaa09f0cac072826287ff03941ff832b04c5411e3178ce887ff301407b8ce101ce40f466b826d19ba337c3158cef208e0ffc672504783820b6c244904709ea33b40f18cd3242a025c6b0504798be410e04c8e94a07b03949284e6990ae335a605cf5b0132336a316c62d19b9241e7c68c048047089c66d821f19ae00c4014802325a2339427a8ced19d6127c7cb869903d239a48848fd5022d0d4616682db19ba33bc08a849321b1055e0ab847b05be03ec1a8903d007600f466b85cf19c50d4603386c124b6097c1318cdb04520d441ab865119c23f6c0ea81cd19da334c4838c0aa07b10ec81b8f2282db0994016816ca06f0b7c92b82631f72335a812cf8d2037007412f50178c5233a2808c62b19b9003e0e88063066240343b190610e22003c12c500d8012002c98e4faf82020b1c17582e719b2336c76c8ee719ae4e047d78f069fff096437592c29ff30afc148826d14693fce7f381f69fdf41c43a8832b23593fb60e281c71ed733441a88ce09ea704c47a94e69822a33a47e280ed021a301408a8ce9022233547b58cd901aa3fb46728e6904bd3fb60888cd5021a30140bb81c50132018408a8ce901da035c069843b0fbe13d44568ced0d7a1b1c36086d30f0a3f6c16a8ce119de1a6485d85869fd73e746724f6b813205dc0e282d104d245ec7b59371065611f423f8cdf19c233b46778fe987a6308a7f3c1771e71331e1648cc69fcb13d479c4f8b88fa3e2a6efc1e90d3217ec6ef85889fc700640678f8c9fc301a408680ea9fbf10ec67485a119d53f760e382cd0da53f6e04c82d30ec53f5e16582d119ba438466d4fd589261a642d085869f93488c7e2c47b08f23efe74b8ce49f7309a466f834719b13ece1fc92129f6301b442b807d19ae00d410f803d00660fe46714fa599be0d1c6684fa1825e05aa7c4c62b19dd3df60e281c31eeb33447b9cc2519a53dc696b92269edf0b1c16482cb19b6496466c4f6d886e4b5c6714e7f81ae12646738091244d2666787806719ba0404136803b01021af4816899919b20b2c10a8ec104a633bc195849f093233b467392431cef074c0e78e7f19a126667878cdd020209b401d80810d8a1ce435e875f08ee3da4677849f093233b4673809b094e13d46688999184a0d446698ce1039a39da7b4ccdd04da0404167925b05f63d3e1488cda9e87042c9118c051e1e09b401d8f229e770f4c66f4f3982e23342734c0d71cd1134e24384d319d93cde1bd8cda9e63076c1274f2381f6020278fc10109593c3e21d8437180a414c6714f0b85d212642fd845520ba00c429191f505193c1e148910c9c970d1c66f47298bd60b2404c921105221ca481c87550e661b54725839b05f93bde16a92b69ddb0d0466f4e178132385a73cccdb06f6334a112c05d038207240e381c5038633b46708cd119a612442d0806b013e04bc2c38581241e1a5c293834d044a39e2773c26704d6335c6028edf9db244746744ed99d823b0e8358c049d83040416c826b1d6310ec46a44d3890211ec6738ce90146134a755c5e50c213a5e7ce8ce69d2b496c66d4e7fa41e334a73cc3f9006536e60e0816e99ef17641f584890859331e1488276996b331c65a843b1e61331e21b8439198d33ce6798297052233da679ccf3052636e249ac935027e27026c1d2271b05364673c8d9108c233a273cc46708ba339a73bc2cd0a79158611585609cd7127487d8e69806210ba705c0991c15399e24586d29ccb0cac3fb415180b6054272ed25b24ae0b0a725c2d52431004600884269c7724fc09f8a029c4f389c4994e2b8c9a17e420f4e27936207b44d342a58c120a92711c51f10cd386605180a1013e0e0c1c386830c9e14c242cc53b10b1214e2a088528f7f154c84b4515889618143df85149c170b4c6b04d5d852e0a4c6ae4e0587122aba639c319155d304e050809f06323eb2608c09d01423812606cc1118e630341488c1298e70a4c14b8c729c0b0e2c1604ddf8b0e150c2984dc58142027c1db8c949b6b028c050860298e3028404f8c70990f028404f838b070531c61c483828feb1fd48728c3298233044638829b190d1f263028677097e112c3e487c30bd9) (ReplayFast.packedGroup 6 0x241a199c11906650cb60978cd302320d2c39b9033065a0cce24f84991fae33b2196c0270042008c075873720660d2c3ba812f19a607344c58cd9023200bc3e68b2d065a339c41d8f9b0a1a0612196c02f06962cb49688ce50eea04bc6698097018207344c58cd900ca04c409980270042008c07587cd0dba1ddc83887270e6e1d3c8198395023200b41f7844d1c96189c66d86870d2608641d18c290ca21c840c28333065a16e4303850e889b019401185e5089a14347e286510bf2204a7e2c6930b112cb61a58775025e334c4c58cd9005e009c010802301d61f3439b9033023233b47eb8cd308aa20ee03285e50bf6204e5968cda8f9b204c3e68cec9027008c9688ce508f633a4409848119cd204e25884490c32161a39bc34b0eea04bc66981cd131633640328097018203347e2802f069604bc66981cd012e03044c58cd900ca1dd406680270042008c23b80eb0f9a33b439b8ce9244643bc0878cd519ba445460247cd890e03123bac021004e008c076816d01d6124c674434b825e334c0e683951316336409880c102320084013802d004633bc1a580ed02da03ac674848f092212346728ced19ce1764344851110761f343ba88130ffa17947258cda907705b4674849119da12346738511206606121a5ccef025e334c04b80c1039a262c66c80651f7e41c43d49019005e0d2c676883b0bb23f8a41dc689072a262c66c8131025e03040168023102617947258cdb22e21c4a1a5cfbf005e45146728cdf1076262c66c85d900ca04bc6698097018207348389019072a04cc098802d06560d2c389865119b617049714e4ba5be0a324c5ce4b131541d6011816e9faf30cc6734f6d88763db460240c181820b1c6efc02d04bd1aa696f841d070d03061638021004e00b40118cd905960b4466e8cdb01821aa445a828c8d5333641688cdb05ae33841bd80c105b233bc01186a90e0333b4366c6991bbe132c2c446a999b20b4466d82d919de17ec67385e505ae33841bd8cd301960464017851118661c043bb844d07de03169688ce48183336416c8cef0932339c24e8ce507de127c67680211fae33a41688cdb0596337416b8ce1019603140608119005e006c0138ee306f60dc4669851118661bec3808777089a11742f28ce30d9a335c10a86a9007646746024fd785b233bc01184931fad41b634a85f90ca1416e34d86450bf9413e0ea8db9068633827bac1d3039e3dd281ec16b19a140de0188432a03707247c54fff8bd6336a7b9c3c10c2b1a1c30a4e6985b213d42ec8ffe86a31a1c66a81c5065603b40678cdd05da008c0388177022e337c1a08ce106a20f141d0874d0d8249447344e6b83a2018c0b681771ee6406c35e86c10dca05840048f3b19de39ac672847b1d2b3f6c74a501b82da310467183f900fe10ec7f1c43319c93dce01d925719ad3cee23f82db0ec539966708d1183a233440e68f729707008c0b548cb8bb210a20acc26b02b1055e1f5847b00ce05b48d3842902ee1da466f8cd102ae20ec6128cd90686334c16c8ce1012e232a355c31d02662e0a215c16d00ca0d3c66a92d719c63df421b8ced10e23e2a16ac2ef00d2008c08683d31fc634441e0424f85aa07540e48ce119aa3cec1708023049d0b5621d816d0912019c16a8099019a1b4c36e8fa30d7a1da421585d919b2495c4198cd7065600ec040903719a213d4008846e8857026416a848900ce05b483890190dba1da421d80230d5610ac668903719b239940b7427985aa09e27becf7119ce125c05180231efa337408690d90c5633642ec8cee9efb0a448358cd704ce3364201c08f011a035480d4291869e33547be903d1ede0bc41a78cd51ee2339c23d816d00ce01a41198291201e336c2018cef0bb2296e92d8cd88807035424b85fb1ca6100c3499253051a20d61c582c48523125c051847b02da019c01180eb052233642ec8cef1f2e0ba46708cdb078a20d2148c02309820bb466d8cef01320a4452d500f81320a44807503da0d6335a817d0190e25203e86d8ce689e33e2466e416d81f603fc0b64023804633942788ce901ce10bc7ce83f50ff7489c673402389e233a40118cd900ca07043fd8cd103ca077c0f381d919c2334c6768cd505ae025c07f880f180a10ec7c547fb89e233a423d802319b207043fd8cd501fe40f427a8ced03d2078c6708cd3242a0b5c19880971ac205dc817503d89e233a43fd8cd508f603fc3ef902e8ff713c4674847b004633641a781d703ba076c6028cd319da338407d84f50ff54046243901119c913c6278902f980a203e069808e89e3008c66c8065038213c467081db03c207a44078cd519a633b407b8097205e3394808862f0b06337467182cb04d600f481a50118916120c677901119cd40be2788ce103c2334c04b81e919da0794668880f004633640e0848709ea3afc81244f189e24092808c3fd25a113c62788cd103b2335407b81df19a6025c0f38ced00463364135802319b20b5c03281c10c521ffc6778e670e6113c680884f1203f18a4677501180463364808826b204940460118cd903824dc47dcc0f92049203e0ed81e519aa05dc66847a78862338a1ffc0fd01f205b666a834f1809008e01180e502da337a0b1d25119ad008e80880d3003a3e340b1802319a1058e66a81db03ae08a41138386804730141ff80f702ee)) (q (ReplayFast.packedGroup 6 0x17c6778cdd018a0874195872119b20cc46708cdf09a633b427a8027004203ac1ff81cb0182025c031841f0dba1eac36a86f9023200bc2ed86870ade14342888ce70bf6116a2edce530bf63f5a269c027004203ac017801b259a308c1e78ee30d9a0e1220fc08b19a21c8466c821d066233841958cdd018a017c677817f07823394017801b0042009c0118477090e12040758ced19ce1a6496685fb06673b8c20f421d99ba03143908cd9078233940458cd10042009c011821d19c20ccc23b847b09a603ac9118c050fb63352199ccdd043a33841ff805f19de1c8466c808b19a2072c04b817f0782339403180c102320084013802320e2418480c84f519da33ac24f8f970d324b347ea91090d9a33a408b8cdb1efa1c4a10ec0c507fe1c8466c8701078233940458cd10042009c011847708f603ac674810f244630146bd8cd4818b0ffc02f8cef0e4233640458cd103960f0467280c1023200bc01180e905de0ba46708cdb018a1bfc0c28487090214346768ce708b618942c4405f8e4233640458cd10396025c1e08ce501821764244805f043a33741ff83330e32301419886eb19c1087602f80e9078233943908cd9011633440e5811900460b741708cdb19c208641988e690fee1c646768ceb0e1e05b437c8ce91122061202fc3c119ca1c8466c85d90116334408c8021004e008c02f80ed02da03ac6748491091a33b43fa8ce680bf0f0467284890e4233642ec808b19a2072c04b8063018241c436e90190ed21c6410e8cdd1dce0ccc02f8c0500260014216815f206908760458cd10e42336438c8cdf066233841e08ce50912072c060809700c641c43d4821d0bb2008c2ed471987823394244808b19a2072c060809700c61b743b4907120321c8466c85d90232358438682591dce004c10a8cdd0852335c03d84f7a1e6301210ec3c119ca12243908cd90bb2022c0bf8cd10396025c03180c102322f74195831d027212d439990710dba3584830870d20321da427b8ee704b2004c10a821d08521c6403d82728e670f04672808b19a204640108027004603b40b680eb19d212442468ced186e339a390c02d0e42050e1ff814319b91c860bf87211bbe0bac37f8ce08e430f04672808b19a20084013802d004611dc244848708f633bc6768ce905da348c877826501d60c740878139180a132c1a890f68e03022c668809703960464060806320551bfe0458cd1012e072c08c80c100c61b5437c91628dd70b841738cdd19b60ffc1358e168bf3022c6688021004e008c8ad811519c243641988cd88a1f117495e8ce6878300bc219408187820202226c26b02b20f06002825286171bac38942ffa0c20cac13040c58dfe1d4439386fb0e2208641988c2904a60bdc88f408b805e022c67780c505fe022c67782ed19b20c2c1748cdb003603541718cdd065a404c19590748687083c66a432d84d6241a185c2ff011633bc1768cd900ca04bc66982e919b608641718cdd07fe0c2c074809701820464017870f0e2240e437c876304f6061424085e50659022e17f808b19ba04bc17082dd02620e1a196c50d08b6339a045c08b19b2337c1a3907481170bfc06a801b065a09ac7738c0501163392199c3ff0bb20cbc76f8cd6865b00bc196847f091233a47bf8ce4865b0ffc185812f19a6025c06082ff01d200bc011842f19ca17648b8870c86170bfc07480d5025e334c060802f0042009c05d81cf038607346768cd519c23e5c1a78c2f05d633bc6028cdd19b209ac2178ce511aa3b047ef8ef919d10bfe017833306860bfc677830b004e0084011833301d603b41968ce1131633640978cd30182176424483c119aa070c28743c181da0d3c91183a39e1e235460242ff8616008c1968ce1131633640978133026203041d187210bca0bfc32885f91c56336c195821920261c3c81c827a85ff0e8c1998023025e04c4099832d19c21c8439b8ce70616009c01080eb01da334c060811906aa11341e083c31f9a337417f87330df230cc38047378bee17ec22686508e430e8c199832d1d4a3382287c0970e1a0cac89043a3804e0084011833301d603b41968ce113163364032812f19a6025c09981310182046401786950d32194467681cf0e42339c24183a286170ccc017830b068710bc672430b804e0084011833301d603b41968ce113163364032812f19a6025c0608119005e0c2c67785d91dce122466e8fe1185e04546028cd519d2070c66f80cd20e21abc1a183d320661ea46738bb1030a1a1c28686170bca116a185c027131633641998021004603ac1968ce10a1e336c18586270c5618a42fd8cdd19d2339c1358f7118090c2e0988133005a1a548368651051a0dc418585cd0589143e017812f026204cc19980270042008c075898b19b21f34076832d19c2019466980970182046413a844d0ca2143c34c8ced039e03348198c3319ce1c862fb84548a1f008c20f834319bd113634a8355083d0e8e066903318650d2e24b8ce686670ccc0b68ce906963ee4602434b82da33a41a7905519a90cce1968ce10666337c1a18db8866711dc4c58cd900ca04bc66980970182033483890330f520ccc677834b092a125c67285d91d562cf21a5c12f19a6025c06084771316336403280cd20660ccc677876320ae035c08c801b19ce30cc676849b0922339467485d92192) (q (ReplayFast.packedGroup 6 0x33440c48cd9026e03041e08ce50bb2003c6708027069e48dc1eb8f0f180a125c0ff8c3104d2339c3b38cd70f520aa47ff8610801b01cc0628ced0042017c66980bb19ba43fc67483c119ca062466c85d9026e004c0458cd1018200340e28cd5069e0e8a05dc3c119ca062466c85d9018a33b403981370026022c66880c10042009c773800d038a33541a791af180a3b0467440738026062466c83c119ca022c66880c100e602ec0c58cef0bb2003c67082e105ce337466d8ee71f5e4e0467487170ed2492467b8ce71f02338a05dc0e90026062466c80c519da0f04672808b19a2046405d816d07fe33a466e85f905c60b740b38cef19b61bb42ec902e8317004c0c48cd901163344060811905de0ba46708cdb03a20cc487440738026062466c80c519da017c669808b19a2030408c852919ce026c039818b19de0bbc67081d1219d062e039805f19a60314676852919ce1434009818919b20f04672808b19a203042ec800f21be33842f582e719b501ce0748013018a33b40458cd1023202ec0b683ff19d233742fc82e305ba059c6778cdb0dce1dcc1854013831233640628ced078233940118ceb002605b41ff813719d2337407485a10bf20b8c16e858119de336c2ec871326ea0c2a009c3c119ca022c6688ceb031233640628ced00be334c0108027002607140e88cd519c20d3c2d182d5180a33bc03991af19d23b0466e923707ae4b3a039c5a301aa03a48848f950762062c62c4013831233641e08ce504b2338400982e105ce0bbc66e8cdb19de026410c85d91dce4b92009c01302fe0cb46774013811633440c48cd90026337c0af832b04b233841e08ce519d6031467680630182008c3b186dd0d821d540398291048e33747f483d31ee633ba123c32f04d6091a148c18919b2017c66980c11c2e3cda039c32b00461764126842319de02147ea8fe9180a33a41488cdc8027096467083c119ca022c6688ceb031233640628ced00c6030408c8021004e008c17f8cef02fe3f5416a8f970daa35840098ce90c56109408b8073085509661e08ce5011633440c48cd900c6030408c833105fe33bc0bf87630daa358436087110026108c21280730baa0204123cec319ad01ce0c48cd90116334403181190036091c35380730665004e0458cd1018204646b080630ec61c4482b818919b20f04672870d04b2004c10a842919ae01ec76142ff85fe062466c80c519da017c66983c119ca022c6688063018200842ec832d0ec61c3482b87111dce096466e8013042a43fc2148cd719d210ec27b432d878233940c4832d19b10bfe0c48cd90782339417f809919b60ba4677832d8bb2147217fc2ff19ba03540c48cd90116334403180c100361d8c38883a119de0ba466d832d20250e861e08ce501821764773825685ff062466c83c119ca022c668806301820b8c16e8cef19b6176404c90150e2506260628ced1bbe0b9466d82ed19de026406082df19ba0ffc0458cd100c60bac67081d10dba1ddc18586d30e0641c43a880e9023200b4011818919aa0f1417f81d10b0216242c5868703ee057c1d0430b80be334c1e08ce50a1a14a43fe8ce68313377c1728cdb0132030416f8cdd07fe022c668806305d633840e886dd0eee0bb467780e9018a33b402f8cd30782339467585a303123e54673850d0ff90b5624f86992211062624b8c6082e7125c0a1c52908a504de0108027004603b40b680eb092233a2062c0c519b204dc1758dde826f031466c802d0286338409b83c119ca04640458cd102e611bc37480c519b2074c27a805f19a604d403180c1005a41847ed8cdb05ca05fc1328cef06ba19a43448904826f0f046728119011633440b9846f0dd2031466c81d300c63a5402f8cd3026e0ffc66e82df114d05ce0628cd9065600b413040c581163344062833105aa3382062c0c519ba0f04672817319de17640c4808b19a2074c27a80c102321ccc806906085ab031466e832b19be0f4c1b64189878233940458cd102320b741708cdb19c20cc4185846e82e7031466e808b19a2074c1e08ce509ea017c66980c10232008c171877502fe41840b9833119aa33841eb81110312081a0bfc05f19a600bc0bf4173818a33741718775011633440e983c119ca13d40608119208241840bb817306560cc460282d519c1031600d80c506670234602421d8bb23b9c00640c587fe022c66881d30782339427a805f19a60304017826b001a176467780c502ff026404d8cdb19ce12642fd819308b503160458cd10182074c66f83c119ca13d408c904120c205dc195833119aa44ac670400da3760034216405f818a017c677872119b2022c66881cb012e0f0467280c102320084013802305c61dd40bf80eb1fc2044408a8c0519aa33a40bb847b19be12ac6b08ced06560cc47f48ce082ff017c677808b19a2072c04b83c119ca018c06084770932127c24986dd19ce33b4674876902fd031602f8cef011633440e580970782339403180c119ba0ffc20f86dd0ed2031424c849f0926339c6768ce902ff0fbc27a8f6d084d031666e83ff011633440e580c1012e018c20f86dd0f561c8466c821d19be0cc4670832b018a017c677817f005e006c01080270046134c67685db06660f04672808b19a213d40e5802f0d0e15bc286851108a6339a2edc3c119ca022c668802302fe) (ReplayFast.packedGroup 6 0x32473282e107a603ac315830f014633bc1478ce70bd63bda113c15719b60b440318c0519be4094674816d19ba022c0bf806108ee126c24a849d19da339c6778217209e074c66842178bd6026493e415780c630140ab8cdf04d2335c8128ce902da3374045806f00c2008c86e82170b9e126c24a849d07be0f4c6718ced19ce33bc66a8ce1087a026c16c81c71f15055e8128ce902da3374045806f02fe008c66f822721ba055c23b849b092a127466b8ced19ce33bc10a809b25b60b6480c82472041089e66f902519d205b466e808b00de05fc0318c0500c2008c66d809905a24e043889019044e21fc0758477093641c46768247a09e4b04668422799b602640b68063180a018417182e119de33847328f3a82af40946748cdd011601bc01190dd0b9e12543fd408b8c5e022c6728063180a008c674815719ce091c66d80a121b233643158cef244e0b6411385cf04d2335a123cce502fe018c6028ce902ae339c86487672032096413c8cd905a21c4c12386af05230cac6dc8cd084f3096413a808b004601b416f9207116509660ab8ce719ca33a4045802304b2336416f92a884b305fc0318c0521921d8481c821905a21abc3158cef1cca09e417090aa849f0cc479c424788f6018c602816d00c2337c1e98ce11cca0cc47ed87110e25055e04580230146436466c8ce919ca018c602862b19de0b64113826919ae055c1848c211f99055e0318c050c5633bc67482d9044e09a466b821719b6093c67681570d0a0ad480182110891055e0318c0505b2089c1348cd7042e336c1278ced087605fc0118e2319c633ac2cd81570685085e16e9306811733940bf82170d06022c315862f19de33a41238e5d19b1091e147847700c6301416c822704d2335c1548cdb049e0864123422780c630140b68eb0817702ec66a408b82fe18ac6778063180a18bc674843b02da07fc23b8061001a008c1138cd924ae335c66f83df07a63354670808b038e3d6c7f38cdb115a1b047ed422780c6301421d847705b2337c1ef83d319aa33840e386af19ce125c67688030d1243343c1421799ca085c11381fe842f0a3c0bf847700c63014315862f19de33a434282ab056a336c66b8217049e091e77b8ced0bd60d2a113d17319bd062e21d8f2282ff05fc82341899fce33520bfc62b19de05fc66c85d919ca3e74673845d200a338a0bfc02305be4aa40bf81ff071639720bfc83324b6481a0a1cffd04bd04de167876280c704dc677806319ca4b4400f808c80c702d466e8f6f20d233a40b6834f19aa004c66881c500c611ec96b906b19c6335c21b817f0ec6415c201814319b2099c215417f813221c466d826714b504de05a8cdd02fe33948348ce908063364773813682ff3a5c8348f7119d1059e8538cec828711ec21b912c826f33942018cd91db2176466b92db0e221cd461e83c306de337a040cce501ae33640408cd7026e33bc760808f18090206165806702da11dc06b800d00463b646778499093e339c676809b07de3db47ba90710da61d8c80c86bd20ae109c7f2832b0102412c602413785960bc424c8ce7093e33b47b6809b02da11dc07480231cfe301401d89990a7a072466a40cb99de127c676806702da11dc10f822719ae336c164900f1cee03160e981d51ed5017e81b825e806b337c01a8cdd05be0b4c04c80c11fda03dc195806d00460d1c0458cd119d2017c62f8e0b242a027c87f87e71ba1017e08a802308ee017c86c403585a609d404c80c11fda03dc195806d00c2003417880c504da335c7f7821f08ee04dc01a807f0196338c02e8142806b11dc036800d006a00f46718143855a10c4673848119c904de35e874b2359032e21c901119ca454467640c599ba3bb467080c5013e3252062c0c11fda0cac1ff800d063246b43a687510d8241347d8835719a103060bb8fa4817f20cc0888cd5022a33a405dccdf01170cac1a3834106920cfc6688e6b19c101ce2e085d0802700345c1400f99aa301400780130c59003e02f8023001e0b8c877405f801a00a400c802b0146339c24092d319c9004e0bb80bf01920034011806d19b21f6c6bd826b00920cac670808518461b0c1e187091fe6162c009400f99aa301466e800f08ee008c075805f19b201cc0458351237e11dc0118586811733841e28c05001e05dc05f80cb10f6335c17c8f5b1e9d01ce66a8c0508ee008c00786990b0e008c8df405f801e008c6bd8ce1237e004e34c84770b0d003e17682ef19b235ec670400d805e0f04672805f19a6003423b84870902050c676400d80be334c0458cd101820464010802700460314676801300e60034677817f093e03ac0078ce9244643fc0878cd519ba30140bb87ee801f02ec0078cd4817702ec039800d19de05fc0628ced026e004c0c48cd9078233940458cd100c603040108027069e24447878c0519ba44ec0b387670ed24064363844d02b602120b3c3c119ca3c3c0068cef018a33b4009849f00be334c01784a70287050c67340bb801a33bc0c48cd9018a33b40108027001e33541a78911180a09ac66e400f80e60314676813700260f04672808b19a2006c3ef8332801b03146768073026e004c02f8cd3078233940458cd10036008405d8cdd21fe33a40068cd50fbe3e3c602400d801a01cc0628ced0042017c66980bb19ba43fc67480130116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3014620808519c63c3c8a38ce48017001c66e80030026334401a80ed01ae018c60280610da61d8c81a8ebf0d7a1c44002808504aa108c83240078006002402f801319a200d40888cd5038a045467480ed01ae018c60280610da640d435e803d01020212001c0090026334401a80ed01ae018c602806104d6337408a811119d233540bb81c500be1b4c3b186bd20ae31040058ce3000e000c6b0824d0faa01ba02fc099012e39e2005c03501da035c031808b180900260098cd1006a03b406b8063180a018467081d10016337408a811119d233540bb805f19b20cc48bd800919ad017e005802399ba018c60280bf0069002e02f8063180a002c136826b0196335c10f8cd8801700d40768063180a01840098cd119c2074400587630e221b4c35e805f01ae02ec671802319b20cc49b8844d02ae01d40c5806e8047017c0318c05004600ec66b821f006a0354132402380be004c6688ce103a2018c6028061006a03b400586d30d7a02ec67180d5001a008c81a8fe719aa21ec0608cd68177018c602803d0189002e02f8ce10026334401a80d501a2003404c809b0002002c66d8ce70176335c110859919c6032c06286bd205a056443d8cd882b30cc412940cb806a03540318c0504d6099466c40c5806a03b40318c05001a008c064807d2446062205dc05f002633446708063180a09b405d8cd9066221b205dcc0b00bf338402f80bb19b1030601a80d7019502ee821832b002633440e8803501da03540318c0500c21b4c35e81570176030466e8ce3018a03220abc03501da018c602806119d2488c08a8cd51a963372060c01319a207440318c0500c200d407686d30d7a035c06880cf001a128c05d8cdd022e337c19f83490182335c065cf4300dd030610f8fb2817700d40318c05022202ea02fc32b0026334467081d1006a03b406b8063180a018402f937122f609ac66b8cdd022a33a4004c0090da6358435e80030117310403f808199c610ec037c43119c9002601a811519d2004c66880ed00c6301400481610b9e3e8c67186c31881017e195801319a233840e8803501da035c0318c0502ee3354911811119ba09ac02f8ce30862339421d81570002002c80e815880bf00f4064843d0a7a1af4005902d04a500d602f8ce5010200d424d8f7519d900d602f8ce500c63014045803519b209ac040801319a20744670802300de485c66d82cb07fe0304362873905f63c1c1478cd7200610ba060c0c119d2017c6728063180a022c01a8cd904d603243d34081818233a4040805f19ca022c01a8cd90596018c602826b07fe032c671803d087a14f404d8e968197017c67283f500be3f8a064c03d087a3c8a060c05f118a3392040cfbf19de017c9188ce480bf0034011805f0192030202fc00d0046059c1958f3902c6059c02f8ce100c63014045803519b209ac165808119d2032c1ff86a50046074c0e28ced19aa337c7ef86da82b70cac006802302b63ce20b3c163010233a40318c0501160ffc01a8cd9059609ac065862919de1a9421c8ce304ae1c5c3aa816702ba35046738eab108d0576006802302ba40f20b3c03519b2020467480cb00c63014045826b0596095c38b875502c60ffc3148cef0d4a10e46718ceb001a008c8bd8cd7044a33540b58cd103a633b424886152211058e0068023018305ac06040cb8bb2407a060ccd1011600d466c82cb00c6301413583ff00c2030467785d90912087428e90210e1a1b4c002815f17ad030680b80818832022c01a8cd90596018c602826b07fe008c7608081087611ec67780c119b6028417480eb00d63344065881102af018436987630a7a44ec35e8711000a02140af8252819707440ab8ce0818300d466c8063180a022c1358ec119de1064040800d0182338417780cb02ae33448bb809f19a6073c0b34157801a008c0e581d3038a334c6768cd506e61a140ce85210329032e01a8cd90432026423d8063180a10ec04582cb04d60ffc030800d00461b4c3b1913b0d7a1c44042825302be40f2060c03519b2086404c847b00c6301404582cb04d60ffc030800d004634443b1871104a60cc481e405f83a20a4201ac08b00be0bb469a803521c6339201ac05f05ca0bb401a80c119ce084442340c180be0b9466d82ed19de00d424482eb19c2022c1ff8063180a01842e7872919ad00d60318c0519c610e402f82e519b6022c178803510323fe466b403580c6301402f82e519b60bac670803519aa33ac2d6850880bf01b40458063180a008c02f8ce9208a339c06080c584da058a060c05f19d201b40118447018233b424884c101d6336c3148cef0bd618a430088808183017c674808b001a008c3148ceb19de031416783ff00c6301403091b70e621af4006802324a2335c42b80cb19aa03047f340cb859e418c82f40c5818a074c79c405f80be339404582f100c63014011925119ae00ec136818b0d8a1ce47b4825f01964aa2045ccdd0116055c66c82df00bd055e8128ce919ba022c0378023044e055c23f847919de339c17180a301d5055e66e8f8919ba05fc0ab8cdb05a24094674816d00c63014030824701321d8c38887130656089c045806f001a008c10b8ce7014603ac170824f19c1085e66e817f02ae336c168902519d205b40318c0500c2085c123c22702ae336c10c8cdf19ba022c037817f0046) (ReplayFast.packedGroup 6 0x1d6c68083cd04660bc43ef47fb80d601b41ac8395009247ac46847f78a0e315a3fac4e1100d1f9e035806916e6209a3eac7d51cb11f7e036806910dd1f6e1cb92028fab176473147cf8a9216ba3e6c26d19091efe2618f608f770df4328430b87120eac797830a8f6f195c32d8a468f53496c43b47a78a9a13b23c1c3b723a11dde2f58ec88eeb027c63244cd8a86152426640f381e634b40808d1e81e703cc07a8eca8a4b025404d8d0a8577149424b82ba8ee728c450d856514211d9e1c5837e8ec3026404a809b1a351d567ae84ea89971944264c4cb099200ca161ccfb058633fc2338df68ea30f1481d447f88fe12b237ac5b703ba16ba0a8c6f502a217423a7c023093247823a6c53f13611d2e25886308e7f0d24328419f894a067c03e473787160a14160415b82b60e1a39ac4ab0b65157e24c855e8e6702844894729812e42f2390c5570aa62d5238cc3ab07120dfa38bcb3d0add1c4e2a089ec8e2315045034701889e1c02387cd5d00051c3675e8bb28e03150c2b8852e80fb00e407b817900f91bfe04c82c90ec510fe142821081073ef4041843e8ddb035c07382068dd712fc2a992ee8dcf16e46a746dd8932114a36dcd3714111b3645b82070b611b1657189428d5f193419746a785ae0b4c73d43d587aa2882352c93913be07b44f9462d826205a22f1c4bf09f2178a30ac3ed177d109e7978fd286a3070c213429d8a8a0a7218ec65d06a108962a6822482db0c740b646118cbe371a2fcc3911c69178e29d88ec8bbf07748ba44c1805a13022eec0ef10a1176e18491108b3300dc467456f8a8a225a29ec095106d14e608491b0836315240d8450f80d234ca27bc54b23e113c61c68b9089a719642ee44c180362c02255c54312d5129e2a68c06892b19545d44477871e2f3a238c38908e1029e29c80a688df15f46df445b96962d7c2ae8b56889b0e24799442d820a46c2215c1051c79034629480d0884f03c40f944258292053402d8dd4883f0a4c44f43d187a21a12042ccb5010a3caa201d3551df90ffe175826287ab25040f689e6874741ec7b143078aae0c1a138c24d04e10b7621182dc8743077488343658a824a1a1afc07b18710a766ea8847112d02160428f4081770e3c05d429985320a74724435b84ce23a21a8c5bb0c1a177a1a5c38d0a8e063446d43478b5a4142052c0a519e633d21a1c4010de90cfe14582308667016c2708fbb029d0cbe1ae835f05d6050a196ce0f1b8605dc63e430b87560b5616a8e9e85ff0e2448e42fba22e180a176c993178506ee0f4869905da06ec24f818d0b110be60e281f283770e340dd42ed8a8e152c40642e58a6e1efa16ec6630f261edc80442d587c60f84488869c85a332cc22f8cb0858733ec6f440a5814a33cc6db829b1b950a4606a916a84f3186442d4265891a114a12cc05900aa06f212bc06104d60b2c81a425587160a146b786f71b15093e36c8ea506fd092e1c78902848f04ac0ca422780a643c2112ca2f0a9228c42a28a1d089628940c48a12843b208c1058e288433182456142178c061264965421587da2f1a0c4c65910d105fe142838b058505b662a9207074a04bc92d836282cf18748aa4163876e1a720aec3930371056e710837e82b3196432b8b9882af00bc00f8148826f028c24b923481a3078c3e740cb9f7623e2064d0fb0bfd031621185e281832f7c2dd87ba817f0e448fb40bb86120f82045cccd199e1a246554085996a10f465e4081984a0d7203ac53b0c0a112c48b88ec80df22ac7144063897e092a02fc73f1ac900d628484e680470a1430140138c9a19141ad400f86b2309464a400d88fa0754369400b81fa04da004c39107c9001e07f9178800b015c15640038006001466c82cb05b213c2002c003000a33841668022800700d40018fc90006018c0058035022e001c67380091fd5001e0098cd100c6121424180068017000c0048ce5006a035c08a8ce908f2203a004c01319a200d4031847b0912121c6749223000f33bc0078cec800700240018cd9000b3bb401a80d504c5000e0318c05000a335c10a803501da0024001800b0d7a40b4129800d0e3e001c66e8cc719b609540098cd100be0dec6d981cb19a500360028cd7042a000c00586bd205a094c004803501da018c602806102b6017c369400b800a335c0318c050076000c0098cd1006a03b406b807d02ee335491180c9031601bc67140058006004c668803501a2018c602800d001605dc66a922300ea1af40648ce3000a1c5c38890190ed2020404c809b19b62bb4673408180c6301401a801319a205dc66a92230192338c07680610ec64b040ae8ced228e339421d9139031500160018035002633440318c05001605dc66a922300ea1af40648ce300ba00140048cdf07aa0d92002c063180a0324671803501a2033c0068213000a00cc0c583f519c901d60048063180a004c668800b000600d40768061205a017c369815b0396404c73c400b800600d4076800719ba02041e18c35000600d40768063180a01f403a8001001502060038cdd000600240098cd1006a018c602805f0016072c0e981c519a633b466a922300ea1af4816808119ca3b046778c230656404c79b4081806a004c66881c519aa488c0e98ced0396334c06b84310a1e338a03ac035002633440e28cd52446074c67680ed00c6)) (q (ReplayFast.packedGroup 6 0x18244e4444988922cf2572d13105812b8e64f8d7902f238a252dc6691bb6107448e47a78cd20efc3d3496b827625aa523c6050896351a4b5c96b0fcd289629d89fe93e7034c06b85848f7f3edc00a87be93e3130c328499997422e6a4c6c1e7176d21de1d983b501d5020618c80808d530c6443b808181021aa2479c3cd13fd139e47984e693173f642db498783d203aa4b5cdbd2619247e950849f10b5139629b84e4923b0c641db8d9d06c615e4612816b070e00b49714917984a0d8a489c3b70fcd0036166800c922321fc328490b871636b2483c53b13e1241622885fc91fb116c2ab8565169923de2ab932e91db0eac8e88e9f0b8e3e540f1868f08e123a618c81e703c61aa41b148e59abe0d8a46fc3ab071219a495088df10b5213630c91d10e4a1924322884d0701237e4c6920691af0fac46ac5730e2d23462848e28919f14fc4f9429799f236ec14b8dcc9197232c467845f08ba349a467cef108ce34aa035c06b24aa11742338c1a919734b478284611de522fe1648e7a916b373c6dd826d188d1e9e2bc869e8bf314243d345978a6e23f20fcc30d060a07f44488b2b01d500261d58c71001217e445a81f90b2e224434e48b5875631c400485f903f222442e392850d42191424886d71811171e1d585c71d3d22ce34e86490e31209e2b988268eab041c05b4017802e1d52399c0170e651dd600b87748997005c26544c9802e1322185c0170615113600b844c8e1b005c38642d5802e0b5217dc01705f504de00b813682cf005c0b348b1802e4112002c017000922b600b8da89157005c6cc48a3802e247a44fc0171ecd0c0600b8300912f005c6914891802e3472278c01709e10ab600b82ac8363005c0d84883802e3702440c017172521fe00b8ebc90f7005c7714871802e3cca437c017253d21b600b90dc90d3005c91b4857802e485a428c017185d211e00b88b4902f005c8da41fb802e07ea27bc01709ed1f2e00b91be8eb3005c7cb4633802e3f32075c01701d500ce00b80328c2f005c7ae42d98c320a1416c45f78cd20edc6ce87e70b8f37bc34e42d985b21a6a2cac5410d7113ae2b98d9c89cb154c1d144a7902e383405b446f802e19a434f83bf16090fae30c85730792129c392864701c60dec40242d9a2da171c0714025804a19d433c8b5f05b2151c4fd42d98cea009431e863314b22dbc33787e30e7a47d47178aa4845f105495a84ea817302e494b805500e5009633b822f004a36844fb422f8b8208bc33e86770c6619d4237861901c647e42808f9d18062ffc244925b17de0b642ec861716ce2d3c5a187cb0cda415c3f188cb0f120fac7de446f8b8211ba253c5430ae6192c322852b0bee0f22237c0250a8615cc30c86a101c60dc4342422f804a130c2a284a709d610541178677004a129c272859713ed08be00b80250986151425384eb11b249a411786790b822cc47718651200a19a4284858b0ae62014342856f08de30941ba8373089e0da41088bf117ea2fcc5f18bf90c4a0264169806703aa165424380eb01da242a352c5c101c5139600b84c30a8a13ac9348b31082a39d477180330ca2064c3b544a782760094261822f0cfa19ec4238f9d094e15cc4028d9d184a0da45fa8bf917c613d46348b52894f005c42380250a8a49a4261850909ca016c1fb8ee30d4a0e340c688830eb2129a352c509045e082c3528bea908f00942a284c30ade33c42988573032614242124837802e445a3acc0171e660e1434b92528b2b2fe42b784f51f3a2fd21e4c5730d35009633c867716b6211c41b8b57045e2c5c33e88570eb21ec442882f10c62128c0128395078a165439240258cf220dc4f88df9004a14045fd4025802e19e433b8b5b1bf22d0442388570eb221441788631094620dc5ab822f162e19f431983b907762d740128fc30276154434d905b0c8a41142ff81090791215e33c86330fca19bc5ae48518cf219dc5ad8847106e08bc58b83c7072a474439289f10c921914426855a908f19e433b861916b520de33c91ff13e1171e2e3875c845f19dc33c83ab106e08bc2b98b5b23a2005c41b822f0ae619e433b8b5b0aee15e41d58c710712192438c828901d608147e7422f8cf208bc33b8b5b106e211c32486450d26303c426c0d10bf9211e33c822f0cee475c5ad422f906e0eac63883890af615f411780171f9a18641f2883ba0a218c2117c017106e15f42bd8551075631c41c4867d0cee18cc5b08b6b045e41ca41bc3ab106e209c6ce8ed3241e0eac35086770c322d44572850912f6057c5f248378cee19e43928b5a904f3a7c32383ab0d420e2447b8ed30a863c2c29548238ae616c2409c01717a247b414084c887930e541bd89870791204633c8f76901f075c0cb820685a30f5c798414f9ea605aa035c2d1182d01a621c8e9a8093152428340258c6618ec7fd40218bb23c4200bc827002e00942a492a70091005e0248507109a005c1018024802f01ac0348021002e053c4b8480d887238da403c1a320b11ff61d5868e8be315142f847fb916235ca3f3c38d25fd1f7e286845280930dbc02441b9837230640da43cd8cf2343a1cfc4f5193101b61cf8ddc80930f3446f88270fce04ec024806d00d601a419692fb11a21964941831311460d6476d839511ae23942ec8748879b237c02488bf03d61fec4518f5f0fda) (q (ReplayFast.packedGroup 6 0x188c35043ed8ab214b210ac3ed042a18542a98bae89e313c49494aab955634f254fc4e102952a1654f824d150926564ca8a8095b32d9456c8439087a3c6a5b2cf17194a10ec78a4b459f3a4b448fc4b25887a10ec76a4b0b9b22360c6c04aef99263b9421d8ee0934f25444d38a4a95b717142e84ad9994e10dc6544aab887634e2531cf5b0f3e0842524ca4918f926d662489b514c52a5e4c489910aca2682531cc271895297e2a48fa8949b28fc51e8a391c3e290238aceff0e2a327a524ce8708763a2a0ccccb7033232fa300c5ff0c02028c41b47cd8f9a4ce463d826b1ca91f3674087cd1c8d285e63d8e73087639c23fdca1704d61fea50bcd6b02ea3722506c5cf01091dde7c390be89e31ddc13584f08eef3abc3bb8ed09407280c6424721990a3a8c21d8ea680d301a43904a039d3a10e475149d181aa039410448fd98a6298a19cc2a906711c864e88c8288b723f422d872116c9274663f8437190101a6034843d08763a62034c0691d4126f66468437191d07de07b81f6936b10f421c8df0931f29ac541856514e5100e201898f26c232724d9c4f51e05269e0af8a6a932b112c539498193023bd24c7d34b086e325a4c2d3471e19260664f84391dfd25b61348e8a8107103c0414159920e056429d8a1d141632ec50b49618a7e14ec50a41598a7605624a7c669079123ee261823b07ee14c2468cd451f8219ca43ec8d110f923ce29f8e1c91c335944da48238a86208a468c241002d227e12687649073408c63e482f8c0e31323ecc5bb0c1a1f62373c60511e5178620488fa8b2b14fc8414593a39e1a822a6c68310f913ce29f8a1489e3326c65185eb19110cee4fe8a03084627b2192d023233a0b12139c53f141908ee2618cfd01bd049e2ae8ff6808b01140938a4915b6258411d8273151508ee022812713b601140938961125e16545774127808a196c33687e30e7a08ec4a781271aca2562093c045047625b44a789410cb619b43f087450fc61cf40938981072620e432d866d0fd61ecc3f1873d1b5649fc119813b0a821b8c4ca8593131e19e425c83250dce2612093c393107215346d5927f024e08cc09d839510fa2cc420a84f10502227a11dc0450cb619b411d833b0fc61cf42798dab0472272a279c23b008a26d219dc33b047601141c5865b0cda1fac3d987e30e7a49fc84291d916fd0cee11d804513cd08ee11d865b0cda1f8c39e804511c237e45558d6514bd08ee11d865b0cda1fac3d987e30e7a011447081a3125e2e1c7628b448477196c33687e30e7a0114526823b1aca2a5a11dc0450cb619b43f1873d125e23845924045808a0cec49b880b008a0cec11d893686770cec02284f30bc2269413989ba86770cec2f0c4f3101509ce33987ed0eb61fa438e82f7211e08e41398179199513ce279823b008a178433f86b913a9178611d80450cee2e0c62644f397e2011411d836d041623a4468433b808a274211dc605008a068c4978aeb15b1049e32d8dab1526099c594404597f208ec02281270cb619b43f487bd0fc61cf43f084f31aca26fc4e4833b138513ce39e89330cee2c2c4d985bb1b622fbc4d684bf1372235c4d7423b808a196c33687e30e7a08ec4d3433b8b7626f2022c1270cb619b43f087450fd21ef43f1873d0cee0c4c6d5927f008a300c11a8bf11c7616ec1268db10676178409083f109e620bc47089fc98071cf45f88933161723844d549bd849a108c2f0423b9aca26f2093cc0304160db4468865b0cda1f8c39e8dab046a08ec18987e10e8a1fa43de8677105a2c2c2dd824d1b62178419d812707e213cc417c82f0ec92c2e189882d20de2c2a601c20b06da389c468414790661e7c3184145828e05144514bf997f2202a206c83304c61e7c2064bfb846634025fccf7b0a6a196c5f9c6771b2d2fc62a491f4955725644708aaa96ff27dc4a08ec5144123a65bf89d0831f009c0c7447f876a23a2080c10108fd107e077841e8ac3087c2b041f581fe07d22efc1130bbd130601784c08a4b025c292462d869a18b21adc2cb06b5085e10b85fe85cb19e4172425780c240d207cc0f904ad030630680c081fb03f47ee40078392001a28ac53b0a2922ae70c88aa83eb07240fa45919e5e164229ecd050a7922b664388ac913f3cbc44f4b7f93ae07b449b48dd96ee018c5bf48138a7628622c9c547261a23740f580af0b2615444094a5d8a8214fc52e4bef8c1a35c25f5c16f224207641f14be58a82280a502c541140928962a08a2497c704ec6aa41398c961934322813903ce079434f4bdd832214c2572c38f15ca176a0c7c38b005e006c44f887104fa063c0754bd7967a14ba5e8c5bb0f912f3e2bc86a0978f18144da4aeb8a7e15045754bb386d60f825d4c541141127862a089e0974314fc4eb4b9b8a7e28825c9c675172319dc5174b838a8227525b0c54113552d7e3048605159d2d6e57282bc95430414160463b8c12181455045e78bce18ec2684b51847234025a6c211229e188c2294b43a4b62d0a180c301040a0e3c1f24b4b877a188496446bb8a7e1aec3084b178a963f1a420cbdf0aa22102197c6450c9a192c197812902d603940f28b169687097c16f82bc968318245204b2b8a862caa596d1870b652cae2ba85b28193496c0644b178b8a097c0094b058c0a2dfa580c609137d287e29f8a1e95db) (ReplayFast.packedGroup 6 0x11161b58c7480ef14fc33987eb0f661fa43b787e30ef223442548ff7088a11d40e4807700f61ac226bcc3b00e505ee0bd80c3047a165c51b84d711f905ee061823d0612165c30284d702f6295226bc7b70cde1fac3d98d4503d6135a2cbca37136109c654a8a8b0f6908f653a89bb14ea08f45388a3704e223f456780c30cb619b43f587b30a7e12a47fb85511066196c33687e90ede1f8c39e8dab244a208438e85e084e329d411e8a71146e030c4198271160220cc061865b0cda1f8c39e8dab0fd21dbc25486050b2e272c38ec07308121374317844522e625b2138c65b0cda1fa438e82f1153a2b1c469824d04e217040398c0900e218bc5424a75847a28dc3048a74847b268c4d280c3146e1edc33687e30c121cf493f813b1b5608f43f587b30fd21dbc3a683c3189a23f433c86771692102454584a91a8a3fdc22281c902f24262545c6791afe29b2542c721149213748b94a71946e2a1447e8a8b159e14fc33987eb0f6612a47fb85510ce61fa43b780c314e22a145458c4d10422c3c2f048218e2e2082567ca37138d2a2e5428a71146e29d63398ff114e921361c483ab10992a265be8d64950b29c43048acf151218ec542807314c602e43e68d17200211ac7534a898ce618243f4876f146e2a242cbc6730fd21dbc30284a90bc22a2c32d931b027623645608597156d17860398a630bc12a264698a89158e01cc53180b9049a10243e68d1700e211ac2224acf81862b3c587863a959f030c3048605159e2c3c5454acf8ce61fac3d98a710fd21dbc0618609161a35140f586050fc21d1432d931b02762c3c567824d16520e541f28ab70a9a10247ab4b0d946e030c58788d294eb08e46b28ba11acd29c651b87b70e9a2c7c62990830cf218f433b928302762d2458688d914e229d462c925c961b19e433b813b16922c340614b4980e617c45384b1f81862f1c53180b9163e0f0c1b58bc2963f2f1c0618b0f80e62c3626e92a6952b182451e4a3790aa030a504c239173d27f631885b70dea2756102816689e71f941e687e30cee13cc3da4945928a4d1450449af804a2f6c5ff843b1801262e0bf80728187011403980c302ff34ec02b817e91fb00944678c4c91d30f3453a4601938235944ea45e7935e133c4d5433b8c5e184c4c542ad8c323192061c04506ce01cc2048a95172e3eec4748b0f0cda1f8c3c480c30c0223f415689150bce314c50442ad86ce01cc6a486f10a860ab4028833a91fb2d842f388fc8c03030c022807306ce2a545cb88e9161e19b43f187891f7610244fe82fb146e1804028850118c128de022807308122a541b388e9161e19b43f1878905f627f43f4876f14c618ac63a807116022d2422242fb8cfe0bea4fec67f018601140398367152a2e5c4748b0f0cda1f8c3c48fbb081235243788543055a014419d82fb85f63ef44d6433b8a0e318217dc609146d0ab617d82ad09920dd429843358c563192061c04500e60d9c54a88e91f76170406183350622311c58f8b0c8187011454a807318ca18ac1b388e9161e19b43f1878914c6102433f8c7f18ea01c458080c3067627f42684c7f8c12268a474ca630c3231941f5850111d131ee33589f098d338a46308e26952b011403984150826352443d8a94961b3c9c629867914392a560228b0d00e610542e08d49152a185c59b4b0d808a01cc2e08c0914c60d9c30c8c6507d614245864b2389b22cda472c8e525bd2a56531833e866b19ac19a4563a4b6158a547d19d1e6a024205bc0b71ca6129a4aad0790fc23d9432a8c530dce28145f28b230a5511063048a91152a25542208a8e98cb47e462c863103fe4b2a630cc9f1cbe09a41368e8d1d9a18ac6374c5f9426251451584418846110262cc6291f0247e2625c609139d31262a1852c988f41e462987e117ca2d845c189e10e8a375a620c283042d2ba6314808491df103c47746598cb22ba261ec8a3099530c63158c30986f440447a45e38846178a61ac44b132130ce2058c8104ce323a618c629022e22422c9cfb50b252c361058e8d1c523c4477f85d910591d5e4e089c3082226fa16cc2a10eae3f2a071c28501c60b624ffcb3f08962cd24afc24d12bd189612c88da8c47189431180ea91d714fc47549fd961a27f425f89fe961b12e425b8a0a8ccf199c57d86631619199e3328667174d2d2658086090952271a474c20b1d1a38a471388e9049a20b2592c9d107c920462a98810937b2d2459289bc985f108c4be4b47968e2dba614c43517f1309e24c869a906f20dc0194b4d8cd20d74853869e8bab2d341fb914e86b70d6c2ea40e38c8a038a611cd870b65308628488d88dcf420c336818b940a15043f286e6807700ec0c54bef9c823ab46678dff1dd235ec792433587f20cd22acc45310ce1562482c7a7112120de2648bee85f700cc22882fa8c0318040508837120a00ca60fc5510add306e4f481ed83da288a60bce530e952efe33a8679177d20361c281e1048d069e0d38d5b087a2032605c0e5051a0782161cb6b08962d72035cb0b00d605d416141e186fe07841c24c099f3a44bc2fe4c07814a05d46064aab9556307a602c6270c61185630a8f189807045c0754bf98c8e191420344738cea11ca5f7c451080d2e1e66182bc9133182444c4b7f8c9636d430b4b659e4232ac21d8f1c8c2b32ac21c8f1c8ab3)))) (q (q (ReplayFast.packedGroup 6 0x18ac31492cb098630844f8817d06a632540c8882b0e6a07ac14a829901720844314862b01e6182c0c58073082a023424a866d0fd21dbc055840905da47a463c82cd07d2179404c82770f321c9c62588b50842159c96043e99a3211ac75b42ed888228ca14ac2ed18f2270c14a8a7a85330a6414b8d2909ea34c21ecc60913850ece039841523b21424046833d841631a2197c0ab06dd0bb63048a90857b19a41c583b70f52376a0c5c077057a062c5cb8b4b04be19a418c838b076e37cc6ce91f50a4223920c5c495031619bc48a82bd13160bb4197835b0fd61ecc19e435b8c0a28ba19ec6051442049c4fb432f8c0a283a18ecd5f176d062e15e838b057a0cf42e886450c9a16e4055832f0de201dc0c5831d172e2d0c4728395076a0ecc44088c905e218c43058749142628ac26989fa867b0cbc03b84950cda1f8c378818b159228943c48409067a0c645828b9500c62dd45b88a4716ed0cf62678fbd14150cbe4c582bc863b18144f342bd857a0c7448a8505067a31340a68677210a2f8218ec2bd00ee0cf4197867d0a6a28145f28a250ce613ac3f187e90fc22ea43e087bd1eca0c64306831d17be1a2c3a48245088e15441ca89550a5e191c48b432f857a0cf403b8c53189a0cbc33b84eb145d0cf633f87c50c0a182435c8958831719cc0c5832f989a19e433b8a1885db420c6298b90857b02ac15e820b00e64b5c1b7850b18d10af605c82bd00ee0ecc1da83b7072a01cc70185c11a9202ac1b780c925ae0bb436b8c7501d612c43a581170c1607ac3a491e9149d0bb6315833504220b161b886f0857b02ac03b80731f76380c05c85c106de03241ac8f450d1a076428382ec846b108c0a2c40b186631da09ec64b028a239a061c64b0d5d02ae03b80c3046a02aa061c07901560c240558077046a02ac09e80c300ee0b1415e83d912061a141ef830d011e0c149038c550d6e357c80284dd09c625c42bf862f114a0b749a08f50858b215409e42bd87120e949038c55120610746af8358827b02ac184813c846b18ac42d413d8156030c03b9207172e3aca055c13d034204f40618077046a0e3c15e82c501560ebc42d92a1123e0f9417481dd102d02ae52f838f058a02ac32285d10a723cd48d842718ba20cbc2a6423580ee030c11a827085bb18ec47e427187120e9462a83e511be075c3bb89d11f4e301211ac8550279050655d8ad305ba2a9209ec23507220504162813d00f105060a080c3002a08d60a08077046a0e3c16283a5015619142e8842d0d1d08d603b823504e10bee6f390a706b109c61c483a507c108d60a080c300ee0c641c483a5240e31542b18c2506c619142e88e03164a0a320b6d001151d02ae903828102da0e2463983a506322d0c4728363187a02ac7c9868e828308d403b85d10c8a05b40a042359f7601dc0a0c389074a4a9c1f285ab0469030e17d807700e605042e0833d018609c431585fd2596039c637862b042201cc8ce8413082a09e42bf83c306560e241d292a718aa0a2c2c884d709c606541ac811907be25c44528e3f1bfa4234666427180e605040618077067a105420985c11a9209c41c782c518820fa42168b7f0e1a1a3a138c07700e609e42e08495067a06ac301925b181201cc19e8c590c62182c061807704f2050420a82fb07120e9495384d707ca14d47c889af0f9a19b43f187e11eca31341388b410c2226b219ec0730282104c03b841507120e94903828b1155050603b814101860cf20a0d2a705f605042a780b900ee17040398e030192302496b850b06560e9462a852323f218ac31487cd13521c845778a1716ca0d6c55542fb90aa0bea222cc5f13f50fa61c782c5085a0fa219ec5c100e611dc216805726a21a3c4f1833d068a0fe216ac3af0cd20b5217dc07700e60e247dd86850de2316411acc5511f2078c0eb85070b6905ee636830b033a367a03bc07702f60e4c37186f7008a0c24004c00900f105ee03b880b028301cc06180791b420ab209ec3fb0ff9030e1c885c100e601e4980861918b217f48e98a270ab101de0bd8077172e030c09e84770ada030c4d5830904c2111209ec17b00ee32bc33687e30e7a18044d5407782f601dc5cb8261018604f418484770ada11144d2413d82f601dc5c1813d081e274a09ec13d0fc619b432b89d8827b1cf43c484d1134a17bc4dd40778cb605ec5cb826101860c4c03b867f0d724a0c3378141027a1f8c3f0873d0f121d146d585970bc201cc2048fbd09a212ec0bf8aed05f609346b28235108a1d922f0c65b0cde1f8c39e8bc71aca11d418484770ada179a2cbc65b00ee19bc3f087450fc61e2439e8313250604f40a0867f0d7205ec06185e100e610247de84d109761ac417d8597071e1bc2358cdab0626196c6b2823502fe2bb4422889e8bc3196c03b866f0fc61cf40bd8b9704c2030c5e38d6508ea0c2423b9023088911d630289ca80ef196c0bd8b9704c2030c23a866d00ee1f8c3c485e080ef0f0c03b830908ee408c2f3c5010f9901de5a889bf138e2d4403b44758a8211d22acc3ab0ab111d60bd8b9704c2030c62984750cb619b43f187890bc22d443ab83091f5211dc81187cd0b521ff22f0c9ad082226a22cbc9a9081e179a23ac65b0cda1f8c3c489fb081e251203bc40f00ed08f608682c482f708f4061817b08ee176c18490231eb6) (ReplayFast.packedGroup 6 0x8c228bc9851941145633483af05f64a821f6c54707d90c06323830089e73a1c2438e8e89cf17ec31344d78146028444384f11259134e4628435246229fa268d25b04be207406a8b5a8983496c75c837e83330664664443b871e0f5c22242978aae0a5a0ccc199087610f479644bb8b8a08fc2e8444f8c9631ac30b444595422d6a220c7710ff10cd633485cb066910762ae835a87e3154c28a43e98d1a07fc2c443d98ac2097a1eaca270eb90ece4cd89910bc626721cdc5bb0a290d76306860708e50d6e32f8df50d5a32ea1a4c60909520bb219fc4c31212386a09ec5cb02790cf610f80c8866b105426c8413122106b60d6900724a20d74072816a863700b418d8b4c865f369c22c43018c96193c49342ed8cea2e22172c4a90c7d0b7629f85411551063e43b818e85af2d1c5e642d396ce2f045dc8ba709520b92168c0e501ce189a15ec54116410a8e09b8c2685330dac05d42978aba282a14ac1fd13a90a062a0893a84f715044e042778a8a23ea11dc545047509ce32787be84e3033c180425b8cf21baa129c0ff203508de1848ae484630f0c416422b91be315210dc2e105a1030632e80c0842f16ec0e8c4bf0a2906461b582fe8317008c3a7845282fb24342c341618a2e200a0acc22b0bfd05062278b3c824f0e24319888307c103ce1c89300814b104c20a926910fe130445189f0801f01dc05280ab001e03161b782bc81033eac399400f818a020400a800e818b01dc05280c38cd21e0a052c079001d02068ff800e80c70c6448b8380801f018c061818b0156003c05285090986151446c8dd509ce05840a440638ce61fac3d980c30156018c007c00f018601dc0558b4b0cd20edc48e836f0101030e03b800f0cd2062c6a480730b821054209887f0ca227c430b828b0ba9029633984f304162e6c1ea8c4d06de2fa2031c60507aa28846a289f6801f062c007849500c602944b380c3081203141ad9082818b059456440c3892a19b450989670fd21dbc5f98bcb16da3d5c5e240a5831602ac03b91d902b2018c007818b0a9247d473784950cda1fa43de80a51592050484140a5801e062c2098449082a47642a491f500ee0c6403180ab24d2130c11d80f30e2e2f741ba88a3006615c411889f104b60d5c1a492a902da189c60b8fd9139e05245b9899f1412254a031c0c3024e193400780a5092a19b40c5838b018a059403140c5814a0e2c03b8c130186049c2e185c50c9a003c24a866d03161054062415986de09c2093c5d10186062c20980a518d601dc00784950cda0c64609838b170e0a04062c03302c2018e0be867f0c0a28640318a0e8187062c5f880a580ee02ac00784950cda1fac3d9818b0186031405282dd02b2049c0be81658a1237520acc66d0fc21e4c20a88a302b2314c0be853501e505660ac81618a8a03ca052c6450a9205843b58c250149058624a866d0fc21e4c3f487bd02b2050462941598c762d7c3028609156e38c456040c5801e125433687e90f7a1fac3d980c505ba049c6298b9b143e32ec139412791a6049c1ec40c5831617448029297082a1024055800f092a19b43f487bd0fc23d940b68b1906de031462985490282130c47d856f01e630942a881490dbe168c5b989410d1624fa0a0c159102503ce0c988fa818b0dbc33687e90ede18ec1ec8b5f1eaa108c2358d28818749a442c889918a502961b780c2801f262c00740418b82085a007c18b00e6105424a866d0156050419783b3011a01040078509067901063f1873d0fca02e405580770b8201cc604832b066a316463281ab01e6182c301925b06ea31d429289a911d22924210874900ca0b5c10d825315ba075480a400f831601cc20a808d065e02e46a4841300ee21fc2e085e5065627c40078041005a084c19f828b02920d5c1a98211052e18ac53d87530e1e0b4c13d81d1180e046c0b04041801e02940c58073082a01dc055832f07661a0c0a085c11a92104c24a866d0fd21dbc05c80330192368c0208073081211144dc40418aea15440c98701023219b43f087930fc61cac21088010c160b6c1ca821106b209d414481550252218487584ff0cb218c40768067091214f41f882f105420a8c02080c5073608dc81440c593be108c4f2400f814a01dc055818b065e0ecc34185c11a9201cc209841510fe125433687e90f7a30244e789bf001e0cfc14582450422182c06289c8801f02342e08d49006603246d185750aa2125433687e10f263524400800f137e0e5414483590f96055452484ff1cae2722052c18b1a9201cc2098077082a21fc2e089f1011a02ac19783b30d06050405c85e5138605940168213067e0a2c0a4835706a6084431580a514f6301c38741658b8235244e184950cda1f8c39580330192368c509855108422004305839504220d6413a812910c218c417882a1047226b20b0c72302c1029603b832b138602943a98a7b03a20594169917e82fb258462941418c1202ac03b85c1031601cc20a84950cda0cbc1d983d902fa00b4064808d0d061f843c98f6504ee368c2a88191001f3d94108800f0c160e543488140832300b4064837106b205540c8427780e602ac19a8c6518ea182c52087dd147506462a884ff1602108c576417d80ee02ac0c585c11a9201cc209841510fe125419780b9181200cc0a48213067e0a2c30182110c36)) (q (ReplayFast.packedGroup 6 0x383c16ec1c3038a0b667008c251b850af671281c51bb106fe16e8a5d04720b742e282bd14ba06fc48a867f0dd62bac1c68319031a1f9c1c2839504ea0b62375c2dd0b8a0af452e82f7037e245433f8d6522861d041ca872d071a063449183828b8b2a9c0df8915183a171457542dd85ba14d48fa42bd8a7e0af2345c23f048230f225cc5350cfe210434542d3945247fc5e08df9171e36845dc84b905a62f247bc8553174d0b4e6d091ff0dee2b4430482d28dbf0e2c3718a2887770eec5e7427d84fa0b02183c537060d1ae62a192a6833b0054347819d1f511abe07b90268d533c4c4d98de08ccb199432e8b1286b30d641a7c63b2101061e76b89a8800716bc2a585b5030e003c059834f0d521abc35c80031b0a119c6c946b98b5e152c3e7814c8d630dbc6bc46af830e1ab62e7800e869f061c00785cf0b6a061c00790f5069d1aa63e785af0a961a466c489ec869f48c457441878b5e152c3e78a070b5e152c4fc840f0b5e150c2a58a1b0f9e0d3c2d7854b0d8a152c29a86910f22061c5034691846635da1a7c7cf172e43ec2d7854b0b6a18ac1a790530bc10d3e2da85af0a9627e42e885c325a20d3c042467d8d8a2c2a330c6690089186e08e809700ce122416780cd20661f7c0c245858922261a1f8c4bf07e1158604c9168898301ac00a428b829a37b436d8d7880d709e4903828905160c647028bd918aa0e941c485c10d0a01e433085fd0982182c30d86290c560f940eb8775052a205c085806b0ba210c42b085850a121f34526892908b6285c555829b15dd15862a280ab0a161782035c60b2006090c200805900ba4b440ca85f10a163094574806b0ac119861c4868518aa148c5ec920705160e9418c84c1048d197e55889a08cb7003c4ca45ef8466003a2f3c6f71315158e33083370e8e1f42226c563162a11342f38adf0cd20c2c2268563162a179c56f83af0cd20e2403145e796a617165fd800e8ac7179c2e2856316aa19a41db83c306de1aa22f3c5c5078601145a945c58ac62d5430c856316aa2d4c5a7843f1532030c56f8a8914a1158e343844d80f227ba031c3190ac6018a15cc60517bd062e0c5800f00da01e44fc418b80da01e44fc85cd0b9e08cc036807906b21f8c39e82b902fe289c2248329067a04ec12385f10e26185a0bfc5cf00da01e411f838b09a21bc40c592e102fd0ae603683590fd21ef42e780790146233c4fa89a913f6185c120823f07160ae4268831910f611344e984510fb227da15cd2df1bc60ae459e444d82fe091c036807903164b821acc66f20f2195c5b4430f86de100a123c17f00da01e45138453048e1714226424782fe289c132845908a60d6424c80e701ae03a40368079001e01cc048844d1abe091c0ca8fbb0c620c3c8b9924b09ba25c44a1435980da01e41ac8d5f089b17bc938417f80da01e40bf85cf089a179c801826508a6035c825836b1f3a1966201863f920e185e5808c5313f5179e1b5844d02fe01b403c80bb008a179c89885e28c2318ac15482108bcf113405d804500da01e406a80d301ae114c017828587160a146c7444d82fe173c0368f9d089a035c229905d144e0dac2f386291215179e03c85e70ada178a226c17f0b9e01b403c8f9d20961134801826513f201a4300c9dd145209344db45e7880627e2226c17f2096173c0368f9d089a0d9c2f3840315ce2dbc52b8b1b0fb62d9a2f3c06d00f244c4317873708ad11360368079163a08dc184838f0d1e17ec66086311f0e41420bfc06d00f21eb4039817f0f5a01cc03680792596035c04880e707ee003c2f3844d0036016c20a817106d61fdc4a145ef81ae03a41c48bfc889b035c074844d17f9179e03c818b0f5a170403992cb0082039c7b0866b0f75062e2e685c5031600bc0ca80d32262178c4158b3c8bc70e2c21f82850c560b020c5c18b08b1171680184011ba6114a27fc241047e00ca036c5c523a21a943348f5b0e4a125c32486190b82028c2ea84ff0442178c3188b81055221a4200900304860f54415875d00b22424607857d0ae614041b3817115c601b449b45e38b8a1a9427f85cf0b8218642ea91d10cd23d6c39284970c5e17bc1b385e70b4216942bc85e28bdf1c94426859d0ae63ea4801875c8bcf11942c0905102ca14042f1c16f1e9513fe2e285c10c3217548e886a50cd21c9424b8f9d0146174400792cb1c4615f42b984ff0c6621b431783670222142438a816f00de25f227fc40923a219a47ad87250aa2194c92e84a309fe4a9c1b344ff98ea29f452b8a4b14d6108c7aa88310f2e13fa2f0c7cd136d17562ea85d12002467431845d5a23a43cc31845c5967a125c3a187870a3e47d2222c68f071e11122dccb6716de18345b5459797722c0c1268a7287ab47fc00a83d506e201e42e686850c320eac2fe85472006099422981ff24b90f568ff801507aa186403c43d59b4247fc00a807923f20f543504591a3f619340114519888e1462133c26904ce32648ce8ec68b0f19a42c440118dca1d7c27a848700220f2a2b8c03d00fe2f5407b8e1485b30bdc16c45679f563be20afca4502be299a11ed023047a023a2b0c02512ae25dc4bf89730c121aea2accc0b032a37ea2a0cd391ce20a6c770443380c2019c64c4231a2a248c434d41ed8a1207b40ab84331dfd07b6284820b1c5227a450881ed185e) (q (ReplayFast.packedGroup 6 0x3a2c076803f18fa053c030857108ce1b04689810704a639f43dd92bd1cf63a2423c86fe807f00140c18e84800b00040038e0f02020b740878e8b01da001463e810d020639f46898095228e3a1c033847b045a01346b181b5007e0b6405486c905661b4c74182cf03763a42116c0071c1e001463e81031a263a340868e7d00020b740878e8b045a18b41bc8dc31c0243441c2422d9cfa383c74183e721ad04d622f83f71d1104060e381c51d0600ee3168dc2800b001c70783271b86071403880610002043c74580ed228e3a1c23d8101020e39f401d86c10dfe39ec11683fd0136025c7448e01026a00121fec00100e2001c70791471d0e04040838e7d00c20c9c6e181c5021e3a2c23d80ed00761b0437f8e7b07fa0ddc741403b80e2043c01d8e8a87fb01c40038e0f228e3a1c08081071cfa043c745847b00c203f435e803a864f000409890a6829f001c000864d0c92034c0a7832c800f0004326864901a6042c63e80071d0a0c9c0a78dc31d1a05d42d190c31ac50c9e0038e85019e035c06a88691cfa034c40b8d13021631f416e810f1d16117c74483f70fe20004067829b1c86017443d400781ae03540698817000d0b66000864d0c92193c14987bb1cf500060008e8c8593119c74241838206001e0038d1280030b2468980011d0a001e08784671d1500060c1810b1c1e043473e82c91a2602540878e8b000e3a1c23d8067000203b406b805108be3a241fb886702e6105c2868e0109c2070c6b184a50c3640cc74880cd05b222fa0c1c0010592344c0878e8b08be3a242338e851036033c06b80d50202383c434925d221104066898c7d021e3a2c0f58101018e1bec38384671d0a060c1a8845f1c0221e47444183821e3a2c2c58fab0a1a117c74485291c02070c0c142c98002001c0818105018e094c742810702060b742e7800f064d0ace1ca83c501fa0f9c4604253820631f474382dd01da00f403f86bd0d8e1b043c2810f1d16041470781071cfa11ec03382dd01da11742568e890b1603447008097038603f400586ff1d063a443758e7a818f383c2428c7c800f4544000c0d70002001c21a8e86800f034c06a80d7021e3a2c747858f1c1e205c689810b18fa00dc0888e7d05ba001c744846705663a1474882cf018e1e3c08ac5cf18e9031e74584671d0a39f414d8114800f043c745858f1c1e034c06a80d7102e1cb2000c10f1d163a3c0038e870002344c1298e0f0e42031c159c1111cfa0254033810f1d1611f407680d701a6119c16c8e851cf60fdc16484550bca122481c87270daa4b040e78dc31f423802129c09500ce043c74582dd04a6031c0878e8b056631f40868e7d059239ec390810f1d160b66233855f07ee3a12159c1c9018e182c0878e8b08fa035c5f681010f4a117c234846b08ce3a2474283f72596157c28686a70ad62e142b4410180e207ac16e80d30201031e74880c71cfa043463e81111c1e0b740878e8b01a6200c3c081018d8219fa063c09500ce043c745847d05ba03b416781010efe1b4c39481d305b100060038e871d1e0004744810f1d163a3c22e8e85020e040c0878e8b018e00ee2e78c7d18ea00ec72140c78d8e1e140634001821e3a2c23e82dd01da000425640c785ba043c745847d01da12b2000c1051c1e040c63e8067021e3a2c23e82dd01da1dfc00081071cfa035c16682cf05923a0c7488e7b0bf6115448c8da705661a541274007800e1c7c74483fd018e344c0838722818f3a3c003871f1d120ff40638c7d021a1c8e39a8e7c818f1c7c74480c705ba03b43a08e7d0222383c3918d6302f245242ee474187fa1cd616782c91d22157c73d4723821e3a2c23e82dd01da45bc03882dd01a61c8c2ee471f821e3a2c38f8e7d020e1cb622f8d128e474124196471f821e3a2c1678e91225e4a42003c10f1d163a3c23e871f1a26040c08381051cfa1cb463e80611c1e043c745847d05ba03b43bf800180021ca4391832c800301843c0877f0d82001c000807e8e5b0b740878f1f1d151c963948723984a3802390c45f1d111c7e0878e8b0e3b117c7ce8e8885bb0b74746470f9d0a10f62188e8685bb0b7406b843d08623a1221ec10f1d1610f463e81030917119c689443788ba3a2216ec10f1d1603b45248e87021a040c085806708f610dc73e8d131c1e3a1404a83850d96122c74882cf05ba1b52245c10d1cfa043c745810b1c1e040c68983850d921c7c24546eb8bf64b32245c10f1d16035c22f8e8907ee157c22a8e7b0bca12262e792111c850e16028845f1d120fdc1c2841709c2358a1c2c815022b173c721410f821e18a4748410f821e31f40848d13006e044c70780ed070a122c74786eb252a045403f8485865a05e48548d62822b1bac743848909163a3c08a8e7d059e043c63e80610212344c04a81131c1e03b435e84850da6070c70046eb870a3a14084870f1a25122e0898e0f03920424689810f18fa122c08a8e7d070a3a140308c3f0d82034c3758717a52a1c3e7ce870188c23a22375cc7d1c1e19fe2ee85c5865a05e433f44858d7e1b2c35e81151cfa043c63e80610212344c04a81131c1e121407e8e83083e0dec73d44858912121474392bd1d110e162c18e870912045473e82cf021e042468980ed070a173c2e2467fa092358a2e2c09518fa018436a86cb1cfa440c72143858226) (ReplayFast.packedGroup 6 0x73c0e68e8f1d06125c43788510111040e2338e85000a00042c584a9012231f43f8828f03b2001c00081b702d64c4c104820f0036236c28a854700b503c6000913d1df23842038ce87091a0004081807118fa0e742598e8f01e2344c0259059034615b2038c0f700e21b0c384848d000212cc002858b0b4207cc0e48e8e80e303dc0038d63007201c4002807d00fe02a494a410383d6001c6b180051c0204740e1813118fa00e407b81350e0e1c1436086f900fe06140819294826b07ac0988c7d01ee38040e1848d000a00040f9858b096504c6700848d000e000425985a70262344c02581b92061040e2868f8081e3162c07881031c1d03c604a848700ce001c6b1800500020724078902703e60b1c38388b10dd2077c6e184f518cd04c60038d630b16001474685ad1c1e21d41a8412388be105c02b8d1280a700140f381dd1b860be47074037886e3a2a003ce8d006e001c85c8e84800f001c68980530e0102c63178e7c80a73e7401b40078002001c8b24037806e3a2c0298e8509c2014c7428007000246c469281351a2500de0038037153e3a1201bc0370b5a383c2d08e8f039200048568c7d01ee13cc74380670b16001421c803d00fe1af436186c100221c246e181f7025241fc0b5914b10521e9c7418763073225fa029c0b1000f00dc0038d130002014c40340899cf6107c73e4007800e3a141998e8c810f441490f40439d220b3c73e4007800e03bc078808918f9001e01b8e8d000e370c021858b000a119c74585ad1c1e0714622862f024639f2003ce8d006e162c00280010252429c747808718fa119c74585ad1c1e07240f987070d82001c2ee41258e361f5a08ac00100160b3474887591d0502c6000846722ca344a01bce8d006e140a054c62f022900de74684e11d0a00dc745800108ce344c0299165125e416201bc03701523a2474280b108c2344a058c00100a6459449790ca8153000424684b280b700142bf88a51d1d00de2708e8c800b3a340028e0f0002016c74585ad006e119410440378162344c01d8c7d006e03bc030809500b63a2c0028e0f0c5218bc7488e7d059e048c05486c90da21ce417e83c320be177c0e08e671d1d048e1478293053639ec1ea8e42821f160c743410d8bf2142a044c0891c1d02c60028e0f07f6016c74580051c1e00040588209020716b474640b1a04631f40028e0f03b2370c0ba810c80b702c408780051c1e000402d82090b523a32058c001021e0014707805b0162081a02dc05b2046040c74380051c1e07646e181dd1d1e13d42518a49089902c6091810f00b6001470781fd0ada31f4092900b0162358c00d817502d6370a092c001000a383c087812303fa0492091c05b204600147078001021e08240ec8dc303b6082c02d8c7d02ea358c05d900a821f016c00283fb1c1d04361b08d62820740147428f9d086d016e2458e8500b6039c2188103021a370c0028e0f00b6077474784a31d0e292427a844c821b122c74280bf8002024202dce8d09163a1408681031b86344c0028e0f00024b5c63e81751ac6016c10d80bf040e203c0d4845f1d120fdc43840bf800a383c2458e85021a040c6e192d718fa05d46b1821b09c2016c08780bf02a5043e08680051c1e040c6e1800109163a1496b8c7d02ea358c10d8d590411040e0868d1309460014707800103b2428c0b7816b184a009c091810314923a3428385090a92168c747845f1d12043c748813106aa19a474186891bf227ea098cde707ae081c1c681bc8207001470781d902d6006c08141238e3a344a087c2e3093243e2086c00109163a1404884a3021a4014524410d9a2600042458e85012231f401b8e7d021a390c63a9103212a3c8a086c48b0b9e3a12083d0a51b85040e0008f8c800b0014063c03b18f900fe8118d1280770004047400d88ba3a2a002c00500e207ac74680c702f2358c1968129001a00ec01f814d09c2037c742814902ae014c689846108ce3a241328e8a807f07942ad403b80e207ac2e2400d80e207ac612832c800f04a43fa8e8500e21c5a002c07103d605e46b1832d063241fa000c001000e344a000c10f1d16119c7428001021e3a2c06b845f25963a22000c50d021e3a2c0028e8f08fa000416e80ed000e344c04a803b1c1e042c0888c7d1cfa018401b803f0206370c086888d1c020b6408380a91d060034364410d806e018404a86fb20661b0436780cd0b320bcc054410786f20002081c131214900fe0028e8f0002073c0e981d51c02370c741834d241d00ee0038d13021e3a2c0028e8f08fa000407681eb0b1e072401d8e830c5a370c2338e85007e15a43d287ab0dd21c2c69f81f31ac60134196403f800a3a3c06b84f5087900ee0028e8f0392043c745858f03d6000407680d3007607cc0fa83c51cfa0434196813102d500ee0028e8f021e3a2c16e8160800f043c74580051d1e11f400080ed0206041c0828c7d1cfa383c03080070c5a3a0c1e282cd03ea1c943814007821e3a2c0028e8f020a383c2c7810318fa0b7407680d71b860cb417c87070e061b0400885710e1d001600082dd021e3a2c07680071c1e04040028e85007e31f40a78571007a1af436191050e12060c70084671c6607cc689858b020e3eac73e850d078a061474181230075060e0028e850002001c70781010c9a192432782dd021e))))) (q (q (q (ReplayFast.packedGroup 6 0x3524317862b18de03bc4f1854907a22cb412384970aea18ca066c2b71f3a170430980d10c5e18ac6378211247e03bc00785d105a60fdc20b854923b20aac7ec81ff067616cc06684e106de14a40da8001136e014c13387d481df18ac10886112139034615b85c10c2618bc31591e11fb207fc0668543067616cc15d822f0a0d03362e084532596289c30885d0818f0ea498140bf803600bc20089e2817b07fc36b40b18b52167c00140a383d2109a045c2d314d6108c52b408790ee325203fc287070d01c61a9814280cf295c4008a5880c305ec953405b8b82008c11f82411ade11440194057849a0002029ca11084627e2025c61501161e3421c8f470d123d22023ce091945010e835823c807f41240b5813309d100e60fd80118ae60f24177869e801b195c33240079c7635e2000c0111d160014006842f003e001c74280531d12000423080471a2500460298e89000e4a42006c0071d0a00140298e89091e0032003d005000b001401b80111c1e0764000820702de309462a40058022383c01b81d900a63a240038d63000a00fc63e80391d1a4294083814f026605bc70080430b4616b47478e8b1492073c28880fb09dd010e0088e0f0002083c28a83ed00b500fe0088e0f230200da01dc49f0d323a9201bc0071ac6370c08d80531d123a1c24080111c1e001400080371d1600ec74284611a2600fc94a815300863a3a01fc0111c1e012c7cc403b9b8600dc7458e87007e00ec68940438b4a3be201dc0111c1e00ec74680ef000e358c08d80531d1212040088e0f0136001400085ad1df203c474781d30086410201fcdc3006e3a2c0088e0f07f614e201bc0531d120044707845f08ba344c74280570856380401b80fb0077414c63e40378946001c6b180111c1e00148298c7d149200e403f80870d7900460028037039200fc74580ff0b1e07cc383803b007e3a2c0088d1300c23a1400091b100ae41641c980531d120fd48c68122807700fc0088d130076408c524403b8d8200fc74580ff000e358c002803b191631f2030c0531d1200fc0064047a27a40c460c86e2807f010c0038d6300ce3a1402380531d1200dc24181c9013600140388d13014600fc63e80610ec61b0403f88c52529028e07b883880e3019c74280530e0100fe033803f1d09010e31786290085019e01b81c9000e358c00280711b86028c69f86e91f461c1c36180b1017a07c48008c7d00ce01f2058c03700e2370c05180071ac6046c0298e890906072404d800520821fbc07b8e7d233a31f2051c4f5021d01c60298e89006e120c0e4809b000e358c002900118fa00e407b80711c02077c05180a904ad028e04f8001058e03ac2498e91059e02c2038cc7d01ee001c6b1806100a63a2401b84830392026c0028511033e12948199105019a1c0c0f8806785ea02c201fc0531d12118401f40379d1a3a3c038803700ce004401f8a4881131ffc07e873080cf3a3c0008250806f3a3c0008251000a001c6b18e8f011231f401c80f700fe1af488286c1006e01c474380111a26015c0338dc3038a02fc0f180a280cf3a3c01b80111a26015c04e844d00e23a1c0298e8909020fbc00280071ac6022463e803901ee01fc35e875f0852198c3608067013600045f681e7017e070c08081c71c023a0c097920f0eb20d5474883f90ba600cc10986a3023e048432183f2817f02740298e890902019c04d80010da60b1c08a80eb1cfa127c7488561247e39ea044c0bf006f000401b849109663a140298e890b42003201bce8500a600da038c0531d1200048a38e85001a126c2d084b280a73e740298d130232383c00880711d19014e08c8e0f000a040c74580ff00a6125c0634053811204c4746805318fa15b412e839301a2166c34240d180a631f412e828f0ada012c0818e8b08f6019c09881191c1e03fc0038d6301a238040ae8097023a070c2a3858120ba07a47418c431cf617ec91f8e911cfa0b6c3a8405382063a2c07a8e850262046470780071ac600145ea86bd220a014c2c580d1014744647004053800a040c74580f51d0a2f54361870908f6019c09881191c1e03fc051800100a603ac16381351c0214a40b9858920ba007c202862323c2416209ac09703861aba098c1191c1e040c74580ff000a031e74781c90b1e07cc00280f51d0a1c1c3608bd5018d046674681311d16022400280f51d0a058463e8bd50d8203ec03081351a263a3400081191b8642940a781d902de006c700809702ea073c0e68e8f1d06125c09b83bd221105d623d80a300021d8c16380eb09323a442b082cf1cf648fc73e411988f63a34083800501ea3a140b08c7d17aa1af437286c101f6018400083cb1d1e168c06881371c020b1c04b81cb0ec5041e0038d630232046c0834161807e04d607a813482a70f2c27a86ef0ed2455a07ac0f51a26040c008414f825e4292081ce8d1f3a12340a740f580ae0004818919507ee24bc20b40899f3a3a1a008ce8b059202fc74580f5000e358c0028c7d08ce3a140a985dd0d7a1b1c22f91050f0a3a240518f9d1d0e11ec256858b00223a3c06888671c02143425280891c1d004607a847b095a001440180111c1e370c852812f0205054e745871d1491053e03883471c1d02260038d63023a1af435f91050d9602240c241359d0a119c7458e8d026312341a340898002) (ReplayFast.packedGroup 6 0xedc80383b906ce011426b80ea804747d400980770c62173c00f80230c3e1a143c39127011d008e03b80230c6101c603c807113f101de03b80130b9e4564047c36f119501de009801f0d0a0ad40ff878680e31c4c1ac40678b1247d40ff40518b7601045d781af0c0a183494e40418cba198c5d740138082426c009862f0081004e009804100a2019c6d7838b0082014410d81110026019c10381dd0d421a148ec85a90515019e0208111011e086c009801f0dc601e41c9819b0d424b240ff85a322a215cc419905d1d51014631580408027004c02083dd04061a148ec85a9001e052c3628d78802701041eb83dd1f0e1bc41848203003e174440e85c30c56004c8ec8459094e01dc0a6867c8083010402883db1f0e18c4058868480a3010402886310b564a9a02ccaf31cc101567688e6304da328a028c04105fe08140fe801f00a20154074812680ab01040fe801f05fe014444b80b1254d014606d80dd0c4d01068ff80410c62003c83484af0e960a44103877503b60a441b781010097098c92d8c948083003c8ff8041096204141b7804b0ba24acc465404b803e28b400f80230c3e3a4c897804109620dbc058810b01a6033c16986210c1616ec02585510b4615cc38a844d03a22d72025c2d30b760dbc36685070ade141c19a8263000231d42cb8a6b0f92292a020c2d30046187c310860b003e1dd410385790f4e076c1b4869f0c8e191440285d101221e7c0008c750b2e2a045358bd11495008e00f8079182e0b44103401f8b82352406686d70046014402a804f003e01040258b811656300a025c02300a2007c37885c100ba18a4108837123f2062c02089090a8601c40668067092a01e419e804f00b2006c36b84350a0e16c45018551214e2fbc4b8893d127624fc2ec828111dd01060288023003e242437885c100ba01c403c804f00b2033436b8435008218a42d685a5042247e41b8818b00961b6c421404180a2008c00f89090b8201c403c80cd067a013c36b84351a9218c414a850706de03c40c3401f80ce1704011805100ba01c403c80cd009e010400f86d7086a352422991f90c5202fc14a836f0cb102fe2e0802300a2017400f80cd0dae114c8fc862900ce01c40278055086a352408b8167018e02fc024c5b5009216ca05fc629022e182c03c8d490aa21d6421089fb137a069c56c83c513d5019e2e0802300a201740388079019a013c02a86d7086a352403380bf0c52045c0b380c7061e27e205fc023019a0b4c2e0805100e201e400f86d723f218c422984a3121227e43888a071422014c04140718046007c2e080cd0dae1a9430c91f908a60b1403640678b82033436b80670d4a497430c84b10b4a21bc35040678046014402e804f00b201e403385ad0b5613b44fc89b712861b141af40678b82008c0288079009e033436b84351a9218c414a80f113f10146011801d019a170400785d10192014420a806724ba01e428385e080cf008c2e085d100a2033400782d3003a032436b843518b203ec1f580788083008c12085e6804702340118041019a1704077925d00f2019c0c58603213a003c4fc406780460334077925d00f202e431880410b821b5c6a48067017e05440388507000501c692e8759022e442414a86910d61019e1ca80cd24ba01e405c86310b822e0436b8d4901be15440f487590b12045c2619109052a37545d8836f00ce173c0388c7481bf476406685c10dae0dc41b9914f01be2f4a077c02300821704314821123f242740c58a2713c60dc48ec40238082008c314843e8047008c06686311a920a5434783950c1649740d189fb0e9227e2011c0d10bce033492e81a30b82008c39b825502fe40c418c8bb081a3179c6a4805a8083034402480d101de168402080cd0b821b5c21a92a701e1010606680d101de168492e80790c62168c2e08d49001e174407e91f50172045c0b385750082496c080cc75136d03f6066800f05a617042e880d101de168492e807917021b5c21a850709b2229c07dc9b700a60512077c0d1019a170436b84351a9203bc30c862900f216cc14a850701e2003c2e8842d153e136407d8c490a56053c2fd836f057e145c6628943136e301c03d88b5073e2ae207dc5c10ba2003c30c804124b60dbc28b8c75131d03de2b28a8281e3173c18740ef8d0a03342e086d7042247e431880f10d0a084407782af213903be64885c10d0a08444f1837501bd034606680d101de16ac2cf80030c6103be06880cd0b821b5c6a4868501de22dc2d78629042203ec3ba80f7192214b406f8a01099103de31491f901ee084207dc0ef0b5e18a4144821081df034406685c10dae10d46a485a513fa0dbc38a40d1819a03442d885b70c5247e4077806d00f203ea077c1e901dd03ee06680d10b6e18a4108925b096216c42e086d71a9203ec2ba80eb04fe03f42e780ff801e178207ec5c1213a174207dc62923f2084434280f78b8203c662c84530ba20abc51340d1819a150c06880f123f206ac2e080cd0dae10d407ac36f130103c62a1854b019a170436b843515d2173c020800f24b61782068c5430d0603342e086d724be0f9406880ef0c3218a42c4800281df170436b82110e96215a068c3ad06d5033615b85c1019a0c24513862b18de0344108801b00d60e2495386f1099a091c1d58b3a81a30adc1848a270b82)) (q (ReplayFast.packedGroup 6 0x172c20a84d916e601441ab807680570b4c12285490b9e494410f80db10fa38e45168a310096030200bc54900ce000c0028549002e00640158053092a003c11988190cda1f8c39e889500ff191c32784c70359014e00180050a92005c00c807900a60b4a03bc66b09f500662d9862918461a8433483fe802f00ac00280030a9216c42d9862f0c52007c22b8013002e0dac00c807705a6022c03f84db010e47643508371000213c41268b10810f173403c866b025a194203fc003000a199c2a4836b0026007c83386470ef6308c5b9805480ef152400b801f254e011200cc00f18ea022a00bc02b000a000c2a485b30c5e23140098017003201dc00785d105a604f407d4077802e15242e6822f00ce0c0200bc02b000a000c2a485b3096212bc00b80770052009c06c80db21d6476403f906706020136026824880ff090c0d1814880ef005c2e6802b000a000c2a485b3003e115c462807103620c04203887f124e19a403c814923ea1002038c54900cf4a9c1b74059800a0dbc9508079216e297c20040178056001400185490b6618bc009800f00462b6c2e8808b1146005c326864518ea04a48ec8363009b0f3c1b7402b800a000c2a485b10b6618bc2518013003e10242e7800f0046022c02680a906d60cd403c802a80ab25f454b83b31311013620a8005000615242d980130b9e003c16986851832022c31780230b62136420985cb0c52496c15f804d00a2192402a805916460ffc35040598b9e022c19a835300f22d1c02c823913990146328887f09f501361b5881f0e7d012e516844b143500b661a899c80571dcc0164013800a000c00f902320d202d483592d7009a16cc9518de5001e152433e4005802600142cd91f4800b012c2bc801f00260b4400280770c61001602585790026007c1689151005600142a8862f01621b7c37a80510a9201fa025d151002600ac0028551003e01c4869804b01621b7c02880670a92166c03fc969010e108c7a4406780e2434c00990d523a6019c0254071802600ac0028003003e15dc423807f0c622244349869904e201c41b7831b21f60bea043c08705a5023e18c88e4810f2dac1cd8b5c80e31a642a8804506ce0b4c038838b0d0a166c4c9407f802601de1c58f848027004c002855100ee47fc50d4077803e0b4c03b84bf073647fc51640779c7206bc5ce8a6b17562ae41cd85bb0c8217b439d8e2e80e32cfc59a8217165d012e86990d50c61004e015801300fe012c038807680ff004c29a801f000a1544022842100fe2b24379407f801e004c2a5885d0b3a00ac00185770af22d2c33480eb0802400c266850f022e30c40584013803e4a9c00983e9010e01fc3184087803e004c87b800f254e011401584af21aa03940f191cd010d004e00f92a7008a003c01585770af2004c5a580eb24a2023c96680b10c61023e2008d52809700ac00f808f009601fe16890d280ef000c00f86830b3a0f9401d8630806f01e406780a1046e0064014824301562192015c0dd01b2033c050809f003e16240159277046e11c2015c019005200ac4508243004500ae608838b01ba068c015842f003202843428f85170e166c05f884e800b001406d802901ba03642c4825f0056182c21780270142027c00f807f1b8a05a41d58367008a22ec01b8925049a221a011c0db0052097c01580dd085e033c00c8f8d001e24944808887046a238a002c0cd0c16008c05880a305a6007c3a1800322a201dc2bb8579108e00142db80cb0bb2000440e814705be0cd41ec40cb9dfa3bec8ff875501bd00168a882d30a9615243aa80cb000a176477e8efb01bf117c69440778c1645440668023016201dc169801f0aa216e4028842307d247d42cd8efe819b01dc1b740cb85be0f62051c62f004501de011862f22a2007c3058023016201c42dc8309060a0e2403b81e3014501de953854907120c24182801f019a01dc21380cb0d6d03361868309060a007c1e883d30a92166c1d2866b097a0a3438a8f8d0baa006c32684aa817f43cc50640b1803e003c05882b50612068c11f86851f0a01142e784d1017e07a44c640bf8b360c2400790f3003e0ce417888470aee126c04284950cde1fb43ad89df078e0e5403b40b1803e023c0ff80450d1a161c0b18588811f003c0388b1721e6007c3a1862f0b9e023c0079003228a166c04285350c2d023e00785cf0c5e45648b988ca80e315dc2bc86328047182c318859d254e008a025c6310b3a4a9a016ca2d142201d450d40238c1618c4257874b003e1d0c001804b06ce011416980230af223143e5802d000217647638e251df627fc1e28eeb10ae3ad42f58a81049a340a016c2eb1eb60984016822902b5008e305801f009601141b38631095e16e42c4804505a616842a880e504c62314011906901522602025c60b0c6216748fa860b0c62004c25785130c161d2c318801300f21684257801f01d616140f18c9500961adc8e6816d01fd01460288baa80472a04541835b14d5004e2bc8b4b0f95000e001836f0006004c2e780230b56007c2a580b30a8601c203bc68306fe0e0c19088f880e31bb482e88ca8007008c2d585a90b3e000c318854b0a920f5c1ef86a10515008e95380230c5218bc2d285ad096212bc00990f50b9e007c8fa91ff20063dfc03b80f5004a27e40388359053a241a03bc3bb0d42) (q (ReplayFast.packedGroup 6 0x3c6304828f06263e7c09d85bd0c4a01ca077c397012e026c6159077189d037e41e80df121e03bc4788df910c503be09f8c1481bf03cc43140dd874e2744981406f80de1c5402340db910e015c45d40cd86ce232a018c0310b920a0c06340cb86121112063c5ff0dba180a060c40316e6011a05fc6c51aa102d660d894281630d0438a408d837e00543628c62810b023404240ab808e1a443fd8c3881470ffc41983e0813f4b54274864f098e2abc27f855904e608840f040818cd20e2c6f983b71bb636740f180810d3902266ea88d904ee04ac0c68424810f258404382970112314c303899881132acc55e408795922b1441784d480ff2244075869d05c218c203ecd57193901ee30286550cee1652023c07d12fa003c835804700f224e2023c07f06de25f403a896500f625ec30c86a5259247e492d8979072a3e7400080470cae09ac549407f80fa01ec035897a80fb01d403d897b12ba0dac531805712f101ee03d897d004a17a44bc407b927214d48ee4077909a005203ac0751bf224ca03ac951128e253432b89330ce21f8c3c48da11292133c207805280e3103c1724067892e0502031c6750d75016e069827080b318a42b3869a80a7016c119805914aa181452b802500a61aca02dc00f14ad016652b85ef14ae21cc0128d011486003c02986b30c1228d402ac31900b60952029c53f0006294a028c60918b5013603c89d280973634584403d807a2c241698a79006f09341b580368083173c8d88476807b0c241c7836b01760e541ff803700861a1401e8a7718ea3b5c2e7850b09be0434412403d807a257c4a5403d8cae00f4522866d0fc21d140af831e807b31d412685cf1dae142c26f810d13ad00e640c8f5b0bb500de05d83ff000100b635283d5001d007e28c91f880330e2c181827c802f34542f84013872a0a62008c017002218a46564011a4f215cc2a18013003208040cb88050a5e191c00882a30071006600988d70299004e27580170032076c41383eb008a49e42b985430c3e0bbc27b889110a2042c1b488d717ae098c00086c5184a004a00bc3eb0ae6150c00b83c880330fac2b985430d3e005e3238b3d0a55004e6b68c2d1a8609ac4d3400b871e4a0416a8669075e018a002c5e5132200b425f88108007000c002800b1046004c283400b803e002c16991ff000a010451689f91462284465d87b90f121f0420882b9140e111c60f835a801700143788003003e002c1c88045002e32b493c894f0962241200bc0790017003c00f80050de2002c00b8019047e09041c7804509d6181424a8677006e41e462987e30fc2214c5f287c11eca132425c40379752420a00cc0170016007c0028019008a13ac01b8635001e19dc119866d0fc61cac01e8ba90f6900f633b908316c209ec4f08be505ee0a9c23186b4806f007c005860708e9006635c8004802f003c00289090986007c356906702ae05240c9823a8027235c002400b800a007c00588d5000a002c261800f0466173c24a8be320cd002e00f800f046600142a18a0523ea359c30489ca800b007c0058013003200f40258005001e08cc0228813063201441c5867313ee1f8c39e878906461904517903f11b9001601e801f0096004c00c80510612305c001801f0026006401e801700960144347839506120e3c58e80370832001411b837705ce031c02688810942182c3a48bad13ee108c5e54051902628bc30789ca8097007c00180050096004a026c88310ee011201ec013001e08cc01e86391a99012e6ce8045260a0eac024c62b0d4100f600986770032002c00f86050dcd006603c8013000a000c00f854b1f8e198461140138016007c16980130d0e01e451689f9140e286c025840f05721f0c3c584ce80270b4c00b801f0092108c5d5801305ae005a009c2d3002e00f413a80490846004c0028003003e022c50889010a964a8c7e3846f0032115c314862f06ce13c201ec03d009347fc4fc403d85a6005c00f842317560b4c00b8423003e06bc30282d30b76005c211800b0be61f0c3e3878b0efa00f42078b78807b005c0058b7b05a6108c002800308da128c9518a1b099e2de200bc003000a005c015862f009100ae91888c50c61008e87e8b9721f5005e0058013000a000c00f80170b6a16c422b862f0a96008c00785cf22023cf479584611a71008e0118cbd1e7a0b0c03d89948047260c4be802d12a2103c65c8edd04da3ca42e78e6c802f141c005c013000a000c00f85490b6616c446284a308ae18a4317801723b200ac005836b00a2008c833803d096a191c0aa836f18463f1c52f804d05a627e45168a1b14622e94508404d892a19b431f87e90fc21dbc3c9844309fa24f403d89ac804710242e7800f004605145398a8114d60cd407b8074807b0134833400b80023bec2198e2519323c047818ec70136120c0e4800b04d602243608eeb00fa35d4270914b00023bec7128c991e023b1c7778dd9057a026c241803d02ee03e2028c02b0026001400185490b66231400b862f003e115c1b58059001e05141b78a730cb629ac95080f71e7d00ae00280030a9216cc46280170b62007c22b801900f200ac270822700ce34a477d84611ddd00ae00180050a92006403c80130b6647642d8862f003e01c4015800f0b9e206403f90668057152459882d300560104011854d00aa) (ReplayFast.packedGroup 6 0x2d72030c2d314e60d9c02b8b02802701845ac865700da014c7fa87e10e8a002c5708313049a004c19b406d9536014c11c8d01003e2b82030c061004a2a6c001860916ae06042264061818a038c022401f803e1304115405b80f2287202ac5fb1b361b62024c5051af100de1c4866906d631c432383e307c2044401b830500da012435085330c3e1dd2024c57b10d100de1f083e318e207e401b83e10aa20122028c2d30b2e012c2a98046806f19a4051800100a2165c01b8a4b00aa29842c6895080ab014401b81a1136d00de33480a30002014402583e303d602ec329803700aa0934546823900b62bc4030813f000901860f7832880b7014433481a113b901461f181eb0cd2028c05d8653006e01540008051049a016c47983a280b719a405180010cd2018441240518cd2194c1f181eb017600dc02d8a4507c619a405d865303d600dc02d8a3d14da19e400788eb0466014202dc8eb0745015633482d300b6015453b84e514dd016e58384e515fd0156169831300aa21ac563405589ca2d4455f4037814600dc02a82d314d22ad45a88af880ab19e4000804700aa299c51c853724f501561268af70a6e38b2023cafb00ae29aa01bcb9915ea015c53240319d3e171c1c4890c803f1e9c42d83af2542247c3348389240e01ac18c8afd0e66016c52d4005802200144b781a11285004600f89831286000c4cb8011133a36544c880a712f9007e4ad8097002226744ad8607000606fc33b80150d8a3692008c2d30006265c023800512de007c00889a100620c2439b40318a7e256c1a48988803f004403c801f01710046002896f0c3209e40088962803f01d4002896f00d60b4c01b8962802301d41b5805724b605641304005800a264400189970a6e00444ce86790c0a112c3fc87a31eb22622008c005078620fc16980110c12256c2e085e700aa00c4064807506de015c4b14011800a26441e68fd1013200444d0865d000a31444c886790d021cbc1e68fd10bca256c001899700ea197c47b82391c5e0bdc00f8317062a1bf41504011800a264462886790186038c4b1895b00be2542002c0951342026c046899d0c0a0044002408d813626743028095134200444cb853f011a02fa049c36f0125023604a89a10022265c29f809b133a181433b831106323e7c4b186c51b2a023204dc095134200444cb853f078603444ad8609016e02fc18c836d0126151c04d40bf812a26840088505128602544d080110786244c2eb896306da04ec5fb8c62816f02544d080b58a8a026e34286a51bd60dc403640978472254204ac68700f2250a049c14d041602d405f401f8cba19d43f9835d08e61e6c4ce860b003d02263ec87b90f7a1f044048e44800b265c29f899d13121424044800480ef2d745b583f116c500860108efe8013037c00487e300ed002600480f4802f173c00b400980121e7439e872b012602dc07c823306520c8c09d86410be2025404b809b01de224a05bc6ad01bd02662f3823306460c44068825480131fb43ad80df0132024c007809b012e1e748de873d0e5600241198095112636ac194888912d62112049c0f904661cf405b80931b561bdc4244093816e024c02a40998e7a1cac05b80df0126003c1198095111e36ac02a88a8812b025404c82a4816f037405b807910bd037606f80dd0f861f9433940dd8a3a026c04c80dc816f037c00483c3008a0edc05b40dd8b7618142f940b78a3a03d43f187c101be00241e180450cd2000c6cd92c908fe182c2fb885f0136026407d4009801203d203bcff50a39002607b80dd00ee0c2405b81910012034406f800f01fa44c488087a081fb4a9c06880ff01fa149207fc51f167903f618483890582037c007809306fa064c335868a80130c240018008816f1f8c953853501be003c119879d0e7a025c04d8dab115e35a428d4077816e170403b92a7012e025404c80b901fa289c07f80c70a46341a07fc0fd00ee02e495385fb1eb63e7407f837b0a46091a07fc097012a342429e8d0c81fb01dc05c85c10bfa453c292837b071218ac5d940b781fa037c03b800301fe02dc0078fb50672473498180e905d220ea05bc09b012a026405b8d1a81ff289c22440fd80ee4a9c00183890756213423880df001e217403684010ec20df411085930a42156203bc00300ee01e206ec3a518aa01ac06f8003033a002c0079207067203748e6400b8006315403583a5033a0c641c483090d1e075c7d387770c62002c12740fb8b7617d207bc00301ee08cc07cc00f01bd03de07b80f50fc61e74425809701360e3400a918d118646f46ca88c681ef037c425838d0dee463444581bf0c12359a07ac67301bd03ce2a98f59097e198c21184f881e337cc2908d9c81bf218c00180de81df14ec28d40df81de24ac06f86f7113503be48d80ef121e14dc33c80f10f4618143fc40f1812e424c47f40ef81de22e4489807881bf246c078890f01be233414780ef1172025c04d8095013200540618931110a30ac17b8239053d03c606f88cd01de22e448d89130fce24c41ca86090a7e19d4593888481df246c078889b0716025c04d809901de24ac30288bd2602243a077c0df119a365448780ef01c624c2078c91b0a7e0e3404b809b0c1203c448786790ff21e8c8de918d11e103c61478015071a037c19580970a8e0634078836d17cd)))) (q (q (ReplayFast.packedGroup 6 0x1ba009c00d00121bdc068843f0bc635bc071861d2262034c142400786de08740248007177a4212006c00d0026020403c4013801a02040078a310006003c511800f0046004c2f385b916d618140314023801e179c05180971755004e001800f05a61574038841d1fee1ec43b687951eae38c42048073140e05945dd400d80120d9c001840d001a004c1c583248027003400780030002012c01180270726463400940278006003c0068001009626dc011c00105a609340548ae7095201f2006c4bb04c200241b3800f001a006e3008000801b0034811800f05a612ec13080090ba2170c1b380db0c8a193403983931b2a01e40568685015e0cbc0d281b3006604e4448869b228a00c2006c073106a18bc2e885c300121124066400b86de002600582990012008c0468079071e1a1401391d3001a173401484bb00064a041bb854f089e2cda006c02723a600a4251808d00f2000c01e8023071e11dc03985d10212193434290310a9e003c232801b05a60654112800d07020e541838b0314e602245dd4029811a01e42e7853908ed009e1b580290612023400480270c5201e41c780bb26a20dec1bb8591049e394c24e8041080643d481184768053182c004925b011a014c026836b017600041ca824d05a61d245b4402785d233042734009800600f4011808d06120e3c1e1828f0bb60b04811803900f2173c89884450876440407689f30f420e54318914f04aa182c2238f9d06220024029804d089a116c01382d316de09342b140278842062402d40098c1626f403481a703320b2c0328215039200243a4855500b5008e6ca838f0d0a0234184802311ea08dc01380d10f41008e6ca8029005a4d4401a802308ee192c21685d0806b00a49408241047e1324011c08d00460dec18480350a6633042fd8ea4806b034401d402980524d44016c00b06d500a61c7800323a611946ca877680470e3c6ca80cb0d1e02ec125808d06124a0400182990a02010c0a68fa713a20e8482886310046189c91880550b820a0c014810508ee173c1208ae9106e014c35580aa80533e4c3ba82490a65009e1848c370bb500761b3809a8023000c3348021002a08ac6e28d9d076e11fc96488910c3e3eac0028021000608c42808011096601fc2be869f077e079402283671bba0b4c5da809480230014001850100420354069801d0b9a10048e6906b004e0044910816b06de315a013c021008a0c646ce83b70ca2149c64a401d81a6035400280030a0200845cb800f04be0a3471c8013003a09747f0897515722b545568aa30cee12dc1b2401d8a020dbc75d4013837e014c5308a6b1c9a022c041400580a200d400280210006134c0138029067e0164318860b002600b400e8509010900b6121804f0a122ba2009c687002614ec0234029800a009c001800f0ba21424325863709d20dbc0f640278042001469084d300a200d400184150b9e003c1698077004e4a5c12e90cb232a3b3c01486311c263eac3cf860b008e02c434f402789a6105420985cf001e009c16985cb0812348400180910baa3e0c305806d005a21ec4f8406d85a6027405080a516722e8c11c806c814b02942df8b2e814b108c2a040a1811639347a04091801e38e416984090052091492d809112ea027671c8ab915962b5433b853f08823d5a048c02500a62c6c5518b6305ee09bc29f81248053003c204802900a62c6c5518c7505ee08e41b38e5113f20294161402980522ae45358b2f04720bdc72a4029884605145408a3f14f214fc7ab86770eda2b32013c2d30b9e00a40508027013a033c4718887113a240405380910846102c606407780061422028c035000a0084001862b1a4207fc346869d0d3616042a284c312060dcc2984047889a009431d8d7d005a0b4a01ac00509a6008433480450c8e000c71c8d21006a1514298856f241e154434b840d06ce0b4c0238001009601440458423049a2b9a028cbf51bb220c4573853f0f5d00d601080051a421914269866906ce01143238003006a0b4c334860b0d261e7c01680470002108c0288f00806b134c1b3804505a6000c2ea80310b9e20642008637008e000442e8051019a11942b381710d521764780403185a600c472d8efb1e12326c04585d904da00044198ec880630b4c0d782c3132a108c72c8c9904d209b400088331d8d00b62268b6b0b7601da002c003000a191c32784c30061001601685cf001e001496b80b5034200d434184dd04560dac5f58c56806b000c01a80b5805a138c953402d9afe000c0628021005a187c35b80b4817b131488d40b58e321924476402d8042000c06286b7075622ca010c003109a008401680b5055900b60108deb144e1a942e085d1017a4274484845280431a942e08021005a1742010cdeb144e3494010402d87aa0d0c010c50700062134061861906ce1a947ad80011bd63e74016802105a500b601686a501863d6c6f58f9d0c320d9c0008eff1e22176400340c581ca03a41d88621250902fe1c6818d0696151c12c40b9a0d64b5c2e840b78ce61f8c3da8c530cf2016a004c0092075029e070825e81470e2c8c68a108103000c1c5868501e2020204dc04705a5025e5bc80031746025c5ce80a70899025e6ca8a10812b0ffc023408d8756002c14c40898c0a022203ac5570aca2bda036c2f70846393a009c05b0026) (ReplayFast.packedGroup 5 0x412c0138009002a357c0ca81e301ce11941d4842f15b201a44da8199044a0cc403a4027808a000c000800500f2003c6bf83890b9e173489a92b50a12027a012c0450002001403c8003061a394c31881131afe4c0c9538395044a021c400400980020024405801900f100260018a151436002400c805b002a41e43f1873d013225844e283491415002600480450ce61f8c0008011159225843da86051431002600480031429002650d800d00b6002403d8a18801301ac01280031c0e2c0c004854f254d00260048ac3043200145df805f14e50096006805b001e08cc0048d01000625843078a86802b000c00a80250a6a3dec4678024802b00a40128015119d00960138029000200941a786728053009c01286730fca00a400c800300f2233c5664029803201e400089be804f000c4fc8027000200540618078804f2b9c0138b5d004a000c5b1853700022a8c029860900bd009e6d089f88047006400d80218002004200fc6730fc606fc3da867b1acd006e00680448017000c0058669001a011400cc0010041002e0008021002a002c049400d8012002c185801f06d5002e1d58036800300240068013000e020440c8367008a00040058d950c01002e00980070102003440c800906ce011416980010016000c0258061003a16ec00c824d0626096c029401995ce112c079400b9502015c5884007802600342e785cd047e0904001838b0016006460983190996008c0038345115a1d9c5fc82a90055001e001800d00260e2c00580190632304c120823f0046132403c80090b9e006c31484651e9a240c299850118ba001a011c06702fa2cf200dcb8b2262232a00cc00d002600242e7823f00f20e2c2688018801700342e7823f00f20e2c26880130012006400580d701a60354067838b00f2002400685cf0b9a090418c84350036008c15880b3204604244068fad1b1e357c7b0802f0e1a0302011c01b0016035c067843500264174001807907161424011854f0d09008e00685cd048208fc2e7844f017a1c3420d401b801a08fc2e7807907161344004831d25c1002e00685cf047e01e41c584d100260024001913100160364073846520ba03341da818f011e30a427f400b801a01e42e7823f071613440098009001600661b380450035002e006807922620064005838b002600240018c1301d615fc59e8023055218bc6c783c10941008e00680130006304c11f857f167a0cac0048079041a412c2e7838b09a2008c89e86850a9e113c05e84ff00ee13a4094836f0dc1008e318800b801a173c03c838b00260024001862b0c520b44729868516b6412c106854f0db212740058509007e)) (q (ReplayFast.packedGroup 4 0x265088007804601e40038013002d001e0088009047219cc3f187e50e7a0c8c31e8003000e06fc56640078006002400882390ce61f8c39e8329027630840079003002e2d1400a85c1000e031c84e805d009e009c1874007802e01ac00340098006003c1198017003224843f1873d065224d41198017003224843f1873d065204ec8018b451842005400c90030b82031c004857f213a105402780270331005e00d80170002182423a401b804601e200bc0230006004400b801f0ce61f8c39e80b70f6a314c6ca801a803f37e40df40178006003c119801f1ace005c4b0401b8c7a19dc7178ad68023000401480250022006a014c019004b009403c89b8804b00043438079004a162c3a6860f134500960128003136100960018001147a19cc3f1873d001e08cc30483291ace04ec05f88ea8013002456285571565001e0018025004601e400380010ce61fa43de87e30e7a06fc0118b93189a00a44ed88e1139500a630389a3139e27243ec89ba800f003c2e7800f0b820094011800720062d1400180150a0202e41b58980804b00540008005004a17040079003168a00a495a87d3213a088c63d80c68053173c80185c10be2031c84e804f004e0dac20140278c5209948fc4025808a000c000800500f2003c6bf92a70b9e20642009003004a) (q (ReplayFast.packedGroup 2 0x2c004800b000e0014001801100250016002800e800f14d48ee80068023006c176400d8c120044005c00500f1001e0018016800b0054010800d0002000c00c8367000a002c5998263000e08c42808d2e803712a400a4007800e007200cc00705a5005e0038b8c8027001c5114011800e2732007c0071461) (ReplayFast.packedGroup 0 0x1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35367 : (runProg 6 (evenMask 217) (s35367,get4 s35367 0) p35367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h38 h44 h64 h76 h84 h90 h93 h102 h107 h114 h116 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R Z5014 u14 14),Z799,Z799⟩,⟨(R u65 Z1701 65),(R Z6675 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7322 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z164,(R Z4176 u84 84),Z164,Z164⟩,⟨(R u93 Z1054 93),(R (R Z5188 u84 84) u124 124),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7584 u44 44),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4616 u107 107) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,Z5484,Z1210,Z1210⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z6912,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,⟨Z3449,(R Z7751 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4864 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5766 u124 124),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R Z2449 u107 107),Z7146,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3982 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z5038 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z6731,Z1771,Z1771⟩,⟨(R u120 Z2860 120),(R Z7440 u44 44),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4321 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5254 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,(R Z6845 u28 28),Z2024,Z2024⟩,⟨(R (R Z3261 u125 125) u128 128),Z7613,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4702 u115 115) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5610,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2325,Z6985,Z2325,Z2325⟩,⟨Z3519,(R Z7787 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z685,(R (R Z4903 u76 76) u124 124),Z685,Z685⟩,⟨Z1578,(R Z5798 u107 107),Z1578,Z1578⟩,⟨Z2485,Z7185,Z2485,Z2485⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4046 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u114 Z909 114),(R Z5072 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6750,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2947 57),(R Z7485 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4423 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u118 118),Z5288,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2099 57),Z6868,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,Z7668,Z3353,Z3353⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4747 u14 14) u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1372,(R Z5664 u100 100),Z1372,Z1372⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z7033 u44 44),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3568,(R Z7823 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z705,(R Z4927 u14 14),Z705,Z705⟩,⟨Z1604,(R (R Z5845 u115 115) u124 124),Z1604,Z1604⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7211 u44 44),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4114 u14 14) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5155 u84 84) u124 124),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u38 Z1931 38),(R Z6783 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z3031 57),(R Z7528 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4507 u100 100) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5446 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6892,Z2177,Z2177⟩,⟨Z3413,(R Z7714 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z514,(R Z4809 u76 76),Z514,Z514⟩,⟨Z1392,(R Z5689 u100 100),Z1392,Z1392⟩,⟨Z2411,Z7090,Z2411,Z2411⟩,Z3644⟩,⟨⟨(R u71 Z745 71),(R Z4981 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u128 128),(R Z6155 u44 44),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2637 u52 52),(R Z7256 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z806 u76 76),(R Z5020 u14 14),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7379 u44 44),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4195,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u93 Z1064 93),Z5215,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1996 7),(R Z6819 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z7591 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z364 71),(R Z4631 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1223 120),(R Z5492 u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),Z6925,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u124 124)⟩,⟨Z3472,(R Z7758 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4874 u76 76) u107 107) u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5772 u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2453 u107 107),Z7153,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4003 u76 76) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5049 u14 14) u115 115) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6735,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z7449 u28 28) u44 44),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z268 u14 14),Z4331,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨(R u38 Z2041 38),Z6851,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3321,Z7624,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z4707 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5616,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z6994 u28 28),Z2336,Z2336⟩,⟨Z3525,Z7797,Z3525,Z3525⟩⟩,⟨⟨Z690,(R (R (R Z4909 u14 14) u84 84) u100 100),Z690,Z690⟩,⟨(R u93 Z1582 93),(R (R Z5810 u107 107) u115 115),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2493,(R Z7192 u28 28),Z2493,Z2493⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4063 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z922,(R Z5098 u84 84),Z922,Z922⟩,⟨(R u38 Z1874 38),Z6756,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2957 121),(R Z7502 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4442,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5294,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6875,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7691 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4760 u76 76) u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,(R Z5671 u100 100),Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z7048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,(R Z7829 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4932 u14 14) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5864 u115 115) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7223 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4122 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R (R (R Z5160 u84 84) u107 107) u115 115),Z973,Z973⟩,⟨(R u38 Z1939 38),Z6787,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z3057 121),(R Z7535 u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4558,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5453 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2186 u122 122),Z6896,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3425,(R Z7729 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),(R Z4830 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5701 u100 100) u115 115),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2423,Z7102,Z2423,Z2423⟩,Z3651⟩,⟨⟨(R u71 Z751 71),(R (R Z4989 u14 14) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u128 128),(R Z6311 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2732,Z7266,Z2732,Z2732⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z810 u76 76),(R (R (R Z5027 u14 14) u107 107) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1730 38),Z6719,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2848 u56 56),Z7415,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4218 u107 107),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1077,(R Z5238 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2012 71),Z6834,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3235 u64 64),(R Z7596 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4646,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5504 u124 124),Z1235,Z1235⟩,⟨Z2310,(R Z6955 u44 44),Z2310,Z2310⟩,⟨Z3501,(R (R Z7765 u28 28) u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4881 u76 76) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 Z1542 126),(R Z5782 u115 115),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7158,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4018 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R Z5056 u14 14) u124 124),Z859,Z859⟩,⟨(R (R Z1814 u100 100) u115 115),Z6740,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7463,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z294,Z4342,Z294,Z294⟩,⟨Z1108,(R Z5277 u107 107),Z1108,Z1108⟩,⟨(R u120 Z2076 120),Z6857,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3328,(R Z7639 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z427 65),(R Z4731 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z5625,Z1358,Z1358⟩,⟨(R Z2346 u125 125),(R Z6998 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3545,(R Z7808 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z695,(R (R Z4914 u14 14) u84 84),Z695,Z695⟩,⟨Z1588,Z5819,Z1588,Z1588⟩,⟨(R Z2503 u128 128),Z7197,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4082 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R (R (R Z5129 u84 84) u100 100) u107 107),Z935,Z935⟩,⟨Z1914,Z6761,Z1914,Z1914⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7516,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4478 u100 100) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z5305 u115 115) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6884,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3378,(R Z7696 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4766 u76 76) u84 84) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1384,(R (R Z5676 u100 100) u107 107),Z1384,Z1384⟩,⟨Z2401,(R Z7072 u28 28),Z2401,Z2401⟩,⟨Z3611,(R Z7843 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z722 7),(R Z4953 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,Z5955,Z1634,Z1634⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7241,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3824⟩⟩,⟨⟨⟨Z141,(R (R Z4143 u84 84) u100 100),Z141,Z141⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5168 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1948 38),Z6794,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7548 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4583 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5471 u124 124),Z1182,Z1182⟩,⟨Z2202,Z6902,Z2202,Z2202⟩,⟨Z3434,(R Z7742 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4839 u76 76) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1475 93),(R Z5753 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2429,Z7121,Z2429,Z2429⟩,Z3658⟩,⟨⟨(R Z779 u14 14),(R (R Z4994 u14 14) u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1674 1),(R Z6455 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2743,Z7273,Z2743,Z2743⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3955 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5032 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6724,Z1765,Z1765⟩,⟨(R u120 Z2853 120),Z7420,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4240,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R (R Z5249 u100 100) u107 107),Z1086,Z1086⟩,⟨(R u71 Z2019 71),(R Z6841 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3257,Z7605,Z3257,Z3257⟩⟩,⟨⟨Z387,(R Z4666 u124 124),Z387,Z387⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5591 u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2319,(R Z6972 u28 28),Z2319,Z2319⟩,⟨Z3508,(R Z7772 u44 44),Z3508,Z3508⟩⟩,⟨⟨Z680,(R Z4888 u76 76),Z680,Z680⟩,⟨Z1562,(R (R Z5791 u107 107) u115 115),Z1562,Z1562⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7167 u44 44),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4036 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z875 26),(R (R Z5064 u84 84) u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1822,(R Z6744 u44 44),Z1822,Z1822⟩,⟨(R u57 Z2941 57),(R Z7470 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4363 u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1116,(R (R Z5283 u107 107) u124 124),Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6863,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R (R Z7648 u28 28) u44 44),Z3339,Z3339⟩⟩,⟨⟨Z436,(R (R (R Z4739 u14 14) u76 76) u100 100),Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5636 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),(R Z7018 u44 44),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3550,(R Z7814 u44 44),Z3550,Z3550⟩⟩,⟨⟨Z701,(R (R Z4920 u14 14) u84 84),Z701,Z701⟩,⟨(R u93 Z1594 93),(R (R Z5830 u115 115) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2507,Z7204,Z2507,Z2507⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4092 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R (R Z5137 u84 84) u100 100),Z943,Z943⟩,⟨(R Z1922 u102 102),Z6774,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z3021 57),(R Z7524 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4495 u100 100) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5433,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6888,Z2164,Z2164⟩,⟨Z3386,(R Z7708 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z497,(R Z4780 u76 76),Z497,Z497⟩,⟨Z1388,(R (R Z5682 u100 100) u115 115),Z1388,Z1388⟩,⟨Z2405,(R Z7078 u44 44),Z2405,Z2405⟩,Z3616⟩,⟨⟨(R u71 Z736 71),(R (R Z4961 u14 14) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,Z6011,Z1643,Z1643⟩,⟨Z2632,(R Z7250 u28 28),Z2632,Z2632⟩,Z3835⟩⟩,⟨⟨⟨Z159,(R Z4158 u84 84),Z159,Z159⟩,⟨Z1046,(R (R Z5176 u84 84) u124 124),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6801,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7563 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4602 u107 107) u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,(R (R Z5476 u107 107) u115 115),Z1203,Z1203⟩,⟨(R Z2210 u44 44),(R Z6907 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3443,(R Z7747 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z557,(R (R (R Z4844 u76 76) u100 100) u115 115),Z557,Z557⟩,⟨(R u93 Z1485 93),(R (R Z5759 u107 107) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2437,(R (R Z7133 u28 28) u44 44),Z2437,Z2437⟩,Z3672⟩,⟨⟨Z787,(R (R (R Z5000 u14 14) u100 100) u124 124),Z787,Z787⟩,⟨(R u65 Z1694 65),(R Z6559 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2758,(R Z7283 u44 44),Z2758,Z2758⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,(R (R Z5016 u14 14) u115 115),Z800,Z800⟩,⟨(R u65 Z1703 65),(R Z6699 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7355 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z165,(R (R Z4182 u84 84) u124 124),Z165,Z165⟩,⟨Z1056,(R (R Z5192 u84 84) u124 124),Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z6813,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R Z7588 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4618 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R Z5486 u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6913 u44 44),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3469,(R Z7753 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4866 u76 76) u124 124),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5767,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2450 u107 107),Z7147,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3990 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R (R Z5040 u14 14) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6732,Z1773,Z1773⟩,⟨Z2865,(R Z7445 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5256 u100 100) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,(R Z6847 u28 28),Z2030,Z2030⟩,⟨Z3317,(R Z7614 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4703 u115 115) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5612 u115 115),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,(R Z6988 u44 44),Z2330,Z2330⟩,⟨Z3521,(R Z7791 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z686,(R (R Z4904 u14 14) u84 84),Z686,Z686⟩,⟨(R Z1579 u29 29),(R (R Z5800 u107 107) u124 124),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2487,Z7188,Z2487,Z2487⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4050 u14 14) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5090 u84 84) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6751,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7491 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z4431,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1127 u118 118),(R Z5290 u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2115 121),Z6869,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,(R Z7688 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4749 u14 14) u76 76) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1373,(R (R Z5667 u100 100) u115 115),Z1373,Z1373⟩,⟨(R u126 Z2377 126),(R Z7043 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3570,Z7824,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4928 u14 14) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5848 u124 124),Z1606,Z1606⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7217 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4115 u14 14) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5156 u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u38 Z1933 38),Z6784,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z3032 57),(R Z7530 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4508 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5447 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z6893,Z2180,Z2180⟩,⟨Z3417,Z7715,Z3417,Z3417⟩⟩,⟨⟨Z515,(R (R Z4811 u76 76) u124 124),Z515,Z515⟩,⟨Z1393,(R (R Z5691 u100 100) u124 124),Z1393,Z1393⟩,⟨Z2412,(R Z7097 u28 28),Z2412,Z2412⟩,Z3645⟩,⟨⟨(R u71 Z746 71),(R (R Z4982 u14 14) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),(R Z6195 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2638 u52 52),Z7258,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z807 u76 76),(R (R Z5021 u14 14) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u38 Z1713 38),Z6716,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨Z2825,(R Z7392 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4203,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1067 93),Z5218,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1997 7),(R Z6829 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3232 u64 64),(R Z7592 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4641 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1224 120),Z5493,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6926,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3475,(R (R Z7759 u28 28) u44 44),Z3475,Z3475⟩⟩,⟨⟨Z632,(R (R Z4875 u76 76) u107 107),Z632,Z632⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5773,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2454,(R Z7154 u44 44),Z2454,Z2454⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4010 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z5050 u14 14) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,Z6737,Z1790,Z1790⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7450 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z285,(R Z4334 u107 107),Z285,Z285⟩,⟨Z1104,Z5273,Z1104,Z1104⟩,⟨Z2048,(R Z6852 u44 44),Z2048,Z2048⟩,⟨Z3322,(R Z7627 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R Z4715 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5617 u107 107),Z1341,Z1341⟩,⟨(R Z2342 u125 125),(R Z6995 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3528,(R Z7799 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z691,(R (R Z4911 u14 14) u84 84),Z691,Z691⟩,⟨(R u93 Z1583 93),(R (R Z5812 u107 107) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2495,Z7193,Z2495,Z2495⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4071 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z924,(R (R Z5100 u84 84) u124 124),Z924,Z924⟩,⟨(R u38 Z1879 38),Z6757,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2961 121),(R Z7508 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4462 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5296 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6877,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7692 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4761 u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1377,(R (R Z5672 u100 100) u107 107),Z1377,Z1377⟩,⟨(R u126 Z2390 126),(R Z7049 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3606,Z7831,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z716 7),(R Z4933 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5865 u115 115),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7227,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R (R Z5163 u84 84) u107 107) u124 124),Z976,Z976⟩,⟨(R u38 Z1940 38),Z6788,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R (R Z3069 u107 107) u115 115) u124 124),Z7536,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z3069 u107 107) u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z333 71),Z4562,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z5466,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2187 u122 122),(R Z6897 u44 44),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3427,(R Z7734 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4831 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5703 u100 100) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2425,(R Z7103 u44 44),Z2425,Z2425⟩,Z3653⟩,⟨⟨Z758,(R Z4990 u14 14),Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z6335 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z7267,Z2735,Z2735⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z5028 u14 14) u107 107),Z811,Z811⟩,⟨(R u114 Z1746 114),Z6720,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2849 u56 56),Z7416,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z194,Z4223,Z194,Z194⟩,⟨Z1079,Z5239,Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z6835 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3254,Z7598,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z369 71),(R Z4654 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5508 u124 124),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2313,(R Z6961 u28 28),Z2313,Z2313⟩,⟨Z3503,(R Z7767 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z644 93),(R Z4882 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1546 126),(R Z5784 u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7163 u44 44),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4022 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R Z5060 u84 84),Z864,Z864⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z6741,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z2938 57),(R Z7464 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4350 u115 115),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1110,(R Z5278 u107 107),Z1110,Z1110⟩,⟨(R (R Z2078 u100 100) u102 102),Z6858,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3331,(R Z7644 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1359,Z5628,Z1359,Z1359⟩,⟨(R Z2347 u125 125),(R Z7005 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3546,Z7809,Z3546,Z3546⟩⟩,⟨⟨Z696,(R (R (R Z4916 u14 14) u84 84) u115 115),Z696,Z696⟩,⟨(R u93 Z1590 93),(R Z5821 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2504 u128 128),(R Z7198 u44 44),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4084 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R (R Z5131 u84 84) u100 100),Z938,Z938⟩,⟨(R Z1919 u102 102),Z6764,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,Z7517,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R Z4482 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5306 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6885,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3382,Z7698,Z3382,Z3382⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4767 u76 76) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1385,(R (R (R Z5678 u100 100) u107 107) u124 124),Z1385,Z1385⟩,⟨Z2402,Z7074,Z2402,Z2402⟩,⟨Z3612,(R Z7845 u44 44),Z3612,Z3612⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4954 u14 14) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5959,Z1637,Z1637⟩,⟨Z2625,Z7243,Z2625,Z2625⟩,Z3825⟩⟩,⟨⟨⟨Z155,(R (R Z4144 u84 84) u100 100),Z155,Z155⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5170 u84 84) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1949 38),Z6795,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7557 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4586,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1183,Z5472,Z1183,Z1183⟩,⟨Z2204,Z6903,Z2204,Z2204⟩,⟨Z3437,(R Z7743 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z547,(R (R (R Z4840 u76 76) u100 100) u107 107),Z547,Z547⟩,⟨(R u93 Z1476 93),(R Z5754 u107 107),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2430,(R Z7124 u44 44),Z2430,Z2430⟩,Z3663⟩,⟨⟨(R Z780 u14 14),(R (R Z4995 u14 14) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1675 1),(R Z6535 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2744,(R Z7274 u44 44),Z2744,Z2744⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R (R Z5034 u14 14) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,Z6725,Z1767,Z1767⟩,⟨(R u120 Z2854 120),(R Z7434 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4247 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5250 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z6842 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7607,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4667 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R (R Z5596 u100 100) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2320,Z6976,Z2320,Z2320⟩,⟨Z3510,Z7777,Z3510,Z3510⟩⟩,⟨⟨Z681,(R (R (R Z4896 u76 76) u115 115) u124 124),Z681,Z681⟩,⟨Z1563,(R Z5792 u107 107),Z1563,Z1563⟩,⟨Z2481,Z7173,Z2481,Z2481⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4042 u76 76) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z878 26),(R Z5065 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1825,Z6745,Z1825,Z1825⟩,⟨(R u57 Z2943 57),Z7471,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4364 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1119,(R Z5284 u107 107),Z1119,Z1119⟩,⟨(R u57 Z2091 57),Z6864,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3341,(R Z7649 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z4741 u14 14) u76 76),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5643 u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7024,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3563,Z7818,Z3563,Z3563⟩⟩,⟨⟨Z702,(R Z4922 u14 14),Z702,Z702⟩,⟨(R u93 Z1595 93),(R Z5833 u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2518 57),(R Z7205 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4094 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,(R Z5149 u84 84),Z954,Z954⟩,⟨Z1923,Z6779,Z1923,Z1923⟩,⟨(R u57 Z3022 57),(R Z7525 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4498 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5439,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2166,Z6889,Z2166,Z2166⟩,⟨Z3388,Z7709,Z3388,Z3388⟩⟩,⟨⟨Z499,(R (R Z4782 u76 76) u124 124),Z499,Z499⟩,⟨Z1389,(R Z5683 u100 100),Z1389,Z1389⟩,⟨Z2406,Z7079,Z2406,Z2406⟩,Z3619⟩,⟨⟨(R u71 Z739 71),(R Z4962 u14 14),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1644,(R Z6015 u44 44),Z1644,Z1644⟩,⟨Z2633,(R Z7252 u28 28),Z2633,Z2633⟩,Z3837⟩⟩,⟨⟨⟨Z161,(R Z4162 u84 84),Z161,Z161⟩,⟨(R Z1049 u29 29),(R Z5177 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),(R Z6802 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z3181 62),(R Z7568 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4603 u107 107) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u56 56),(R (R Z5479 u107 107) u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2212 u44 44),Z6909,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3445,(R Z7748 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4845 u76 76) u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5760 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2441,Z7138,Z2441,Z2441⟩,Z3675⟩,⟨⟨Z788,(R (R Z5001 u14 14) u100 100),Z788,Z788⟩,⟨(R u65 Z1695 65),(R Z6587 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,Z7284,Z2761,Z2761⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,(R Z5017 u14 14),Z804,Z804⟩,⟨(R u65 Z1704 65),Z6713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z7358 u28 28) u44 44),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨Z166,(R (R Z4183 u84 84) u124 124),Z166,Z166⟩,⟨(R u93 Z1058 93),(R Z5210 u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1993 7),(R Z6814 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z7589 u28 28),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4619 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1217 120),Z5487,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6919,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3470,(R Z7754 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4868 u76 76) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5769 u115 115),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2451,(R Z7148 u44 44),Z2451,Z2451⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3998 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),(R Z5041 u14 14),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,Z6733,Z1779,Z1779⟩,⟨Z2866,(R Z7446 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z247,(R Z4323 u100 100),Z247,Z247⟩,⟨(R Z1101 u30 30),(R Z5257 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z2031 38),Z6848,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4704 u115 115) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5613,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,(R Z6992 u28 28),Z2332,Z2332⟩,⟨Z3522,(R Z7793 u44 44),Z3522,Z3522⟩⟩,⟨⟨Z687,(R (R Z4906 u14 14) u84 84),Z687,Z687⟩,⟨(R u93 Z1580 93),(R Z5801 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2489,Z7189,Z2489,Z2489⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4055 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z5095 u84 84),Z917,Z917⟩,⟨(R (R Z1844 u44 44) u52 52),Z6753,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2955 121),Z7494,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4434 u107 107),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1128 u118 118),Z5291,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2117 121),(R Z6870 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,(R Z7689 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z473,(R (R Z4750 u14 14) u76 76),Z473,Z473⟩,⟨Z1374,(R Z5668 u100 100),Z1374,Z1374⟩,⟨(R u126 Z2380 126),Z7045,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,Z7826,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z710 7),(R Z4929 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5849,Z1614,Z1614⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7220,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4116 u14 14) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u115 115),(R (R Z5157 u84 84) u107 107),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u38 Z1936 38),Z6785,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z3033 57),Z7532,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4510 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5450 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2183 u122 122),Z6894,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3422,(R Z7723 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z518,(R (R Z4826 u76 76) u100 100),Z518,Z518⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5692 u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2413,Z7099,Z2413,Z2413⟩,Z3647⟩,⟨⟨(R u71 Z748 71),(R (R Z4986 u14 14) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1656 u128 128),(R Z6219 u44 44),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2719,Z7262,Z2719,Z2719⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3895 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z808,(R (R Z5022 u14 14) u107 107),Z808,Z808⟩,⟨(R u38 Z1717 38),Z6717,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨Z2836,Z7404,Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4206 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1072,(R Z5220 u124 124),Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z6831,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3233 u64 64),(R (R Z7593 u28 28) u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4642 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1228 120),(R (R Z5501 u115 115) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2295,Z6931,Z2295,Z2295⟩,⟨Z3498,(R Z7760 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z635 93),(R Z4876 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5779 u115 115),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2458,Z7155,Z2458,Z2458⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4014 u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z5052 u14 14) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z6738 u28 28),Z1791,Z1791⟩,⟨(R u120 Z2914 120),(R Z7457 u44 44),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z287,Z4338,Z287,Z287⟩,⟨Z1105,(R Z5275 u124 124),Z1105,Z1105⟩,⟨(R Z2055 u56 56),Z6853,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3323,(R Z7629 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),(R Z4716 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,(R Z5618 u107 107),Z1352,Z1352⟩,⟨(R Z2344 u125 125),(R Z6996 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3531,Z7800,Z3531,Z3531⟩⟩,⟨⟨Z692,(R (R (R Z4912 u14 14) u84 84) u107 107),Z692,Z692⟩,⟨Z1585,(R Z5813 u107 107),Z1585,Z1585⟩,⟨Z2498,Z7194,Z2498,Z2498⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4074 u14 14) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z926,(R Z5123 u84 84),Z926,Z926⟩,⟨Z1897,Z6759,Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z7512 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4463 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z5297,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),(R Z6878 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,(R (R Z7693 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4763 u76 76) u84 84) u115 115),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1379,(R (R Z5673 u100 100) u107 107),Z1379,Z1379⟩,⟨(R u126 Z2393 126),Z7050,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,Z7834,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4935 u14 14) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5868 u115 115) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u114 Z2590 114) 116),(R Z7228 u28 28),(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R Z5165 u84 84),Z982,Z982⟩,⟨(R u38 Z1945 38),(R Z6789 u44 44),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7546,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4570 u115 115),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5468 u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2188 u122 122),Z6898,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3428,(R (R Z7737 u28 28) u44 44),Z3428,Z3428⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4834 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5704 u100 100),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2426,(R Z7118 u28 28),Z2426,Z2426⟩,Z3654⟩,⟨⟨Z777,(R (R Z4992 u14 14) u100 100),Z777,Z777⟩,⟨(R u1 Z1666 1),(R Z6411 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2740,(R Z7268 u44 44),Z2740,Z2740⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3939 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z5029 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1758 114),(R Z6721 u28 28),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2850 u56 56),Z7418,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4226,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1080,(R Z5242 u115 115),Z1080,Z1080⟩,⟨(R u71 Z2016 71),(R Z6839 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3255,(R Z7601 u44 44),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z370 71),(R Z4655 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5589 u100 100) u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2316,Z6964,Z2316,Z2316⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩,⟨⟨Z647,(R Z4885 u76 76),Z647,Z647⟩,⟨Z1553,Z5785,Z1553,Z1553⟩,⟨(R Z2478 u64 64),Z7164,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3719⟩⟩,⟨⟨⟨Z35,(R (R Z4030 u76 76) u115 115),Z35,Z35⟩,⟨(R u26 Z866 26),(R (R Z5061 u84 84) u100 100),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z6742,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R u57 Z2939 57),Z7465,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4351 u115 115),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,(R (R Z5280 u107 107) u115 115),Z1113,Z1113⟩,⟨Z2083,(R Z6859 u44 44),Z2083,Z2083⟩,⟨Z3333,(R Z7645 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4734 u14 14) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1361,(R Z5630 u124 124),Z1361,Z1361⟩,⟨Z2348,Z7011,Z2348,Z2348⟩,⟨Z3547,Z7811,Z3547,Z3547⟩⟩,⟨⟨Z699,(R (R Z4917 u14 14) u84 84),Z699,Z699⟩,⟨(R u93 Z1591 93),Z5822,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2505 u128 128),Z7199,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4086 u14 14) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R (R Z5134 u84 84) u100 100),Z940,Z940⟩,⟨(R Z1920 u102 102),Z6771,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3019 57),(R Z7518 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4486 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5308 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u58 58),Z6886,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3384,Z7705,Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4771 u76 76),Z493,Z493⟩,⟨Z1386,(R (R Z5679 u100 100) u107 107),Z1386,Z1386⟩,⟨Z2403,Z7075,Z2403,Z2403⟩,Z3613⟩,⟨⟨(R u7 Z725 7),(R Z4956 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z5963,Z1638,Z1638⟩,⟨Z2626,(R Z7244 u44 44),Z2626,Z2626⟩,Z3830⟩⟩,⟨⟨⟨Z156,(R Z4150 u84 84),Z156,Z156⟩,⟨Z1023,(R Z5171 u84 84),Z1023,Z1023⟩,⟨(R u38 Z1950 38),(R Z6796 u28 28),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7558,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4590 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,(R Z5473 u107 107),Z1187,Z1187⟩,⟨Z2207,Z6905,Z2207,Z2207⟩,⟨Z3439,(R (R Z7744 u28 28) u44 44),Z3439,Z3439⟩⟩,⟨⟨Z548,(R (R Z4841 u76 76) u100 100),Z548,Z548⟩,⟨(R u93 Z1481 93),(R (R Z5756 u107 107) u115 115),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2431,(R Z7130 u28 28),Z2431,Z2431⟩,Z3666⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4997 u14 14) u100 100) u115 115),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1689 65),(R Z6543 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2745,Z7275,Z2745,Z2745⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3974 u14 14) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z5035 u14 14),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,Z6726,Z1768,Z1768⟩,⟨(R u120 Z2855 120),Z7436,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4248 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R Z5251 u100 100),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z6843 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7608 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4670,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5608 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2321,(R Z6978 u44 44),Z2321,Z2321⟩,⟨Z3512,(R Z7778 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z682,(R (R Z4899 u76 76) u124 124),Z682,Z682⟩,⟨(R Z1574 u29 29),(R (R Z5794 u107 107) u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2482,Z7181,Z2482,Z2482⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4043 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z881 26),(R Z5066 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1831,Z6747,Z1831,Z1831⟩,⟨(R u57 Z2944 57),(R Z7479 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4366,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1124 u118 118),Z5285,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2093 57),(R Z6865 u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,Z7662,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1368,(R (R Z5645 u115 115) u124 124),Z1368,Z1368⟩,⟨(R u62 Z2360 62),(R Z7027 u44 44),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3564,(R Z7819 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z703,(R Z4924 u14 14),Z703,Z703⟩,⟨Z1597,Z5834,Z1597,Z1597⟩,⟨(R u57 Z2524 57),Z7208,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4103 u14 14) u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R Z5150 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1925 38),Z6780,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3029 57),(R Z7526 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4505 u100 100) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5441 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,Z6890,Z2173,Z2173⟩,⟨Z3390,Z7712,Z3390,Z3390⟩⟩,⟨⟨Z500,(R (R Z4801 u76 76) u100 100),Z500,Z500⟩,⟨Z1390,(R (R Z5685 u100 100) u124 124),Z1390,Z1390⟩,⟨Z2407,Z7084,Z2407,Z2407⟩,Z3620⟩,⟨⟨(R u71 Z740 71),(R (R Z4964 u14 14) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1646,Z6031,Z1646,Z1646⟩,⟨(R Z2634 u52 52),(R (R Z7253 u28 28) u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3840⟩⟩,⟨⟨⟨Z162,(R (R Z4170 u84 84) u115 115),Z162,Z162⟩,⟨(R u93 Z1051 93),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),(R Z6808 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z3182 62),(R Z7578 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4614 u107 107) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),Z5481,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2213 u44 44),Z6910,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3446,(R Z7749 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4847 u76 76) u100 100) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1490 93),Z5761,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2443,Z7140,Z2443,Z2443⟩,Z3677⟩,⟨⟨Z794,(R (R Z5012 u14 14) u107 107),Z794,Z794⟩,⟨(R u65 Z1698 65),Z6619,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7287 u44 44),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z805 u76 76),(R (R Z5019 u14 14) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1706,Z6714,Z1706,Z1706⟩,⟨(R u62 Z2781 62),(R Z7373 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4184 u84 84) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1060 93),Z5214,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1995 7),Z6818,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R Z7590 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z363 71),(R Z4630 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z5489 u115 115),Z1222,Z1222⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),Z6920,(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u107 107) u124 124)⟩,⟨Z3471,(R (R Z7755 u28 28) u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4869 u76 76) u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5770,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2452 u107 107),Z7152,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4002 u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z5047 u14 14) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6734,Z1787,Z1787⟩,⟨(R Z2877 u115 115),(R Z7448 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u38 Z263 38),Z4330,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1102 u30 30),Z5269,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2035,Z6849,Z2035,Z2035⟩,⟨Z3319,(R Z7623 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),(R Z4706 u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5615 u124 124),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2334,(R Z6993 u28 28),Z2334,Z2334⟩,⟨Z3524,Z7795,Z3524,Z3524⟩⟩,⟨⟨Z689,(R (R Z4908 u14 14) u84 84),Z689,Z689⟩,⟨(R u93 Z1581 93),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2491,Z7191,Z2491,Z2491⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z921,(R (R Z5097 u84 84) u115 115),Z921,Z921⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z7497 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4439,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5293 u115 115),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6874 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,(R Z7690 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z484,(R (R Z4758 u76 76) u84 84),Z484,Z484⟩,⟨Z1375,(R (R Z5670 u100 100) u124 124),Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z7046,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,(R Z7827 u44 44),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R Z4930 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5852 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z7222,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4118 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z5158 u84 84) u107 107),Z971,Z971⟩,⟨(R u38 Z1937 38),Z6786,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3034 57),Z7534,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4554 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z5452 u100 100) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2185 u122 122),Z6895,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3424,(R Z7727 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z519,(R (R Z4829 u76 76) u107 107),Z519,Z519⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5700 u100 100) u115 115) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2418,Z7100,Z2418,Z2418⟩,Z3649⟩,⟨⟨(R u71 Z749 71),(R Z4987 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u128 128),(R Z6255 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2722,Z7265,Z2722,Z2722⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3899 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R (R Z5025 u14 14) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u38 Z1723 38),Z6718,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2840,(R Z7413 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4215,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1076,(R Z5235 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6832,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3234 u64 64),(R Z7594 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4643 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),(R Z5502 u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2304,Z6939,Z2304,Z2304⟩,⟨Z3500,(R (R Z7763 u28 28) u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z637 93),(R Z4879 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u126 Z1541 126),(R (R Z5781 u115 115) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,Z7157,Z2463,Z2463⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4015 u76 76) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z5053 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6739,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7461,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z290,Z4339,Z290,Z290⟩,⟨Z1107,Z5276,Z1107,Z1107⟩,⟨(R u120 Z2064 120),Z6856,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3326,(R Z7633 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),(R Z4730 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R (R Z5623 u107 107) u124 124),Z1355,Z1355⟩,⟨(R Z2345 u125 125),(R (R Z6997 u28 28) u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3534,Z7802,Z3534,Z3534⟩⟩,⟨⟨Z693,(R (R Z4913 u14 14) u84 84),Z693,Z693⟩,⟨Z1586,(R (R Z5816 u107 107) u124 124),Z1586,Z1586⟩,⟨(R Z2501 u128 128),Z7195,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4076 u14 14) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z928,(R Z5126 u84 84),Z928,Z928⟩,⟨Z1911,(R Z6760 u44 44),Z1911,Z1911⟩,⟨(R u121 Z2963 121),Z7515,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4466,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5303 u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z6880 u44 44),Z2136,Z2136⟩,⟨Z3376,(R Z7694 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4764 u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1381,(R (R (R Z5675 u100 100) u107 107) u115 115),Z1381,Z1381⟩,⟨(R Z2396 u102 102),Z7061,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3610,(R Z7837 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R Z4936 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,(R Z5871 u124 124),Z1633,Z1633⟩,⟨(R u116 (R u114 Z2602 114) 116),(R Z7238 u28 28),(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4142 u84 84) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5167 u84 84) u115 115),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1946 38),Z6790,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7547,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4571 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5469,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2200,Z6900,Z2200,Z2200⟩,⟨Z3430,(R Z7741 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4836 u76 76) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5707 u100 100) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2427,Z7120,Z2427,Z2427⟩,Z3656⟩,⟨⟨Z778,(R (R (R Z4993 u14 14) u100 100) u107 107),Z778,Z778⟩,⟨(R u1 Z1672 1),(R Z6435 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2741,Z7269,Z2741,Z2741⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z5031 u14 14) u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6723,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2851,(R Z7419 u44 44),Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4235 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5243,Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z6840 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3256,Z7602,Z3256,Z3256⟩⟩,⟨⟨Z386,(R Z4665 u124 124),Z386,Z386⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5590 u100 100),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2318,(R Z6967 u44 44),Z2318,Z2318⟩,⟨Z3506,Z7771,Z3506,Z3506⟩⟩,⟨⟨Z679,(R (R Z4887 u76 76) u124 124),Z679,Z679⟩,⟨Z1560,(R Z5788 u124 124),Z1560,Z1560⟩,⟨(R (R Z2479 u44 44) u64 64),Z7166,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4034 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z869 26),(R Z5063 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1819,Z6743,Z1819,Z1819⟩,⟨(R u57 Z2940 57),Z7469,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4362 u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,(R Z5281 u107 107),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6860,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R Z7647 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4736 u14 14) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5633 u115 115),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),Z7017,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3548,(R Z7812 u44 44),Z3548,Z3548⟩⟩,⟨⟨Z700,(R (R (R Z4919 u14 14) u84 84) u124 124),Z700,Z700⟩,⟨(R u93 Z1592 93),(R Z5828 u115 115),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2506 u128 128),Z7203,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4090 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,(R (R (R Z5136 u84 84) u100 100) u124 124),Z942,Z942⟩,⟨(R Z1921 u102 102),Z6772,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3020 57),(R Z7522 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4494 u100 100) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5309,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6887,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨Z3385,Z7707,Z3385,Z3385⟩⟩,⟨⟨Z496,(R (R Z4772 u76 76) u100 100),Z496,Z496⟩,⟨Z1387,(R Z5680 u100 100),Z1387,Z1387⟩,⟨Z2404,Z7077,Z2404,Z2404⟩,Z3615⟩,⟨⟨(R u71 Z733 71),(R Z4959 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z6003,Z1640,Z1640⟩,⟨Z2629,(R Z7249 u28 28),Z2629,Z2629⟩,Z3833⟩⟩,⟨⟨⟨Z157,(R (R Z4154 u84 84) u107 107),Z157,Z157⟩,⟨(R Z1044 u29 29),(R (R Z5173 u84 84) u115 115),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7561 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4594 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,(R Z5474 u107 107),Z1193,Z1193⟩,⟨Z2209,Z6906,Z2209,Z2209⟩,⟨Z3441,(R Z7745 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z551,(R (R Z4842 u76 76) u100 100),Z551,Z551⟩,⟨(R u93 Z1484 93),(R Z5757 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z7132 u28 28),Z2435,Z2435⟩,Z3670⟩,⟨⟨Z783,(R (R Z4998 u14 14) u100 100),Z783,Z783⟩,⟨(R u65 Z1692 65),(R (R Z6555 u28 28) u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2757,Z7278,Z2757,Z2757⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3978 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5037 u14 14) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R Z6727 u44 44),Z1770,Z1770⟩,⟨(R u120 Z2859 120),Z7437,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4318,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5253 u100 100) u115 115),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R (R Z6844 u28 28) u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7609,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4695 u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5609,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2323,(R Z6982 u28 28),Z2323,Z2323⟩,⟨Z3517,Z7779,Z3517,Z3517⟩⟩,⟨⟨Z683,(R Z4900 u76 76),Z683,Z683⟩,⟨(R Z1577 u29 29),(R Z5795 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2484,Z7183,Z2484,Z2484⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4044 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z897 114),(R (R Z5071 u84 84) u124 124),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6749,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2945 57),(R Z7483 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4422 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1125 u118 118),(R Z5287 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),Z6866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R Z7663 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4746 u14 14) u76 76) u115 115),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1369,(R Z5648 u124 124),Z1369,Z1369⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z7031 u44 44),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3566,Z7820,Z3566,Z3566⟩⟩,⟨⟨Z704,(R (R Z4925 u14 14) u100 100),Z704,Z704⟩,⟨Z1598,(R Z5837 u124 124),Z1598,Z1598⟩,⟨(R u57 Z2525 57),Z7210,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3801⟩⟩,⟨⟨⟨Z88,(R Z4107 u14 14),Z88,Z88⟩,⟨(R (R Z966 u84 84) u115 115),(R Z5153 u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u38 Z1928 38),Z6782,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3030 57),(R (R Z7527 u28 28) u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4506 u100 100) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,(R Z6891 u28 28),Z2175,Z2175⟩,⟨Z3412,Z7713,Z3412,Z3412⟩⟩,⟨⟨Z503,(R Z4806 u76 76),Z503,Z503⟩,⟨Z1391,(R Z5686 u100 100),Z1391,Z1391⟩,⟨Z2408,Z7088,Z2408,Z2408⟩,Z3642⟩,⟨⟨(R u71 Z742 71),(R (R Z4979 u14 14) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,Z6151,Z1649,Z1649⟩,⟨(R Z2635 u52 52),(R Z7254 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩⟩,⟨⟨⟨Z163,(R (R Z4172 u84 84) u115 115),Z163,Z163⟩,⟨Z1053,(R (R Z5186 u84 84) u115 115),Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z6810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3191 62),Z7581,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4615 u107 107) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u56 56),(R Z5483 u115 115),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2214 u44 44),Z6911,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3447,(R (R Z7750 u28 28) u44 44),Z3447,Z3447⟩⟩,⟨⟨Z599,(R (R Z4848 u76 76) u100 100),Z599,Z599⟩,⟨(R (R u93 Z1495 93) u125 125),Z5764,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2448 u107 107),Z7145,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3689⟩,⟨⟨Z798,(R Z5013 u14 14),Z798,Z798⟩,⟨(R u65 Z1700 65),(R Z6639 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7289 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35367 ok35367)
