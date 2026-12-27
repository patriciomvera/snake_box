import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25589 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947336) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1044912087619141644) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 7969759141945038684196) (lf 44535388921869) (lf 44535388921869)) (lf 136905775456473)) (node (node (lf 756688309476966532) (lf 8855256894083166552088) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 32438747504683) (lf 7674638242969750470664) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569923) (lf 8560226107782356140102) (lf 14698569923) (lf 14698569923)) (lf 3244321)) (node (node (lf 7674638256168252833928) (lf 92363808931880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 417829) (lf 7305649320498383061004) (lf 417829) (lf 417829)) (lf 17114554575) (lf 3490135)) (node (node (lf 119307817394327) (lf 128655075131446) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235342531) (lf 8560226080294565445652) (lf 15235342531) (lf 15235342531)) (lf 129207784521898) (lf 981868287690473483))) (node (node (node (lf 1335435) (lf 1117012562409111563) (lf 1335435) (lf 1335435)) (node (lf 11275640964) (lf 5903624711100845686792) (lf 11275640964) (lf 11275640964)) (node (lf 5436465223) (lf 7010528451209908797478) (lf 5436465223) (lf 5436465223)) (lf 17114783983)) (node (node (lf 81000833945388945089052676) (lf 8634031073187070640152) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 8781541966586139164680) (lf 26941055082509) (lf 26941055082509)) (lf 5570617367) (lf 3244337)) (node (node (lf 1220629) (lf 1053934678895558696) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 8560181039900245147660) (lf 135801968320663) (lf 135801968320663)) (lf 15101206689) (lf 3228009)) (node (node (lf 85232590957989897410068490) (lf 1117004865827602504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 598087) (lf 7305793441184017317910) (lf 598087) (lf 598087)) (lf 132507192090831) (lf 116557292929052))) (node (node (node (lf 9463472261) (lf 17046790270) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 7969669054559328321544) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412361) (lf 7969930279830390702118) (lf 53331750412361) (lf 53331750412361)) (lf 3260681)) (node (node (lf 1433745) (lf 9150638986443679940632) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 7305577262904345001996) (lf 11879702699) (lf 11879702699)) (lf 53332287332425) (lf 3162431)) (node (node (lf 1237015) (lf 9372062974519473537064) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 8559982885914686996500) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1612349146718289958) (lf 3424633)) (node (node (lf 2080595991) (lf 128656551526476) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 6272613645666841002010) (lf 57729259986953) (lf 57729259986953)) (lf 62129856913457) (lf 112159514787884))) (node (node (node (lf 1368199) (lf 9150341748868272947224) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 7305649318299359805448) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556881) (lf 7674728344649111994430) (lf 123709085556881) (lf 123709085556881)) (lf 3211543)) (node (node (lf 2214731785) (lf 12214255644) (lf 2214731785) (lf 2214731785)) (node (lf 11216124826914795094032) (lf 6272586616372495335436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 136354476007576) (lf 3391821)) (node (node (lf 18143619768329) (lf 16643981356) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551833759) (lf 7305658332095684329492) (lf 140200551833759) (lf 140200551833759)) (lf 16108036264) (lf 3441023)) (node (node (lf 10625473221738958618640) (lf 131956025983066) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99739700883462732043010058) (lf 7305649331493499338784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091) (lf 1080963973643681803)))) (node (node (node (node (lf 286731) (lf 13691347020) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 5460866824533992112136) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386380) (lf 7305766427282834440228) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16712007896)) (node (node (lf 221195) (lf 1116976278525132824) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 7674701293364533772296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522516036) (lf 8560262142076933308496) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211559)) (node (node (lf 1812127763) (lf 819747495050919976) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 7231871351402665394188) (lf 1499191) (lf 1499191)) (lf 139653010899102) (lf 3490139)) (node (node (lf 119307280490633) (lf 589882) (lf 119307280490633) (lf 119307280490633)) (node (lf 46734412161093) (lf 6272631657866327261206) (lf 46734412161093) (lf 46734412161093)) (lf 7315742765) (lf 10201686040))) (node (node (node (lf 1597603) (lf 15033524320) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 7305577260705321746440) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731143) (lf 8560081975002093977638) (lf 7449731143) (lf 7449731143)) (lf 140204243271870)) (node (node (lf 918813498284261508) (lf 8265123213309972791320) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11068532859376786292772) (lf 8781587002582412951560) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 188021991850006) (lf 3375413)) (node (node (lf 5704458261) (lf 116559507521576) (lf 5704458261) (lf 5704458261)) (node (lf 1107986125593821334) (lf 5903633724897170210836) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 876643) (lf 3285391)) (node (node (lf 981871590588432522) (lf 1144030862041055304) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356253318) (lf 8781532967083465801750) (lf 13356253318) (lf 13356253318)) (lf 140203773485263) (lf 819747500218302504))) (node (node (node (lf 10000375941) (lf 819738698689249304) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 7305604282303086018568) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843418185) (lf 7305793452179133595690) (lf 62127843418185) (lf 62127843418185)) (lf 3195149)) (node (node (lf 1695883) (lf 92362869375004) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 8559955859918876213260) (lf 11745452199) (lf 11745452199)) (lf 66526963769417) (lf 3350935)) (node (node (lf 3691241495) (lf 1008906378532012076) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705591) (lf 6272613642368306118676) (lf 69823216705591) (lf 69823216705591)) (lf 8121098345) (lf 3187075)) (node (node (lf 10805829783) (lf 9150666036628746534988) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745221) (lf 7674566195271317061658) (lf 57730333745221) (lf 57730333745221)) (lf 13577312605488510992464) (lf 128652189450284))) (node (node (node (lf 40133852209157) (lf 954846689523761176) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104447402121) (lf 6494001586253917896712) (lf 128104447402121) (lf 128104447402121)) (node (lf 1008921229322190992) (lf 8560181067388035842110) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162395)) (node (node (lf 5436088337) (lf 116553870278684) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 7674539165976971395084) (lf 16174686383) (lf 16174686383)) (lf 1558312547387064394) (lf 3244369)) (node (node (lf 48929945346057) (lf 12214288438) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819243169) (lf 7969759133148945661972) (lf 12819243169) (lf 12819243169)) (lf 1925227) (lf 9060286475)) (node (node (lf 15100813471) (lf 128657893703776) (lf 15100813471) (lf 15100813471)) (node (lf 120410416455883) (lf 7305703374689027883040) (lf 120410416455883) (lf 120410416455883)) (lf 2023635) (lf 119852807700491)))) (node (node (node (node (lf 1138821) (lf 14228185172) (lf 1138821) (lf 1138821)) (node (lf 3020202019) (lf 6272523563778688778248) (lf 3020202019) (lf 3020202019)) (node (lf 112713566560397) (lf 8560172045895129923620) (lf 112713566560397) (lf 112713566560397)) (lf 1007675)) (node (node (lf 1269899) (lf 10201137176) (lf 1269899) (lf 1269899)) (node (lf 1053937981793255562) (lf 7674728314962298044424) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 119311307530437) (lf 3162411)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 7453250294686092181516) (lf 34638307680295) (lf 34638307680295)) (lf 1843297) (lf 3408225)) (node (node (lf 972861642219094152) (lf 14630469690) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 116561924366530) (lf 7969741119849947774998) (lf 116561924366530) (lf 116561924366530)) (lf 1957999) (lf 1116976279532273688))) (node (node (node (lf 1409359877) (lf 1144037459110920203) (lf 1409359877) (lf 1409359877)) (node (lf 819747502366670982) (lf 8559955857719852957704) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 16040730831) (lf 8560145025396877279270) (lf 16040730831) (lf 16040730831)) (lf 3252619)) (node (node (lf 647185) (lf 8634085116382599184408) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 5682263784414951669772) (lf 4228259887) (lf 4228259887)) (lf 8120901717) (lf 3227961)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (node (lf 991287) (lf 7969669061156398088212) (lf 991287) (lf 991287)) (lf 15772442787) (lf 3482023)) (node (node (lf 18143888187405) (lf 15704342600) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 8781541974282720559126) (lf 48933166964805) (lf 48933166964805)) (lf 1080995317913600174) (lf 11275395112))) (node (node (node (lf 13221666949) (lf 1053925882802176024) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 6493974564656153624584) (lf 2751766537) (lf 2751766537)) (node (lf 101553310987325458780586000) (lf 7969885246033140170794) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3211535)) (node (node (lf 1433759) (lf 1116985074618007580) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 6272568601973985820684) (lf 16040452263) (lf 16040452263)) (lf 136904298930389) (lf 3375433)) (node (node (lf 6715326495144419672198) (lf 589868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732696719070564040734) (lf 7305631310497920057364) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 8121032745) (lf 3416479)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 7305793443383040573466) (lf 48933703852041) (lf 48933703852041)) (lf 132507192074417) (lf 954863182198259723))) (node (node (node (lf 79791760605869319544422404) (lf 1116976278525018136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289417) (lf 7674593206973476683784) (lf 128104984289417) (lf 128104984289417)) (node (lf 1080987069898653840) (lf 8560181070686570725444) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3293467)) (node (node (lf 11879456909) (lf 14227767324) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 6272613637970259607564) (lf 16174686353) (lf 16174686353)) (lf 14698504347) (lf 3391829)) (node (node (lf 1677893641) (lf 12214403126) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 7969849205141493235732) (lf 5033730115) (lf 5033730115)) (lf 109412288167125515646877738) (lf 83571943768088)) (node (node (lf 15100813457) (lf 9150666047623862812768) (lf 15100813457) (lf 15100813457)) (node (lf 129207314784459) (lf 8560181050895361425440) (lf 129207314784459) (lf 129207314784459)) (lf 1728691) (lf 131948912001035)))) (node (node (node (node (lf 1204359) (lf 1117009265149542484) (lf 1204359) (lf 1204359)) (node (lf 11275640994) (lf 7453115184498247565320) (lf 11275640994) (lf 11275640994)) (node (lf 112713499443340) (lf 7969930278730879074340) (lf 112713499443340) (lf 112713499443340)) (lf 210015244730478)) (node (node (lf 42334217707533) (lf 8265060162915189489688) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131661) (lf 7453376393276635529224) (lf 26941055131661) (lf 26941055131661)) (lf 118761551708308) (lf 3309867)) (node (node (lf 14161207443) (lf 1144006672785031208) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 7674728317161321299980) (lf 100617327796375) (lf 100617327796375)) (lf 1585320401054597152) (lf 3514795)) (node (node (lf 50031738724379) (lf 16643981370) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561924366468) (lf 7674701301061115166742) (lf 116561924366468) (lf 116561924366468)) (lf 69826572574799) (lf 100064618266652))) (node (node (node (lf 2483134469) (lf 16107266160) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 7010438362724686807048) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695943) (lf 7969876236634862157862) (lf 1695943) (lf 1695943)) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 128653061865496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 6272559594774731063308) (lf 7449468971) (lf 7449468971)) (lf 6510288921) (lf 3440955)) (node (node (lf 116558434312338) (lf 131952670539816) (lf 116558434312338) (lf 116558434312338)) (node (lf 8120508441) (lf 7010456383720266088468) (lf 8120508441) (lf 8120508441)) (lf 7449944103) (lf 3506547)) (node (node (lf 1302559) (lf 1117024657037197384) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 8781587010278994346006) (lf 57729796874311) (lf 57729796874311)) (lf 1974385) (lf 1080956277062172683))) (node (node (node (lf 319495) (lf 756688305114120216) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 6125057697579801018376) (lf 7046832169) (lf 7046832169)) (node (lf 123709085573325) (lf 7969876242132420296752) (lf 123709085573325) (lf 123709085573325)) (lf 3326223)) (node (node (lf 1187857) (lf 100059450884124) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 7453160222693544607756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136354476007636) (lf 3195211)) (node (node (lf 819742003734659206) (lf 14227767340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325175) (lf 6272631656766815633428) (lf 17114325175) (lf 17114325175)) (lf 13282196226605859799080) (lf 3539325)) (node (node (lf 1564831) (lf 8855491114249139077204) (lf 1564831) (lf 1564831)) (node (lf 99135754527523827993837576) (lf 8781541976481743814682) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 132507124957360) (lf 12214919222))) (node (node (node (lf 92919001391241) (lf 7822239225953552613400) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 7305676339897124077576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 745555) (lf 8560262135479863541828) (lf 745555) (lf 745555)) (lf 3473693)) (node (node (lf 14026940553) (lf 15704342556) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 7674566187574735667212) (lf 3959873587) (lf 3959873587)) (lf 17114603739) (lf 3539285)) (node (node (lf 5972893705) (lf 116560447045686) (lf 5972893705) (lf 5972893705)) (node (lf 14161584323) (lf 7969885233938512265236) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 83566776221707)) (node (node (lf 2885984291) (lf 136355548954736) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478226456714) (lf 7305658340891777351716) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 17114783927) (lf 123154362794056))))) (node (node (node (node (node (lf 155653) (lf 136348502523976) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 972858891627593748) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 7231916400593078714404) (lf 42336231399437) (lf 42336231399437)) (lf 136905708339416)) (node (node (lf 756688309946753158) (lf 9150404799263056248856) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 32438613270563) (lf 8781442887394336833544) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698569875) (lf 8781587036667273412678) (lf 14698569875) (lf 14698569875)) (lf 3277089)) (node (node (lf 1204243) (lf 954855485616783400) (lf 1204243) (lf 1204243)) (node (lf 417813) (lf 7453223273088327909388) (lf 417813) (lf 417813)) (lf 17114554527) (lf 3359067)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161633475) (lf 5903651740395191353366) (lf 14161633475) (lf 14161633475)) (lf 1071985919098699946) (lf 981868290979348504))) (node (node (node (lf 1597579) (lf 1144034161448697946) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 6051198663690790535176) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 7305676356389798494246) (lf 7449747535) (lf 7449747535)) (lf 140204310388927)) (node (node (lf 81000834017446539126980612) (lf 8855392002071987912728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 7674755336560062316552) (lf 59926672416805) (lf 59926672416805)) (lf 188022394601542) (lf 3260721)) (node (node (lf 5704425491) (lf 1116985074618269736) (lf 5704425491) (lf 5704425491)) (node (lf 855784546461073558) (lf 8781541968785162420236) (lf 855784546461073558) (lf 855784546461073558)) (lf 123709622460577) (lf 3359083)) (node (node (lf 86871821664394) (lf 1008922871206674504) (lf 86871821664394) (lf 86871821664394)) (node (lf 581699) (lf 7453367393773962166294) (lf 581699) (lf 581699)) (lf 132507192090799) (lf 119852807454731))) (node (node (node (lf 10000343173) (lf 1117024658043895920) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 8559964864919107715080) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434569) (lf 8560226090190170095654) (lf 62127843434569) (lf 62127843434569)) (lf 3293449)) (node (node (lf 1695889) (lf 9371999915328597213208) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 7453151215494289850380) (lf 11879702695) (lf 11879702695)) (lf 66526426865737) (lf 3244351)) (node (node (lf 2080579607) (lf 100060390408236) (lf 2080579607) (lf 2080579607)) (node (lf 11585104749883086422042) (lf 8781343814799604269076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1612345847780524070) (lf 3449251)) (node (node (lf 4228112411) (lf 131955086458956) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 7010483408616565243930) (lf 48933703852101) (lf 48933703852101)) (lf 62129856716849) (lf 116557561364524))) (node (node (node (lf 1630343) (lf 9371702677753190219800) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 7674584199774221926408) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178579089) (lf 7969876249829001691198) (lf 132505178579089) (lf 132505178579089)) (lf 3227927)) (node (node (lf 3288473609) (lf 1116992771199516700) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914660876304) (lf 7010456379322219577356) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1117015867454554264) (lf 3457357)) (node (node (lf 2214797335) (lf 17046683692) (lf 2214797335) (lf 2214797335)) (node (lf 1144019320927797406) (lf 7969741118750436147220) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16644907176) (lf 3473791)) (node (node (lf 10625756950164884619280) (lf 136354072559706) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291179273090748661770) (lf 7453223284083444187168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 679987) (lf 1116992772206690358)))) (node (node (node (node (lf 286739) (lf 981901273039798283) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 5682227753418909384712) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531337228) (lf 7305793448880598712356) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1040507)) (node (node (lf 352267) (lf 918817891968155672) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 7969849198544423469064) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522515988) (lf 8781623070961850581072) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227943)) (node (node (lf 3422740499) (lf 819747495990444072) (lf 3422740499) (lf 3422740499)) (node (lf 4228309031) (lf 7305658327697637818380) (lf 4228309031) (lf 4228309031)) (lf 1144037465285836958) (lf 3539291)) (node (node (lf 119307817394313) (lf 13690830906) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953832472922519257092) (lf 6493992586751244533782) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194637) (lf 1053925882802143243))) (node (node (node (lf 7158066364012550996100) (lf 1053965465221333003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 7453151213295266594824) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448523) (lf 7305766428382346068006) (lf 14027448523) (lf 14027448523)) (lf 3162371)) (node (node (lf 112159850864778) (lf 119856968712216) (lf 112159850864778) (lf 112159850864778)) (node (lf 1433647) (lf 8560262102494514708488) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 3391797)) (node (node (lf 5704491029) (lf 9371900844932887904296) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974220062870) (lf 6124994653782087483412) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 811075) (lf 3375473)) (node (node (lf 18143888236565) (lf 14630469704) (lf 18143888236565) (lf 18143888236565)) (node (lf 13826056326) (lf 7674737329858134196246) (lf 13826056326) (lf 13826056326)) (lf 140203773485231) (lf 92368037019688))) (node (node (node (lf 11074117765) (lf 83567715778584) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 7674539163777948139528) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 7674728333653995716650) (lf 62128917192781) (lf 62128917192781)) (lf 3244301)) (node (node (lf 1302663) (lf 954855485616750620) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 8781316788803793485836) (lf 12819226795) (lf 12819226795)) (lf 53332287234073) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 12214255660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732412989545260630046) (lf 6493974571253223391252) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7584161865) (lf 3219847)) (node (node (lf 12819112095) (lf 119860995244116) (lf 12819112095) (lf 12819112095)) (node (lf 48933166948361) (lf 8560009910810986151962) (lf 48933166948361) (lf 48933166948361)) (lf 13577312605488510992432) (lf 139647305891884))) (node (node (node (lf 79790579942186610048679940) (lf 1008889885857513496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 7010510420318724866056) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080978823360118928) (lf 7969930293024530235454) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195163)) (node (node (lf 5436219409) (lf 589852) (lf 5436219409) (lf 5436219409)) (node (lf 11879653521) (lf 8559982881516640485388) (lf 11879653521) (lf 11879653521)) (lf 1558312547387064346) (lf 3293521)) (node (node (lf 5972893719) (lf 1080963973643714614) (lf 5972893719) (lf 5972893719)) (node (lf 1450145) (lf 8781415872393642328084) (lf 1450145) (lf 1450145)) (lf 61030076604459) (lf 83571943637016)) (node (node (lf 10805780625) (lf 131956428636256) (lf 10805780625) (lf 10805780625)) (node (lf 129206509478091) (lf 7305793446681575456800) (lf 129206509478091) (lf 129206509478091)) (lf 2023603) (lf 119856096297018)))) (node (node (node (node (lf 1204357) (lf 14227767307) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 6493884492663606050824) (lf 3020234789) (lf 3020234789)) (node (lf 114362968260804) (lf 7674737337554715590692) (lf 114362968260804) (lf 114362968260804)) (lf 1007725)) (node (node (lf 1400971) (lf 1080947480969412632) (lf 1400971) (lf 1400971)) (node (lf 128654538793098) (lf 7969876220142187741192) (lf 128654538793098) (lf 128654538793098)) (lf 119311307530389) (lf 3195179)) (node (node (lf 14161191059) (lf 9150404808059149271080) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 7969759128750899150860) (lf 34638307581975) (lf 34638307581975)) (lf 53332287299617) (lf 3440993)) (node (node (lf 972865490711134344) (lf 15033172026) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 954875284410613892) (lf 8560036930209727168534) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584211051) (lf 1143997877296545816))) (node (node (node (lf 2483101701) (lf 15704612970) (lf 2483101701) (lf 2483101701)) (node (lf 819750800968704134) (lf 5903633718300100444168) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13893198023) (lf 8781505954281794551846) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 385055) (lf 8855446045267516456984) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 5903624713299868942348) (lf 7449485359) (lf 7449485359)) (lf 5973385241) (lf 3277113)) (node (node (lf 117108257235077) (lf 9150593959243499175976) (lf 117108257235077) (lf 117108257235077)) (node (lf 335897) (lf 6051225691885624573972) (lf 335897) (lf 335897)) (lf 128658095751330) (lf 3359091)) (node (node (lf 1279039888305635348) (lf 16107044936) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729259987013) (lf 7674755344256643710998) (lf 57729259987013) (lf 57729259987013)) (lf 9372026984762365821102) (lf 11274616843))) (node (node (node (lf 13221798021) (lf 1116976278524887064) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 7305631303900850290696) (lf 7046766629) (lf 7046766629)) (node (lf 101553901283135817486237712) (lf 8560181056392919564330) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244303)) (node (node (lf 1695903) (lf 1144006672784883740) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 6493929530858903093260) (lf 16040583343) (lf 16040583343)) (lf 123709622493337) (lf 3408201)) (node (node (lf 711652314142883974) (lf 139646433034284) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 96114251522628260181950494) (lf 7453205263087864905748) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 7047028777) (lf 3441021)) (node (node (lf 1302683) (lf 131955623329876) (lf 1302683) (lf 1302683)) (node (lf 57729796874249) (lf 7674728324857902694426) (lf 57729796874249) (lf 57729796874249)) (lf 132507191877809) (lf 981884783653765174))) (node (node (node (lf 79791760605869320014209030) (lf 819738698957897752) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 792726454291169416) (lf 7969741112153366380552) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728595) (lf 8781541999571487998020) (lf 1728595) (lf 1728595)) (lf 3375389)) (node (node (lf 14026940557) (lf 1053958868151468060) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026295952) (lf 7010483400919983849484) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 120410684874907) (lf 3424597)) (node (node (lf 5972893717) (lf 1144014369366540342) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 7305793440084505690132) (lf 5033746499) (lf 5033746499)) (lf 109412288176132714901618730) (lf 83565836697611)) (node (node (lf 1008894837821472912) (lf 131957099724906) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129207314800843) (lf 8781541979780278698016) (lf 129207314800843) (lf 129207314800843)) (lf 135255098540210) (lf 136347495383051)))) (node (node (node (node (lf 1335431) (lf 1144030862913814612) (lf 1335431) (lf 1335431)) (node (lf 92370051022980) (lf 7674476113383164837896) (lf 92370051022980) (lf 92370051022980)) (node (lf 114362968211596) (lf 8560226089090658467876) (lf 114362968211596) (lf 114362968211596)) (lf 1720444884832075838)) (node (node (lf 42334217674757) (lf 112160387203096) (lf 42334217674757) (lf 42334217674757)) (node (lf 59926672416811) (lf 7674737322161552801800) (lf 59926672416811) (lf 59926672416811)) (lf 117112082825364) (lf 3457325)) (node (node (lf 12013756563) (lf 918826688061177896) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 7453376395475658784780) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401054597152) (lf 3359079)) (node (node (lf 50031738740763) (lf 17046683706) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 7969849206241004863510) (lf 1630279) (lf 1630279)) (lf 8523735147) (lf 3892543499))) (node (node (node (lf 4630618117) (lf 16643981319) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 7231799291609604079624) (lf 2751782949) (lf 2751782949)) (node (lf 16040714439) (lf 7674737338654227218470) (lf 16040714439) (lf 16040714439)) (lf 3178761)) (node (node (lf 1187979) (lf 131951596797976) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 6493920523659648335884) (lf 4228243495) (lf 4228243495)) (lf 8120901705) (lf 3473723)) (node (node (lf 954846693886673028) (lf 136350717116456) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1405189058061467672) (lf 7231817312605183361044) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 7047012391) (lf 3252619)) (node (node (lf 2214846491) (lf 116561923440716) (lf 2214846491) (lf 2214846491)) (node (lf 44535120453641) (lf 8781623039076013375510) (lf 44535120453641) (lf 44535120453641)) (lf 62129856946281) (lf 1116985074618007559))) (node (node (node (lf 581639) (lf 7822176175558769311768) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 6272631650169745866760) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178595533) (lf 7674737344151785357360) (lf 132505178595533) (lf 132505178595533)) (lf 3178773)) (node (node (lf 1140957193) (lf 918834384642424860) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126824) (lf 7674521151578461880332) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 123159866671256) (lf 3244363)) (node (node (lf 1253401) (lf 15033172012) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 6493992585651732906004) (lf 17114325167) (lf 17114325167)) (lf 136905372803241) (lf 3359103)) (node (node (lf 1318945) (lf 9371999948313946046548) (lf 1318945) (lf 1318945)) (node (lf 99135754527527676485861384) (lf 6125057710773940551712) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507124760752) (lf 12214255627))) (node (node (node (lf 6198790635083801870468) (lf 8264961083723387158552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915957384) (lf 7674611221371986198536) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14698586323) (lf 8781623064364780814404) (lf 14698586323) (lf 14698586323)) (lf 3490077)) (node (node (lf 11879587985) (lf 16107044892) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8560009903114404757516) (lf 12282388643) (lf 12282388643)) (lf 15101288607) (lf 3359063)) (node (node (lf 88520954929301) (lf 8855392018564662329398) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235326147) (lf 8560181044298291658772) (lf 15235326147) (lf 15235326147)) (lf 130857656139978) (lf 83571943997464)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 7674593222366639472676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929) (lf 1105992))))) (node (node (node (node (node (lf 286725) (lf 981896878281670732) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 972886379418288198) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 7969786163542802956324) (lf 44535388872717) (lf 44535388872717)) (lf 16712122600)) (node (node (lf 1138699) (lf 1008889885857628184) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 7231979435594699227144) (lf 58827831877675) (lf 58827831877675)) (node (lf 981901281160872082) (lf 8560262136579375169606) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293473)) (node (node (lf 1543675923) (lf 11274649640) (lf 1543675923) (lf 1543675923)) (node (lf 303125) (lf 7969732107153134878732) (lf 303125) (lf 303125)) (lf 139653010899150) (lf 3391835)) (node (node (lf 88520954912905) (lf 136351656640566) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235375299) (lf 7674566193072293806102) (lf 15235375299) (lf 15235375299)) (lf 7584194667) (lf 10201653272))) (node (node (node (lf 1335443) (lf 15033491552) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 6493920521460625080328) (lf 2751782947) (lf 2751782947)) (node (lf 5302214727) (lf 7231916401692590342182) (lf 5302214727) (lf 5302214727)) (lf 17114783935)) (node (node (lf 112709673787525) (lf 9150539907251877609496) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 7969930263337716285448) (lf 59926672416781) (lf 59926672416781)) (lf 188022394601494) (lf 3309873)) (node (node (lf 1946361877) (lf 112161460944936) (lf 1946361877) (lf 1946361877)) (node (lf 1107989974220161190) (lf 8781559983183671934988) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123709555343520) (lf 3441003)) (node (node (lf 981871590588432522) (lf 14227767368) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 113263053914246) (lf 7674728322658879438870) (lf 113263053914246) (lf 113263053914246)) (lf 140203907735759) (lf 229387))) (node (node (node (lf 11074084997) (lf 1144046255204073483) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 8781325793804024987656) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192783) (lf 8781587019075087368230) (lf 62128917192783) (lf 62128917192783)) (lf 3326217)) (node (node (lf 1302667) (lf 9150666008041444212760) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 7674512144379207122956) (lf 12819243183) (lf 12819243183)) (lf 48933972287513) (lf 3277119)) (node (node (lf 3691192343) (lf 918834384642424876) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124557991190806554) (lf 6051252713483388846100) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1612349146718060582) (lf 3473785)) (node (node (lf 4228112407) (lf 136353133035596) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 7231844337501482516506) (lf 57729796874309) (lf 57729796874309)) (lf 62129722695761) (lf 360459))) (node (node (node (lf 1122313) (lf 819738698689380376) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 7969732104954111623176) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353681) (lf 7674737351848366751806) (lf 132506252353681) (lf 132506252353681)) (lf 3277079)) (node (node (lf 5435957257) (lf 475164) (lf 5435957257) (lf 5435957257)) (node (lf 11879702697) (lf 7231817308207136849932) (lf 11879702697) (lf 11879702697)) (lf 1794139) (lf 3490125)) (node (node (lf 48930482233367) (lf 954863182198292534) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564849) (lf 8781397857995132813332) (lf 1564849) (lf 1564849)) (lf 136355549880488) (lf 3506559)) (node (node (lf 10805829785) (lf 139652607492186) (lf 10805829785) (lf 10805829785)) (node (lf 99740291233317385788735498) (lf 6494001599448057430048) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1666398938913718322) (lf 4832313355)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981901276328181844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 5903588682303826657288) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 7674728330355460833316) (lf 114912724082885) (lf 114912724082885)) (lf 1007723)) (node (node (lf 614411) (lf 954846689523990552) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 7305793433487435923464) (lf 129204361715875) (lf 129204361715875)) (node (lf 1531270608053633044) (lf 8781695128555888640080) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260711)) (node (node (lf 10134659219) (lf 7822239234749645635624) (lf 10134659219) (lf 10134659219)) (node (lf 4228309015) (lf 7453232280287582666764) (lf 4228309015) (lf 4228309015)) (lf 139653010800798) (lf 3318163)) (node (node (lf 720660063086346376) (lf 14227767354) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289283) (lf 7305658333195195957270) (lf 117111747289283) (lf 117111747289283)) (lf 7584194605) (lf 1053925885017407512))) (node (node (node (lf 1089541) (lf 1117015861950873696) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 7674512142180183867400) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027448519) (lf 7674701309857208188966) (lf 14027448519) (lf 14027448519)) (lf 3187075)) (node (node (lf 112159649513604) (lf 9150566928849641881624) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288719403) (lf 8781623031379431981064) (lf 3288719403) (lf 3288719403)) (lf 6510288981) (lf 3522869)) (node (node (lf 5704425477) (lf 119858042454056) (lf 5704425477) (lf 5704425477)) (node (lf 450601) (lf 7305586274501646270484) (lf 450601) (lf 450601)) (lf 811043) (lf 3408241)) (node (node (lf 18143888236557) (lf 15033172040) (lf 18143888236557) (lf 18143888236557)) (node (lf 113263053914246) (lf 7969885235038023893014) (lf 113263053914246) (lf 113263053914246)) (lf 1144046262788374734) (lf 92368305455144))) (node (node (node (lf 13221601413) (lf 954846689523630104) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 6051252706886319079432) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 7969876238833885413418) (lf 62128917192777) (lf 62128917192777)) (lf 3260685)) (node (node (lf 1433735) (lf 1008898681950502940) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 5682272791614206427148) (lf 16040452267) (lf 16040452267)) (lf 66526963769369) (lf 3178821)) (node (node (lf 100615582834835) (lf 1144014369366392876) (lf 100615582834835) (lf 100615582834835)) (node (lf 11732696719070832541726) (lf 7010483405318030360596) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 7584161833) (lf 3375485)) (node (node (lf 1319071) (lf 123159530176596) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 7305649328194964455450) (lf 57729259970569) (lf 57729259970569)) (lf 13577312604388730732592) (lf 100064618414134))) (node (node (node (lf 79791760533807327459983364) (lf 10200907800) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 7231871349203642138632) (lf 128104984289445) (lf 128104984289445)) (node (lf 8855446076609906966672) (lf 7674737355146901635140) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3244315)) (node (node (lf 9731940489) (lf 139646433034268) (lf 9731940489) (lf 9731940489)) (node (lf 16174686377) (lf 6051252709085342334988) (lf 16174686377) (lf 16174686377)) (lf 14698569931) (lf 3342673)) (node (node (lf 18143619751945) (lf 918834384642572342) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752126112) (lf 7969786154746709934100) (lf 12752126112) (lf 12752126112)) (lf 109412288176133265261609034) (lf 83564762955787)) (node (node (lf 123705863905425) (lf 136354475212896) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410282221763) (lf 7674737335355692335136) (lf 120410282221763) (lf 120410282221763)) (lf 1859795) (lf 475147)))) (node (node (node (node (lf 1335429) (lf 14228217940) (lf 1335429) (lf 1335429)) (node (lf 3020201989) (lf 7231754255613330292744) (lf 3020201989) (lf 3020201989)) (node (lf 936861435992506508) (lf 7969885242734605287460) (lf 936861435992506508) (lf 936861435992506508)) (lf 25502367852)) (node (node (lf 1663115) (lf 1116976278525247512) (lf 1663115) (lf 1663115)) (node (lf 128654337392778) (lf 8560172030501967134728) (lf 128654337392778) (lf 128654337392778)) (lf 119311307415701) (lf 3244331)) (node (node (lf 10403111059) (lf 11274764328) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 7969786150348663422988) (lf 105015642841255) (lf 105015642841255)) (lf 193520556769360) (lf 3473761)) (node (node (lf 972865490711117960) (lf 15704342586) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 112163408068740) (lf 6494019608349008805910) (lf 112163408068740) (lf 112163408068740)) (lf 8523751535) (lf 1143997877564981272))) (node (node (node (lf 4630585349) (lf 16107044871) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 6051207670890045292552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695947) (lf 7305793449980110340134) (lf 1695947) (lf 1695947)) (lf 3350935)) (node (node (lf 647199) (lf 9150593950447406153752) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 6051198665889813790732) (lf 3154468903) (lf 3154468903)) (lf 6510288969) (lf 3359035)) (node (node (lf 83572884127876) (lf 9371954888128416448552) (lf 83572884127876) (lf 83572884127876)) (node (lf 991273) (lf 6125012668180596998164) (lf 991273) (lf 991273)) (lf 7047241799) (lf 3391859)) (node (node (lf 1279038238836817932) (lf 16643981384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 40136939708425) (lf 7969930271034297679894) (lf 40136939708425) (lf 40136939708425)) (lf 1144046262788145326) (lf 11275427880))) (node (node (node (lf 73735) (lf 1143997876691763224) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 7674566185375712411656) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553901350691461298487312) (lf 7305793455477668479024) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3260687)) (node (node (lf 1695919) (lf 116553870049308) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 7231799293808627335180) (lf 1450033) (lf 1450033)) (lf 136903762026649) (lf 3457353)) (node (node (lf 819738705199775878) (lf 1008918473160097836) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12819292335) (lf 7674566191972782178324) (lf 12819292335) (lf 12819292335)) (lf 66528037642313) (lf 3473789)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 7674737332057157451802) (lf 57730333745161) (lf 57730333745161)) (lf 132506789224625) (lf 1008906381149601846))) (node (node (node (lf 92918464454789) (lf 819738699897421848) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915957412) (lf 8560036922513145774088) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 696403) (lf 7969930296323065118788) (lf 696403) (lf 696403)) (lf 3391773)) (node (node (lf 10805715081) (lf 1144030862041055260) (lf 10805715081) (lf 10805715081)) (node (lf 450611) (lf 7231844329804901122060) (lf 450611) (lf 450611)) (lf 120410617757850) (lf 3473749)) (node (node (lf 2214797321) (lf 7822338321638029361206) (lf 2214797321) (lf 2214797321)) (node (lf 13356277955) (lf 7674728321559367811092) (lf 13356277955) (lf 13356277955)) (lf 131407411962059) (lf 83572212203544)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 6272640672762163413028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114800375) (lf 139646432919563)))) (node (node (node (node (lf 1597575) (lf 14630469639) (lf 1597575) (lf 1597575)) (node (lf 92370051022980) (lf 5534689829625983565832) (lf 92370051022980) (lf 92370051022980)) (node (lf 1695823) (lf 8560262117887677497380) (lf 1695823) (lf 1695823)) (lf 210015244730430)) (node (node (lf 42334217805837) (lf 8855355973274968883224) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 7969885227341442498568) (lf 24741897609229) (lf 24741897609229)) (lf 118761551593620) (lf 3178801)) (node (node (lf 14161240211) (lf 1008898681950765096) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 7674737324360576057356) (lf 135802505322663) (lf 135802505322663)) (lf 15101272273) (lf 3424615)) (node (node (lf 85231410240267290920763402) (lf 1144050653250650170) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4899528771) (lf 8560145016600784257046) (lf 4899528771) (lf 4899528771)) (lf 8523735087) (lf 9060286492))) (node (node (node (lf 2483200005) (lf 16643981323) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 7305586267904576503816) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 7969885243834116915238) (lf 1958095) (lf 1958095)) (lf 3211529)) (node (node (lf 1187975) (lf 136349643374616) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 7010429357724455305228) (lf 7449468967) (lf 7449468967)) (lf 5973286937) (lf 3506491)) (node (node (lf 116558232961156) (lf 139649252048936) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 7305604288900155785236) (lf 34638576050203) (lf 34638576050203)) (lf 7449665575) (lf 3375481)) (node (node (lf 2214846487) (lf 123158993305676) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745223) (lf 6051252716781923729434) (lf 57730333745223) (lf 57730333745223)) (lf 62129856946257) (lf 1116985075625295912))) (node (node (node (lf 1122439) (lf 8264898033328603856920) (lf 1122439) (lf 1122439)) (node (lf 7046766601) (lf 6493992579054663139336) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353743) (lf 7969885249331675054128) (lf 132506252353743) (lf 132506252353743)) (lf 3227925)) (node (node (lf 2214731789) (lf 954863182198259740) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 6051225687487578062860) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1117015867454554264) (lf 3342667)) (node (node (lf 18143619768341) (lf 15704342572) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325151) (lf 7305649324896429572116) (lf 17114325151) (lf 17114325151)) (lf 16644964585) (lf 3383707)) (node (node (lf 53328528777241) (lf 9372026969911710318676) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 6272631663363885400096) (lf 1663051) (lf 1663051)) (lf 132506722107568) (lf 12214951990))) (node (node (node (lf 684626317392527492) (lf 100065759117336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044931881915941000) (lf 7231916385199915925512) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14295916739) (lf 7674755370644922777670) (lf 14295916739) (lf 14295916739)) (lf 3522845)) (node (node (lf 14027071633) (lf 16643981340) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 6272631652368769122316) (lf 12282388627) (lf 12282388627)) (lf 17114603727) (lf 3408215)) (node (node (lf 119307280507029) (lf 119858981978166) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624729795) (lf 7674755343157132083220) (lf 13624729795) (lf 13624729795)) (lf 130857656139946) (lf 954846692946640920)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 8560036937906308562980) (lf 1679437) (lf 1679437)) (lf 8121032793) (lf 1138760))))) (node (node (node (node (node (lf 155659) (lf 13691314252) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 1044953869060997208) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386436) (lf 8560081973902582349860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16712122584)) (node (node (lf 106507) (lf 10201022488) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 7305766411889671651336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 8781623065464292442182) (lf 1744981) (lf 1744981)) (lf 3162407)) (node (node (lf 1812111379) (lf 1116985074618040360) (lf 1812111379) (lf 1812111379)) (node (lf 169328146415636) (lf 6272640659568023879692) (lf 169328146415636) (lf 169328146415636)) (lf 123159933730974) (lf 3440987)) (node (node (lf 119307817394325) (lf 139650191573046) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 7969714098252183502870) (lf 1613893) (lf 1613893)) (lf 7315742797) (lf 10200743947))) (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 7231790284410349322248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 7305703377987562766374) (lf 7449731147) (lf 7449731147)) (lf 17114718399)) (node (node (lf 79174300680324) (lf 9371900836136794882072) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926403915789) (lf 8560226073697495678984) (lf 59926403915789) (lf 59926403915789)) (lf 1540279456575832086) (lf 3326257)) (node (node (lf 46731190542357) (lf 9150503887250951602216) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 5682272796012252938260) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1859683) (lf 3457387)) (node (node (lf 119857371897994) (lf 1117009263874179144) (lf 119857371897994) (lf 119857371897994)) (node (lf 113263053914246) (lf 8560172038198548529174) (lf 113263053914246) (lf 113263053914246)) (lf 140203907735727) (lf 1138716))) (node (node (node (lf 13221568645) (lf 83565836730392) (lf 13221568645) (lf 13221568645)) (node (lf 7046766631) (lf 5903651732698609958920) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395977) (lf 7969786166841337839658) (lf 53331750395977) (lf 53331750395977)) (lf 3178765)) (node (node (lf 1433739) (lf 819747494782369820) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 7969660049559096819724) (lf 16040468655) (lf 16040468655)) (lf 66526426865689) (lf 3309887)) (node (node (lf 3691175955) (lf 954863182198259756) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 6125039689778361270292) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3506553)) (node (node (lf 10805829787) (lf 139651667968076) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 7305631313796454940698) (lf 44535120437257) (lf 44535120437257)) (lf 62129454063665) (lf 1138732))) (node (node (node (lf 22541666164741) (lf 918817891967926296) (lf 22541666164741) (lf 22541666164741)) (node (lf 128104984289447) (lf 8560027915313891016712) (lf 128104984289447) (lf 128104984289447)) (node (lf 1080987069898670284) (lf 7969885257028256448574) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3293463)) (node (node (lf 3288604689) (lf 128649974464540) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849705) (lf 7305604284502109274124) (lf 132503030849705) (lf 132503030849705)) (lf 50033349713947) (lf 3211601)) (node (node (lf 1677910025) (lf 1008906378532044854) (lf 1677910025) (lf 1677910025)) (node (lf 1564833) (lf 6494019607249497178132) (lf 1564833) (lf 1564833)) (lf 136355549880488) (lf 3539327)) (node (node (lf 123705863954585) (lf 9372063002007264231514) (lf 123705863954585) (lf 123705863954585)) (node (lf 113813212455107) (lf 7305658338692754096160) (lf 113813212455107) (lf 113813212455107)) (lf 2023651) (lf 116553870163979)))) (node (node (node (node (lf 1106053) (lf 1008922874092453972) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 6051162634893771505672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 7969876235535350530084) (lf 114912724082829) (lf 114912724082829)) (lf 1007707)) (node (node (lf 1155211) (lf 1008889885857742872) (lf 1155211) (lf 1155211)) (node (lf 95668988559498) (lf 7453367386077380771848) (lf 95668988559498) (lf 95668988559498)) (lf 1531272257522401300) (lf 3309863)) (node (node (lf 10403094675) (lf 8264961092519480180776) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 7674593209172499939340) (lf 3691307031) (lf 3691307031)) (lf 139652608147614) (lf 3375457)) (node (node (lf 972865490711134356) (lf 1053958868151468090) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 117111747289221) (lf 7674593214670058078230) (lf 117111747289221) (lf 117111747289221)) (lf 7315497005) (lf 1080947482513244184))) (node (node (node (lf 872488965) (lf 1117015862219309152) (lf 872488965) (lf 872488965)) (node (lf 783718705347707014) (lf 7969660047360073564168) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1712335) (lf 7969849215037097885734) (lf 1712335) (lf 1712335)) (lf 3195139)) (node (node (lf 385041) (lf 123155503644696) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 5534689831825006821388) (lf 3288719399) (lf 3288719399)) (lf 5973385289) (lf 3178809)) (node (node (lf 83418980732527781374738436) (lf 9150566937645734903848) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 450585) (lf 7674521155976508391444) (lf 450585) (lf 450585)) (lf 15772442819) (lf 3457393)) (node (node (lf 15944730714125) (lf 1117015860944044104) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120453701) (lf 8560181045397803286550) (lf 44535120453701) (lf 44535120453701)) (lf 1144046262788374702) (lf 11274616839))) (node (node (node (lf 11074183301) (lf 10200776728) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 6125039683181291503624) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750363153) (lf 7674737340853250474026) (lf 53331750363153) (lf 53331750363153)) (lf 3162383)) (node (node (lf 1695879) (lf 11274616860) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 6051207673089068548108) (lf 12819226791) (lf 12819226791)) (lf 66526426767385) (lf 3195205)) (node (node (lf 100615985504407) (lf 475180) (lf 100615985504407) (lf 100615985504407)) (node (lf 11732696719070832476190) (lf 7231844334202947633172) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 8121032777) (lf 3391869)) (node (node (lf 10671579287) (lf 9150593983432754987092) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 8560027925209495666714) (lf 57730333810761) (lf 57730333810761)) (lf 132507192074449) (lf 954863185621057590))) (node (node (node (lf 79791760605864921497911300) (lf 1080947480969183256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 7305658325498614562824) (lf 128104447385737) (lf 128104447385737)) (node (lf 1080987069898670224) (lf 7969885260326791331908) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3277083)) (node (node (lf 10805715085) (lf 13690830876) (lf 10805715085) (lf 10805715085)) (node (lf 132503030800529) (lf 6125039685380314759180) (lf 132503030800529) (lf 132503030800529)) (lf 14698569883) (lf 3375445)) (node (node (lf 2214797333) (lf 1008906378532159542) (lf 2214797333) (lf 2214797333)) (node (lf 4765294659) (lf 7305766418486741418004) (lf 4765294659) (lf 4765294659)) (lf 109412288176133265261609002) (lf 756688309341978648)) (node (node (lf 15100813465) (lf 139653010145376) (lf 15100813465) (lf 15100813465)) (node (lf 129206375243971) (lf 7969885240535582031904) (lf 129206375243971) (lf 129206375243971)) (lf 1859763) (lf 1138746)))) (node (node (node (node (lf 1597573) (lf 1053958870366240852) (lf 1597573) (lf 1597573)) (node (lf 92370051022980) (lf 7305541231908302716936) (lf 92370051022980) (lf 92370051022980)) (node (lf 114362968260748) (lf 8560181053094384680996) (lf 114362968260748) (lf 114362968260748)) (lf 2089087)) (node (node (lf 1155085) (lf 1143997876692123672) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 8781532959386884407304) (lf 26941055131685) (lf 26941055131685)) (lf 118761551708356) (lf 3260715)) (node (node (lf 12013723795) (lf 1116985074618155048) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 7305793435686459179020) (lf 105015642841239) (lf 105015642841239)) (lf 193520556769312) (lf 3490145)) (node (node (lf 1269787) (lf 16107044922) (lf 1269787) (lf 1269787)) (node (lf 116561454579844) (lf 7010528442413815775254) (lf 116561454579844) (lf 116561454579844)) (lf 7584210991) (lf 9328492572))) (node (node (node (lf 1409392645) (lf 16107044875) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 6124994647185017716744) (lf 1384489) (lf 1384489)) (node (lf 16040714443) (lf 7674728331454972461094) (lf 16040714443) (lf 16040714443)) (lf 3482023)) (node (node (lf 647215) (lf 9371954879332323426328) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 6124985642184786214924) (lf 4228243499) (lf 4228243499)) (lf 8120967257) (lf 3391803)) (node (node (lf 954846693886673028) (lf 128654135607336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991257) (lf 6272586620770541846548) (lf 991257) (lf 991257)) (lf 7449944135) (lf 3424627)) (node (node (lf 1279039888305586188) (lf 17046683720) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 48933703852103) (lf 8560226081394077073430) (lf 48933703852103) (lf 48933703852103)) (lf 1144045712696787118) (lf 1053934681110429736))) (node (node (node (lf 188423) (lf 6715371531134182948888) (lf 188423) (lf 188423)) (node (lf 3288670217) (lf 7969714090555602108424) (lf 3288670217) (lf 3288670217)) (node (lf 101553901350691461298454544) (lf 7674728336952530599984) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 360476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 7305586270103599759372) (lf 62125695672361) (lf 62125695672361)) (lf 136904298930329) (lf 3162443)) (node (node (lf 819742003801809030) (lf 13690830892) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819292319) (lf 8560009907512451268628) (lf 12819292319) (lf 12819292319)) (lf 62129453998121) (lf 3506557)) (node (node (lf 1302679) (lf 139652204838996) (lf 1302679) (lf 1302679)) (node (lf 99135754527527676485877828) (lf 8560181047596826542106) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507124957392) (lf 12214255623))) (node (node (node (lf 92919001325701) (lf 7527091320773662916632) (lf 92919001325701) (lf 92919001325701)) (node (lf 8560081976655523119240) (lf 6494019600652427411464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6107603027) (lf 8560226106682844512324) (lf 6107603027) (lf 6107603027)) (lf 3440925)) (node (node (lf 11879456905) (lf 15033171996) (lf 11879456905) (lf 11879456905)) (node (lf 483379) (lf 7305631306099873546252) (lf 483379) (lf 483379)) (lf 15101288655) (lf 3490133)) (node (node (lf 5972959257) (lf 112162400469046) (lf 5972959257) (lf 5972959257)) (node (lf 13624713411) (lf 7674737328758622568468) (lf 13624713411) (lf 13624713411)) (lf 131407411962027) (lf 819738704125280280)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 6494001601647080685604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712130743) (lf 116557292929096)))) (node (node (node (node (lf 1204363) (lf 1053962168901124186) (lf 1204363) (lf 1204363)) (node (lf 11074289796) (lf 5682263782215928414216) (lf 11074289796) (lf 11074289796)) (node (lf 5436465227) (lf 8781695104366632828964) (lf 5436465227) (lf 5436465227)) (lf 1720444884832075838)) (node (node (lf 80999653353768227677749252) (lf 116558433779736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 8560181037701221892104) (lf 59926403964965) (lf 59926403964965)) (lf 5973270551) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 11274879016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 7969885229540465754124) (lf 135802505322647) (lf 135802505322647)) (lf 15101272225) (lf 3457383)) (node (node (lf 85232590831888008332066826) (lf 13690830920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5302198343) (lf 8781505945485701529622) (lf 5302198343) (lf 5302198343)) (lf 140203907735787) (lf 4832067595))) (node (node (node (lf 4630814725) (lf 16644137080) (lf 4630814725) (lf 4630814725)) (node (lf 3288670247) (lf 7674521149379438624776) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 8560181054193896308774) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 1302673) (lf 139648178307096) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 7231790286609372577804) (lf 7449600047) (lf 7449600047)) (lf 8120901657) (lf 3522875)) (node (node (lf 116558434312324) (lf 9150638995239772962856) (lf 116558434312324) (lf 116558434312324)) (node (lf 11585104751532957909034) (lf 7674539170375017906196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1612349146718289990) (lf 3408249)) (node (node (lf 4228128799) (lf 9150593979034708475980) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964745) (lf 6125039693076896153626) (lf 48933166964745) (lf 48933166964745)) (lf 62129856913489) (lf 3892674571))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 7231862342004387381256) (lf 97318121824421) (lf 97318121824421)) (node (lf 132506252353741) (lf 7305793463174249873470) (lf 132506252353741) (lf 132506252353741)) (lf 3162391)) (node (node (lf 3288473613) (lf 1008906378532012060) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 6125012663782550487052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 136354006204568) (lf 3375437)) (node (node (lf 1677910037) (lf 16107044908) (lf 1677910037) (lf 1677910037)) (node (lf 140200551833775) (lf 7969732111551181389844) (lf 140200551833775) (lf 140200551833775)) (lf 136355549880488) (lf 3408255)) (node (node (lf 53328528777233) (lf 123159932829786) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979623499) (lf 6493992592248802672672) (lf 58829979623499) (lf 58829979623499)) (lf 1007699) (lf 1080963975187660854))) (node (node (node (lf 756683911430455428) (lf 8633895965198249279512) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 7305703361494888349704) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 7969930297422576746566) (lf 14295916691) (lf 14295916691)) (lf 3178785)) (node (node (lf 14027202705) (lf 17046683676) (lf 14027202705) (lf 14027202705)) (node (lf 100067571941522) (lf 7231862344203410636812) (lf 100067571941522) (lf 100067571941522)) (lf 17114603679) (lf 3424599)) (node (node (lf 88520954929289) (lf 123157516910646) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161600707) (lf 7969930269934786052116) (lf 14161600707) (lf 14161600707)) (lf 130857655943338) (lf 954846689523597323)) (node (node (lf 11476967587) (lf 666609718919331852) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 7231889378995314442276) (lf 44535388921925) (lf 44535388921925)) (lf 206716307046488) (lf 128651921014856))))))
set_option maxRecDepth 524288 in
private def p25589 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c0a8415780be055a0acc05f02b1020e02e80828153023c05440ab811e02aa0aac05f02a9054e02f8152834b02440d241a38122068a1d4c06307510eae03183aa874b0df41d24db781f232c26dac0471975324e0308c929b670104076807c9aa335440354db18a5e00aa6d7c0ef014f023c0534dad80be07240bf81509b570ac407382d88d231a44144469f86161a2a337c08b03860cf4337819c8d271a7c34948f391e607826bdc26f042d35b60e18059062635b265fc521197d3466014821e874f006401383a68e1b148c2374697839a147c0f9466f85161a5c33746c78e1a1b1a345c2bb00b2070c6bd868b1a3136a60e0868f861e1a3a345c68b0e761b0a36ec6c90db919a63a486689b4f009c009839680ff017403f426b808a09aa6d2c1c901ad368e21e8d909aaf355c1454c9d812632726d0c0471949139e2738c9e8cab03d403e40b98caa02e26cfc0ff085a035a6cec0ff0cc710bc06b465384e201fa327c0550172015432786530e921cec31d866300d6052c11b83090459335602a8cd49b3701841d54d8386e6360a6ccc05502ea09140358005044d365e15a8d189b2b03fc6c946d98e961b626c9c0930582035a1fcc09507f10fee04a83fa9b23018416180d69b1f144422b4d8d885e143a6c5c3130d1d36261518c9e9b0f00bc0514cd584820b8466a8d189b0b361405c4d1f9a3e02e26c2c6530c7e01ba32cc6590171360e2b583e49b030a5c16c4d7f8c9e02e26a7c0b90c9e1d246a747358ea21cd42f24d7d80aa08f4019806a9af70cf41a54d798c7e1a82692c16101c20904157868f80aa34e4386868f044e002c0028d249a73015432186671a711b1639486c49aef17541794d29801a02e4694862e8d331c3434c4d7580be075c0a946518ca202e26b9c2c70bad35466a881e09ae307f410b4d6f8c7e192a6b6c10902950a1e19e82869ad711e4275472f80c21cba35bc7510d6d23ce69986808d2f1ca434b48a183de149231ac6350dd921464288125025223ca428c8a1025621426b4c2c30459359e30a873f0ea21d3a31cc6390ded1cbe161872e9acb11c428b4d638ebe1c163a887048e831d0c3a046578cae02e2669c7010e321d92378c7510de11a463488cd305b1358611583249abf07441b14d5d81de34423adc75d0eb618726adc17f0101356621880d69a7f03b469f4d57817234a43494d558e921a4266cc04519b1354e39d868a9aa31a0431fc73b0c7d353e34e82e08d6b1d7435a4d4d81a60d8a6a5c6930d3e0b72324c74b0c91352668a82dc993f179430a8c9f0e65351e30e8d458c2a327c3ad4d438e961a4a323c1bb035a02e4050864f0e92191a6a0c0df05420b7269fc08f0082029a31ac0b90c6a196269ec653017134ee21a850e999b059c689463180863332316c05701c6095c0b380b90c9e194c31686310c76198c69cc06b0006052a658c04519610b7e16f80b89a6f192434fc74b0d3d34d604a842b01ad1a9635280b89a671cec33146a58caa332c0a542df8cae0b7c319c6330d4934460478d109a631abc32fc7490cbd34be02b803301c20584689c06b0172344c31d4d218e5219ba343cd210d0d34b60e0814a80fb017403e4d2b8e921a1a03dc05d00f519ae3a5866a9a531d2c3284d1f9a3e195a693c1e10172344c33f41a78122069a332c6650e521a32692c14b00d6348e32f8d218e9218ea110c0930441331e04a8cc69a3f089c68ec6330d1d346e34780b90c66195a110c2cb0525086610c8015044106a604881a89a3307ec11341a9822a06a268bc2d91a2b02e434e8d138e92193a688c049014d343e05f8d0d81820d8a397c1fd0459020602e80808b97172c31bc6370e5d186e30d8c9b993617fa685c0471955342604881a88d531324226855519c1082635486b4840f081c10485f28c7318e43a34d0780f2064a682c1dd0a2d340e2a785fe9a0306640d946ab8ea21aaa67fc3a1094533f62fb860699f708040154cf98a2e11d438986f309151876305861c8d531d7435447378e6e179267bc4630bb533d633b86f38e861bca679c5f50c511c0e3ae870299e3128c677c6ef0df71d7437d4ced99d217ca675c2f105d2035a674c025004e14ca673c2cb051d3396164829099c70fc42094ce18bfe1454238c7410e861c4a233c467018611c266fc4af19bb11d42444cdb83fe0a3a66cc05d04de020266bccd7154a0ee454e4cd7999e2a9c1de8a9a99ab1a1c669c7490d391b063a486c099a3030c06981f2999f0f3c1db8a9e999b017407a818500f9332e394866499930324067802a8403080410185f2874b018c21983a4998f10d41fd4cc58bea14121d6c063075932e602e80fd1971330e2eb85dd058e330621e80d6997f10bc65ec1cd0a0d32ee07a805d1973062c03e4cb78bea181a65ac521196710bc237426b80ba03dc135807e99630174137807e995f0b1c2da4ca3812a0ddc6514cad885a14260318375074d141628480d30a0932ae02e80f900fd32a60e68521085e142a653c05d1941329602e80f900f9328e206842b07e9328621683a489d313a430a8703193f1d743a64c9d859a0a4a34dc205051d0aa615486150d361cc43aa4c9b8e7a32663ae875a992f135c30341a5823a069264ac47d08fe00aa649c205059208d2648c60f08f213a24b7c4b7097625ba4dfc449089a26fa647c3a107ad) (q (ReplayFast.packedGroup 6 0x172e2e587389047023c049809115c22f040d88b368fa7208c1a487d29bb338d42b74bc3812a024c6ff4b4d8c223762579c8330b0a20e2571c08f01222b8c74a8b4d035e2bca571cae317853a6e2c587528c7318e42454e99836206ac5744e97812a023c20b4e058b3e176a59cc0c51c092b8e59c81b115c53a560d581ad15793a4e1648205045d3a46691814a9d1f0b0c0fe825f045d3a362f084a29d17182c2c4859b1d131c843af861e9bb316241428dd88417082c10685f29d0f07f4131822e9d0b147c2864e838396035a740c0fb1cff073406b4e7d88760eaa73dc5d5085a11aa73cc2c119b539de2a4854f13651d6e3ad873c900f201c1c487fa9ceb10041ff8abe9ce718dc3a24e718a522602737cac702d22aba6b1cd6309d52ec607e80ef15892e365d78bb10a722e32326cd210c9a0282736c7170ea539ae04982cb01ad39a60828109156116ce06180c10c4e16ca144c2ad03f20a5c1444e6781aa030c732c22f002a01fa731c5c305c139860e7811502b1397e161826505e52e461868b909cbb11d4256848a827f11d409f4e5b8c3a145c72cc7170ec904fe256861d09161bcc3b0410f821e068a09cc13f002604e272bc47b092d39562688e509ca7125c1ccc5e90c0d0e461c880170731394623d84989c9f11ec24d46e18dc21c42726c2ed0bb1392e17685dc9c930fc427a4e4788be1492722c48b1c871bdc3a94e418de238fe38885149c7b19f40da46cf8d9e1b9a71dc1d1034538e62d380d69c6f04ac0da4e358e461ce2719c11b034538c61658cda9c5f18443a682f70d6a0d0a6b3cd670bfd38b617b83429c5710bc23280d69c530b2c6af4e27811a109c36b4e25811e03bc06b4e238026085a1a9c33d06a538861fc83fb06ee106a70fc1cd01fa198a62cc03501c6096c1e6806e964b2c9462e83cb18a92c961da83bf18b12c6e592853d1635387602080a89c3704546d644ef839e04540d141a589de069270cc26d1aed385e186814a9c1703dc0238e0a9c2b043c709c1c70345352e14b81f91a95347e04480590576070c68f4db18a6236c2708c5330be50e061898db886ff0e041bf85f29aaf022c15b833d1aad383e1898d6d0cca089a706c2451b2d382e138807e9bcf06ec6f34e0983ee35f434382269c0f10ec1d64e05803e0562688c0f11a21380e02f81d501ad3806008807e9bff167c2bf4dfd858e17441794da58616365a334c05f1b49067606a846880170cf415b86691aaa0674005828a833b0cf40e1819c9bf700e414e809f813e193434181e09bf30b140ec8d9c998307646604df78b42035a6fac10d02b137ce01183ac9be30e9c0a94def808a01fa6f6c379072d37ae0ea81529bd3004c03e4de7805e06b46a84dd99bb20cfa6f0c43d1bc1379621c8508997f139465f4cc185a633026f1c4390755192e32e864a9bc3189c6ea4ddf861e34b26eec2f7067d376e2dc85609bb31ad43a64dd780520e526e9cdd30c85375616985b49ba718cc1704dd18b0214c410f4dcf861205626e6c025043d372e100821e9b9318fc0374dc7887614226e2c43b01ad352e1568d4b0511370e1878dc19b2e19946964dbf81da01fa6dec1bb035600c46a8469181160a5c3484dbb9a4601aa348c1f90d210de61bd83790be5367e0358d231a5935166a286189b331d4c6c3c7170a29360e07e84689aff04340a94d2f8dca1d4a692c04500f9346611f822699af05846964cd581e6029a191c3230bd60caa667c5fd0675193e030864e8d230ab4348475d802e3462323c0dd0c8d1d66021807c8eaf03846cc4755855e33523a8c1bd1a5d19be15b866e850f022c143474f85620b823a5c08d1b051d263058d468e87151c66b465380c6194a39dc0631b3d1cde0de8d248e63021c6c3461b8c16186a394c3d1199d01be02a806e80d70154035407180aa01c2036c05500d901ce02a80728ae718342b945718c1a15c22b7c60d0add15b6306856c833b02240ce422780b2089a051c08701450a260458288833f02240cf41a18112068204fc087013d0f8e04683e28297015c0a543e1811a0f82050c08701410a2e045828a87cb02341f246198c16186219fc611067d13ae30784ea868b18441a243438c220d0a1a0c6110681187e305861e8e4f1d0c39b471d8e861c7237fc7430dfd1c863a8874e8dc31d4437046758ea219d238cc73b0e411ac639d86b08cbb1cec32e46d78e9235fa315c7490c551b2e3a486d68d7f1b2c35f46ad8d961ab233ec6cb0cf91c5e38c87168e131c6438447018e321c0237bc7190ded1b9638c86e48cf71c6433d47238e621c9a38fc7310e3d1b8e39886e28dab1cc436a462f8eba18ba38dc75d0e451bb63ae871a8d931b2437646b38e521aca341c7290d0500363a5800c8d9f1d2c36746158eb218523a9c7570c291d3e3a786148e9b1d3430a47398eaa1852399c7530c29179639c85e48c5f1ccc2f2400d8c5e0032315c62b0019354607080551aa136e619e81c3056e0d2a6cbc0591b2d34b608480571a59366e2168d9a9ad301846b44d6b8c1e35aa672c09319c9339e0498ce699b7024c66d4ca180c6328265ac0fd19690fd604a83f4815b023c056422d80c208b21fbc09507ed08d6030823484630184118422f80c208ba119c06104650a3e049828e8523024c148429381260a4a34dc0930d350a56049829482a3) (ReplayFast.packedGroup 6 0xf823e7c7cf144228240d68a1e8f9f1f3c50681af148d1f3e0d881ab1415192e050864b025d1eae2fa86048f3b076c0c642818f562e6414084d50f090a065cc82810242209425587fb0f9e20423ccc47519fd0a063cc8281003a003c3ce83971b911f3e23a8cff19de39723cec7990f562e64255805f00ba1dec3fc87f7031a076c67c47998f560a043cc87cf0f3a0a040318061003a003c1dd83c7072e30d23e7c03101ca17ec031805f003a003c122806b0c821acc19d830f072e1e741dd83c717411e663cc879d8fee04ac3ce47998f561e1402f805d031a1f6402f805d003a003c51c8799072e28ea3ccce9500c201743cc830f061a0d9c53547998f3204ac3e747d98502033c065806300c2017c02e83af147a29bc187850d1d2a1f626e4c0631b923a7e1dd83c716e53726031805d1b0f28a41d78a26970b017c02e8b848f571eac74a8a39819e032c28647ab97320a04031805f1b921eac6c383bb078e05c40b38b2d092a2e823d5c15b019602f4030805f00ba1eac51b816303e6293a3d5c7ab14721f323d5cc2d02b60a04751844d14721f7c2ad87aa9473051406780cb00c6017c02e8a3d0a1a0c2c51c86271d3d3a8e031805f00ba1f540a283a114793a7e29e8a449b932e640ad84da985b30b43024d87865e1f32616c0cf01963af2140c2811733033c0658ebd0c0d28ce0b58a328503033c06582810a192e165418b8502de2e3e0b18a1c970b017c541805d165328cc0af8a20826f00640078136950705d40b8816716511ec630e87a19b0e1d923b5c5f70c090cae3d0876a85030a043d885f50c0a033c05e806300c2017c2ad846f0656295461d8bab061e37243bb432b819e02f423780cb03e60caa52ac3a10ef51ec674a87ab8f560cbc196876e8f571ddc19987a88657017c02e832b147e058c52a432b82ea059c5c2428189aa17d430280cf017a0cac23782810ab617543d587ff0f62201e030880704ae09445fb480780c20174534824b14b11ffe007801b04391eae3d583a10f62018c02e823f048a29fa3d5c06300ba1eac11f8245150614f453f432b819e032c283832b19e61ffc1ac87d8900311d467f85150df61c3a3ffc5f50c0a018c030805d003a003c5c78c45187629c43ff8801076a0e5c61b4801865a1eaa3ffc06100ba29c40318c3b003a003c2ad8397186e0ed43fb8801100e164c67187fe971f018c02f830f175614f45dc432b8bea018402f862706561f640308b8f061a0c3c6164b8f80c2017c5c7830b17310a0606780bd05013a56030805f1b930d641914d2784e2020a347c1670d1d33262f685f1041d30ce0c181529843125c09d4bc19b921ba25cfc04701012e5e66483ac882310441bb83f4969b06fc6934b39820e06bc0cf4b278bf218a2411c3850be5207e05e80bb06ee0144015417b82f6054a40dc0510729205e21b8575070a0fda406c6bd0e1213aa402ce21082d1fbe0cc8bc08fbb065c1a047d38f96213c09488f08f970494095889e8ed71dac095877c8f43049409487a08f93017c0a9801f01ad1f0e030822f0042035a3cbc865013a2122246c09d09191e560e58e6a8f1b0fc420c448d836e33d4246477589a639421cfc04d01590a0e26a860681371c842ef848a810b1fbc3ee8085164e026c14187750c0e1e541cf87c88eeb1e5c26884d70f861dd43c1c4751d450e7e2b48b390192031c06285f50b6e0d8c3e5859b06922e7c1878c3285071e9c04d8b390192031414184e503323ae400f801109a2135c09b851f073d0a0e04d8b3905062d34142878d0f2a181c2688ae30f051e5604a80931d591e0e59c808f003e004426b81370f2a20344028783013a049c0a28aae8f2b2ce406380c509f20d8c28f88228f1b0254048881f1d4213d440b84730bd23a8c30384d70f190a0e1a487d30506025404884f909ea206c23985e91d46181c26b87948fa73a842688cb70fa50a0e1a3809b0046007c3e984850bea0a0c28f8606969b026c17c8b39018e0314049833f0d721bcc5a683630bea13e430384d109ae20343c18b83824e3a925a6cc21061e2e5a593ce9f107d2b6e7508ae295ab0be41a48b4c959b30dc1878ba4873f02440478acd1d2a0c3c5c18b26873b11242e4439387262b6c1ff8ad4872710042018ba4810b032406280850a0d0a0e00f801106da208c09e813509aa18240c98e0b092d0a062e7846e8137031c0108234810b2ce475080850f8d02662258d98810b205457188291012032405d808f010a008c008809301220eb423483930ffa0e242238bd3174a312c6368b190382042402b828105060e741cf809b013234a275ec5f50a193aee73685169d73181c2fa850e9d6f07bc0c74eb59932187a571c095011e008c0088ae2959b2b341878ade9d671bdc2f24eb18b1e2022757c1991ad53ab62f385809d570e5424d4e9f86621f72571c3970831208e4118ae3067a3a7a754cb45035a2ad271ece3d0c293a7e04780911d3e2b8a5c1c1b117052bc604a808f08be105a411c09310462bc40d681af16912bc6411808f01262ae40d58af09d4f11dc2454ea1812a02447504ea588ea12cc2454ea3828a12cc09384a519de122a356c6ad0df13a8623d84f49d3f3a541898b27170606c45664e9d805e01aa74ac08f01222efc59a81b115bd38d639c86370b912f062c48285068615bc59bc7230d75))) (q (q (ReplayFast.packedGroup 6 0x3bea22ac41f08a93efe13d8d2504e93c5e2c98f1689d713ac3a64fbd9f5218626b1c4791ac618627ddc0c30a1d3ee6230845901ad3ede19b88ae9ee70cc47b94fb5866225f27d9c12109313ec60ed8d649f5f171c6a44fad8dde122a7d5c38d09353ea666984a49f4f03ac2e182b31a913ad617a85e48e573ad43954fa5865e22da736c44b1cd925764ae85850b12257a79fc43d19e537160318dc4890b00a424246e18dc2101a4e0cf3f13813e8e1bf83ac9f43030c2864c9f81a611a2381c7110ebe327a275c70309d539062608e4119bd3d667ac84f48137145438886f101353e7e21a83f68d9b0e2466f462b887e14521c5c62b0d9a0e2a7cdc4c10712111c24484070dc61bd27ccc4350a19268e4d184ad096e3e624e7ce0b0325268e4d184b11f35268e4e784bb13453e7623184169f3712bc4d74f99896a269a7cbc15306453cb67968d6a9f2b14a42c9856e9f270d1c1b64f9185aa0db27c7c4bf0976223a7c6c0c30a0d3e2e20c80f308dd3e2606a85069f0f1f8c19787909f0b0ddc1fb4f7f86623dfa7c1c4d50c111e8625b87a10c313e0625b8c9a842f080410b4f7f866e21ea7bec4c90aaa3c2a7bdc44b013a10227bcc1dd1d753dde25186ff0e0d25764f9858d12b906ce0ee81b29eeb03c42ed4d4d81aa35327b9c33710f93dc6198833512213dbe2238514877b0f3c1e483bd18d93dae23d8f6a9edb162446b4f6b892e39441bb881a8e4b0c2c392871d0a813da623d8f6780a63d96027849a9ec7156c17682749e930cc44c34c9f8c323d2428a43038ea6327c37b830309153d862cd8618929b0cc44a64f399ae63ce26b4c0151ad13d7e2fb83249ebb0bd43174f5b8a52166c78b4d739ae6177276cc7170e021bdc23a8ed89eb317a43024f579eae1d4a425c12910953d5e37b8ef09eab0bb42ed4f538bee3d0a7a8c45f0bad3d3e17782e701ad3d362ad87aa9e97151c2ec4f49887e16442eb4f47809602b27a2c4750915208e1c188228adb1ce4391856c9e87156c302456d8a52166c2b64f41887e17724e0c95d0b1e270279fc5890b0e255a78cc42b1e313cf60958e449e7711d47224f39886e16da79bc40d0856125c23e847b07f53cd6215846e9e6707747364ef9812a00ac09a8ef8899b1324266889088e3145c23885fe9e630cc44c14f2f81aa0fea796c7051c7d3cae013801702753ca62fc83249e4f15242ff4f258aaa17fa791c5950a92186a0d4c1cf03513c8607e846e9e3f11347364f1d8b2a18624ecc59513b12156095812910a93b6624484a3075e14523a1c7431db13c6e22d8f19886e176a771cee303253c5e1d0853e8ae714a42cd85729e2b04ac72e4f13887e106a788c5950c3d3c3e16685da9e1b0cc44bf4f0b8c16359a784c73f0bfd215e1988337066a215a783c1db06d938f60958e3c9e0b014c1ca4f0383ae05626abc1c31aad36a61228da89aa305d46a8468f848a1a3a731c0eb1cc50d4e15b83529c1f0aec7074f0181f21d623aac0e30ea9248e21f892299f3041c67c40a38072028a412c3c1104939ee07f8e7a9d0b07347424e1981fe386270bc1c51c2d36f60b68dbc850f0adc143474f81ce1d3a3a5c4250e953b961308ee48437014c10d4ed1883e3b42764c18b1d993b1e1618ec89c13074c76340a183a6382201bc037014105ee0e4817a9cbf03dc72f4eff85a208d2329c0f70ca51cc606d87309b7f163c3e34041808236fa0d2c1d303491a6e164869a9dfb313c62583b514f53bee025821e87f30fe41fb847b1df30ddc24d4ef78112022c7164ef5887a0b3406b4ef38c221ce2778c1291d493bbe1ac8b269ddb0b0c1194eeb83fa08c2774c16110213b9e2f883289dcb01146b8472f84be1cba771c1571bea0652770c0f3015536ae14b8daa9dbf10dc16685790b613b760fb823b044d142e21e81d90c4e142a76dc04f0279282e5058edb0b16270276dc9f3141716142c389c282e705cc50e49238776362a2a6c5490a9a248a3a1ca0b0e853b665058aa70e522aaa535c9a5025623aa505ca6b14153b5e73b89b491e7058c08481ad01ba23ca76ac1f70576089a70ec0ed1c39086e13681ff04353b4e0e9810e9937326c30c4ed186e20ffc1f04dfb816602bc0d68dfa99cb08146724ecf823a13cc6844ecd81ea020a765c17501c201aa764c267046500fe01f83c5071523ce0de88f31c2d3b1e21a84f10a153b1629783ef0af53b0e467821311ad35460df8d50870b025402f83210632081c2f98385005516be0fe82348b5b16b406a85ae9d83179c2f68267040e3afe161822e9d7b01340534a2f945e059c5984eb9808e01f2756c63305b1349e07b8d269cdb39b428d4ea389ca141a704c4f11a11027e0d880dd013d362e6c583c7079a32026c5cc6d07a631c26bec1c5102102860d880dd014133e601b81af025d19b6097865d8cba19b2677c0cb0032068a325c03701ba192a5e3c3af147d20961dc882497330064007813d09a604d231ac3130e6d028e15080a288ab18d422a4ae78b2a14fa551cd6f1af929ae1df83bb07823222523c23d1c11180e2fa8602943f2a8c2018a1a941b3a3429f4a0b94160f441e98c84941731fc1ea8c80904b0ecc54846478112191a408c2bb1b15007600e800f072d192e0d8864a8ff31fe45e381af15ed1fe60d881ab15cd178e2f184a28fef0fc42bd47d986e6) (ReplayFast.packedGroup 6 0x134430450a9a11a1774616860909ae1dec09b90a786d62e12846cc2d0c07147430442818c062f0c2cf908d0bae147414047ef85ee14a43f750a583de0db2848c199212129de53b854f0ff9203e25884b7101d3aa623a84b109151fae30786110fd52ef614e829916b5102e04e840a968b151c1e08d8a96673aa45994b3d95da2ef40d78b4495df03240628ea109a2141a509c1af15dd1fe63fc8b3c942328448528a0f052e284a852c299053a2972700c0bb1c0129de04285470ed620fa52dc09501261602508ca1114b60a8453b42ff8052009c17f50a3804e1204850d04909e9427e2a485ca9adf3a4c760857c8e6335bc398484990f204ac424509d87d615ea84dc43b0cd142662788cbca12f256c1098930a12b0cd442f5093804a08d2173c2e7045609ea68ac0eb1a29424617b8343850a0d0a744c60b06923a22847cfed1ddd42362cf85d720ee17627e5c3231f9635d2845c38309da0fea844c325065207547f28152a10f11ec24c90859da613d2841ca63077e304a6ebc0151bad420602480aca0ff03d40f94fed887a3fb278bc54b1e2d41f602a805700b628f283dd055049a35e283cd02506b22c9c1b681eb1c7141de6fc8cf29f5311d430e84ad1f5141d60288496a0e73374838c47519e141be1a482f9067d41b60d881ab15bd3f262f48fc8924f12ac2a385fd0c12249a835c43d0b6141a61668290985310b41d5425998520964129824717ed30a6834823b049630a2834cc07047e2ff25e2c55b0c112bd65e281af03562bd25e2cae503622f1259ecb3d15812cd659a8ab69a5f03e46508023002e035c03f83551a5d2d1e59d81ad169d2cf65a881ad16792cd659a81ad168d419e55b8b578a7a2b025a0cb57159206b45a0454da0ce15325e5c1b1035e2f2a833c5510a9224e22abc2131295153649d89f90aae153282ac03320a9419612d8072a0c700cc0364a4182c605d40bb8a40a0c30094673505f804a04d282ec15b02a5416e105828ea0b3082c6734d799af20b6282bcd331c2d4156126806aa0a71a0c0f14f07868e3c1a828c58d12a1413e05f80d308d5413626981949f0b10ac7c2504b87762cb281ec013207941260e981a2a08f075c0ab4b8f82de2e3a104c2f7060e08241a04b8f83b62a0c5c7504580a6375c816504386360db2820c08b01122b8268ac2b31a2a0d4a81fcabb156a1a4455c503d804e0e5281dc029004e0bfc1bc503981160ab414b8d1698570c3c6154c0981f2020a5b7cc09060a2dba81bc0131ab540d610282c90459073e08a81ce82ab055c0aa80bf1bd140ce1bb8f9ea06304340aa502f85a208ca229c41f08a540b6029821ea05711d42588638a05310d41fa50279e3216842bd502583ca408e1ab836ca0431c7c3b1501f80a62c4a799c7110ebe14542df86189c1b18447994d8580aa361251cc2070461210e13081fd045900fe1ff803e90070c3c706466381f201740ec86628527024c16480d6841b0a4c147820d0af51f7e08a80a08fab03e428e8fd48d53167c2ec40cf94720a043548e950fc60cb43de87cd14720a043548e950fc6210c3ea80cf017a018c030805f100611bc226901e8f9b018402e800f00364082354ca390faa0cc419a86a88f53167c2be46a980c20174007801b1d2a1ea43e686a90fbe4086176821f04e5340e0ed8d02a03f0e845d5830f1875407626a8cb6a0371bc4369501994723a548079019065e0a043c8501985021f8a80bc0e300dd405619787e28fbb0be43ee50138afa09fc716501180c2017c191500f86620cdc3bb500d85ee0d02615c30d185535961da8c769a0713246b28d02905b17bc2f383288c5f184417b862e8fab0a04416833100c2017c3ea83230faa033c06583590a19402e00c800f027918e631c85fea0131bc466e500783b20d8a731c20b05210d4e1598e6281bf070c1a940a381be028a0bdc10d02f540162fb8c9689cf183c27346a580ae1a92801c30b1da940061e3803500d93ffe0228cfa9ffb147465b4ffb99d6176a7fcc5f5192d3fde07e8d589feb134c24c4e398b4a38e27e2c5491f893fce23b8127091633d46804fed858e3a027cdc35d06b6035a697c2e506d91d6e3ad85fe988f05341944c0585a21762600c5e90bd6047a58ac5ef0bce0c9a23fc47b08fe3422203c4471f36101c2ef8d2e962702547f64b05960a311c58a829d18092c16582829705422c4a582cb05053230027f8c42f0a190b06160828e9fdf0a1419f4c9f817e327a0e7c1cf02a528be517817102be2902711c0251c453fb61bb802a9fd70e0c1fa4fe9823205626f5c3291bd60c927ddc0bf1f753e66167822e98b73e6427a4c5785a616da540ca8118ae0ed462d4fe79f3e13d27ecc5dd1fb217627c7c4b71f1d3f961948fe3823217ca7f0c5810b460a3a7ebc2fb1fad3f7e7ed85da9fbb075c0c94fdb8182030c2db4fd9886211a27ebc2fd00553f5621784689fa70b441174fd1888e146a7e7c47919fd3f262f883248a17142c7e44fcd8bee3f2a088c111022617ca7e5c2fd0649259e17b82f512cd3f260eb83229f8f07ec6ab4fc58b16359a259cfc5095e12ca7e2c8a7097a26a2259c4b3112d38866fe8cf2914b22942598fc487cf105c71083e7198d269e23b84ea914b229425e89a69f8b12bc44a4a3b974a28ec1dd8ba09f870cb4197886087330e6424c4fc183fe)) (q (ReplayFast.packedGroup 6 0x2abc55881150b6611546bdcac7030635d22d9c091083e16e42e18acb198216cc2b483e509ca06a26b9c43f07ba382c20a8e7501ee09c4658807f12362ad400a823b1d7e2ada6b4cd1f1aa635a40df81bd03762af45578ab11cc20c2418d8ab71dba08fc1138ab503ea01146bd4d699a3e107c1b980e900b6023436b86510cfe1a7436c8d69156a33646588cff018202fc0618511185a141c55b84e5047e0f8422582e09ad3347c02d808d083e03a436b869d05aa076c1258d1505c22b2c1b685b91bc1347e15582ad055e2ae455b820504d208ba67fc15b03c5334e29d8ac8994b3294661cab70a7a327a652cb8b157603ac126803300de190c3198c69193f10f45654c699576093407582b3142e170c74982dd052e2ae22d0c0c30b4130fe557805715720b3c551807f01b203d407b8ab3157606f41259038985b07f4130822e97fb0dbc5658beb8a7a2adc1348ec9158e127c55786cf839205fc81b815286df10f43678aaf03920dba367c49f158e062c6da851f197a393c26d436f81ea05fc0a981cf02ae1f240098ab106120b1c16982cd05a2329403d8abb157a2ae455b8ac5046e03ac0fd8d1e807f0dbc5c58a7717a22fac55d80eb0b8e14ec55b82d117fa10dc561837b0d9e00fa5fec0f500ba39fa5f8c0e500dd2fae5e88b8f158e062c07a853b156e099403d80151fa52f5e24f8aae97a314dc565445781d6171c22b4b8f8a6e2b2c21e8537171e2b2a5e0c2d1175f14ec55b4b8f81ea127c557853b039205fc3e482d1156d2e2e1dd83b7075e28245c3cac71b6a2afa5bec2651ad201fa5b7c14f064d2ca60b18d2c95a710347c24acf885e017407c82d30c4e330453b8ac90b9e16d2551c42508422b0c56280950cc52a660e184f115612a0e1d28ac094eb0e9456147df8fbe2ac252bcabd06ce2aca52ac28914931a6c55c4a179576285c519c5371591285e15980eb046e0eec29e8ab70b86098c55a80331ba601ba4d4c53d156d25ce11d8ab491e7043c24c48ed81ae38e446ac42f0bb5229e17785dd01f209f2434c86915260eec63a4869875e0ed4552484790da163c44d47298e5208ca3c1c78314ae059c5c3478382f228ca3bbc777053a0a5c5694777959e0a645c547298b5e09f2373c855114d19be337812502522352337c8690256211a336c66d16fa100c562466d880a0ffc561465b81ca2f041bd46038ac6175a2d0c029075911562108513076e115a229c3ff06f615ac37386d907c51046028813c86f70ffc229416d808e01fa09bc13717fa097452c413784a2094c53a400b8c0a002c14086030bd210bc662850d193e074c724400b8c12002c2eb8591026e134426b816d112218643af89a50de23bc20b6c2811352225c3b589730f0623b209bc4ab0016175c2c8813709aa0a044db86190eca1c5c4d688911a0a23aa09bc281136e26b430c875f0de22694084ca6b1cb9041e5418b8f1651002e6f183a1001502a61dd83af1529002e2eb85a11ae60a040058c8101521d0c54f8d8b01ca041c0ad84d709aa30b42868c3f03ae07640e98baf18d22f5c15d8da8820f002c09b85d70b4235cc2ee80a90e862a7c6c581091d022fc464087290b220a0408380d705de05b46168c3f02ea091452a416d89a21432097c39706ee105a084c01100462bbc1cb4107801602a454f8d8b017e075c0ec81cd03a62ebc5eb8bf118d223cc75e8b208153002c64085d70b42177414080f701520bb404140a984d602a46388609007a135c28681d3021102a660b83c3190a06241828b7a8017175c2d08d730bba04dc1408a771d02002c07b80d71982075c0e980a9025e04246718e1d020d042630286090bd213547248390820f042408383c518be2c5c5d088f317d5041e5f6810718c905761e28c7e825f00f430440a981ee09ac03e8043008e36cc08480a917da0f145f5410997aa0f145e840a996de02a41e28107975623cc58e40a9962e23cc5d0403d89ae1412005c1370bae16846b985dd14ee3a0414085b90e86002c54d8a53078a03a4546803d0a0a14442688fbb0a1e30b466081b903ae074c5378a8720fa28f452482bb011202a44798a168153104402680a915320ff422a403d850217742eb8d730b4204dc7408a5309ca04bc0838a6f1d1e30b45308487092a143451481b903ae074c01e8a3d149204240ae81ab0cda067a097c5dd026e134427d8cc301e204bc1f88390825f105c1c84107850217742eb8d730b4204dc7408a53020e074c28641078ad229247ac83f10af229e40fd8391092a143451481d9020e06ac3378a86801704dc2eb85a11ae6177453b8e8107a62fb46c582810ad21ddc1bd8487092a1244286850516ee075c0ec81d302da00c45d58c6509ea2f5408285790356313c097800b0cb50dee09b85d70b4235cc2ee8a771d022fb46168c3b07220ff46698c1315460e5c014837a95470384028804d16ee2c740b68aa3006d0dee1cb837b06ee3f82669c053072e00a48164777826e175c2d08d730bba29dc74083d317da362c2688777187630b63b582351857005401483968eef135c1e982490eed295642d886308ea18646698cfe8eef03846b9828102ea18142fb9047200e2eac6be8c64826f0a0402e805f00c2018c0668c2d211a42a43a184d109ae1dac09b851f200e2e1452a877718562ebc51e83d3175542a661690a92157) (ReplayFast.packedGroup 6 0x36d432a8bd7158d1a4e13a82db04c22ad40fc8ac106de2b2402e803f158a29dc1158e1e85b70dbc5648ec9158e07e45608275093e2abc6ad80151fa62f420fcc1f9046e0dbc56480f504a637bc55a41f984ea0dbc5648a7701ea1a5c0e4817f0caa2afc0fc8abb04ca0b0c6c88ec90e7610cc56384150cda249a0fcc0f506de2b2453b82750d2e1b3c56585c108721ac413a8261156a2e1c55e82b103920dbc5648a7701ea017406b829304562ae470d829703f22ac416d8693050d1b3e168909a8d631b3c34bc275170e2af41b78ac9155e1a5c21c8ac70d620c343ca46b184ea017407a81cd06de2b2453b80d705a22b2c6c88abb05562e1c55e86b10d421abc36081cd038a0c341a883530c2e2b14290850c8b331664653479582d6333a13accd304ea2b1c3ca8aa315811e564b98ab684eb2adc1b78ac904ea19a629d8ac084eb334c21d896f06de2b2453b80f50f2a2abc0bf86691a4a0b1c13a479599a603d45f5879500f92fae55b8cd3218a2ae421d896f046e0dbc5648a7702b62fac55d8dc3058e2ac40e390aca19b371c56050cb958a37c66568ac08cab011c32a4cd386de2b2455b8539159525be55b896f15960dbc5fec539159125be55b80f512de2aec7648ac712e62b048628ab901062fae0fd82af06de2b24121815b02fe2abc18782270d1a1acc6674bd782fe2f5a4b9c36f19a525be07a896f0316020a4b7cab712e60da44b7497386de2b1c564860906d22af418582470bfa244a1b7c36f17d62b024b7c6cf06450dbe07a836f156e09a448dd0b10b33005c03f436f81ea32c455a822306de2af415d8973046e09c455d830b20061a346a986b30d42166456590c51c0e2ae400b837d052e01f465d82d902fe2b1c48d896f155d166607a8cb1156a25cc11b836f157a400c6a986a10d1a1acc1388abb0616088c1a98ac517fa2abc2cc896f158d2ff607a8cb1156a25cc11b836f157a400c6a986a104e22aec1a98ac5085a07240bf8df092df05040b58323067614844b7497386de2af411180f51d9205b4041807f158e2afc0bf801712e62abc191831312160f0c6508ac497d72fac5658bfd08422b142e78cb4971f3b7455a4b8781ea433403f82cf039603d402e826104d22ad45648a772196035c5608bd108622b1401fc03f171e2e1a866c2cf039601740088045008e2ad455f90cd04d22b248658ac1007e2b147fb8bd0a19b00547cc50cb80ba03d40e58a77059e10e406b436f88720dba69cc3ad06ea2afa2ccc1c505621a5c50480e30d1e059c12b8ab71a721b1c319835105c2185c2dc869b1572022c316841d0b322b2c16885b4a193381c56550c5887603d402e8093059a39fa861ccdb15692a8e65d8795802e381a1b7c79515822fac56582d315460dba3cac05d01ea1e5455c8cb1156a43241388abb056a07dc11b82230396430c11386891a860a248628acb0ad629d2864c05d01ea072c111807f0022005c06b82d3218f2b2c1d69066a18b0b4c703843b0046035a861c30901ea2adc1878de9955e36b40bf8de8a1830cf40d050bf852e093448050bd837a06fc85dcaaf06362af27f1c1171fc51d4602a87510dae2abc0dd81bf15622af418d8e609b1f03fc5628da901b203dc50480fb156642ec55b808b018603046c78ac10b4208bc11a82370ea20adc55e9063862a0c747d14d8f81f62acc07b8a0902c206f4045805501fe2b1406c80c3017e0eec831863b0c8a18fc36b86c90d0e0ae455e8acb1bc2189c2dc8d8f0a1942ee0de82b50d1d42e60ad816102a22aba85bc3c1159142d62bb8ce4a1671a3c55b491b95862b1407580e915762acc70582711d922afc20a8e75158e0f0c48d4973808a25ca858ce67075942be29d85b50ba22b22856c05d01ee035a594c30906362ca455750a987760efc562851d158d423636b8009044d3e1604488169ae3014c6b84ed181fe2b1406c80c3017e2afc73a9001078e18ec32286cb0d923b4422884e50a22141a7accc29158134be0df808b056e02e43628db9102f068c55847578af20a42343c08b056e34f20a6c14f00be056c184841d0d8628240a68ac71eb21d5c560842508521a1c5618acb156e025416880d68eaf10741d5414d9d021b0c504841d029e017c6148ac1084a10a45618acb0a3a053404a850d0a0e2adc2fc84ed06320b442f980d7102e15d4231906a8d87060c697414d80ca02d405b841d087e05340a7815b06123e1455e908d1566065428e850d0c2e0d44361863f1aa61d5a846c05f1ae62ec43438ac69b2b0abc15a8abb1b2a2ae281bc4310c4e14742864f85829e017c20e842508522b0c56580950c4e3304286851d1eb134be0bf8da9158a34bc55e8317063e3e14560842915460b4c5654f8586fe32827accdd3032a03e4740cda91589374e5d88da98842107c6c5ca75158134be69780f9032934be69781948d0f02c405b841d077e10942148ac31596025406b82cd058e2ae455d81fb0482089c34380729a5f05340a7805f061210746978ac1084a10a45618acb012a035c16882cd058e2adc55c8abb047e1a2c6bec0a1156135ce0c08d7486f3018482a806b156a00b40fe803500560de455f4697831603d434b45b3874216ca6b4c1b9037a06ec5578ab1030604540a945b381d20dcc02d841f011a01746b98abb1a3e35a436d86e91a7a06fc0de81bb157a)))) (q (q (ReplayFast.packedGroup 6 0x3a65608425011a016c01f8ab3156e419c5658acf157a06fc68d900281cb0394074825c80e301c456080d3075501c60e58071158a10840e88ab700b206e40e68ab301d207640e98abd156239a415d8313011234f43528d5302b6058450481d1156e02fc6928083156a08dc76a4667802e01f2038c0711592074455b80d30a761a4a332c28f15710a7e829868c80e301c450481d1156e199455d82af053d199605f80d104e235da14fc071141200fc559829f02c6072a14fc1cb03a62ac40ec8abd03a22adc1898d6d0cca074455b8071141236dc5c7407180e2076455e41c7838e2b0a038c0710397075c55741c786fa381a038cc3f03a22adc18982bb037201c45c38ab301c21a3a038c1d1156e199c68e824503a22adc1898071159206e406888111daa038c55a8e19157501c60e88ab704920a7c0708ab30392071c0e58aaf15622af41898c3f170e383c66580050c8201c2551c5d308dd0a7e0e88ab70492074455b81b903ae07640e68aaf053e2af23abc75715850a7e7748ab283a3074414f8ab3007e07245f58a088f2b0f341e08794853f074414f81db154628241328163155e07541b64aa382ea074614f81d11576099c1328ca7159125ce06980bf08dd07460e8825f81ce038c12ecab3007e28220e8c1d10d4218fc12f8a09007e0b540ec836c83a3074414f825d12e62ad46498ab9055a36024b9c1fd04c63bfc5648acb0d9f0acc367425f853e097c564826704c62aec55a80e320a9097e14f825d12e62aec12f8ab5006601c24b9c0d301c631648328abf078218562848ac083a30a7c5518a0903a2097c1318abb1592038c30a863b18b2419455f83d30782432a30ac29f03a2097c184865f170e408a0e8caa314120a7c184825d156a00cc4b98abb04ce2b24038863b0cbe074430a407180d601c407283cd07822b143cacdf1157d1856551829f156a25cc55d826715922824019830904ba06e432f8b87156603843ca8ecb155e19040a786830d66078c667833b0a2218525c3c1c9038e2abc6968ab092e72a8c504803306120974071806b0c76197c0e88a49157907460e581d503a22acc4b98aae9493038c158907b052e2922551c29f007e0994811469387562b0230ac5fb09c22b1a14fc1d7053e32e2250c16315650a7e05f801500fe2abc504829f09422aba14fc16719722acc0e58abd038e39a4558825d13fe07d40fe8205156a2ae419e88c9036e19f430a829f050e415c34a44a194120974070816109422b2c65c81fd040a2ad455c803300d6190c3198693157a1e546d58aa2894328240b080e103722f5c5c384a10002000c01986a5156a0acc15c8abb1cf22ae2250c16104ba2e1c07081b9094201ac0038e90894330fc02a825d037203845c38d9f1a262ac415f81d11579097612e8237017e0344732425d81a2282412e8ac91d0e128212ec25d141132e6068822e994f075c0ec81cd155e1e545594aa395922a8c55d4c3f82ea2acc0e48beb82ce2aba5ebc429084e362a5e8c26706d92e1e18480d104652a8e05f8dfc924f3a4c55c47959412097455e830d141203843ca8ab50066367c4934a559cfa2b024b9ccd715611ac63588ab520f60a5c4b7cc931571249e0e98ab08f2b076c747836c8d9f170417046b183b61cbc1b64697861208d2349c205157207f455a80290042006c7038ac1093e2b1c21e8cc10c4e07646c78e85206e0402339c2ad1b1e2aea331c1d502b119565e88ac08a6b099475f44a184a22ad2180c43d17a10b8e11b826904ce098c5048abb156a00cc1718ac107762fc431d8d55087a2aec16885b10ad22952171c033087e10ec28482e3157e15a41e38bf10c763554365828915723b7c561866d083e0dc41f142e385a210ec2d8425384d228ca085c253157a10842508ab7059e042c1718acb0a6e2b241348e6485c7128455b814105c62aec1328fd31d26005461f42e38842042c01f8ab301d206f402d805d20722ae40498cc08217128455b803f156603a40de805b13fe03dc55d903902162ae43518e9319260d4c1348315063a2b2c56490b50a6a171c2f982e308e60c046c444a1807e2acc02e853d0a762b2c56485b31586195407b8abb055e128476e4655812a3302250c10b0d190d361298abd069a2adc567836f8a7a2b2a1a6c2cf069a09a45648a770cc50d3616780f91cc90b6e1298abd046e08ec1258ab715760b3c07b8e6484a7094c0f08ac483ef005411741e180b600fc55981bd02c6108407481f7156e0c3408582db0cce34cc36386810d0e078455c82050696022405c82b1057e2aec56582651fa50d2e0da867319321ad4716834b069a0afc30c42db807e2acc0de805b0296001c73480b90122074c15882bf15762b2c07b8da2821700fc55980e902c606f44ff8ccb0d06052c69681e10942040c0858e69014206d456186770b661c9c29a8ac883ef0c340fb823b0576089c13ac68d1aa6332c69e80070295094e186803f1566058c0de8253156e07dc11d82bb044e383c3468ab10d8a0d4430b81d30a3a3fc2129c03f068e094c55f81f91a15094e01f834704a60db42ea8e5e84a700fc1a38ac904a60ecc48f81f984ca0db201fc36f159209d45c38abd03f22b0416d8261156a00fc56286930caa2afc1d98697158e32e40098dad12e20c34557469783f22b0434980f5093e37a232ac1f91582) (q (ReplayFast.packedGroup 6 0xdb2188c0df02322adc167803f1f21046606f80d5004e0462143c0df01aa030408a8ab1004e006400f81c3157a330416790c682330eb45ab40df81be2b0418883a681bf037c56586651351037e143801f003201c418880d701b2037c55e8665156e016408a8ab10112046408b80af004e1a8c6a485691aae2b0c18f8d690be615dc1b18ab9061207ec6cb86891aa6350c36c8d3d0516066c6c4431f80e2037c18f8abc9aaf15d418f85f29a931a8c18880df18ae2af2351c0df0c4e2af2143c311004e0a1c311c3ad15810a1e3328ab706de0c4400f8665156e0a1c56480df157a189c2da85d1047e2aea18fc623063e0d8a2dbc2451411139e21c8ac08623199455b843d159610e45ab40df9a9210f406f428780e2090c1248abb215a282206fc01f003201c406b86a31a4235246a881151562070c3328ab70232045c0818027004a35a406f8ac31b020a446638ab909ca430206fc0271a92381c5608d51022a2ac404480af0386199455b8059022e046400f801900e2035c6b486590dba195c34c86a30d8a3484081802506e635b414885b71572185c31081fb067a037c14385f31aae068418885270b12139a6b6c05900e215a41f284e51b1617cc2bb8d6c9b1718842874d898ad20f941b98d5a9b0301642b485791adb3f1c55c4d6980e2381c5608421158a35a42128ac29ad335a423184651f3e167c28646a39a92354408a8ab10386199455b8059011202bc05c8da9004e045c08c8d49022a2ac40e18089015e199455b80591aa202e400f801900e2107406b86a3158a367407c8abb1412090417085b91c0e2b042128ac31ad316c42da85750c4217ca6adce071581354600c801f00e2036407280d708622b126a4cacb0cca349655b8d1b804e14f41d48ac099a7195c3638db88ccb006400f80710cca2ca606c80e501ae10bc56246658cc22b0402d81151562424c18d8abd0386045c08c83210be60c2404480af0cca2b2c5948ac50842195c36380251b722ae42bb906896530454558909306120c6c55e8661158219945658019003e01c47fb843101ae03fc821466580b6070c04480af004a10a432b86c71b721992519c253141228cc50b4661804e0ea229ac263156902be01282ab19a602bc11a434d807e099407c807915662aec56281630b8e0ee444940b380e2052c24f850d158e147c25040af85fa0c246928acb0a6a2b0468d856919a602dc05980af0556040c01380130032007c012822f046e1b0455d82ad05622ae455e85770af20c6c18e85f315862abc64a811d06e62ac46a48a09007e09845598ab51652127c3308ac70db20d341cb83e31cea2b126a4c1670296367c66580330c822ad40398e87216d349629a8ac119a60aac01282b3157608bc519c267146514d666980b3015e0aac08180251a4a0c246a48abd06362abc6a88acb05720acc55c8abb1cf22ad41178535046e28240b380331b76052a6a8c0271c0d352601382bf2191349666982ab2125346e6698d1b15960ae46728ab89a3710f466982ab0032007c012807101ae0a4455c82ad157616c4177822e99a72adc15d8abd056a418455c4ccf857a2b2c03884311b2932e676f8ab8994f00a41d4479580e20562032cab301b22aec032810102c206f418482d100e2095c5f5814b1996190403990550f2a2ad461fce8715912fae08181a31cd11b060388267159229dc36082eb1b211b0621d830186022b021a5c63b0d8207141a58d509783108c15f8d3c971f090480b4b878a7a2adc1338e928ca710ec03882c7215a004453b865315912b3e53b8ac89203240455b82c304ce0bca480c25d14121084072805b00e214f4565843d058e16c46f08569157a24046c980d7157202440fd8d571561240615d805f155e0714347425d80e200fc1388ab31c0216cc56184351b220974856429f858e0dba0e5c03f156616cc5618435012a01c414f8abb01ee36442e881ca853f0a7c32ac65504962ad232accb101823a1c11f8ab6853f347c2dc803f156635a421080e500b60a7c55a8cb119b203040c18e87155e2adc170830f0d421a746a9908c853f347c2dc803f156616cc561842101ca016c02e829f12022ae432a8acb0a7a2adc1348e928cab030421a85791fb6422c3108e62853f10d404a842101ca016c03880d7053e2adc29e8acb059a40e455c429f80e20a4c1688ab91596022c14b8fa681d3378c560803f156610bc07c80e9158e35a428e846f053e36dc2ea8ab51576092c01f8ab30baa2aec07385cf15960acc2148db7156a16e407c805b00ba01c432a8ab705262ae4480c08b052e352232ac5cf06dd0a7e21780f901d22b1c28e846f00ba01c45648a7701ae0a7c1748aba853f2b2414f842f01f203a4563851d08de0b542ec429f80ba10bc07c807114ee03a4563851d08de38e428640e981f210bc6f18ac100ba01c40748ac914ee035c5e08655159103a607c842f1bc62b0402e807101d22aec1388e0101ae364412ec2c703970dbc55b40e99b6e2ad407c842f1bc62b0401f8ab301ce03a4685823704d22adc29e8acb159e173c55e846f037e400c288829e81d30b5407c842f1bc600fc02e807101d22b0c04a80d703962b2c83381d1859e0db20e5c03f05aa2b3c1b640e99bc62b0455f83b11a3e00fc55980e71b6e2ad407c842f00ba01c412580e9052609a455c82971201) (ReplayFast.packedGroup 6 0x282421885cf00ca2adc08d8aaf001a01c46e7811515760abc12b825f0b2210fc4ff8d970eaa354c35082d9053638d208dc30f0e6d019655d8257156605d4060825f1d0e16c455a8569207e324c0328a492175037e55d85cf0862046c563811d01be16d208ec25f05560b4c16682d1157a2ae455b830b047e365c6a98d2b0d4218ec16c8297156a36dc504817900e60f2c1df90cd157d046e2e7843102350456564843101fe173c08a811b8a3a11ba08cc2670f85045656484310b9e32bc06fccb70ab902e6006807102a502de1338ca7045d02d671d8ab08163109c29e8ab700b61b2c6aa808d001a01c40588ab90e9615ac27280b515760b0c133822f03ea0a2c19e8d09156102d612f86d7038a070c55781a9156102c6213853d156e02341648b871d263a1c55d8a17046e2ad412f8ac50ea22acc21f8bb10d960184038842f05262ae465f874a80f701c403086430c6629dc06b8d9105a22aec565825f04b61b3a033ca09016202d405b807b015e01c403380b3858e3672057c00d004200440118095158610945cb8ac080f7018485940679566282455d8067083a01c406b807b156e02bc0328a0902c202c405b86b0815f2acc504841d00e2019c313850d00e238ac6f0407b816202d405b868e80cf0b441698ab70c6a2af2006c071003e006401380df155e198456081151562046c08e800d083a10a4212842115962b0c56284f107f60fd42ba85f30c4232a47048ab30a3a3ee456382d1058e0b4c0b28ab715762af40748635141100360598ab70cc22b04006825f03420a7c55d400d8cc22b0406f8aaf093e2b1c0598ab7001a06f40e28ab3157a0f841b7400d81be2abc0598ab7061e003455e86611582037c557849f158e02bc081807b02862b2c08f83e109421a92006c6611582037c55780b3156e015c0578103062601ec0a18acb023e34f432886a50c7e354c0ad853b07420e8c564800d1daa04640e58ab4801b056c0598ab701be2abc02b8103002608dc112800d00ce02e20e5ccd91411050e0598d2480f702cc55b8661158201ec0458ab9059a0dba03dc143157603040598ab701be2abc02b80af0206004c69e86a51aa6056c68d8acb059a2ae46cb8237048201ec504414381662adc330829f158102e60408a08816702cc1648ab905a22b2c04580af05862aec12f80df155e015c1678abd038a196436e81430dae19fc32b86c701aa01c405c8ab3038a141c28785110c2e078c0a2835082870454558866115821394278874b158502e605982c91572022c05782c31576097c06f8aaf00ae0b3c55e81c50cb21b741688acb01aa045455886611582127c563851f074e32f456184e50e9502ce0e58661158200940598acb146608ba059c0df155e0d3c0a1814503420454558811b0cc22b0402b80af0206009408f843d046a02e466580b30c4e17e4193434f8342037c55780af020600941c08a09007e2acc0de84511596047c1a744518cc22b040128253045d0e0606f8aaf039606840578103004a0e041a781bd038a295a1f0c43d0c4e3a121d3c43521310e063308ac107760454558802700e202340008ac300da10d427883f50c8a141c1fe86c90a2211421a7c6970d49072e0d081151562198456080df155e015c0578103004e006400f802500e22b1470f842f1566035c0de80f91412058424f8ac70a3a141c27284f1158602341b986510c9e1b6401a803307c22afc55a83fd1e09068600c801f00e22ca208fc025011602343ab8ab8822b04541c08acb023e2adc06f8aaf038202bc00f8071058e35440d090ad0d1e28220d0c381193d045606f8aaf023e2adc1878abb022a2af41c08acb01be2abc3308ac10032007c038849f158e10f46608de10c4e40dc7428ac50202072c2ee4115822a097c1c08acb023e2adc06f8aaf038202243308ac100ae02bc00c801f004a01c40d086510cae0d3c36c86c7157210f414880d70ad215e4561837307ca13947dd861706a106863308ac101be2abc00c801f00e2107421080d7158a03e45d88a090c6a2aca08ac25f07022b2c08f8ab701be2abc0e086611582040c013807101aa0b4c1668abd15720c4c19e8115069e068421284e515860fec2d5850e8703349408fc019003e01c408f80e504be2b1455d82c31b39047e1c080df155e047c16482cf15722af4186834e823f0e9c56580df155e065c3308ac1004a01c411a822f05fa28cc08f8ac5093e120c563842f0a3a141a1d3c08901be2abc0e080af00ae065c1c080b9199630043308ac102060094168823506120bf421e80b30c4e0c9a1c0c6611582037c5578019003e0094038841d085210845658ac505a23fdc6ce823501ae03e40328a08869f037c5578089038202bc02b8cd2863f10b45624311848a2ada08cc11900dd0a1e1208b8f0233001411341158ce21b1c1c040df804e04645658d5b01be046456582c715760b4455b823f05a62af41668ab91b4a037c08c8acb05a22adc02c811515620b4c55e82cd15720cf40fd82c71576097c14380d5011202bc08180270d12354c6a1866b1a7a0a2c0d084250ad20c7a08cc0df06222aec1618119156d0c7e27283fb15850c4606f80d5004e188c08181151562037c08c8ab7059e2af41648ab9067a0a1c12f8089015e0c445048055085202e469081a109ca1b1412b82d5069e345430b8ac51952))) (q (q (ReplayFast.packedGroup 6 0x2de05c8ac904ce0b0c05b8d77158902de05c8ac904ce3a4c55c807101ca2b2c16187c3016e2b0401f8a091d820eec21a8581158615ac01f8a091d1e2ad41338251124103961338dfc817300fc5048a7701722adc0d48301016f0b0c01f8a09016e0c7a05cca7700e214e429d8acb15820b1c6e24059840e08ba01fc059158203945648baf03a22b2c05c803f15660b448178e931fa630b485e8ab9002a2ad403f808b00b22b0402d80e51592036407b80f915762b141568297049e10847d7405983a22b2c05c805902162adc2d08fd28217039456481d11596194c55d805901f22b142e382af0486071c37586330215071e0728ac903a22b2c3298abb00b203e456285c704be10ec1d6837506fa2afc56183c506f501660e88acb087603945648a7700ba01c406b803f1566074456582d3157a06fc1668ab90116194c55d80e515920b4455b824300b20aac12f80b904a62b142e3874f0d3a1b5c20f81c683a303945648537158214e455b80b903a203042d0822e83a3039456480b90a6e2b0429c891b156d03a614b82dc8173039456480b91576099455b80e91596194c33440e981ca2b2405c8abb04ca14e455b40b981ca2b240f08acb14ee017405c8ac501f201c4074842d01ae0b5401f81e303a22ada0f1c0e517f907860728ac914ee017405c8ac501f201c4074842d01ae0b4c55e82d1156e0b3455c8237001a1a7c40b40e981722b1456080f901ca2b2453b805d00e214ec29b8ab715960b446ac40b99bc62b040748ab701722abc1308ab501ca2b2453b805d0a6e07845658abd1982229c1a640b9817200fc55980e51592171c12f823703062b1c1e785fd1bc62b0422a86e90e3215620bbcd15159503a60728ac90b8e08dc0068071055e03a455781f502161a9c3648c33158e0f3c22b81590d86054a085c25f05c103a60728ac90cd200fc55981bd055e01640728ac90b8e097c11b80e91a9e107c53a40e9811a29d2072c03f156605dc5578057037a03a456280e5021608dc138826904de2aec55b8ab502c6347c1878edd0d1a354c68e8ccb0d061a840a581e305c2001c22286568217081401f8ab302ee2abc0b180e9158a00fc55985b31586003408580891af9042e1128abb04aa042c42c81f719b22adc11c8ab48217089455d8d1f02ee2abc02b803f156606f40748ac501ca108469e8d330dae19fc0858acb0b662b0c21b807119fe1444283850d09e2189c7348e17157909560748ac501ca10840bb8aaf00ae00fc55981bd044a2aec68f86d70cfe195c319810b159616cc56184371c0201740068071075e2afc1bb8b9f19fe144422685070a1a0b84276862104963ffc55a410b82ee2abc6f18ac10216127c563410b82162b02112c03f156638040748ac501ca05dc55781bd00ae03dc1128acb084609ac03f808302c62ad400b818f02162b048588ab7061e0af413a8edc821703a4562839b0216419a112c0e9158a00fc55980710ca6089456085b3158503a60bb8aaf007e2acc0b180e884a703e42cc41e384be078a112c437058e42b20bbc00d00e2054c1128ac5007e378c5608ab30b662b0c1298177157603dc12e4253956606ec3ef422582b603a20bbc177040b378c5604177801a01c40bb83b718662b1a0bbc17703eb00fc559800d0a2635ea0bbc03f156616cc561800d02ee2afc02e8047162607d468f843f00e208946a9815902a60c240c182051a322ada112c0e5001a01c4340905d03c505de0068071186600fc55985b31586108402d8d1f01ca2b1c2898177044a078c55b86850cfe08fc29e86330dae0b84565808b0b7232e2112c03f15662b1c28985b315860ebc21f8205807e09a404a805d001a08141258ab503fa32c4022802b018202041c18843070a063a102c5251239042e129839b044a060c557810b1576399c32a8204821703dc1358b7d156a0c2416d810a844b094c0fb4205958226a429b8ac9007e2acc2d98ac3012a170c159859100ba108402d80e5087e01c412983530c6607dc0c18aaf037a195c7fd87b883ef020c04080c103ed04666618ac0816f3a3c55a8033023210ec2198acb158602dc56483d304aa16fc32d81cb9bca2afa08cc11f00e206a408c8ace835301c408f8d90815f03841848055001a01c40d08abb1a5e3a0407f8071083a02bc6c841a185aa3c1a0b2cabb04ae05d485e830904be003403880931e0e2af418d831d062a2abc1bc863b0cbe2fac0a541438c76197c69680b4823f03ec55981751d1e2ad4006811f19262ae46c78f03155d047e7478ab5006603ec55980ff158a015406c90bd023e0944564806b04ce18fc7498da915721a1c6c790ba823f03fc56280fb156642f47478ab500aa0364006807104aa0f4c039863f023e2abc18d8abd1f0a2f046ba8acb029a1b043438926823f036407f8ac507a63a3c55a825500e618ec32f80fb15660c240198d8f1a5a2ae41a5820519ce2af208ec00d00e2127c557831b02b1046e12082af04be0034038863f1aa601cc143815b1cde0c240a841158066097c29e806f156e18ec0308d5500e20a2429e8ab905262ada06fc0fd0b9e10c43864065822a2aec56485cf086210fc06f80c1176203e45598a0900ca2adc08e8ab902360abc0ba825f0612291c861411b95762acc5048ab702362abc0068794823b045455d843f1592037c5d88ab301f2) (ReplayFast.packedGroup 6 0x4002004c00501b2030405d803f14120034038815902a60c240ad80b71576002455b831b06420c6455e82b104ae0de432086430d6618cc19d82e100de2ad42a48c3e80df056c01f8a491411002605b8abb00de2b04006807102b2054c0a6815b0612001406c80c3007e282402a8241055e14f40578acb158a04041dd81ed016201cc08d863b1a56089c28680090c4e34f455e81c3102d02de0378ac1001a01c40ac80b7157a0c6c55b80050186030429e8acb0c4e42ba05bc00500de2b04006807102b2054c0ad830901b200fc504807b156e0aec5238ab50a7a14ec5658ac90ba209b42b0407b800a00fc08f8a0880df0034038815902a605340ad8005018600fc504806f0162142461481011da229d2037c00d00e2054c002803f00de2ec40ca406f801a01c40a98005007e01ec0378aba80f700fc21f800d00e2054c00282d503d60402037c0fb0329001603d8ac1087201ec560803f141201bc55b8145000a2abc0e28abd00e2018c7358ab902ca18ec6958802800b045456280e900f62b0403180b700de2adc157803f14120904006807102b20c240b2863b1a56365c1138ab9000a024c1d2850901ae2b0c55f82cd02162b2a0b2c115158a01ec560803f141202dc0378ab70482046469c4145822a2b14074807b1582018c05b806f156e0abc01f8a090482097c03881451572059455f8035078e04646c2863b011a00246958ac3044e10cc735830b1579059603d8ac106ea01ec56083ad00f6139a0a2c115158a03a403d8ac1016e01bc55b82af007e2824120825f00aa022c69e863f02322afc1ba8e0702ed046601a83c717e1045603d8f5881d32f5c565807b14a902c60c0815280f701bc55b807b158a02be29e853b00ca2b2a03dc39b016e01bc55b82af007e2824120825f00e214f408c83bb08422b2c03d8ab901260b3406b805f155e02bc3b480550dae34f46c2863b1aa600140398145044d02be0e280b1157901ee0378ab7007e282405b82af08420eec29e8acb0736046400681fb00f62af416980af01622abc7018091012a2ac456181bb06e62acc3138d7318ae046c2b486950db60a2c0cd83e481630b4c03881c11562024467780d6815f01bc55b81fb0116108401f8a09077602dc157824104be015400680710dae34f431d8d5300e6089c0ad814503c101ee0378ab703f6022c210803f14120eec05b82af0482097c02a800d00e201ec36b8d3d0c76354c039822702b60c4c0f0407b807e28241dd80b700de2adc157824104be003403881c5155e01ec1138d2b0c764174039407b80de0c2c55b406f807e282405b825f022a0aac1688acb05922ae40578ac500f62b041dd806f156a0b5450b8d71157e00d412b803f0162282203dc0af158a04541648ab905a22b2c15580d5016e097c01f8a0900f6142455f83a5006a0f1c56181cb038d01ee08a80b7015e2b141648ab90556097c01f8a0915920f4c037807b156902c605c86430c660d4a037c033049a0a5c6bc806e815f04541648ab905a22b2c05b825f007e28240578ac904b617040588ab51a9603a42b4856b0d422b0c31f8ad318b22afa058c0af159201ee0fe80b7007e282408a82d1159603540638061001a01ec62c8abf00a600ac1ba8537158102be0578d9b158102be08a82c91572022c1678abd05a22b2c15580b704be00fc5048055085202bc0588ac315a60ddc2068ca30ad20e5454c80530cae2ad434c8288816304541648ab905a22b2c05b825f05aa15ac058823704c640fa058c11505922ae41688acb0ad602bc05b825f05aa05946b8903e815f04541688acb059e2af41648ab9055602dc12f803f14122afc01a83b5039602bc56180b10c76095c03741cb84be00fc504823704c601bc55a8643052e3ab2057c03f14122afc1da811505922ae405b80af1dd642fc55a40af807e282455f83b5006a04541688acb08520b2455c808b059e2af415580b7015e2acc12b825f007e28246c28a991dde32a20b2c03f04ae282208ac061016e00fc504807102ca2b1469a8ac303962b0412b811483970594562806100e210b406b8023194104560b28ac500c202dc03883dd085e0a4c06b8ab914ee0194565856b039629dc0328acb159210bc05b803f141211bc85481150a6a1eb20e5ca7700ca2b2455c825f0b72352c2bf8ab504c61eda0b2c06100e205945648a7701ae10e418041659bc62b0405b82d5007e28240388e87156a00cc12680b90c8618cc6348165193e1f0a0b2cde3158202dc16a8e87156a00fc504824d006602e4321863318d22b2c12f82e30b7203a455c8165192503a615680e882cb018405b82d5007e2824038829302ca329455940b7816e2aea0d4c40d08d5039601f85b681730eec5f840b7816e039456040b781722b2405b8ac51cf632b41d28418816f00fc50480b9159206a41368ab5006608dc05b841d086610ec5618acb0396042e21f83c70cda196c1b88bf10b2618ec36583e2816f00fc50480b9159206a41368ab5006602dc55b823700e2142455f83c717e218ec6959003157a0b1408540e5817202dc55b81a905ca039456282ed12022b220f0c153155d074685c8ab2838f109c1e383711bb6114a0d4c0b7156e02e456481a90ba20ba4565853d158201c421c810a835302e42b08ac88217018c6f980d681cb01c40328acb0a7a2b042168df30e75)) (q (ReplayFast.packedGroup 6 0x7c09a437b804e005c09e437991b204ac4b240db81b63a721bace3319da068a1b8cdb3173e302420d436f88be17721a9c8e70256263a082c1050c950d4681e90a0869f1ab4183434d9e6227e21a5c1170cc50cf623c84a286430d2430e431f826204cc015400581fa001218ec4af1db102a61dc80a886330fb4851431583de4132189c0d11f110c4621287d8849303fc124430183121d62171c20320590b86043904085bb0bf47f2422d845a229216dc3311f850b6659c865d19f10b3e0278cfa859304d409c80511cad0af60f2836c835310ac0d442bb89e2331a15ac5e91dcd019e0338869077e0edc1d88a9080cf019c15a83cb07862a6a15acc6d07a22a32033c06718dd0ace1678232855b1c842268e3e855714b41c5429f9dde174483c42959f6217fa11cc59504710a4e36a8714832f065c27a40998b160262039c1cd00e503ee2c580fa8517134424c428982a640140ac42879fd237d424c427586921d22135c22b0b6109860cc84ea84bf02c41ca425d8b1a1cca002c4310009096e1b585da84ab11f40588faa80cf019c63f424f872e013420b424d889a323a124c4311545091e294859b0a81090e280850301ad09062c78720847b16042bd82cd0b6908e639585c8845b12ec25f84b11119070e24a81c2812f025c3bb8ad0844f388c76d42259d66397210dc32706520b3c02c420584e607ee167823483f312b472d41f7806604de2f68e48823b04dc08e41f587e242120f1c6fb0dda28320f0ce8d0a8502de21a80b683a32a442008a8e83970e4c5d141c7838224920e1c0511e560e5a04bc0970eee2e241508b94838324a41c4891e837b0a8414c8bfe833f0a8414c8bf4833703bc0554179809a37b20bbc6110e4105ce2cf8eee82d705fc191416588560fd201fc285007d05860fc8322829b07ac683414b8ade2cdc19f414586fe0ea209bc247026d050e76b854f0a9627e208fc4470dc23f4208ec137048a08ec533411b80520a3c14a82cd1d8904662fa8562822b0fc46ff40dd81ba0454528823d17c904561268239149d03765ef8a4d04822f6a01dc03b01ba06b4326819e8217062478040fb88961722074c59f0c5103962d18df681730e3c24d40b786ee0fea05ac4491c6902c60138017026902be04a84351cfd016e02b805b165901ee03d8b2f02e228fa03dc15f02ce28b2039ccd10a1901c62f485f1064d01be0f9836c80db0e842a24069839e13842fb832680cf21a41e38a9c80cb03fc659405594821e0a01fc5851f2900d60ec850c80670fc42c0400d8c1e269a004c5ef0bce0c92003ca2f02d605e40b9400585a63a0a001c5ad0b6a10dc2c0400180060c240038ab700122abc0008005001a1cbc55a867315720bac81a400d80060c240038ab700022aec156896e80070024557803f1412015455981610002001406c800d00662aec08082b30562000c5658abd158201941e0814320c900ce003807b156d001e000800d05762af405a8009155e0c3c00082b51572001405e8ccf158a0abc55d8007007e282402a8ab302c203646ef8d9f199600d40198641157e2ad4039821b07a62b22003c03f14120c4401f800714110156000800501f62aec1588abd05662b2c1578ab700062b0408e83e1158d000e00082b1157a0ab455c82af156e001406190631925000600280011ba6000401f8067000a04040018ac300aa2a0a001c009155e00fc213800280cf000400280ff1d0101560048aaf000a00fc2108429158a2ec4001c0671595000601f8a0900022adc0018007846e095c1288abb156a07f475f400380122abc01f8a0902ce000c0048aaf03822ac4003800d1c75000e0038001156e01a40048aaf000a036401f8a0900aa344c00180330d4a2ad418480e880d3003404480b4800300fc5048009155e059c003800100de18ea000c0e5000a036401f8a0900d601b4000806880df197c0048aaf001a377c05a406d800a002455781bd15662ec406c803f141240040398abf17163794560406981ca001406c80c3007e282402a86d70c7601cc1d08692800f0024557800501b2030c01f8a0900aa2af40e28007157603fc07d8ac5156605840348ab7062620441248a47159201b455a4069800e01ec55d4007815e00fc5048007049a090405b8ab503fa2ada003c00501b200fc504805500122abc55e81c5000e34f46a98d330dae18ec05780c300e22afc0588ab706262044143806f00d202e430a40b1815e00fc50480b100662ad4074c1fd000a030411a40b180122abc55e81c5007e282402a800501b2001c6664071807e282401a8070800f02bc55e8009155e001405e803f14120034045808d0002001c55c8ac301622ad40ff901f157e02dc038863b0cbe059c70b40b7800a030401f8a09046e09041168ab680e3001406c803f14120034038811900d62ec40e840b1957a00fc5048009155e059c01f8a09000e002455781c5000a036418680b0815f02bc55e40b18296348c82a40af815e0224558800d00e2068a037c009155e001401f8a09001a01c45d8806e815f002455781c5007e282418480af0c5a2aea057c00501b200fc504805500122abc0e28d3d1a660c24006807101f601be5598cd7102d01b603786d70d4a18ec001900100da2afc1dd861480df001407f8ac500122abc06c803f1412022c0038ab90296086c6658abf0c82) (ReplayFast.packedGroup 6 0x3cda1e0c5951d11042682889b280b3042432185490bea40747a186390ab205cc67e83591dde1dac79f8aef0b4e17442e7836d039a32f42bb847b06ea13d41e0831908360e3c2cc80591ebd0f061e08f9e8ab3190c2a481090bea3d0c80e85588a9315244da465985e233da0cbc3dd032d15262a486428caf14042818655853e170a329c4e11ca1190e32981090c864074197889082d3025c0b48a108ca726cc32990510212190c80e805f11d622444b889ad03ba33f42558eba8ca7042431c86428ca30bac17280d68c9f0d6477780b306d919362d585a903d6035a325d06b0c51190e4d99051136a190c02f87530e2e0cc44b883591dde164432582d5213d192e1b681db03de26b425b8516883f0064191415f82ce057c51844058392055a1ffc369083d003e0078a1f07fe101450c464586b202142df4643936a18fe19b88908c73134465b46359d7209ca319c2ff1f4518b6095884a8c5713f414f442b81e202aa003c0070855114e00384528727001c1c942cf800e0b3a20fc007083d0c7e003831e800b001c0024243800e090a311c0071e9d02be00380ae81cb001c0724615800e34d2059c007016517f600388ec8b8f001c84745c3800e41e22e0c00720ed16fe0038f9a8b6f001c7fb45b3800e3fea2d1c0071c7116860038fb88b33001c7eb4585800e3be22bcc0071cd515de0038e248ad7001c70f4477800e330214fc00719d5035e00380d68057001c0154225800e3252084c9a5053e262408489b109f226b429482248213042423b85f51e86247c0b9832d12e1089623a805f14d60bdc1124477934a0a7c084847709f2268c165805f136229ac23a8e450b122542165c59f07e204543fb820d0bce0b2c0744477934a11dc2b589c11346017c23a8a6b1c8915ae2b581088adf3b847ba80aa8ad705cc2a9c4a3136904264d289b3053e414427c805f135a1ccc379810888ef13e414fc477053e154a2acc559065a0cbc42c455992160ccc43a429f800e17d47a187fd123e1814199832d11220a7c4b84553936a11dc2a4c7fd000e0cdc1988335112225c448f82ed20f1150e31585da8a830a4483482cb0c5113a600b8cc688ef26944d989891356414423b805f04c223aa07dc59f01d203ec165820d09c7115482c40fb9bfe03ec3d444858b1e2542195c0070b3e175c3548bc30af637e42f380e885330094242424f8ac21eaa0e8c3f11bc215fa09dc0071b6103ee2979028819f18a42f387f6819b3c9c73980fa8197093c671405f8c22262202ec60f09d100761c6849680370cdc49d40199fc6054a007c1d11429001e067801b0032003c2ac800709a21fec28e813b003a0cac2b54007819e006c2ac8785019e006c2ac805f00ba00640078135000d018e1da8c3680c314a478b401b8036003c00c8577026a429c065800f003215dc09a806100be403c74a82b500c612ac24c854280c7018402f806306460d1c00d82ed0aee15ba065c00f003215dc09a85770f22006c030805f170a0da4191901480c715dc03140bd8bbe18e2031c5410199006e00d8063053202f40078019026a12ac2a08b8506da1e443b78347201e1f3474a856e817b032c05e852303e50a66031829903de033a14cc05f00ba06345cc80ce819b138c3de406380be017400c800f00c6033409a80070f21018e03180cd8a92033a031c541019a02f4030805f00ba0064007813500c6138c195800704e6029c3b8877d0ef6336c261829880c7006400781350af2406200dc54100c2017403180cf0aa615e43de827300ba0c54030805f1f0e006c15a849a8af3017418a806100be138c139801b09360ad4807401b803640b22a9c063019e006400785530269138e19b876e80c7402c02f805d0af2018c26c819080c715e4031805f00ba138c00385990ef515e602f805d0af216143bd84df000d1616031805d0b0a166600e80668b0b137c2bcc05f00ba07bc0c6456b80c601746e48b7716ea0ed45164541866a08dc3ff832d0a8215ac3f14577819e07bc02f805d0a922e640c6456f8f221e3c79187928ad70d9480845418a820914403455989ae15222a9c4d30a93017c02e81ef0325150e25f84b10ef9150602e8807047608fe11f8a5c8a6b0c341858b92885310a4618452d8b0a164c2e442ab8a560aaa289c1991e59142649d8553136902a60548aa71aca3202054c92301522a7a276c0f5031605b424e439d8b160e72275c3351209128619a8936835f128459941ab835606bc0d68b54835700040d58af889cf3cc42aa84a3866225c2250cb3d036206ac56e449f813a0002240c207046905761d9815c88af31e464283af1911100e58e8c7d080631b222ac4ed086a3faa050c0270141114e2f983938906120401541cb8726072c56c84051765044e0898eda88a3073429244458bee0a0a21dc4650bb510ce3058611133910b61d087f88857024c77a4429861e2e72213c5db01f23f5214cc00116d20a645b64423977a000220fcfed0c51107607f846e88033e3c4d784b911290fe622f85dd082e03c41f641a5834a3b4c24c43ed882e3af420943e5938a163c4b043e192c216244fa43c181620fe21d3c4af19be406c1eb43a380f209ca1cdc5910fed0e2e3568ea6801b06640064385889a3832051c0a31a6e35021c1cbcb15f606ac575438187960ec4514437f90aa1b9c09288f486fb))))) (q (q (q (ReplayFast.packedGroup 6 0x2a141df8c6292673f7477147978f2e21b2480c6311201249e1e583b1150d248e4cc828512c1248620d841912e603e430a491d9e6a106248dc15903192406780852491eb23d42cd89d891b3408478843ef91b227e208dc52f02360fba47cc0c1018616d243bc52f10ed23d64ee859313b5239e47383b707a22a82473caa9077e320a242c60b1a89115e4738d66877b0f9426182c282bb05741de88f518ee0edc638415d82ba115a1dcc485133d05760ae8c75077231ba47ac3c3076232023dcc7b9006123ce47689d4858725642c789ba84f309f416182788f833ac46df87c0859b1604166857a91db0e244e247d9937e1f62473c60b017a275a46cc58b1389229e44d858b117522966358a8b0776319a44aca1102ce025a449cf6b0d11222e1d68e07074a035410644cd917a133445748779fc215ea434ca8b076a319a42ac60f0c222642417c80f103212b4417484b851e000a1f7c3ef0b01210e4e98ea713c12096308899a902f205c2c6858b12ad205e4af858f13852046001895c8fc716344fc47978b1a22ea122c44d04891d0e6e387428d4b1a944e9441d879e1072122c79704a209145fd479794c608ec5384795876a304a3c1c7950f051e4e3cb8b1c87ab10bc23543cf81aa030c17943c98fc61e4c1ea83c9079e2a421d7c811075e0ed41e38c649023318454283bb18bd1ef63de8a428ff711dc2ed41ad8ff21f3c1da8af500021fec0d68b3a900f3a7c5ba83b516ed200e1e383bb18a91ffe6c38a2c8ff72d3c1da8b508fc71e4c3f183cb07862a9a3f1ca9507a231da3efc7df10c2132442e47df899e132c49947938f261f7c1e283c715551f7e55283cd19111f664dc89a1089626ba3e6c8931116112c44747bd976e0f1c5d343af950e0ebc54447a18f4222cc22488988f730c3c3a5ca3b0e962f1c51e47b78176031c179406380c61d5a3d6c1f306d91e86223844d11391e7653783b114d91e5e18786c28f2b1e5453883cb186d1e561e883c314d9000e001857c859b0b34147413b8afa15fc04a813a8f2731e463a83d315251e465328c19077630523c7c051072d1e160f885a28f0729cc61c83c718811df63be8a71076e29ba3bec3bf07a230ea3b8c77114e51dee3bd830f06162e6a3bdcb91185d1dde5398c3d077631023a8cc25076a309a018c0310ea11dc661c83b5187907ce06081f28edf35344b98d0d08dd07ce06881f28ed3095c128824517ed1d5e5308a63075e297a3a8ca7114da0ebc5374063848a00c601883c7077630d2018c063187500be018802f0001177e53e83af14fd02a62ef80a88e9f059c51d874b878e0ed45d5417182e2059c825473b888e27222d8c2c70b611cde22483890815049e22481268e673344790448f88921cba1d3c389074d049e1c4812707b6406c247472f87120e841d3472b896e359a394cd5d014e1184292471985a218a2386c4791eb919a625d86688dc31b344ab46238c46176a14bc2970dc11bb623d8fe68a5b11342964551889a26f2161c2c3046914262a885088dd701644db434b862e0d2a130c61104c11ba63068dd8880f0e24203447f88fe23ca373c2671add1b86071907a8d33163c7bd43f78d121a641fb46dd88f209820eacee303aa064a36dc1eb03191b660958ea88daf07bc0ca46cf85ea25aa364c72904f51b1e59a906d14262efa1c6c4b107191b1619886c08b5f0bb413e827b180a16ba361c79710ed1b064a5858913011ac67b688f88d5b25642c489d08d4f153c00284a28bbf2d144128a8d078a2a6a2a4c4d30a9112262ef84888d4b0e244e146a386c22dba350c5ef04351a761af85a7164d1a560b0818c8cd7034405f82f288db030406a846c88cb119422e8e028b773a4c7e9857c863f0d5c18f45b7845e3f4c17485d88b0f0fe420d456d8bba0fe6231845b01ad0446674811087bf12fc443431b909e226c04e886c83f3161c1ef856c82833d4422f8f3907f104fe09f8fa903f204840a0879c85cf1a0c1f640059cee0014173835506ae15441768a770a8e177472684310cd50b9e0028e770aa229dc2a382ed0bb217741b690a5086203f40f480d705a23efa002c0050a9e18fa0a6c6110b75001634a8e770a8e0534173835506ae154417685dd14ee151c218800501ae03e4453827b063608a40c68133043d0b9e34a8e7705ce1542250c4a10b1213aa0a6c6951cee17ec2a3855105da136417385dd06aa409453b85470862035c0a680f9063609ea173c2ed204a151c1b685b705ce0b440b545b794ee151c2ee85b706d91a6621a86888d2f0cd449846959cee151c2ec82ed0aa3153c2a8891e841b08342bf4693831e064c0218caa8d1f134c450468d831a05b424d468988f64212343c29f0bb11a1647f8963013a271a341c0bf1f410ce62fd90950672006e00d885e8be711ec2f946818cc200aa33fc043093519ce804875e8ce30cd449e438d896e273218fc14f064508961128499092e0e3418f422588fa089418f838f093919b628681d309e919ae23280d682f3104c0bc84168cd312c44d2466588ba035a0f3c1e70325198683a84988cbf10f4777465d85d60db232dc337113d190e17e8c468c73162c73645c5866a24e22accf330ab21c822ddc60d1329166619b88ba8ab317142dd87a0869f11d4095834f091515260f78e46834b11ec0f784d3034a149427a8f6b07e2) (q (ReplayFast.packedGroup 6 0x3c2c19b884706620a444bb42f381fe0e2417943d5866e21b21c4c4b7062b12ec4d642f381fe3c2c2ff858f0e8e256c38b8f6f12a10a46812850c84830cc44bb8241129509de176854708ca3f6207fc5fb04ee0a4418a838907aa0d6477790a5058e0bcc07f80f70d1e159c02c83911bc602a21eac389062a0a440f783d50d1e10bc2448a410cd6143a244c4d311261dd21eac389062a09dc002833513fe24f449484b11e150e2618a829104ee0e241ac84ff1dde429431585d10ba60bc40108011003e008c03f8395172e27221c4c315052209dc0028389066a233c494812b20550e260f7868f09a61174349814f14ca3dac2874315852209dc0028389102e0c541ac84ff09f23bbc32f90a503e2164416a82e501ae1fac2e58838862b0a441c4881704ee001418a86691e16271c24486ea862b07bc34784d3085e11440c98315029e224c2874389852209dc00282ed204a42941a3835906aa0f541c884cf0cd2154c3a488ff138e1a1437589d7074204ac1c48b1700020dec1d4455385da25ac3e0861b0b223d5421d8664899f420470e8a5e85230a4419c43bd88f20982148c29104ee133c1ac84ff0cbe07c419b878906bf0d7c06b41f183e21972161c6dd11550a4619c8277099e1a7427f817306b20a4477785fb05da0b0c1b6819b0a3e1e1411683bc899f09dc0028615066e22fc44884c389763c2a20fc89b113e0e24448435f86b217e477785ab04560d7c20f43d58d1e134c22e89810a1d0b0e176835909fe197c34e836d03e2147c3e4807104bd09de13b82c309cd09de7b882770976128a13bc4c3058617ec2ae8277099e1a3c23283d4899f17ec2ae8817066e359c50083310d85130e2a984ab058617ec2ae84a30722133c26185a508ca0f546f1815c8b4b0cc443c45538586154c27c82c3102e21546b34553902e3c2c25189c7091312244eb446580f20bac13e445181f211aa195c2eb05ca021406b42c3858617ec2a7855285870b0c19585a508a2215c042846509fe0a7a232c1ef0771114617680850f0a0ee6313836c86570cac42b82c30bf6158c22884ab0771114623285d308a210f4411446583de0db4292808505a61194349432b85da0b0c7b990a505a6401a161c5fb05860cac0428a1286570b0c195494d8476071a1dcc33515010cae2fd8553066a12ec54042c385da0b0c23e836d0a42176a161c2ed1ee607bc85283470ade10ec16184ab07720cac53643b98bf6154c26183b90e92275a161c2ed214a0d1c6a682c309a607643ad8579160a2532161c5fb0aa60b0c7a446e185ee0d3a161c5ff0e7e1bc478582c30dc2163c754812b11dd097e24c866104be125a23ec43b0bb61174322401d88fa00720fcc60d03f11aa61ac8f2889db18c4276403b837600ea30ac337108d175e0f5836c865711ec17685db0a3a224c24c40fb86561aa42cf82e905e2175c30a850301f5242617a82f71211284e27e84ff053e284a1a8c47b06a229ca1cfc39f210202ac7278fba951716541ce4a8592b621b40b288d6950713247b74a81927a285c78548238bba021414f42ff85fe208a53ec42b1dc21772244c4c3071212224c7c42f0a49122678486f109111a86308860d131d192e6f084550af516c62f686a087ef192c2d887ac8523339414880251f2d0996132819286ef421c7288e5706ee0fda53ac1e9204511fe23d847e8be711ec51685f2839307241914a73945e393a537c32305f608ba536c52508ba2902286c50d1fe210f42ed4a6589a61a3c8438d8c82d705ac139435f8bce17bc1ac835f0c95086e277821a94bf07bc52ec273208606320b5c16b06d911fe23f8c5a94af1a6c7e440eb81d61a4252ac36d064607bc0f4815294a318bc3774a4f8c221caa524c1ef1265290e07b808302da01fc2698a42948f13fc3154a4382661272520c36d03b2143a3c2c1e90f0928ee2ed852508a228ce0f880e494631a3c827842f08d603e40f784d31dc528be05883f6945b38cc62d4a1f808e09ca105c20b20b20b041b647318e62036a0c8c195032207240ac423d87e21fdc11e88f908620fb2244c4890e4128660558fdb0add285e482858f124920be1c49072903320bc6b38818942b0a641034a138ac61762506c0bf1f1928262d585a901ad0d0e17c834293ff24e42c5892493cf0b542e549dd8e5624c24edc9bd1f8a27aa4ecc199179d200e26d8cfc8bbf2a0440185de885b10b442746238b3e2f0c1fc86228d4717e43514819903220bc79d44cb840e12e21c2c4cb0709272605480588aa311242a849bf9f3e42124dbc6eb035a23fa479c8f3136926be114822b1095248e49189f4935717b42978eaa935317e46ba83268e332bd45a38000897308d40fd871882cb12e468240fb865603ec0b285e70f5109de7a3842b1a7e02ac05682770182005411a49a7993a088431447cd83a6069a3d0c7a10f9925be27f85a285df0bbc4b749a1814e03c44b743bd960a1f1a1dcc3bd077126761c488ee87470e8c06b435f8bf20d7c6b04995902e1c824a7c94f0b1a265a4c8c9eb0b1a256a0b2c59f0d52175c160802902c926067b5908692df3f6c21d496b938e163c4b144cd8c16183c4f344018802133c266496581aa08d23f1c7e312c10d468198350911739f461485d690ef0e94445802910ed255e26a8bc4924f1d6413c486992ae249c434495798be) (ReplayFast.packedGroup 6 0x1a2c5a1424b84962012068c0d110060954297835708861412297c0d104aa200c3b5850514e628bc19189b904ce01cc8114255900617dc114884b04aa0d5c29985f30a0903463ec85f7100603441ab852e8abf15342af8c0691e707bc269868f0d2610bc0a78a650a1e1f047b5476791e60e4460845ef8ece18722bfc2f70c16066423c8d631d5e1644383870b0e4e1afc29390128437001c72485ef0bce086a105c7f707e217b42f3820b0afd29667278504918b0ccc46240cb8632032a512c5f7200a13fc34e835902e626043d6491d923a119a16ec5f7004a08bc16e47ad8bee1eb20bac25502e91eb653783268ed3020c6048fde8eab15843b541bd8722071c60181bd15fd095e09c83050002108c1508b6684a32d6c12b8a22849736bc0cd80ef002e05d61fd83ec82df092c1288a2481bb08643aa816f02ea0374511475584321da45ef8bdd149a1d545ed47699d86049406e41c983e60d9c0e44207840e1eb20e4c5f70ed208bc0e485de8ed3009417d8a8c847f29a43b4823f14b129a6125823b04a229a24d4ca8104151b1e1c88ec30e32253436348d9804a0bec4d440eb86ca15f4373800881bb086484b8ec303ba03745aa8b4b01d62d223d6c22f1f321eb2123c8d9048d2a561ac8d75162a16024f8c9f108be0fb412a8f2e86a307c41a84807833240322d0c5f704521dac1af85a106be29d467e84d102360fac065850e8fff201c3ff4a938ed60db42d0826705f63d7a52ac267064527a600189af19b609ca4d5ceef06b2140c32e8a0893030064674815291270cec6988d2c90971dac2828a73064601cc5e842e18cbe0d647778cbd05c2141a297c505045717cc4f4810f0346004c4d540d18ed63d4c068822b04ce0db466888930a5d03467a985df064629cc06843f79dde0d6432f83f681a3034c068852f8b6a08341fa80290a5e212a072c0d701ca3c6410649558cbe141a449ca730c6a0c8a3a7c4e1130118d658a89ae8bbf3f347cb450b814a04020f8c1f109ee035c328822b06da29540128013014e087c29086350835110e51789b8875f11ec53984e10cc21a0c039807d00a90b865e8850a80d311ec72485031c6601a2158c1a302a60b8483e81710386177c1d7874b0e9e0ac40e287571422345c34884431df905c603d844d02e21124508895487d7030c1f5845907d91686172836504ce002442540cb8a3a032a0e7c4d119f903b6176845f0bb6154c1b685a108ee11ec1f88e49210a3e740e780ed020d16861b6902306aa16847dd8892952311ec724823d0fd6147c0e785e7162a082c0e84a8f843e411401281351c9d2a366b98326950317dc2f685f1211129ce0e781d713d129b63058d988ce719cc30c430388ea0c0a52fc4c1074241ca527c60b0b2a351251dc4471c8128ce26087989427302c60683bb0ead280661b8bd31b82312a0f3c14f03cd27fe1fc89f11fb6172a4f8c3f901ae3c6c1f649b99c9e27a481e90488fb314141f8868319660fb239dc7d913e21cec4dc40078fee00cc724868303a6001a4f4c47b18b525be40b8f5307c90d7e77783590cbe13fc0f8896f06bd0b2627082c893bb07bc34784d3085e1a4c0a7864f0a1d1f0626987eb0f81267e002899f2149211e1ac865f09fe1944852478d87e2338c3c682cd002a3352132c4f70196315a0d2c1ef0d1e134c21781a504ca13fc327426583de2904287831f029e0992351c6570b6f0d6432f8cbd0a0e211c777865f0d46170c2838a0d05f637f42db831e8d47197c35185068d530bec2fc82070d51013e027821e92d7195c777835912ba16ac4b582428b4b16943ad49db81a20c7c1ab814f204a1a6c58a82ed1021267e1a3875a92d707ac32e495b87d60832449cd3b07d921ce1d08c16843b0084008821c8453009417d82291bd5211e335836c879f0f3c657482586ba0d6c2fe4823941242723f5c3f1210d1f06269868f1e6e421a3c2c32b06d91b3e26985248d0b164421f8f548ccb326c326c5910b9518ae176845f0bb628ec2c8855309563e4c30d460385ea0d3a2e5cf550c05032e1f880ca8b4b3c1c23843e988be13ec57886590bb60fb41f4829e8aa707a45194401809e373409a424185ee1b3a07fc60b1049033619a80cd080203fc49889250b4a090449c844b0aa6184448a4553800a38d42a985911dde24f22d2c0cd0f6a100419c80ff142e1694305860f127a195c49645a5800a27722a9c931000a3c2c264891e880303347b84241866a27fa066c0ff05e6100412080cd0aa6205c25b8eef0b220d6400289eb1052256c4c986111de6172c39182d5007e40941b6864d13d1154e17685c300b2132441440cd9dde16440028553102e16946b38611132e03344c545a593b6159e30889928aa70d6417681730b860db44e0814d1052076c75d424181fe0bcc12084e780b209de2648f0c8483090473b881709cd090620080ff04ee0904273cd670c22133e19889688483184c2ff82410e7d100607f85fb08023dcc07f84e71f6e133c19b88bb08ca221a273c2f306b203fc176817306da27040a681db1d763eda267c337113512c619888728913340c1b644658c22026214ac29506d90bce179800509ce0bcc00280ff04ee3dca179c0ff05e625ac4f78a4f13350bce17980ff137a119440b89c31efa267a232c0ff05e626f423284c9133d119617982ed01fe))) (q (q (ReplayFast.packedGroup 6 0x5c00484c9000a0bb42ff873f0e0a1694019c8ff13363abc4f24009823e005c00284c90bfe1d1c38b873d0df632643a2871f13f63d6c30e8fcf07422a0c0f089f3068e27844e18223001200ca00bc00313da005c08f816b00b906861fc841682e33d840a9d0211eb5017600b833300ba08dc0018961042627f441d883d02a600f44ea415393fa12d4305896108f605c44e2821b12460f846a382a903423aea02ec11f002e01740d68333046e000c3518eef02e6054c45688530b2222243f788c0835b08dc00185b7118905ae11b8003029e1a8c4fc405d800627f44f188fd08f226640b78260802f01740b581ad035e06fc28083ab000613644d189d5074228140e183e1002e27d20e1c69d0bf203a41b0862311da41ca0dfc003096a0e842fc8501075611ec0b986570d52150449184e118a106be08f800313f105ae001816b127506b6001893a82e312d42c7844714d905ae02e800313fa05ac00189d513320bdc0b8417587c2248c4fa85290b361ba20b8c60b08ea0c743b285e50ea61864293896f07360f820b5c11f000627e41768291075e22f202ec05d0006047c4b089e313f23bbc0b989990b2223f43f789f480bb000c0b5890711a224bc184817102b60cec35784b5128224bc26687bb00ba162449f857f122d017623c8ebb0e92121402e81bf03be0afc71341718fbe218468281dd024a1c4433a8d01122d05ae001811f099a27f425a89e313f223f44cc82ed02d605be2bf83e082d73aec0ed836d068e1d220a9c33310e1051623d8144829f0ccc45e4033800a1d6c0038033068e295a08fc11f029e16e400289910976159c6b3414f823e000c4f641459ed2085a08fc003023e3bbc2c884b50b72050c22685150e261c543a086370b923c943f1411f8006113425a80ff023e16346cc411f92c200146704071917e0cdc4fe403d89820c7451988010eca1bf437f844f0882186430e86f10e26167472e851702562d3200bc5290605003628a8e591e39000e00b80031ea60862001c017023e086467e85f7050612ac3b585470bf6098c136826f063e190c0d18edb00e20db40c68e31068e0d641aa831701fe0514006881100061c84396875f007a053c4fd86eb0a5a27da0a7c0ff1a8d00362f6820305c6316c77d89b7001a26444b78f130f6101c667e85f70956076c0c0882d06460ad41a3835906aa416407f881100e1047e00b82190ed6005c13188030bee08a454080eb843e40b47b240dd87e6083200cc01901d500c611d803081a3111c4e140718e9a326475d803c801b1d2409b800c807b27bc78889ea802f1dac01e8f53002e3bbc1ac86a30ba201c41b640178bee00f47a98cfd002e0a0c06e836b06ca0bc417487ad029e05f427781830a6603441928145045e00540538ded0b0e03ac08f88f111de23ac4ce8a3b11ed047e0d681af0237084c4a840eb923e06b446740dd807a0a4400bc03d002e037206fc16f04a103762fb8f5319fa01c426d80dd068e0d5c1b289810ed216c42f980eb047e081c249810710da22e42c480de81d724f449b8e8b1209037667e85f709b63d4c3b5836d05e20ba42ea87ad130229cc06981751382037419980df81fe213c161888680330ccc00c40dd927a24dc49681f9124900662168890802f17dc01e8f5319fa01c426d80692046005c23d821b0455005e01e8f5300e201a48118cfd0bee136c00b85ed1502124c00c85bb002a020408388bf109e221c2bf88aa802f00f47a9807100d2408c1b6835501ca030c67e85f709b615a43b5830920b2081c06e85b1065216042be82dd05f6173c2c2801707ea0dc428540dd8b72054c6bf8013004e126c0408395047e0fe406e885e80d31dac2fb85d10dce26a4075403d8eaa00f432f83591dde1dac03482e10a0619441b6816b03d628241354069807a378c2fb83f71dde16ac2b48059046e197c1ac8cfd0ed617dc2fd83090452200c170828f1356140c121847b00d2076c2e380df0aee036407a811f093638540bd832702361d2c17e82b10aa2224c18d8ae8823f17ec4b7805919fa12ac1c381c3207a2a546ba83dd023605c4457811f1135046e4af8895117503462f88a2c807b00f43aa4071839233f201eccfd095617dc2fd80ff01a20a0c08d896f132a1d7c1238071007a04840be837b0d2a0d1c00689bf08e639144eb88f50c3d00f611b85fb12de17dc141824700e203fc3a986f719fa12ac3b58309007a0d1c110835706ca297413481830c860ca415a81a3145a09545358749138e1b344eb403d99fa1dac345803c848f17dc1418cfd0956110c549834706ae0d941238a5d04e6048408789af001a17b462d424786aa33f43b585f704d2060c15a882d20b2000a08dc5f701a20a0c07f8cfd09561dac2a3811b12ba01c431a852f024205f40c48695068e0d5c1b2810f04e6316c11184731c8a275c4e8824713a51a563b58a5506d914be18c868b06aa0d942978a5c8d170db434a8267029e13bc7e48c5a8c6b0344299c03d19f9095607f87530dee16b4006884304aa164c2ca89f680e317dc67e81e506ce06041938071145a00f209bc8ff0256275a08dc5f7050633f408d844315260d541ab83650a5e29744f4803d021e04da006c0ff0e9a1d4c64c86f710863c4447f899b13ca00344eb452f80ee34fc1cb892088870dac1b381810c6a05aa12acb6516d6) (ReplayFast.packedGroup 6 0x33ca062c2b3205e33ca05dc7cf00c60eec3fc40b587560ea40618666812b0e8444b408f84921702038c4310b69008e0128013043d005e03e8eb90cfd000e038808f0006032406380c50176008c00887b5043a0cd441f876b088a0e5c3fe807f075a1f0c2b0823f0baa005a047c0b500060254011801f0022008441f821f0f8e033457887fd172e15741d08a77011e024c6298b21053a305a05ac095000620fc001882914ee031425b85ff0e7e1cf43788c99016a21044aa87a71d421b6440a40b5803e004404986190b36164409d8832812b000c06480bb012a023c011801f002200842fb8c97088a3d4c41487fd172e0e5c41c846f089a0e8420a8403101101c6001801101761e2419b883f06661ed403e87fd1ea620e43b58a770192031c06287c900e2177c416834706b2296c420883302a63c42038c08f0126098c13388950f8d018e0d58063179101a6226880080c706ac74c8b3e8063162c15640178062018a004c60b0e563e0425b85bd19c100161d0882e8007005c0018069001201c400284ff0cbe1952002c219019a1524334845f000a17ec332867080e3005c00484eb0b8a163403480030432001406680b50cd201c427c8eef06b221542c889e7214901c6275858d00e102d63e089dc802f000c0348847001200140d28669016a0bb48528347002e10ec2c8861b13ae23fc37586d90742078c37740b58012000c0348847034a03fc0028669016a205c6b340b58012000c03481a50cd200142ff873f0de202d44e986d911f502d60d28669108e001405a895d13b616341f589630ca2267a05ac66900e317fc39f80ff0e4101a6001807106be3bbc1ac806880e3002419c800900e20bcc7a3800501fe185406e8615000a032c6b34071800602d41768a75001200142fd845f00e218ac4ff80d506aa07c4125836c81bb037432d81390fa6000422b84c7063503767b48a8e81970f7c25f82c3109d02d6004859907aa17ec038863f000a163426140698bf223647e98fca803303dc0b6401794ea42941aa80d708ba1fea004c003002e086400484f90f9a00644b0893b0ac614244f1899911fa084c4ec4019944a1d52004c003002e02d410c80cb0032258449d80090ac6142410988f30ecd006600181cf0ed640142fb82190fa604e408f80191432000418d8069017e020c0eb810680d301a46938981020d01a63b4898101bd00660019005023e00640348a748033000c8028877039e04e408f83910ed60394174829f0ba2349c21580dd034e0062072c003039e40143e98139023e03b42fb821906da0d54072843b029e068c14485b101be02040208015084616ec67386c716b1037e08380df10bd053e10c802500263f4c6738081015a08fc12b81bc8197005c05a82190196258449d85630a1226d4109888b10e5032e001876b08be032c08f814f1f760f9c1f684e91341053e1f484f70ba2315c1b6411f8a3e33f2065c1cf200a33f406583eb023e01a453a850e823f117c2a9825a81db2414199886c816b15843b585610432258449d854d13fa27e410982d70b2a157c1e78c1e80bf152c2ca80b4802f005c7a988fd136a017c4ea8475025612bc24580618dde1bec3cc405f802e3d4c4da83a1000623f44b082ed14ea06941af88bd024a12f402f839f138a027400080b11afe0ea458f8ad702c6147c57b405f834a0d7c1768a751ea603b417789ff13e20d541a8405d9a7e10ac7a3827c802f000c00b9005108e10cc4da87e3034a275425784751e7a23f200bc003002e1f8c4b785a112b9005e00b800306be017c02e8071117a27543058f5680bb000c1af876b19fa151c25580ff00ba047c3e98060823f1bac4fd89d7091e271a030c0610e7218dc79d89a5151626ea030c9b31176274c47d86a5138611d477883a1091a1bbc0b186fb094d017e00b800302721f4c02f84df117a08b44ea8a031ead017e1af8cfd0b4212ac07f805f0e721c7c79d89a500c2274202fc8bb13a6265c4f98ef108ea14a4528405d90da3d5c4ac401780060d7c0e789b512c227e43f18071117a182c25e87390ea61b8c31b870111fa005c092839f138a1124205809d000210241ee8a8b07660cf434489e2802f073c47e80710c161f8c4cc86dd13c62a440ba4009829e24ea001c009002e000c19a891e802f005c00489ac802f000c00280090dd6005c25b8ce10d0a326a00bc0090006017c00281090e55000e00480031369002600b80090d2e002402e82ed002e0cdc45785c311ee001425d85ff0e7e1cf43788c990df63f3c4ef816b0db2273202ec009023e27aa004c05d0012005c08f83390d46171202ec00906b2005c2648005023e0174176829480bb00144cb88fb066e18442ff8d6711761cfc4b587051d5e2782019c3f12141002602e80170012132400280030ac600cc26c8a070a0a05e41c88c79066a071a0bcc4d9000a06b46b3836b0942086c1f8820b0bd217c412481788067005c00284c90bfe1d1c38b873d19321cfc382805d0432002400180cd01fe00cc23d821b09421c82019c0330a2a186421f864c80bb002400b800300ba136426482ed035b03fc00285ff0e8e1c5c6b3829102721f4c5428b6d05460a6c1528b5f16d23f04000405d802e001426485ff0e7a3264004805d02d7000c176816b05221d3a0b5c2ed00060a4427087eb075e22e47b088be80bb)) (q (ReplayFast.packedGroup 6 0x8e6197885e83a318242ad8122837733f40f789330c0e179c3048cb7047a0fac12182711481065630385e9051633f40eb8df480af06ec0ca8bc500ae32dc15189cd0212274c0c189d68377048430385e9093218240ca8bc500ae0a6c65b8cfd02120cbc18283a103a207bc75b86d71142263c730826f04e234fc6148a41179a2c045f084e503760b620e8c7cb1099065602b82a312520cb414d412d865a24aa02bc057196e121c09b405780ae0a6c090812b02520cb4096884f0c122f142a38cb719fa07bc36b8eb700f209c41b68175068e198c21f898f004a339c520846b03a2257411c88fa825b217c091c1ef0485015e08d812100ae04ac14d8129024604b447b84af14be28cc40083870dfe10fc389851703b60654020841b13390a961968938825b2f1447d412384c22f1445d4057853604ac091812d05ea23dc2ca84750c1612b478e81830ce600347de875f0896015c39a879f05550a8e30385e91f650a6e090839919fa25e467e81e7825623820b0c4bb0712077c0f784ab03ce0a6c0eb81d903260584251429b8cd20e240ef868f085e07bc255829905360db4322835901f224ca14dc1df071219a40f3868f085e000c19541e78cd20e240ef84ab05360a8c8128a4303cd0a8e34781ef05323bbc1ac864f214a174c3db429b83be19a41c4868f03de12ac4998d0b093a04cc65542998d1e36345328f3706ed07b60f684610d9d0a5602c84c906290a462d180d70c520b142ed40c7858e031a147c003121d0a262c682ac84db236c39788dc84a312d453640098c1609440044183896a060a0bbc98b102e05da135c025003e08946d340e781ce046a130c32d10bd096e44480030961085e11f885e8307113400640818306020207ec0fd042d095e0eb8fe884ab29dc40c404980921ca2128c4b70ab1092e2f6864a824f1314093424780063cc2121c4d7200a14944998cab0d2608ee0098f02836704940d942358b720422117cf690729046e084800312e20cbc198832d023622444da891f12ae269208dc00312e2042417a8331065a26d448f8bc511d612ac1a789890212046c4b88951042608bc48f89b10ab6002a08dc1091ea6046c48f422f95aa1baa116c58d0ea508ae282847f1cae07344e782bc8453164c46142018b161cda0e7c5030b45039e25a82ac81c3038452980e714fd038607180e117d1006e00d81ce83bb155c48841c9927a084c4b1416591c60cb44684151803a1a0200dc15b003500fe14282f90a52164c01f8725029501f6176836d0bba17641ae82d301f217f2003c141000a001c19780031efe22d2003c141000a1eac19788b7000e0d244424007800a050419787ab116e0cb442e8165000e22c4294886b02a22212003c141065e00143028609111e0e8425585e70bd20cb442e87ab116e01f44598f110a961d843b186ff0c6e0cf454588a9000e226203ec6050bce001400182ed0b5e177481380f900fa11a20b2c5910b2a39344594141800a000c4bf805d028205940e441b780060ccc48541658c1212ac305800312e20e840b28f7911c1059647081dd024a059438887130cea1aac37f81b70bc6252c15383068393077c0afc00313090506001814103be26120a0c0030f56261a02ec00310f90016001800510fa0014427800500ba226c0af87ab000a072445d800b028107260af80052156182425587ab113e16e408483a1025611d42458229117d057e002805f83be22f202ec00510da077c00288bd07fa057c02e858f013a1eac855813900020dfc100860b060a017c30484ab2156057c04e83fd000a000c301888d11460e842d78a7d02aa02d456b8b01061e3b94585415f8392182c2c781df000a0cb4721815e8393077c002832d10c21eac431415f90c242ac42c86cd10b5006e199801a800b0cdc002800300f70cbc4c24061975a059c0b18a9d0c622fba002c003065e238400190ab02720cbc11581250c1208b400284ab074201ec5bd854b12f60184752407b8006379405a8c2907560ea473e80d501a600a40ab823500f607240b3815f078a289a116d0ab065e08ac30484ab00060ccc48680611705001609c84ab00060bb42d7836f1b6608b44a28005128d08b6176836f000202744bb422b8272000c08482010666242c4a182ed0b5e0dbc6d9849f12d908a63778c990dea1c7c2a585950c3e0c2c2a241cf8006215c16d8882814302840e740b98bb633cc32c845b0b7d01f67a18bc50ab616bc2f484db00fa1d6405c42238cc6063a0a8c589050a0be40a8421d9886323429e8c808437311429d8c82842f14847ea420b8cda1412103c43d01ad080e0018f70840318b4446812511d107fe257879883f333241c941f1853a38da0f0c40d194606a42338dd7072240f440f8e54835f1d0c1e440e5914a06bc07241df80063dca0e7c4f1205107263de81c9146e14e452241c987a60f345d241c3802a417a0dfc003069906f629a8428835f0f441df8c64835b1df43bb41ab800602120d2c4e50a09067632883a282f324ec109896082eb135c45041098dd626cc0848a4e82d707642bc41518692052a07ac79121060f441db8a60810703d40b640818106020405f801302a1054e0ff821e829f18cc1d6411f85320802076ccf309fe2822072ca87076e2a2206fc5d30b810376776902f0bb5032e5068fd4819303040ce40c7858a) (ReplayFast.packedGroup 6 0xccc00180831222056c0a0855b00ee056c0a080610956151c001896912f20e845c184750dea1bbc36a86fb0c5e129c2938e7102ce058c1ec81271fe60e1c4bb878d12f90256268801e8107056c0a081b70ab6042203bc003130501c600188e080db0cdc0af405783ea206a02aca130eae0f1c3ca4053839a081a028c47b1b1901260e6907e8077183c38640279092049409488dc803f014c00f8027054a0184029801f136600ec029801f00da274c00f80530c1226cc1d0806d00c2056c02b8cb700a21a946f18b7900e201540f7804904e209bc03c836d12be263c0b58b0480e320d44fd8837007a27aa028c0511bc631ba013c053004d01b60288e5280c3007c0298cfd11760cbc4c1405380a618242ad8cfd00c208e4488406180a633f4196833310f9014e304811b0c0e17a402881d10ab6056c65b8053127a1ecc3d78931092e00f449440538c12156c10c8cfd00a60cb40ee405383a233f4196811b12fe0e8425a8de318290146029806119fa32dc304855b00a2074408d8de5010601b42ea82bd0a1901b6304855b0432037407a81ad01ca0c2c0ee40618c12014c08d8de519fa156c1d08061065e0982030c21903ba21f425e8c1480a7009c00f80570c12151c30385e7196e379408d89fb07420cbc45d805300762de403089eb02e227cc3418cc5196608f40688c7e80c3090c208403b896a12bc4f5824313a5009e00f8cfd1305007e00f8f1d0ec21c7437f80270b2a16e43048547021201b41d0803b15cd009e0138de500e2015c67e811b10fa12f41d08b79208e0182038c071003e009c2dc860919fa014c03b805503de090c705836d0822088a03bc11b030625fa038c01f0b2a181c65b85e9004e01c4304805300ee382c1348095068e187c3b186370a8e1d7c08d839d0d6e33f4331826f0b72179c2f5808506ce063c208817702a2083c13f906f129e293a04ad0a5057a068c62d850480ef01dc67e836b126501de67e807701070d9c0ea407799fa009c30480530322104402a8cb706da05ec11540519c16020c0b6802b9a1e0db200fc02b196e007c0288fa5196e16e40138de5003e042422683a1096a01dc63f405180a208d425a801f196e27ba028c01f004e379401585b90c1233f402880b503aa3b8c1b689730cd6099c04a81090616039205ac051003e00ac01383870c12151c65b81db016a0cb408d8935089a0934149851a816b07943048cb719fa014c0c88159016a324c13182671aba2c144b140b586ce1dea04ac1ad0211014e135903c80a300ac01380570c120144041863102fe09a45b1830f1661014630480271c16007c6f285b9196e33f4151836d1a9a343c237816d04d20424028844d13dd014663f8c8b0a7a310200fc0271bca00ac2dc80570c0e17a43048cb7003e014470580530486048c852817500f207646c68da703524282029c9010129014600f80271bca00ac02b8cb719fa015404a8051206204d40128053175a0c341878c6703f630f204acb7900a70cbc04a401f804e16e430385e90c1232dc00f80530ac209bc02a84b3051604d4012902c80ab33f4524401f804e16e43048cfd003e07bc12189331b4e382c023813d0446429200fc6070bd218242dc80270ac237940158cb719fa12cc0ca828b0cc2097c024801f0a4a368402a88be803f04d400f8631016a324c13388bf02d212f44a940b583d216e4139865108b210f41f5810911ce0cbc114402b996e33f44c34027996e33f401389870b72042401380570c0e33f430585e9092e25e42578f3b005316344a54027805632dc67e85b90212113425a83a1016a31fc1d483ab0052009c0698c4102b20c3c5da40b58a2201de4b98ff080e3376c3044067895e3d12015c6090b720cb41978071005604242a38f1d0ec21bfc38e83a100da14fc01dc30f0bc212a2015c0670b72042402b86070bd232dc24b89ef01c200ac09c80b5096602545bc402b8c1209bc13482710b72042430385e70bd632dc67e81ef053601dc0ba90a51bc60a8c69f842f010a2904228822109ca0ff418c8419041e0aec0158103074231cc5ec8bf300762c8a070c0570c12151c65b812d074212bc23a81e31f5901c62dc832d065e019c65b85950b2627bc038832f117d01c665b829b13ed019e2dc810900ae181c2f4860919fa019c15385970b26378c08482a703260384038830b0a7a21a4331810d16e60e045bc40e199261584131826701c60e845308a7f14f228a4348817b01c1038e133826303762c941df83b501c631343488c0e8377098c1338b2501c606ec1e58c490d22302a0ddcc510d2230520c9c109037601c464983a103260aa46288bad061a21a4159826304ce0a5c60a4193821228f4514830d10d207ec00a802518420d9c0c942a999260f2c1df8c4917420c3443482b304c6099c6058297852e2c920ddc30f0a7a2eb451e83cb174101c63b8879d07960efc61a40678212015c30385e9196e33f42d68e7d11f2019c038843105a60b1c168846f08d60db4434849703760c341858139080a2caa153c2a70552321c63d83b515590aa61548c73077e2a5a154c3b107962a82153c3a918520eac014802701a61e0c0ac830f17522eec1e18bb880530ea41d5802912c90a8e1b68d4d1ba90a6e0dd8175085e1142121c1950c0e17a424b8609196e07bc3478193131e078470590871481)))) (q (q (q (ReplayFast.packedGroup 6 0x194403c81eb019e0db408b818c8123033401180210242140c0ac80e503bd01be28085030ca213e42df806f0a0614042df865106da076c0898021024213e406688170eba04641178e4e8043140c28084f901220334010865103be3d1c3ae80230126205c08085bf01ae28241b6862903b617a42f3857d051a03ac08cc38d1cee359c2388566820301e40f5810106da193c312866304960b3c0c640938122033401190490eba1a9c0b08a0b0dda02f46b34021812203340108011043d024627c85fb023202440498a771d42203c0fb80bd15e6095208cc1df0227033c0b08e77022617fa067c5010a0619441f8811903d616fc50480ce82330db41ad86270419045e312825702b20d2c0128e108227053439f895d0e4104360b08d66817b184430686a106a602f202fc06100bd04262fd83310006018443f828504b5040e353866f10a216246b340f780c2217a07ac21b0a7214dc61d40e580f21b6a005c00b1a51038e00582de806b10f4313803481c304ac1c5830681bb1a24727408989ae007a02ec05d066a0222018c61105ee0d3c4bd803112e9017602e8cb709560cb4199800310fa03444b4897905ee23842ab834e80bb0cb400189870236037402e80d1065a0ccc00187d7007a25e202ec32d0666017206ec32d0666000c06e887b00060cb4199801f10ea134443c823710ca084c6f183a103ce086409c8b5c81bb007c196800301a2135c4e6894904260cb4001801f0956259c1a788de805700ac6ee40d189aa007a064c2b31dda0db201ec00b007902ce05985c0816b018445540a9938a278c4fc8eaf0e123a6a046c5010a060a7a043c203010d022e0458077057a168c46a8506810f00640448086811707bc523836c8113000c1968984810f0064101893a80ef0bc42eb40538c5210f42e785d1057a0db40f582908033018400187ab196e33cc81780190ba2169c042836d0432014c76481eb042d006600d8f3f00323fe4283866b0579006e001806110be0cb443e401980ee158400d801903ca06ac0f580770b4633cc2b14077803601dc00c87ab03d613e426c80891346021a044c0031bde388c1138190810f14241018179183901de00d801909f2000c80e8ea109da07ac03b80870c52073c280902f1e4204240d781810111021e310801b203a378c00c807703ca13b475084f90a021a1c7908087021102260018509040608640de811d1225021e284820302f208645338c1b0776305a03bc1eb1d42046431481cf0ac9006e00c84f900c2000c00d885f1d9a007c2fa8cf309b640bc57783ff028a08fa00cc4f900c2000c00c801b0236217c00f87ab0bea33cc1b6832d09b6349c81785d1049221ec44081450489006600c84f9000601dc04580870f560222045c00319e6022626c8932810f01dc001808506da006427c82c71d8e09246fe85d11cfa02fc0848ee3010e13643008089031a39840ac84f5004a004c08b84530aea41aa044c0031bea089c1bd878f0006020a043c00309063fa40c681130822020e02a87b903b901de1b6801909f203dc03b84d91c421eaa03bc36d01ee01fc02180130006063c28181588033000c23d836d00ee125c00c893280ef13e42808ea10a060a7c20e8087018201dc18080191c9d01de80e85651bc6042423d800300ee02a43468ebd1cc202ec0414087a03a14047508503053e042427c841d000608cc06b90ad01e201dc727818d1bca39840ac80bb1c46159408e88c706622342041c20302c901de23d8495210a0e942b280a880e327f427c89ec8017000c00583310fb500ce6488479074212d47bb400b801620f400f84d109ae00cc030877e8067007c25584d7006601843b64033806619dc379812b1e8900ce04480871c6d002e005803310420234648800b00661c2c35f8ef70fe500ce044803300e201846b5870b0d7e3bdc3bc4071806601843c04033803e022404384d50066202c3f48ef70d7a19ec71b87a28067007c26a80330e161afc77b80330e0e1bfc3f381ff0fc900ce0468c90801701c441e800b003e12ac01989930fea182c03b80830fce13543bc8f790f35020e04480871c7a1e6a03bc58d0f7d00ce0058089011638bc2c687c4801701dc00588450fe200cc00187e08067022404582f906920d14015c6bf0bdd002e005801f0ab6180443b802b07e2020c01985cf05cd00ce32c87f7014e17b4009803281070234043808b1622105c34d85cf16362c32015c2190112021c001802b01061a6c05a847b072203245728adf129a2b72064c4830bda38a42798e130af617441b640b5a0b60ba40648f0e81070864044808d010e022c5708b1115fa13bc27981dd15a228e41878b068057066c215802b015501de046808b00ee20c44c9882b1dee1aec391857280ef1fb403b8089011638ba03bc01f0112021c3588ef70d7a19ec71b81b30d5a13543b985890f1501c6413883d010601c403b87a5010601c40448ef70d7a19ec0d9878680e31e942fa8089010e0a0c0388ef70d7a19ec71b80030fa101c62fa82830112021c03840838f4a17d40448087065e1e1c14180831dee01c63f3812b1c6e33d403840838112021c35e867b1c6e204a03bc0610ef101c63f280670fcd01b6008837c80c30cbc036808302b601b4030809500e2050400180770ab6260c4bf896900520e1203bc33300062442030c07100da) (ReplayFast.packedGroup 6 0xa41f78611008a00ec4b0404593aa13e44d18f3a8077271404e89f9007a06640da867902361b8c1004033930a00a402289ed146201a2014c03b0b3e01547aa811b00a6179c2bd83dd006600a44cc403388be0b2c01940298076014c47e817300aa0bb42f387a904fe167c7aa857b07ba10fc4c282f512c227141f28029013a102436f86b51f260cfa029c03b00aa0bb42cf8e4d02360e847aa8c29087e151c0b9883f01d20d741ad8825085e188c2b5820d01e62714050845511fa01ec1d387f920b222f44ea8131026604ea01dc055124626641f08961107e0bb4001805f130a00ec08d870f00a642941b682bd00ee27b40ed85a3096a176c21f851880a7017c4fa800302360e844b083e11332248c4c2803b0da214a417682f70c1a20fc1a383671fde052c03e86b90d7616442a380530e4e1c8c2ed89ed08ea11e42b8843f096a275401e83dd07ae0e1c06e403b93ea14a435a871b007618bc1a18571007a11cc0cb404593f22714308804500ae0f7484384ab0131015e3088e9b0dca1a644b040458c2202a2013c4f9196e135c268811b1ffa015c0228de3004d011665b84d71b66134409c8cb709ae018402284d10fa60c6c0004057996e01142688390808b3ff402280c100ae3af420b8057008a03047fe8e9709f202dc1ad80ec80af011406380c1196e13447fe8e9709fa13fc27c85f50522106c2098d3f00ae0e944e480bd0ac1015e08f8efa808b32dc2688ffd1d2e13fc27e80d70a3e135c27c80571bc601d409c811b0bea009c6d38d751a12041c0018045109e02ec02680f1072e1d741394027827217d43ff8003208e009c02287b880eb36cc03a812f0835033660582a1162d02f62fa8003008a09ca02bccb709ae006a010c9f511fa26648488960803b3d9c6e5400983be008405e80cf019a11ec00484d30eea13ec00e8e5700ae0a62004c0eb02360cc4010898712fe00244c1833501ca2442075c4bb0235033633483310042046c4a5898701d617ec066858d037d03ae0108335122202f4067811b05da0c64072897f08be0fa413290a481cb0bb4010898701ca0d1c24440e58eb61ec42a38f4081c7075c2698eb6819f008401e833111c2261c4b483bd0afe1b02066cf0b066215544c140bd823612ec1988021129625dc4c3858f0c16153c6b340b58a96046a034c32f117900f60018fb513c6007c01e84d7016900f6034811b016a277c05e815b103a278402e803d125a3d344f24069816a046c4ef80bd003e12ac03440bd81a2272a049c4d3044a14c4012801509fe07b44118a090126035a057c0f90a3a32ca051c2af0145024618684a480b302bc048802113aa01647a689d2812300844ea8ff901210166010805913a902be02e89288123018444f405980b218444c64059939a007c255805905122562046c5a912b500ce4f6803313c5015602e893a808b285425c4031803e12ac2fa851f008a3d3430284671bc600c402c404580ba03dc02c80fd003e378c80e818b03020e440018219018a020a014c0910052011402c8de3011a156c00f8467095600c603081db015e02f422380cd203a062c0c3818107221ffc0018547060a015413187b904da00c41bc40cd910e184431c88ba817b01646f1801f095601840ed80bd114e221c44e86111e3d02f602c801f203a062c0c383910ffe23bc09589ba815f26f402c83a1015e11244f540af8a8e22bc80e83a7139901160108061117a01140144093851a04ea046c51f003d01160f7855d0b3e172c2178d8280531eac07d8045028600a2022c05f03d607940f7800301f6008404882e5010a0cac1ff8a09085e10e42f380af0b06324c39d808c805302443d5805f03de000c07d802101261d74014827b0d9207f406a846d205a0eb44e440298eba01148228467075200a2049c27d030a119c39d8b81060a306a048c0210122024c043835905660da410c82591275024e2b180918122167c3aa81cd0122021450481eb003502467778cf306d202141ad856b1c0a093a046c0f5043901e62e7806e80b710dc02d402980b2272465d815c804300a4001807900b2008410181df03de12ec042885500fa091c7928741066209744a5407d80fa16ba014c00300b2023416a84e71e1a153c2ff82030e8a0bb431b8247089a00a42e6408d8006016413b80031e1a01e43538003011a008442a8d670bba091c014c3310051023600180790d4e17fc3a38717004210fc28d81db010a21546b3820306da0d6c364833100fa00a44c140798a8e17ec2ae856303be014c0018295099e0084176808501160d1c198897d0bfe1cf435a880711c1016e17f83fa80a70bb4852862708f900862fd84f90a0600840298ea100b6167c31080350b4601dc32981110591016e27c83890042014c750808d1e963bbc27c8f0d0bfe1d1c38b802100a63a84046854280a7014c01086a700b6167c0b080bd1382043202dc0210d4e13e428185011dde02141c68f0d0bfe1d1c38b8515087e16ca029c02105961a9c0b080bd00a63bbc3628d6680a7008428182cb15c6023418c84f90b7218842d185a7006a327406c84630ada0ea402986a702c202f42fd813909ba040c4c08b6916622db45b88b7f00b62de415b81c508420424071406f8c5219642df4021840606ac010812109f217ec037800301220c6403c86530fa501e600185010a06)) (q (ReplayFast.packedGroup 6 0x7c26a8095095602640368db31a4e336403f800304d20554024855b006600ac00b81c30c623c0432e8ce7083601cc04b80610f4221f4187831b161d01ce0398061110e21bc232886a80e7219c1978944809301840108095034a008400f84d50c1e026403680951b6618042a38009014222ec04885910c52012405781d91d460154061841b0eb21e84040406d8042026404a806d005602342ad807312e601e2039c021013202342ad806d0056183c00f86010a8e135404a807300c2028445d80910b2218a40ec8055013e3a8a050c021003e13543cb409f8042007c26a809900c202342ad8095086a027c20987a0813f008400f806109aa02546688435018601b420980818156018c4274073804201b40158095034901b6010801f09aa006c010808100e6007c26a806d038602540018401013a027c047c08f0041027e010801f00c20264040860100e613540e1806d0006100404e82c11a2240c424984cb001202c41d4809508361e84051803f086a028404f403f80c20bac328864503a600fa040c02100e6007c04c84d5092601b430083ff0006006c20084cb04e501ce010801f09aa02540398021003e135400d80030042007c26a80990802156c05883a90926070c30080952062027413382eb05ca3444052891d0836416c03087a101463b4c01fc03f00d602045ea40a58042007c26a81c308020d9404e40a180d602845d540a3959a1b0c58c40a18f2630ea04fc4151436003c53d8a63053a219a04ec20506d90266010801f09aa1dac04686050f5617a404c809d06da126c68784010386249a04ec021011a1eac00f84d5012a0bac04e875914b10276010808d0c0a17a43b5801f09aa126c0e1840104f1026601087ab003e135404a807281273e2c2334091915e004c71a403f94f629c451f803f1495023603f802080bf017c00d408780061e140434019816a0062045c0910c3901de66e901b00ed016e02d8d9880ef019c05a80768103319461d8041189d00a60148f3a80bf017c002c061000a009c00187970101020e1b683470412221a040c8bb117e21f41e0888680fb21b445c88bf15aa21f2002c55b0009014601080510112018442740518042014404487ca80a3048404a807d00be1a3c7fa80e300a101f627f8121000601f426982871d6d01f604a805e80f700842a3807b00fa0c2403f89571b4216ba03fc0d1003501ee03d89730a8e18142fa8ff080fb01f42a3814080fb151c7c1407b8a8e42ac0104079885e3a8a01ec053059a00f4012904880ef0f5c08d407587b6046a038c44f023501be220811a80d70ed408d40698766046a033c3a10235016e25a811a80ab13940d3403d89ea00f2029c3f100790116280803c80870354046404180ba1a7a01fc05d1b8500d602e8eca805b01644eb40198b1200fa009c44d0235004621f8d0b002217546558c090086004c24e843f1a16000c12980110baa36dc6048cab002a004c118804100ba046c2dc83a1003212d42578903139a117c0e38052803330546378c3d18ba2c7c0e080a2802712ac0c584d700ba00241b68347127a1ec44984011803e03e403f80111812062c00985d308ee0db2009c01f000603e403f80150462094c604802d0022056c0208def023602040c581890faa116c2ec829f058206e402e83a1171a24441878b0b16c2308c5f38bf9053a027a004c003004217d4004801f1e86135400d4009804217d47a180c5003e00240228313010a0064033811b006a015406180d3086a3cfc21c85fd09b60da402d84150082029c03d80130cc5016e0b6903b0f1e369c48d4055804217d4042801900ce00d40048045062601bc2cf805b0ba20154045835d0b7e068420980a500af40ec1cb4055804217d47a1801a806b116c03c4019803200840188009008a032c1dc85da803300842fa8f4305e218146fe836519e5002601085f50c0e00842fa85010a06021414f86050042156c10c80c5006a021428185f500aa00640348de30236015c02280750722136c0ad807701b215bc213823f038e01c411f8fe903f224140168a11012e01ac32086b300120c3c3a8819f161101de02280210bea006404285030a0201da03dc219010501d601085030bea015400c806900e901de7ea829080eb11ec038c37509e900d601080451e9a00d404340698bea0bfc7cf401995b6008400c846301be073c05c401980d2176c01085dd0ab6189c00c40699d2e00842fa850100ce174403740678f56008202bc055004217d44d34055804217d42cf80e900aa1ea43fb84e30af5015601085f501d217b482c80210bea03a41b280210502156c10c8dff07ba045402a859f008a109c11f8a1700ae407400d40578236011402c8925080e24c202acc930f52179c29884b880a7033462a4045804e008201dc25102350026004833a80430024010403388f600f2004c003001100ae727803c804300844cc89fd005600f447e816f077900ae0158021133227f41f2827502bd00ae0af8999004227f41a4832104ea00ac3af83e104fe1adc3ee81f6805312bc08d402191fa266430b802900e200f40cc82f712c200844ea812b023612bc03380e10dde1be435a867d03e238b2010c617005201c401e8479133206644f68033107e017c049880d004100a64cc861100521f8c07389f88067000c47e8999006623f44cc89d50256) (ReplayFast.packedGroup 5 0x3c005802f006200ac03181d300320154022402b804200c4009800900ba24e40018e1d1e8e02b42158015013900660108031001e17d4009800900ba24e4001808500c2009c0e981a3010e0094011835b0972067400c400f804217d4009800900ba24e40008003010a01840058027003e04e41bd817d030e06243c783a90056013c04e82c10972031c04782eb1a22106c01a800f01ae191401f81d318c230dc5e980411895003e0698435021e072c007840300d62b34500402b80020054012813c801700ac03780710042004c0048001005e00ac3d5854700b2000c1208997004218440958003003e12ac1a784751cba1bd437786f70e3e1ad437d895f106a260c10a82111d6a019c253852b02920c3c18681470016151415c8ddc806b004c00489c2802700840158013005e00040138009003e12ac01a805b129e257440b80590086144c03b8053070e024c2094035804200ac009802f0002007c255861300b204ac04d402f805600bc00988e50c22016c2c688d6805f002447d402b8042009c00089cd003e12ac015812b08ea019c678848a8057008401388f6803b425c1a7401988ce00043d0841f16ea0c14606400d8026003200bc089003500160108089000900060108001002e3af40268daf01e20db400f80bf018213546d984910006006c36483630c02132c00e82728003008400f80170922135404a802b1b42000c030801b0092119c0f0838f0002054c00e8dd10c0201ca000c021003e13540308017012a00ac00d8da100060124443897302ae119c1fe81e10e660174656807b087e125400c8039005e00d431d863d0d96192400083051b7a00dc5818add00da2c02000c021003e005c24a802b087e13546d0807b195a025400d80030092078423383fd12e6055c03088870e66006401c879700ba00043988de700ea01940414075853a38ba01cc021003e135403082f720fa000c00b8495070e121c25580750da61adc03c8a290002288c50e8a2b007221f4212830d068237746fd864680f30c1451a8105141d006600c8a4d060a288200cc00312e6119c1fe805d00f200045a88b5301b61cc443e8373084a18ec36588bb00320f8a03cc05d060a2f8c5768be101b618ec3658079062101b602a8310806700847a980488057008400f84d50036000c03080210066008400f84d500da22ec010801f09aa213c010801f09aa005c6f28495012a22bc009802a80e7008444387ab00f901b60108017003e135404a81f31b6a01b40108095003e135430080171b6a07cc248801d06d61204139406d86d61b22024c0210ab616ba019c55b1c9500ae0338b77163a06c45f640178042))) (q (q (ReplayFast.packedGroup 4 0x1c00e8a7d081e116c1054007804214440448006803b008430285e70bd21dac004801f0956242400a801900761ec450b87030e0a10641ee8c91007a1b041a489148033008400f84ab000200744e640158042007c255800103920d3c495401380420024000805d0036231c46588c911a602241a4813f11ed0046010800f001610fc004801f095600440858d3f000a0bb42ad8f530bb20db473e834705a6357c00988f70f6223fa009c7190ff201a41c18b40801f00840058001185640b4007801105da156c7a98f631dfe1762007c0010016369c20880330006006c781818c80170084005808900bd002e00480030ede01941b64009804200242fa8027005e000c007800b08ce25cc009842f1e4211bc0a780f901e6106400a80551d9e014c1ba40158e321fe403587ce802700840008003010a009c004800b12e602cc2fa801300ba24e46158057205a12e450f400b8042003c2fa80130012017449c800100060214005802f002a369c6158057205a12e4026804704e60ffc8248062802b008400785f50026002402e89390006021403088bb003234fc00a82eb07fe029c11d818c802b008469f80130012017449c80030bea008c0538015009612e413940239a7e003c009800900ba24e400180ef0cba063433180250046027200cc41b0042) (ReplayFast.packedGroup 3 0x3e00d805d000224a4009805d001e0084377847500220174004801f095624f400ac6fb1932022a009c02100ba0224498401180420174044828f0042017400f84ab0002000c48688c700ce41c478a400b80a200044e6812b11ed001e010801f000e148c0058cb50042000400f84db031600ca005c021003e001c02e80010a46076c21f84ab0016146438886f11252003e78a88ce8017264c46682f70031001e02e80210016001c2ea836d068e0044019843f002e008400f84ab0002003c3d889cd1326425c37088cc801f0024469891905ee0052003c021001600440198219001e10fc004876b0c0a17a400980c9023a)) (q (ReplayFast.packedGroup 2 0x24002800d000227ec0108003003e12ac47d898300263c52000c00d000a002c0008009026e397437b896301fe08b2006c00500020034000800713a50036016800b8042007c255800c800b00240078005000227340058011000f0084007855b000e392a008c9910021004e23a80150ddd00464f7860b0051) (ReplayFast.packedGroup 0 0xe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25589 : (runProg 6 (evenMask 217) (s25589,get4 s25589 0) p25589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h50 h51 h64 h94 h96 h100 h107 h111 h114 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u57 (R u51 (R u43 Z3032 43) 51) 57)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s25589 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4502 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z6095,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z7508,Z1928,Z1928⟩,Z3105⟩,⟨⟨(R Z191 u100 100),Z4810,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1025,Z6834,Z1025,Z1025⟩,⟨(R u121 Z2126 121),Z7825,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩,⟨⟨Z386,(R (R Z5061 u86 86) u100 100),Z386,Z386⟩,⟨(R u28 (R u26 Z1290 26) 28),Z6952,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,(R u111 Z2441 111),Z3722⟩,⟨⟨Z579,(R (R Z5495 u50 50) u114 114),Z579,Z579⟩,⟨(R u65 Z1701 65),Z7165,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2770 u118 118) u125 125),Z4019⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4643,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z6733,(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u7 Z1984 7),Z7569,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u111 Z3254 111)⟩,⟨⟨Z269,Z4864,Z269,Z269⟩,⟨Z1088,Z6868,Z1088,Z1088⟩,(R u43 Z2204 43),Z3547⟩,⟨⟨Z440,(R Z5134 u100 100),Z440,Z440⟩,⟨Z1387,Z7020,Z1387,Z1387⟩,(R u111 Z2489 111),Z3795⟩,⟨⟨Z625,(R Z5661 u100 100),Z625,Z625⟩,⟨(R u51 (R u43 Z1773 43) 51),Z7265,(R u51 (R u43 Z1773 43) 51),(R u51 (R u43 Z1773 43) 51)⟩,Z2854,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4692 u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z6760,Z976,Z976⟩,⟨Z2035,Z7623,Z2035,Z2035⟩,Z3355⟩,⟨⟨(R u71 Z321 71),Z4899,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),Z6894,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2253,Z3606⟩,⟨⟨Z493,Z5192,Z493,Z493⟩,⟨(R Z1470 u30 30),Z7066,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R u51 Z2635 51) u59 59),Z3860⟩,⟨⟨(R u7 Z716 7),(R (R Z5739 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,Z7295,Z1828,Z1828⟩,Z2885,(R Z4212 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4766,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z6799,Z999,Z999⟩,⟨Z2071,Z7771,Z2071,Z2071⟩,Z3424⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4960 u50 50) u78 78) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1207 u32 32),Z6920,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2293 u100 100) u107 107),Z3672⟩,⟨⟨Z551,(R (R (R Z5301 u50 50) u86 86) u114 114),Z551,Z551⟩,⟨Z1598,Z7100,Z1598,Z1598⟩,(R (R (R Z2715 u100 100) u114 114) u115 115),Z3883⟩,⟨⟨(R Z779 u32 32),(R (R Z5825 u50 50) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1893,Z7404,Z1893,Z1893⟩,(R u57 Z2945 57),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4532 u50 50) u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z6713,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u46 46),Z7532,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4824 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z6851,Z1046,Z1046⟩,⟨(R (R Z2157 u46 46) u58 58),Z7844,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u1 Z398 1),(R Z5088 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z6963,Z1341,Z1341⟩,(R u111 (R Z2450 u107 107) 111),Z3739⟩,⟨⟨Z587,(R (R (R (R Z5526 u50 50) u93 93) u100 100) u114 114),Z587,Z587⟩,⟨Z1723,Z7203,Z1723,Z1723⟩,(R u62 Z2781 62),(R (R Z4028 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4652 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z6741,Z945,Z945⟩,⟨(R u7 Z1996 7),Z7586,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z295 u78 78),Z4876,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1098 u30 30),Z6877,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R (R u43 Z2215 43) u47 47) u59 59),Z3563⟩,⟨⟨(R u26 Z456 26),(R (R Z5151 u50 50) u114 114),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1391 u92 92),Z7038,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 (R u51 Z2518 51) 57),Z3823⟩,⟨⟨(R Z651 u93 93),(R Z5671 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),Z7271,(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,Z2865,Z4130⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4736 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z6772,Z980,Z980⟩,⟨Z2042,Z7660,Z2042,Z2042⟩,Z3373⟩,⟨⟨(R u71 Z326 71),(R (R Z4907 u78 78) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z6899,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2259,Z3613⟩,⟨⟨(R u43 Z512 43),(R Z5215 u86 86),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1566,Z7070,Z1566,Z1566⟩,(R u51 Z2671 51),Z3866⟩,⟨⟨(R u71 Z736 71),Z5750,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1832,Z7302,Z1832,Z1832⟩,(R Z2899 u64 64),(R Z4240 u86 86)⟩⟩,⟨⟨⟨Z156,(R Z4774 u86 86),Z156,Z156⟩,⟨Z1006,Z6807,Z1006,Z1006⟩,⟨(R Z2078 u100 100),Z7780,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3441⟩,⟨⟨(R u7 Z343 7),(R (R Z4992 u78 78) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1217 96),Z6927,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R Z2316 u46 46) u47 47),Z3691⟩,⟨⟨Z555,(R (R (R Z5425 u50 50) u93 93) u114 114),Z555,Z555⟩,⟨(R u96 Z1640 96),Z7114,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2719,(R Z3927 u100 100)⟩,⟨⟨(R u96 Z794 96),(R (R Z5839 u50 50) u114 114),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1899,Z7437,Z1899,Z1899⟩,(R u121 Z2956 121),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4566 u50 50) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z869 26),Z6719,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1957,Z7544,Z1957,Z1957⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4843 u50 50) u100 100) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u86 86),Z6858,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2164,Z3517⟩,⟨⟨(R u65 Z421 65),(R (R Z5096 u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z6976,Z1352,Z1352⟩,Z2454,Z3759⟩,⟨⟨(R Z596 u92 92),(R (R (R Z5560 u50 50) u93 93) u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7223,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2825,Z4042⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u115 115),Z6746,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2013 71),Z7603,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3322⟩,⟨⟨(R u7 Z306 7),Z4885,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z6885,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2245 43),Z3583⟩,⟨⟨Z470,(R (R Z5172 u50 50) u114 114),Z470,Z470⟩,⟨(R u28 (R u26 Z1398 26) 28),Z7049,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨Z663,(R (R (R Z5694 u50 50) u100 100) u114 114),Z663,Z663⟩,⟨Z1820,Z7277,Z1820,Z1820⟩,(R Z2874 u115 115),(R (R Z4166 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4747 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),Z6782,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2052,Z7669,Z2052,Z2052⟩,Z3384⟩,⟨⟨(R u71 Z330 71),(R Z4919 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z6905,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2280,Z3652⟩,⟨⟨Z540,(R (R (R (R Z5252 u50 50) u86 86) u100 100) u114 114),Z540,Z540⟩,⟨(R Z1578 u32 32),Z7075,(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u51 Z2675 51),Z3875⟩,⟨⟨(R u71 Z745 71),(R (R Z5775 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z7370,Z1836,Z1836⟩,Z2911,Z4331⟩⟩,⟨⟨⟨Z165,(R Z4782 u86 86),Z165,Z165⟩,⟨Z1015,Z6813,Z1015,Z1015⟩,⟨(R Z2082 u100 100),Z7801,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3447⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5015 u50 50) u78 78) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1228 96),Z6934,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u111 Z2336 111),Z3708⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5448 u50 50) u100 100) u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u1 Z1666 1),Z7141,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2744,(R Z3982 u86 86)⟩,⟨⟨(R u96 Z804 96),Z5850,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1905,Z7472,Z1905,Z1905⟩,(R u121 Z2963 121),(R Z4411 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4584,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z6725,(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7557,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z263,Z4852,Z263,Z263⟩,⟨Z1079,Z6863,Z1079,Z1079⟩,(R (R Z2185 u110 110) u122 122),Z3524⟩,⟨⟨(R u65 Z428 65),(R Z5114 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z7011,Z1381,Z1381⟩,(R (R Z2479 u47 47) u64 64),Z3763⟩,⟨⟨Z609,(R (R (R Z5575 u50 50) u93 93) u114 114),Z609,Z609⟩,⟨(R (R Z1764 u100 100) u114 114),Z7260,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2833,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4684 u50 50) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,Z6755,Z971,Z971⟩,⟨(R u111 (R u71 Z2021 71) 111),Z7608,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3337⟩,⟨⟨(R u7 Z317 7),(R (R Z4890 u50 50) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z6889,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2249 43),Z3593⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5180 u50 50) u114 114),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 Z1414 28),Z7059,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u51 Z2620 51),Z3840⟩,⟨⟨Z705,(R Z5705 u100 100),Z705,Z705⟩,⟨Z1824,Z7286,Z1824,Z1824⟩,Z2878,Z4179⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4756 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z988 28),Z6793,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2058,Z7708,Z2058,Z2058⟩,Z3390⟩,⟨⟨Z334,(R (R Z4952 u78 78) u93 93),Z334,Z334⟩,⟨(R Z1203 u32 32),Z6911,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2289 u100 100) u107 107),Z3663⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5271 u50 50) u86 86) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 Z1586 96),Z7083,(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R Z2692 u50 50),Z3879⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5783,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1842,Z7382,Z1842,Z1842⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4346 u50 50) u114 114)⟩⟩,⟨⟨⟨Z184,Z4803,Z184,Z184⟩,⟨(R Z1020 u92 92),Z6822,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7813,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3455⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5043 u50 50) u78 78) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z6941,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u111 Z2430 111),Z3715⟩,⟨⟨(R u28 Z566 28),(R (R Z5467 u50 50) u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1694 65),Z7154,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,(R Z3995 u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5860 u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1921,Z7494,Z1921,Z1921⟩,(R u121 Z3057 121),(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4506 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z6155,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,Z7514,Z1931,Z1931⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R Z192 u100 100),Z4811,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1028,Z6838,Z1028,Z1028⟩,⟨(R u121 Z2128 121),Z7826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3472⟩,⟨⟨Z387,(R Z5063 u86 86),Z387,Z387⟩,⟨(R u28 (R u26 Z1291 26) 28),Z6953,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,(R u111 Z2443 111),Z3733⟩,⟨⟨Z581,(R (R Z5496 u50 50) u114 114),Z581,Z581⟩,⟨(R u65 Z1703 65),Z7173,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2771 u125 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4648,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z6734,Z917,Z917⟩,⟨(R u7 Z1987 7),Z7571,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3255⟩,⟨⟨Z270,Z4865,Z270,Z270⟩,⟨Z1089,Z6869,Z1089,Z1089⟩,(R (R (R u43 Z2210 43) u47 47) u59 59),Z3548⟩,⟨⟨(R u26 Z450 26),(R Z5136 u100 100),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1388 u92 92),Z7021,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2498,Z3801⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5665 u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u51 (R u43 Z1779 43) 51),Z7266,(R u51 (R u43 Z1779 43) 51),(R u51 (R u43 Z1779 43) 51)⟩,Z2855,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,Z6762,Z977,Z977⟩,⟨Z2036,Z7625,Z2036,Z2036⟩,Z3357⟩,⟨⟨(R u71 Z322 71),Z4900,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z6895,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2256,Z3609⟩,⟨⟨(R u43 Z500 43),(R (R Z5210 u86 86) u100 100),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R Z1472 u30 30),Z7067,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R u51 Z2637 51) u59 59),Z3861⟩,⟨⟨(R u7 Z719 7),(R (R Z5740 u50 50) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,Z7298,Z1829,Z1829⟩,Z2888,(R Z4216 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4767,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z6801,Z1000,Z1000⟩,⟨Z2072,Z7772,Z2072,Z2072⟩,Z3425⟩,⟨⟨(R u7 Z340 7),(R Z4964 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1208 u32 32),Z6923,(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R Z2294 u100 100),Z3675⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5302 u50 50) u86 86) u114 114),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1605 u93 93),Z7103,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R (R Z2716 u100 100) u114 114) u115 115),Z3884⟩,⟨⟨(R Z783 u32 32),(R (R Z5826 u50 50) u114 114),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1894,Z7405,Z1894,Z1894⟩,(R u57 Z2947 57),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4559,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z6715,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u46 46),Z7539,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4838 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z6852,Z1049,Z1049⟩,⟨(R (R Z2159 u46 46) u58 58),Z7845,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u1 Z401 1),(R Z5090 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1346 28),Z6964,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u111 Z2451 111),Z3741⟩,⟨⟨Z590,(R (R (R Z5536 u50 50) u93 93) u114 114),Z590,Z590⟩,⟨(R Z1735 u50 50),Z7204,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u62 Z2786 62),Z4035⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4659,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z948,Z6742,Z948,Z948⟩,⟨(R u71 Z2007 71),Z7598,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3317⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4877 u50 50) u114 114),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1129,Z6879,Z1129,Z1129⟩,Z2242,Z3564⟩,⟨⟨(R u26 Z459 26),Z5156,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1392 u92 92),Z7040,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u57 (R u51 Z2521 51) 57),Z3826⟩,⟨⟨Z653,(R (R (R Z5681 u50 50) u100 100) u114 114),Z653,Z653⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z7273,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,Z2866,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4739 u78 78) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z981 28),Z6774,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2044,Z7662,Z2044,Z2044⟩,Z3375⟩,⟨⟨(R u71 Z327 71),(R Z4911 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),Z6900,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2260,Z3620⟩,⟨⟨Z514,(R (R (R Z5216 u50 50) u86 86) u114 114),Z514,Z514⟩,⟨(R Z1574 u32 32),Z7071,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u51 Z2672 51),Z3868⟩,⟨⟨(R u71 Z739 71),(R (R Z5762 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1833,Z7305,Z1833,Z1833⟩,(R Z2900 u64 64),(R Z4252 u86 86)⟩⟩,⟨⟨⟨Z162,(R Z4777 u86 86),Z162,Z162⟩,⟨Z1008,Z6809,Z1008,Z1008⟩,⟨(R Z2079 u100 100),Z7787,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4996 u50 50) u78 78) u100 100) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1225 96),Z6930,(R u96 Z1225 96),(R u96 Z1225 96)⟩,(R (R Z2318 u46 46) u47 47),Z3694⟩,⟨⟨(R u28 Z556 28),(R Z5428 u93 93),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z7117,(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,Z2735,(R Z3974 u78 78)⟩,⟨⟨(R u96 Z801 96),(R (R Z5840 u50 50) u114 114),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1900,Z7461,Z1900,Z1900⟩,(R u121 Z2957 121),(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4567 u50 50) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z875 26),Z6720,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7547,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4846 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1073 u86 86) u93 93),Z6859,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,Z2166,Z3519⟩,⟨⟨(R u65 Z422 65),Z5100,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6978,Z1358,Z1358⟩,Z2472,Z3760⟩,⟨⟨(R Z597 u92 92),(R (R (R Z5566 u50 50) u93 93) u114 114),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1760 u100 100),Z7225,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u51 Z2826 51),Z4046⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4680 u50 50) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u115 115),Z6749,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u71 Z2016 71),Z7604,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨(R u7 Z314 7),Z4886,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),Z6886,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2246 43),Z3585⟩,⟨⟨Z481,Z5176,Z481,Z481⟩,⟨(R u28 (R u26 Z1408 26) 28),Z7054,(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,(R (R Z2556 u114 114) u115 115),Z3833⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5695 u50 50) u100 100) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1821,Z7278,Z1821,Z1821⟩,Z2875,(R (R Z4167 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4749 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z985 28),Z6786,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2053,Z7671,Z2053,Z2053⟩,Z3385⟩,⟨⟨(R u71 Z331 71),(R Z4920 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),Z6906,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2281,Z3653⟩,⟨⟨(R Z541 u107 107),(R (R Z5257 u86 86) u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1579,Z7076,Z1579,Z1579⟩,(R u51 Z2676 51),Z3876⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5776 u50 50) u114 114),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1837,Z7372,Z1837,Z1837⟩,Z2914,Z4340⟩⟩,⟨⟨⟨Z166,(R Z4799 u93 93),Z166,Z166⟩,⟨(R Z1017 u92 92),Z6814,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2083,Z7802,Z2083,Z2083⟩,Z3451⟩,⟨⟨(R u71 Z364 71),(R Z5017 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1231 u86 86),Z6937,(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2339,Z3710⟩,⟨⟨(R u28 Z562 28),(R Z5453 u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1672 1),Z7145,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2745,(R Z3983 u86 86)⟩,⟨⟨(R Z806 u78 78),(R (R Z5857 u50 50) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1911,Z7473,Z1911,Z1911⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4415 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4588,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z913 u86 86) u114 114),Z6726,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7559,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z266,(R (R Z4853 u50 50) u114 114),Z266,Z266⟩,⟨Z1080,Z6864,Z1080,Z1080⟩,(R (R Z2187 u110 110) u122 122),Z3531⟩,⟨⟨(R u65 Z430 65),(R Z5127 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,Z7016,Z1384,Z1384⟩,(R (R Z2480 u46 46) u64 64),Z3784⟩,⟨⟨Z615,(R (R (R Z5576 u50 50) u93 93) u114 114),Z615,Z615⟩,⟨Z1765,Z7261,Z1765,Z1765⟩,(R u51 Z2836 51),(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4685 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z972 28),Z6756,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2022 71),Z7613,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R (R Z4891 u50 50) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z6890,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2250 43),Z3594⟩,⟨⟨(R Z490 u90 90),(R (R Z5181 u50 50) u114 114),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u28 Z1419 28) u32 32),Z7060,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R u51 Z2623 51),Z3854⟩,⟨⟨(R u7 Z707 7),(R (R Z5711 u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1825,Z7289,Z1825,Z1825⟩,Z2879,Z4181⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,Z6794,Z989,Z989⟩,⟨Z2059,Z7713,Z2059,Z2059⟩,Z3412⟩,⟨⟨(R u7 Z335 7),(R Z4955 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1204 u32 32),Z6912,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R (R Z2290 u100 100) u107 107),Z3665⟩,⟨⟨Z546,(R (R (R Z5292 u50 50) u86 86) u114 114),Z546,Z546⟩,⟨(R u96 Z1588 96),Z7084,(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2710,Z3880⟩,⟨⟨Z758,Z5785,Z758,Z758⟩,⟨Z1844,Z7398,Z1844,Z1844⟩,(R (R Z2928 u118 118) u128 128),(R (R Z4347 u50 50) u114 114)⟩⟩,⟨⟨⟨Z188,Z4806,Z188,Z188⟩,⟨(R Z1021 u92 92),Z6824,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2115 121),Z7814,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5044 u50 50) u78 78) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z6944,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u111 Z2431 111),Z3716⟩,⟨⟨Z573,Z5470,Z573,Z573⟩,⟨(R u65 Z1695 65),Z7156,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2766 u118 118) u125 125),(R Z4002 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5861 u50 50) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z7496,Z1923,Z1923⟩,Z3071,(R (R (R Z4490 u50 50) u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z6639,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z7518,Z1937,Z1937⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z194,(R Z4819 u93 93),Z194,Z194⟩,⟨Z1032,Z6848,Z1032,Z1032⟩,⟨(R Z2131 u107 107),Z7828,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3473⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5067 u50 50) u86 86) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6955,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,(R u111 (R Z2448 u107 107) 111),Z3735⟩,⟨⟨Z583,(R (R Z5497 u50 50) u114 114),Z583,Z583⟩,⟨(R u65 Z1704 65),Z7197,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2774 62),(R (R Z4026 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4650 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z921 51),Z6737,(R u51 Z921 51),(R u51 Z921 51)⟩,⟨(R u7 Z1990 7),Z7580,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u111 Z3256 111)⟩,⟨⟨Z286,Z4866,Z286,Z286⟩,⟨Z1092,Z6874,Z1092,Z1092⟩,(R (R (R u43 Z2212 43) u47 47) u59 59),Z3550⟩,⟨⟨(R u26 Z452 26),(R (R Z5142 u50 50) u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1389 u92 92),Z7026,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2506 u110 110) u128 128),Z3805⟩,⟨⟨(R Z647 u78 78),(R (R (R Z5666 u50 50) u100 100) u114 114),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7267,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2859,(R (R (R Z4099 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4727,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z978 28),Z6763,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2038,Z7626,Z2038,Z2038⟩,Z3359⟩,⟨⟨(R u71 Z324 71),Z4901,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z6896,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2257,Z3610⟩,⟨⟨(R u43 Z503 43),(R Z5211 u86 86),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1473,Z7068,Z1473,Z1473⟩,(R (R u51 Z2638 51) u59 59),Z3862⟩,⟨⟨(R u7 Z722 7),(R (R Z5741 u50 50) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,Z7299,Z1830,Z1830⟩,Z2890,(R (R (R Z4231 u50 50) u86 86) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z4769 u86 86),Z141,Z141⟩,⟨Z1002,Z6802,Z1002,Z1002⟩,⟨Z2076,Z7777,Z2076,Z2076⟩,Z3427⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z4973 u50 50) u78 78) u93 93) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z1213 96),Z6924,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2295,Z3677⟩,⟨⟨Z553,(R Z5421 u93 93),Z553,Z553⟩,⟨(R u96 (R u94 Z1634 94) 96),Z7106,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,(R (R Z2717 u100 100) u115 115),Z3885⟩,⟨⟨(R u96 Z790 96),(R (R Z5827 u50 50) u114 114),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1897,Z7412,Z1897,Z1897⟩,(R (R (R u57 Z2948 57) u58 58) u59 59),(R (R Z4375 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4560,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z6716,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,Z7541,Z1951,Z1951⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,Z6856,Z1062,Z1062⟩,⟨(R (R Z2161 u46 46) u58 58),Z7848,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3503⟩,⟨⟨(R u65 Z415 65),Z5092,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1347 28),Z6965,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u111 (R Z2452 u107 107) 111),Z3756⟩,⟨⟨(R Z593 u92 92),(R (R (R Z5545 u50 50) u93 93) u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1743,Z7220,Z1743,Z1743⟩,(R u62 Z2787 62),Z4036⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨Z964,Z6743,Z964,Z964⟩,⟨(R u71 Z2010 71),Z7600,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3318⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4881,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1132 7),Z6880,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u43 Z2243 43),Z3570⟩,⟨⟨(R u26 Z460 26),(R (R Z5166 u50 50) u114 114),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z7046,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,(R u57 (R u51 Z2522 51) 57),Z3827⟩,⟨⟨Z654,(R (R (R Z5687 u50 50) u100 100) u114 114),Z654,Z654⟩,⟨(R (R Z1817 u107 107) u115 115),Z7274,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R Z2872 u115 115),(R Z4144 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4741 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z6779,Z982,Z982⟩,⟨Z2047,Z7663,Z2047,Z2047⟩,Z3376⟩,⟨⟨(R u71 Z328 71),(R Z4914 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),Z6901,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2261,Z3632⟩,⟨⟨Z522,(R Z5221 u86 86),Z522,Z522⟩,⟨(R Z1576 u32 32),Z7073,(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u51 Z2673 51),Z3873⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5768 u50 50) u114 114),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1834,Z7313,Z1834,Z1834⟩,(R Z2904 u64 64),(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4778 u50 50) u86 86) u114 114),Z163,Z163⟩,⟨Z1009,Z6810,Z1009,Z1009⟩,⟨Z2080,Z7798,Z2080,Z2080⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R (R Z5001 u78 78) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1226 96),Z6932,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u111 Z2332 111),Z3696⟩,⟨⟨Z557,(R Z5443 u100 100),Z557,Z557⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z7124,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,Z2740,(R Z3975 u78 78)⟩,⟨⟨Z802,(R (R Z5841 u50 50) u114 114),Z802,Z802⟩,⟨Z1902,Z7469,Z1902,Z1902⟩,(R u121 Z2961 121),(R (R (R Z4399 u50 50) u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4568 u50 50) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z881 26),Z6723,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R Z1973 u118 118),Z7548,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4847 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1074 u86 86) u93 93),Z6861,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,Z2177,Z3521⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5109 u50 50) u93 93) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z6988,Z1378,Z1378⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3761⟩,⟨⟨(R Z598 u92 92),(R (R (R Z5573 u50 50) u93 93) u114 114),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7227,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u51 Z2830 51),Z4048⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4681 u50 50) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u115 115),Z6750,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z7605,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3328⟩,⟨⟨(R u7 Z315 7),Z4887,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),Z6887,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2247 43),Z3589⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5177,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z7055,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,(R u51 Z2616 51),Z3835⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5696 u50 50) u100 100) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1822,Z7283,Z1822,Z1822⟩,(R Z2876 u115 115),(R (R Z4168 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4750 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z6788,Z986,Z986⟩,⟨Z2054,Z7705,Z2054,Z2054⟩,Z3386⟩,⟨⟨(R u71 Z332 71),(R (R Z4927 u78 78) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z6909,Z1182,Z1182⟩,Z2284,Z3656⟩,⟨⟨(R Z543 u107 107),(R Z5261 u86 86),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u96 Z1584 96),Z7077,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2683,Z3877⟩,⟨⟨(R u71 Z748 71),(R (R Z5777 u50 50) u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,Z7378,Z1838,Z1838⟩,Z2923,Z4342⟩⟩,⟨⟨⟨Z179,(R Z4801 u100 100),Z179,Z179⟩,⟨(R Z1018 u92 92),Z6816,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7808,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3452⟩,⟨⟨(R u71 Z365 71),(R Z5020 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6938,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R Z2346 u110 110) u125 125),Z3712⟩,⟨⟨(R u28 Z563 28),Z5454,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1689 65),Z7147,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2757,(R Z3984 u86 86)⟩,⟨⟨Z811,(R (R Z5858 u50 50) u114 114),Z811,Z811⟩,⟨Z1919,Z7489,Z1919,Z1919⟩,(R u121 Z3045 121),(R Z4419 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4625 u50 50) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u90 90) u114 114),Z6731,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1977,Z7562,Z1977,Z1977⟩,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z267,Z4856,Z267,Z267⟩,⟨Z1082,Z6865,Z1082,Z1082⟩,(R (R Z2188 u110 110) u122 122),Z3545⟩,⟨⟨(R u65 Z431 65),(R Z5131 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z7017,Z1385,Z1385⟩,(R u111 Z2485 111),Z3787⟩,⟨⟨Z620,(R Z5586 u93 93),Z620,Z620⟩,⟨(R u43 Z1767 43),Z7263,(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R u51 Z2843 51),(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4687 u50 50) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z6757,Z973,Z973⟩,⟨(R u111 (R u71 Z2023 71) 111),Z7614,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,Z3352⟩,⟨⟨(R u71 Z319 71),(R (R Z4892 u50 50) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z6892,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2251 43),Z3595⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5182 u50 50) u114 114),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,Z7061,Z1461,Z1461⟩,(R u51 Z2632 51),Z3858⟩,⟨⟨(R u7 Z710 7),(R (R Z5732 u50 50) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1826,Z7293,Z1826,Z1826⟩,Z2881,Z4182⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4761,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z990 28),Z6795,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2064,Z7714,Z2064,Z2064⟩,Z3415⟩,⟨⟨(R u7 Z336 7),(R Z4956 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z6918,Z1205,Z1205⟩,(R Z2291 u107 107),Z3670⟩,⟨⟨Z547,(R (R (R Z5299 u50 50) u86 86) u114 114),Z547,Z547⟩,⟨(R u96 Z1589 96),Z7088,(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R (R (R Z2713 u100 100) u114 114) u115 115),Z3881⟩,⟨⟨Z771,Z5787,Z771,Z771⟩,⟨Z1871,Z7399,Z1871,Z1871⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4348 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4807 u50 50) u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1022 u92 92),Z6831,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2117 121),Z7818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3458⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z6947,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u111 Z2435 111),Z3718⟩,⟨⟨Z576,(R (R Z5482 u50 50) u114 114),Z576,Z576⟩,⟨(R u65 Z1698 65),Z7158,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2767 u118 118) u125 125),Z4010⟩,⟨⟨(R u65 Z840 65),(R (R Z5862 u50 50) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z7499,Z1924,Z1924⟩,(R u28 Z3091 28),(R (R (R Z4492 u50 50) u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4530 u50 50) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z6695,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1945 u46 46),Z7520,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4820 u50 50) u93 93) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z6849,Z1044,Z1044⟩,⟨Z2136,Z7829,Z2136,Z2136⟩,Z3498⟩,⟨⟨(R u1 Z392 1),(R Z5071 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z6959,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,(R u111 (R Z2449 u107 107) 111),Z3737⟩,⟨⟨Z585,(R (R Z5498 u50 50) u114 114),Z585,Z585⟩,⟨Z1712,Z7198,Z1712,Z1712⟩,(R u62 Z2780 62),(R (R Z4027 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4651 u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,Z6740,Z938,Z938⟩,⟨(R u7 Z1993 7),Z7581,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u111 Z3257 111)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4867,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1095,Z6876,Z1095,Z1095⟩,(R (R u43 Z2213 43) u59 59),Z3551⟩,⟨⟨Z453,Z5146,Z453,Z453⟩,⟨(R Z1390 u92 92),Z7037,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2507,Z3806⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5670 u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7270,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z2860,(R (R (R Z4100 u50 50) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4734 u78 78) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z979 28),Z6764,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2041,Z7639,Z2041,Z2041⟩,Z3372⟩,⟨⟨(R u71 Z325 71),(R Z4906 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),Z6897,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2258,Z3611⟩,⟨⟨(R u43 Z509 43),(R Z5212 u86 86),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1553,Z7069,Z1553,Z1553⟩,Z2666,Z3863⟩,⟨⟨(R u71 Z733 71),(R (R Z5742 u50 50) u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,Z7300,Z1831,Z1831⟩,Z2897,(R (R (R Z4232 u50 50) u86 86) u114 114)⟩⟩,⟨⟨⟨Z155,(R Z4773 u86 86),Z155,Z155⟩,⟨Z1003,Z6804,Z1003,Z1003⟩,⟨(R Z2077 u100 100),Z7778,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3428⟩,⟨⟨(R u7 Z342 7),(R (R Z4975 u78 78) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1215,Z6925,Z1215,Z1215⟩,Z2313,Z3690⟩,⟨⟨(R u28 Z554 28),(R Z5424 u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z7107,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,(R (R Z2718 u100 100) u114 114),Z3886⟩,⟨⟨Z791,Z5837,Z791,Z791⟩,⟨Z1898,Z7416,Z1898,Z1898⟩,(R u121 Z2955 121),(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z6717,Z859,Z859⟩,⟨Z1954,Z7542,Z1954,Z1954⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4842 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),Z6857,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R (R Z2162 u46 46) u58 58),Z3505⟩,⟨⟨(R u65 Z418 65),Z5095,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),Z6966,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u111 (R Z2453 u107 107) 111),Z3758⟩,⟨⟨(R Z595 u92 92),(R Z5547 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1756,Z7222,Z1756,Z1756⟩,(R u62 Z2792 62),Z4038⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4668,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u115 115),Z6744,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z7601,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3319⟩,⟨⟨(R u7 Z305 7),(R (R Z4883 u50 50) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z6884,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u43 Z2244 43),Z3581⟩,⟨⟨Z462,Z5170,Z462,Z462⟩,⟨(R u28 (R u26 Z1397 26) 28),Z7048,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,(R u121 Z2550 121),Z3829⟩,⟨⟨Z657,(R Z5691 u100 100),Z657,Z657⟩,⟨Z1819,Z7276,Z1819,Z1819⟩,(R Z2873 u115 115),(R (R Z4165 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4745 u50 50) u78 78) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,Z6780,Z983,Z983⟩,⟨Z2048,Z7668,Z2048,Z2048⟩,Z3382⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4915 u50 50) u78 78) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z6903,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2262,Z3633⟩,⟨⟨Z525,(R (R (R (R Z5229 u50 50) u86 86) u93 93) u114 114),Z525,Z525⟩,⟨(R Z1577 u32 32),Z7074,(R Z1577 u32 32),(R Z1577 u32 32)⟩,(R u51 Z2674 51),Z3874⟩,⟨⟨(R u71 Z742 71),Z5772,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,Z7318,Z1835,Z1835⟩,Z2910,Z4330⟩⟩,⟨⟨⟨Z164,(R Z4781 u86 86),Z164,Z164⟩,⟨Z1012,Z6811,Z1012,Z1012⟩,⟨(R Z2081 u100 100),Z7799,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5006 u50 50) u78 78) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1227,Z6933,Z1227,Z1227⟩,(R u111 Z2334 111),Z3707⟩,⟨⟨(R u28 Z558 28),(R Z5447 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1663 1),Z7138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2741,Z3978⟩,⟨⟨(R u96 Z803 96),(R (R Z5842 u50 50) u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1903,Z7470,Z1903,Z1903⟩,(R u121 Z2962 121),(R (R (R Z4400 u50 50) u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4576,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u86 86) u90 90),Z6724,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7550,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3211⟩,⟨⟨Z247,(R Z4848 u100 100),Z247,Z247⟩,⟨Z1077,Z6862,Z1077,Z1077⟩,(R (R Z2183 u110 110) u122 122),Z3522⟩,⟨⟨(R u65 Z427 65),(R Z5113 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z7009,Z1379,Z1379⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3762⟩,⟨⟨Z599,(R (R (R Z5574 u50 50) u93 93) u114 114),Z599,Z599⟩,⟨(R (R Z1762 u100 100) u114 114),Z7229,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u51 Z2832 51),(R (R Z4056 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4683 u50 50) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z6751,Z970,Z970⟩,⟨(R u71 Z2019 71),Z7607,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3335⟩,⟨⟨(R u7 Z316 7),Z4888,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z6888,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2248 43),Z3591⟩,⟨⟨(R Z488 u78 78),(R (R Z5179 u50 50) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z7056,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,(R u51 Z2619 51),Z3837⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5697 u50 50) u100 100) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1823,Z7285,Z1823,Z1823⟩,(R Z2877 u115 115),Z4176⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4753,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z987 28),Z6789,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2055,Z7707,Z2055,Z2055⟩,Z3388⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4931 u50 50) u78 78) u86 86) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,Z6910,Z1195,Z1195⟩,Z2287,Z3661⟩,⟨⟨(R Z544 u107 107),(R (R (R Z5262 u50 50) u86 86) u114 114),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u96 Z1585 96),Z7080,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2685,Z3878⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5778 u50 50) u114 114),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1839,Z7381,Z1839,Z1839⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4345 u50 50) u114 114)⟩⟩,⟨⟨⟨Z181,Z4802,Z181,Z181⟩,⟨Z1019,Z6818,Z1019,Z1019⟩,⟨(R u57 Z2089 57),Z7810,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3454⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5036 u50 50) u78 78) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6939,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R u111 Z2429 111),Z3713⟩,⟨⟨(R u28 Z565 28),(R (R Z5458 u50 50) u114 114),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1692 65),Z7153,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2758,Z3990⟩,⟨⟨(R u1 Z814 1),(R (R Z5859 u50 50) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1920,Z7490,Z1920,Z1920⟩,(R u121 Z3048 121),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4636,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z6732,(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u7 Z1981 7),Z7566,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z268,(R (R Z4862 u50 50) u114 114),Z268,Z268⟩,⟨Z1083,Z6867,Z1083,Z1083⟩,(R u43 Z2198 43),Z3546⟩,⟨⟨Z436,(R (R (R Z5132 u50 50) u100 100) u114 114),Z436,Z436⟩,⟨Z1386,Z7018,Z1386,Z1386⟩,(R u111 Z2487 111),Z3789⟩,⟨⟨Z621,(R (R (R Z5657 u50 50) u100 100) u114 114),Z621,Z621⟩,⟨(R u43 Z1770 43),Z7264,(R u43 Z1770 43),(R u43 Z1770 43)⟩,Z2853,(R (R Z4075 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4688 u50 50) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z975 28),Z6759,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2030,Z7616,Z2030,Z2030⟩,Z3353⟩,⟨⟨(R u71 Z320 71),(R (R Z4893 u50 50) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z6893,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2252 43),Z3596⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5188,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1469 u30 30),Z7063,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R u51 Z2634 51) u59 59),Z3859⟩,⟨⟨(R u7 Z713 7),Z5736,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1827,Z7294,Z1827,Z1827⟩,Z2884,(R (R Z4199 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4762 u50 50) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z997,Z6798,Z997,Z997⟩,⟨Z2070,Z7769,Z2070,Z2070⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R Z4959 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u32 32),Z6919,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R (R Z2292 u100 100) u107 107),Z3671⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5300 u50 50) u86 86) u114 114),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1597,Z7091,Z1597,Z1597⟩,(R (R Z2714 u114 114) u115 115),Z3882⟩,⟨⟨Z773,(R (R Z5817 u50 50) u114 114),Z773,Z773⟩,⟨Z1879,Z7400,Z1879,Z1879⟩,(R u57 Z2943 57),Z4358⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4809,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1023,Z6832,Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z7823,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3469⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5046 u50 50) u78 78) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6951,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u111 Z2437 111),Z3719⟩,⟨⟨Z577,(R (R Z5488 u50 50) u114 114),Z577,Z577⟩,⟨(R u65 Z1700 65),Z7163,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2769 u118 118) u125 125),Z4011⟩,⟨⟨(R u65 Z843 65),Z6031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,Z7504,Z1925,Z1925⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z4498 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25589 ok25589)
