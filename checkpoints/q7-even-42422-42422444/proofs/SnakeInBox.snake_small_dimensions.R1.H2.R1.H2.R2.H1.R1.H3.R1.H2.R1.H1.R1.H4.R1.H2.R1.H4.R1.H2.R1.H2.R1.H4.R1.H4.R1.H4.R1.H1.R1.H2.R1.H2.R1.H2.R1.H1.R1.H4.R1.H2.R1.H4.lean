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
private def s36888 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 8781695128555888640080) (lf 90117)) (node (lf 1008894837821472912) (lf 9371864807339775852568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729796874309) (lf 1117015860944044090) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 7969885229540465754124) (lf 7315742797) (lf 7315742797))) (node (node (lf 756683911430455428) (lf 116557292929052) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289447) (lf 1117004865827602460) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695943) (lf 9372063005305799114848) (lf 1695943) (lf 1695943)) (node (lf 139654621749430) (lf 6272586621870053474326) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 11879587985) (lf 9328721978) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 8634058103580927934504) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 188022394601542) (lf 8781325793804024987656) (lf 188022394601542) (lf 188022394601542)) (node (lf 3277083) (lf 7969759136447480545306) (lf 3277083) (lf 3277083))) (node (node (lf 88520954929301) (lf 83566776254488) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732696719070564040734) (lf 100060390441014) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401054597152) (lf 6124985642184786214924) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342667) (lf 7674638259462424887334) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 9371999915328597213208) (lf 303139) (lf 303139)) (node (lf 58829979623499) (lf 1080980466318344264) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523735119) (lf 8781325800401094754324) (lf 8523735119) (lf 8523735119))) (node (node (lf 42334217805837) (lf 92368037019688) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 1144042956669141020) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298487312) (lf 891802894427799588) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 210015244730478) (lf 7969741119849947774998) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 12013756563) (lf 116557292929096) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 1008906378532012076) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 8560009900915381501960) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 8560226083593100328986) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 8043537104443686584344) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 1144014369366540342) (lf 5033730115) (lf 5033730115)) (node (lf 7449944135) (lf 6493929530858903093260) (lf 7449944135) (lf 7449944135)) (node (lf 3359063) (lf 8560226090190170095654) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 83565836697611) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 4832198684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 1144050653250650184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 7231844334202947633172) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 9328721964) (lf 1187979) (lf 1187979)) (node (lf 59926403964941) (lf 819747495990444072) (lf 59926403964941) (lf 59926403964941)) (node (lf 696403) (lf 6051162634893771505672) (lf 696403) (lf 696403)) (node (lf 3326211) (lf 7674728322658879438870) (lf 3326211) (lf 3326211))) (node (node (lf 954846693886673028) (lf 1117004865827602439) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 123151745351724) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006204568) (lf 7305676339897124077576) (lf 136354006204568) (lf 136354006204568)) (node (lf 3326257) (lf 6272640672762163413028) (lf 3326257) (lf 3326257))) (node (node (lf 1279039888305586188) (lf 1143997876691894296) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4899512325) (lf 8634085132875273601078) (lf 4899512325) (lf 4899512325)) (node (lf 8121032777) (lf 8781343810401557757964) (lf 8121032777) (lf 8121032777)) (node (lf 3408225) (lf 7674737344151785357360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 1053925885017407512) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 1144014369366392860) (lf 7046766631) (lf 7046766631)) (node (lf 112713499443340) (lf 8855446078252865290324) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507124760752) (lf 7305676346494193844244) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1140957193) (lf 100060390408203) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 918826688061177896) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 7969660047360073564168) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211535) (lf 7231844337501482516506) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1053965465221333003) (lf 13745439023113) (lf 13745439023113)) (node (lf 991257) (lf 1117009263874179116) (lf 991257) (lf 991257)) (node (lf 15101288607) (lf 8781532959386884407304) (lf 15101288607) (lf 15101288607)) (node (lf 3522875) (lf 8560145024297365651492) (lf 3522875) (lf 3522875))) (node (node (lf 1302679) (lf 1053925882802421784) (lf 1302679) (lf 1302679)) (node (lf 113263053914246) (lf 136347495497786) (lf 113263053914246) (lf 113263053914246)) (node (lf 1925227) (lf 6272640659568023879692) (lf 1925227) (lf 1925227)) (node (lf 3359083) (lf 8781541999571487998020) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 8855392002071987912728) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1117024657037197370) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194605) (lf 8560226075896518934540) (lf 7584194605) (lf 7584194605))) (node (node (lf 106507) (lf 119856096296988) (lf 106507) (lf 106507)) (node (lf 128104447385737) (lf 1080980466318344220) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 747672313188892680) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905775456473) (lf 7969687076654419230742) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1204243) (lf 119856096297018) (lf 1204243) (lf 1204243)) (node (lf 11879702697) (lf 9150593959243499175976) (lf 11879702697) (lf 11879702697)) (node (lf 188021991850006) (lf 6272586614173472079880) (lf 188021991850006) (lf 188021991850006)) (node (lf 3440925) (lf 7305766421785276301338) (lf 3440925) (lf 3440925))) (node (node (lf 119307817394327) (lf 981868287690506264) (lf 119307817394327) (lf 119307817394327)) (node (lf 17114325175) (lf 1008906378532044854) (lf 17114325175) (lf 17114325175)) (node (lf 123709622460577) (lf 7231790286609372577804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490125) (lf 7674701309857208188966) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 368677) (lf 92361929850908) (lf 368677) (lf 368677)) (node (lf 99740291233317385788735498) (lf 1080983764853276744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 6493947549655459119124) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000834017453136398098442) (lf 954855489039663144) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884478223274941366282) (lf 819747494782402600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 891803993939427366) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783983) (lf 7010528442413815775254) (lf 17114783983) (lf 17114783983))) (node (node (lf 46731190509587) (lf 123154631229512) (lf 46731190509587) (lf 46731190509587)) (node (lf 417813) (lf 1144014369366392876) (lf 417813) (lf 417813)) (node (lf 66526426865689) (lf 7231862342004387381256) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244331) (lf 8560027928508030550048) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 9150341748868272947224) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 9150503894947532996662) (lf 14161584323) (lf 14161584323)) (node (lf 196819964198982) (lf 7453160222693544607756) (lf 196819964198982) (lf 196819964198982)) (node (lf 3490135) (lf 7969786166841337839658) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 83566776221707) (lf 13221568645) (lf 13221568645)) (node (lf 783718705347707014) (lf 128649974349852) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 42336231399437) (lf 9371900864724097204300) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 8560009907512451268628) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 116557561364524) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786292772) (lf 8264961092519480180776) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 7305541231908302716936) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 7969885235038023893014) (lf 3178761) (lf 3178761))) (node (node (lf 2080579607) (lf 981901276328181844) (lf 2080579607) (lf 2080579607)) (node (lf 135801968320663) (lf 139646433034284) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 7453277314084833198088) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473717) (lf 7674593222366639472676) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 7822239225953552613400) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 8855491097756464660534) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584161833) (lf 7010483400919983849484) (lf 7584161833) (lf 7584161833)) (node (lf 3514795) (lf 7674728344649111994430) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666164741) (lf 1143997877296545816) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727649128485) (lf 136347495383068) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 9150639019429028773972) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 7305793440084505690132) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 954863185889493046) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 1053934678895558696) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 5903633718300100444168) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326223) (lf 6125057707475405668378) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 1144037459110920203) (lf 48930482233367) (lf 48930482233367)) (node (lf 32439015923739) (lf 1080983764853276716) (lf 32439015923739) (lf 32439015923739)) (node (lf 17114554527) (lf 8560181037701221892104) (lf 17114554527) (lf 17114554527)) (node (lf 3309887) (lf 8560172045895129923620) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777233) (lf 918817891968155672) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263053914246) (lf 1117004865827602490) (lf 113263053914246) (lf 113263053914246)) (node (lf 13355992207901063725098) (lf 7674593209172499939340) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3285391) (lf 8781623064364780814404) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 8855419023669752184856) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 1008918473160097864) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 6272568606372032331796) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 131950724382748) (lf 1155211) (lf 1155211)) (node (lf 8560081976655523119240) (lf 1080983764853276700) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843418185) (lf 1044912087619141644) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712007896) (lf 6125057705276382412822) (lf 16712007896) (lf 16712007896))) (node (node (lf 3422740499) (lf 131948912001035) (lf 3422740499) (lf 3422740499)) (node (lf 16174686377) (lf 9150666016837537234984) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 7674539163777948139528) (lf 8120901717) (lf 8120901717)) (node (lf 3211553) (lf 7674728324857902694426) (lf 3211553) (lf 3211553))) (node (node (lf 119307280490633) (lf 1116976278524887064) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200551833759) (lf 1144014369366425654) (lf 140200551833759) (lf 140200551833759)) (node (lf 128658095751330) (lf 7969660049559096819724) (lf 128658095751330) (lf 128658095751330)) (node (lf 3293521) (lf 7305793449980110340134) (lf 3293521) (lf 3293521)))) (node (node (node (lf 872488965) (lf 9060286475) (lf 872488965) (lf 872488965)) (node (lf 92370051022980) (lf 954855485616750620) (lf 92370051022980) (lf 92370051022980)) (node (lf 120410282221763) (lf 1080987063388209224) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485263) (lf 7674539170375017906196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112159850864778) (lf 1116985075625295912) (lf 112159850864778) (lf 112159850864778)) (node (lf 1053937981793255562) (lf 954855485616783400) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 936857582399258694) (lf 132506252353681) (lf 132506252353681)) (node (lf 140204243271870) (lf 7305766419586253045782) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46731190509573) (lf 131950724382792) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 119852807700524) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297449857048) (lf 6494001586253917896712) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3440941) (lf 8781442900588476366880) (lf 3440941) (lf 3440941))) (node (node (lf 981871590588432522) (lf 83567715909656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 8634031089679745056822) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 8560172049193664806954) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 954846692946640920) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 100059450884124) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531337228) (lf 8855491109851092566092) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510795824) (lf 7010501419716539875348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302663) (lf 128652189450284) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 9371765736944066543656) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 7969930271034297679894) (lf 3293449) (lf 3293449))) (node (node (lf 100615985504407) (lf 1080980467862077524) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107986125593821334) (lf 1053954470104891436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12765696388194831515674) (lf 7305766411889671651336) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211577) (lf 7674611236765148987428) (lf 3211577) (lf 3211577))) (node (node (lf 10805829787) (lf 8855256894083166552088) (lf 10805829787) (lf 10805829787)) (node (lf 116561454579844) (lf 9372026953419035902006) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129453998121) (lf 8560009903114404757516) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457381) (lf 7969885257028256448574) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760605864921497911300) (lf 9328492572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 123151745351708) (lf 3288670217) (lf 3288670217)) (node (lf 7449731143) (lf 9372062998708729348180) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7674737328758622568468) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1053942377423388726) (lf 5436219409) (lf 5436219409)) (node (lf 12819226795) (lf 9150503887250951602216) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 6493929528659879837704) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162391) (lf 7305649328194964455450) (lf 3162391) (lf 3162391))) (node (node (lf 18143619751945) (lf 1117024658043895920) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124557991190806554) (lf 1117015860944044076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144037465285836958) (lf 8560226073697495678984) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3293509) (lf 8560226089090658467876) (lf 3293509) (lf 3293509))) (node (node (lf 10625756950164750401552) (lf 1053925882802536472) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 40136939708425) (lf 1053958868151468090) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 7969786150348663422988) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457393) (lf 8560226107782356140102) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8855446045267516456984) (lf 12013887651) (lf 12013887651)) (node (lf 99135754527527676485861384) (lf 1144026463994478664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584210991) (lf 7305586274501646270484) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 92368305225768) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1117015860944044060) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 792721503602212896) (lf 62127843385361) (lf 62127843385361)) (node (lf 1007675) (lf 8560027923010472411158) (lf 1007675) (lf 1007675))) (node (node (lf 14161191059) (lf 139646432919563) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 100060390408236) (lf 1466419) (lf 1466419)) (node (lf 6510288921) (lf 6125039683181291503624) (lf 6510288921) (lf 6510288921)) (node (lf 3326241) (lf 8560181047596826542106) (lf 3326241) (lf 3326241))) (node (node (lf 972861642219094152) (lf 756688304174596120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819243169) (lf 1008906378532159542) (lf 12819243169) (lf 12819243169)) (node (lf 195720318353444) (lf 5903633720499123699724) (lf 195720318353444) (lf 195720318353444)) (node (lf 3424597) (lf 7674737338654227218470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 756688302966505479) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 1116985074618007580) (lf 1368103) (lf 1368103)) (node (lf 129207314768067) (lf 1117021358502264904) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913600174) (lf 6051252713483388846100) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385055) (lf 3892674571) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 1080956277062205480) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906966672) (lf 1044953869060997208) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227907) (lf 8560145016600784257046) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235077) (lf 981896878281670732) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680295) (lf 139646432919596) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930329) (lf 7674593206973476683784) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211569) (lf 7969885240535582031904) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 1008889885857513496) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 8265123229802647207990) (lf 1613893) (lf 1613893)) (node (lf 860201) (lf 7231817308207136849932) (lf 860201) (lf 860201)) (node (lf 3490139) (lf 8560226092389193351210) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 981868290979348504) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 981884780365135900) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 8855419056655101018196) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 7305658332095684329492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695903) (lf 139647305891884) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1008898681950650408) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 7231790284410349322248) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 6051252716781923729434) (lf 3244301) (lf 3244301))) (node (node (lf 819742003801809030) (lf 1080983766665396314) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 991287) (lf 981901273039798316) (lf 991287) (lf 991287)) (node (lf 120410684874907) (lf 7453367386077380771848) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391803) (lf 7674638258362913259556) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 918817891968040984) (lf 10671579287) (lf 10671579287)) (node (lf 4899528771) (lf 119852807815226) (lf 4899528771) (lf 4899528771)) (node (lf 16108036264) (lf 7453223273088327909388) (lf 16108036264) (lf 16108036264)) (node (lf 3408231) (lf 8781623061066245931070) (lf 3408231) (lf 3408231)))) (node (node (node (lf 92919001325701) (lf 9328607260) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824421) (lf 139646433034268) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040730831) (lf 9372026973210245202010) (lf 16040730831) (lf 16040730831)) (node (lf 135255098540210) (lf 8560262109091584475156) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940557) (lf 1116992772206690358) (lf 14026940557) (lf 14026940557)) (node (lf 16040583343) (lf 8634031081983163662376) (lf 16040583343) (lf 16040583343)) (node (lf 118761551593620) (lf 7453160220494521352200) (lf 118761551593620) (lf 118761551593620)) (node (lf 3293463) (lf 7305658335394219212826) (lf 3293463) (lf 3293463))) (node (node (lf 2214797321) (lf 1144050654123114616) (lf 2214797321) (lf 2214797321)) (node (lf 69823216705583) (lf 1144042956669141036) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287299617) (lf 5534689831825006821388) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490121) (lf 7305676356389798494246) (lf 3490121) (lf 3490121))) (node (node (lf 10805780625) (lf 7822338305145354944536) (lf 10805780625) (lf 10805780625)) (node (lf 57730333745223) (lf 1053962166686400570) (lf 57730333745223) (lf 57730333745223)) (node (lf 129207784521898) (lf 7969876222341210996748) (lf 129207784521898) (lf 129207784521898)) (node (lf 3391859) (lf 8781695123058330501190) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8043735262827291246616) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1144037459110920250) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 8560181039900245147660) (lf 7315742765) (lf 7315742765))) (node (node (lf 756688309476966532) (lf 116557561364508) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447402121) (lf 981901273039798300) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040714439) (lf 9150666053121420951658) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 6493947550754970746902) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 116553870163979) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 9150566937645734903848) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 188022394601494) (lf 5903651732698609958920) (lf 188022394601494) (lf 188022394601494)) (node (lf 3293467) (lf 8560054946807259938842) (lf 3293467) (lf 3293467))) (node (node (lf 84122774184073) (lf 83567715778584) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 918834384642457654) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101272273) (lf 6272559594774731063308) (lf 15101272273) (lf 15101272273)) (node (lf 3391821) (lf 7969786164642314584102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 3020234789) (lf 9150666008041444212760) (lf 3020234789) (lf 3020234789)) (node (lf 58829979639883) (lf 1117009263874179144) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523735087) (lf 6051225691885624573972) (lf 8523735087) (lf 8523735087))) (node (node (lf 80999653353768227677749252) (lf 92363808899083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1117024657037197340) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901350691461298454544) (lf 936838890701586468) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1720444884832075838) (lf 8560036930209727168534) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14161240211) (lf 116557561364552) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 1053942375476805676) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 6125057697579801018376) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 8560262112390119358490) (lf 3309863) (lf 3309863))) (node (node (lf 50031738740763) (lf 8264898033328603856920) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 7822338321638029361206) (lf 5033746499) (lf 5033746499)) (node (lf 7449944103) (lf 7010438364923710062604) (lf 7449944103) (lf 7449944103)) (node (lf 3408215) (lf 8781587019075087368230) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 83572212203544) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707747) (lf 112155286667292) (lf 100616656707747) (lf 100616656707747)) (node (lf 1679437) (lf 8265096220299510841420) (lf 1679437) (lf 1679437)) (node (lf 62129856946257) (lf 7305631310497920057364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187975) (lf 112159514787884) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 7527091329569755938856) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 6272523563778688778248) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 8560172038198548529174) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 1117004867103031372) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 128649974579244) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354476007576) (lf 7674611221371986198536) (lf 136354476007576) (lf 136354476007576)) (node (lf 3375413) (lf 6494001601647080685604) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 819738698957897752) (lf 1302559) (lf 1302559)) (node (lf 5704884293) (lf 8855446061760190873654) (lf 5704884293) (lf 5704884293)) (node (lf 7047028777) (lf 6051252709085342334988) (lf 7047028777) (lf 7047028777)) (node (lf 3440993) (lf 7969885249331675054128) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 1080947482513244184) (lf 1368199) (lf 1368199)) (node (lf 57727112241161) (lf 4832313372) (lf 57727112241161) (lf 57727112241161)) (node (lf 114362968211596) (lf 9150593983432754987092) (lf 114362968211596) (lf 114362968211596)) (node (lf 132506722107568) (lf 7969759133148945661972) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 2214731789) (lf 918834388870463542) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 954855485617012776) (lf 7449468967) (lf 7449468967)) (node (lf 12544182333624451366932) (lf 8559955857719852957704) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244303) (lf 7305631313796454940698) (lf 3244303) (lf 3244303))) (node (node (lf 1677910037) (lf 1117015861950873696) (lf 1677910037) (lf 1677910037)) (node (lf 1405189058061467672) (lf 1144030862041055276) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 17114603727) (lf 7453376393276635529224) (lf 17114603727) (lf 17114603727)) (node (lf 3162431) (lf 7305793448880598712356) (lf 3162431) (lf 3162431))) (node (node (lf 1564831) (lf 1080947480969297944) (lf 1564831) (lf 1564831)) (node (lf 113263053914246) (lf 139646433034298) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076604459) (lf 7231871351402665394188) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 7969930296323065118788) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 9150539907251877609496) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 1144050653250650170) (lf 57730333810761) (lf 57730333810761)) (node (lf 893005) (lf 5682272796012252938260) (lf 893005) (lf 893005))) (node (node (lf 221195) (lf 123151744991243) (lf 221195) (lf 221195)) (node (lf 128104984289417) (lf 1117009263874179100) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434569) (lf 666609718919331852) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905708339416) (lf 7674566193072293806102) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1543675923) (lf 123154631229498) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849705) (lf 9371954888128416448552) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 6493947543058389352456) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 7969849208440028119066) (lf 3490077) (lf 3490077))) (node (node (lf 119307280507017) (lf 1008889885857382424) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325167) (lf 1053942375476838454) (lf 17114325167) (lf 17114325167)) (node (lf 123709555343520) (lf 7305577262904345001996) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178833) (lf 7969849215037097885734) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (node (lf 303109) (lf 819747494782369820) (lf 303109) (lf 303109)) (node (lf 113813212455107) (lf 1117012562409111624) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090799) (lf 7010456383720266088468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112709673787525) (lf 954855489308098600) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 92362869407784) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353741) (lf 891820486613844036) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204310388927) (lf 7453250300183650320406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946361877) (lf 128651921014856) (lf 1946361877) (lf 1946361877)) (node (lf 3422855189) (lf 4832313388) (lf 3422855189) (lf 3422855189)) (node (lf 66526963769417) (lf 7305649318299359805448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260715) (lf 7305658338692754096160) (lf 3260715) (lf 3260715))) (node (node (lf 86871821664394) (lf 9371702677753190219800) (lf 86871821664394) (lf 86871821664394)) (node (lf 15235326147) (lf 9371864823832450269238) (lf 15235326147) (lf 15235326147)) (node (lf 196819964198950) (lf 7674521151578461880332) (lf 196819964198950) (lf 196819964198950)) (node (lf 3227993) (lf 7305793452179133595690) (lf 3227993) (lf 3227993)))) (node (node (node (lf 10000375941) (lf 83572212318232) (lf 10000375941) (lf 10000375941)) (node (lf 819747502366670982) (lf 131948911886364) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388872717) (lf 9150566957436944203852) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 8781370836397368541204) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302667) (lf 119856096297004) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292748) (lf 8633895973994342301736) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586579) (lf 7453115184498247565320) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 8560181045397803286550) (lf 3211529) (lf 3211529))) (node (node (lf 3691192343) (lf 1008922873824018516) (lf 3691192343) (lf 3691192343)) (node (lf 855784546461073558) (lf 954875276826345516) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558312547387064394) (lf 7674638242969750470664) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3506485) (lf 8560036937906308562980) (lf 3506485) (lf 3506485))) (node (node (lf 2080595991) (lf 8043600154838469885976) (lf 2080595991) (lf 2080595991)) (node (lf 116561924366530) (lf 9150639002936354357302) (lf 116561924366530) (lf 116561924366530)) (node (lf 8121032777) (lf 7231844329804901122060) (lf 8121032777) (lf 8121032777)) (node (lf 3375461) (lf 7969876249829001691198) (lf 3375461) (lf 3375461)))) (node (node (node (lf 40133852209157) (lf 1143997877564981272) (lf 40133852209157) (lf 40133852209157)) (node (lf 2751766537) (lf 112155286896668) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 9371999948313946046548) (lf 7449747535) (lf 7449747535)) (node (lf 203417839091762) (lf 7674728321559367811092) (lf 203417839091762) (lf 203417839091762))) (node (node (lf 5435957257) (lf 981884783653765174) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 1116985074618269736) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 6051207670890045292552) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178773) (lf 6272631660065350516762) (lf 3178773) (lf 3178773))) (node (node (lf 1677910025) (lf 1080992562758418538) (lf 1677910025) (lf 1677910025)) (node (lf 11585104751532957909034) (lf 1117012562409111596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139653010899150) (lf 8781541966586139164680) (lf 139653010899150) (lf 139653010899150)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935))) (node (node (lf 10625473221738958618640) (lf 954846689523990552) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535120453701) (lf 1144026463994478650) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355992209000575352874) (lf 7969741114352389636108) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3309935) (lf 8781695121958818873412) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 9150566928849641881624) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485877828) (lf 1053954470104891464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7584211051) (lf 6493929535256949604372) (lf 7584211051) (lf 7584211051))) (node (node (lf 1269899) (lf 136347495137287) (lf 1269899) (lf 1269899)) (node (lf 1044928033423917192) (lf 1117012562409111580) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 972858891627593748) (lf 62128917192781) (lf 62128917192781)) (node (lf 1040507) (lf 6272631657866327261206) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 131950724382778) (lf 10134659219) (lf 10134659219)) (node (lf 132503030800529) (lf 9372026945722454507560) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385241) (lf 7969687068957837836296) (lf 5973385241) (lf 5973385241)) (node (lf 3244321) (lf 8560172040397571784730) (lf 3244321) (lf 3244321))) (node (node (lf 119307817394313) (lf 1143997876691763224) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019320927797406) (lf 918834384642572342) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7046996005) (lf 8559955859918876213260) (lf 7046996005) (lf 7046996005)) (node (lf 3342673) (lf 7674728331454972461094) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 83571943637016) (lf 1409359877) (lf 1409359877)) (node (lf 92370051022980) (lf 981877083783626780) (lf 92370051022980) (lf 92370051022980)) (node (lf 129206375243971) (lf 1117015860944044104) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773485231) (lf 7969687075554907602964) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112159649513604) (lf 1116985075893731368) (lf 112159649513604) (lf 112159649513604)) (node (lf 128654538793098) (lf 981877083783659560) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 972886379418288198) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3162371) (lf 7453340372176197894166) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 136348502523976) (lf 5704491029) (lf 5704491029)) (node (lf 4228309031) (lf 123151745237036) (lf 4228309031) (lf 4228309031)) (node (lf 136904298930389) (lf 7010510420318724866056) (lf 136904298930389) (lf 136904298930389)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 918817891967926296) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 8855392018564662329398) (lf 14161633475) (lf 14161633475)) (node (lf 925801) (lf 6272586616372495335436) (lf 925801) (lf 925801)) (node (lf 3391835) (lf 7674737340853250474026) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 954846689523597323) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 100060390408220) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 9150639015030982262860) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312604388730732592) (lf 7231862348601457147924) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1433735) (lf 131950724382764) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 92363809046568) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 5903624711100845686792) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 8560226081394077073430) (lf 3326217) (lf 3326217))) (node (node (lf 6715326495144419672198) (lf 1117009265149542484) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 1080976068271767596) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14698569931) (lf 7674701293364533772296) (lf 14698569931) (lf 14698569931)) (node (lf 3227961) (lf 7969759141945038684196) (lf 3227961) (lf 3227961))) (node (node (lf 10805829783) (lf 9150404799263056248856) (lf 10805829783) (lf 10805829783)) (node (lf 954875284410613892) (lf 9372062982216054931510) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136905372803241) (lf 6272631652368769122316) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506533) (lf 8560181067388035842110) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605869319544422404) (lf 100064618266652) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046832169) (lf 128649974579228) (lf 7046832169) (lf 7046832169)) (node (lf 14027448523) (lf 9150593986731289870426) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1053942377691824182) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 9371864816135868874792) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 7010438362724686807048) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211543) (lf 7969732114849716273178) (lf 3211543) (lf 3211543))) (node (node (lf 2214797333) (lf 1117024658312331376) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 1144037459110920236) (lf 1564735) (lf 1564735)) (node (lf 139653010800798) (lf 8781587002582412951560) (lf 139653010800798) (lf 139653010800798)) (node (lf 3375433) (lf 8560262117887677497380) (lf 3375433) (lf 3375433))) (node (node (lf 10805829785) (lf 1080947480969412632) (lf 10805829785) (lf 10805829785)) (node (lf 48933703852103) (lf 1080980466318344250) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139978) (lf 7231979437793722482700) (lf 130857656139978) (lf 130857656139978)) (node (lf 3482023) (lf 8781587036667273412678) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 981901273039798344) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 7453160227091591118868) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 42334217707533) (lf 819747500218302504) (lf 42334217707533) (lf 42334217707533)) (node (lf 25841543503907) (lf 1144037459110920220) (lf 25841543503907) (lf 25841543503907)) (node (lf 62128917192721) (lf 891800695404544032) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007725) (lf 7305658333195195957270) (lf 1007725) (lf 1007725))) (node (node (lf 10403111059) (lf 139647305891898) (lf 10403111059) (lf 10403111059)) (node (lf 450611) (lf 918834384642424876) (lf 450611) (lf 450611)) (node (lf 8120901705) (lf 7305631303900850290696) (lf 8120901705) (lf 8120901705)) (node (lf 3162407) (lf 8781541976481743814682) (lf 3162407) (lf 3162407))) (node (node (lf 972865490711134344) (lf 756688305114120216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1450145) (lf 1053942375476953142) (lf 1450145) (lf 1450145)) (node (lf 195720049623076) (lf 6051207673089068548108) (lf 195720049623076) (lf 195720049623076)) (node (lf 3473749) (lf 7969885243834116915238) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 756688309341978648) (lf 2483134469) (lf 2483134469)) (node (lf 2751782947) (lf 1144006672784883740) (lf 2751782947) (lf 2751782947)) (node (lf 8043708269824413548682) (lf 1144042956669141064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762365821102) (lf 6125039689778361270292) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 647199) (lf 9328607276) (lf 647199) (lf 647199)) (node (lf 59926672416811) (lf 1116985074618040360) (lf 59926672416811) (lf 59926672416811)) (node (lf 1080987069898670224) (lf 5460866824533992112136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3252619) (lf 8781505945485701529622) (lf 3252619) (lf 3252619))) (node (node (lf 83572884127876) (lf 1008918476045942860) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 112155286896684) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007636) (lf 7969741112153366380552) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244337) (lf 8560181050895361425440) (lf 3244337) (lf 3244337))) (node (node (lf 1279039888305635348) (lf 1053925882802307096) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734412161093) (lf 8634058111277509328950) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121098345) (lf 7305604284502109274124) (lf 8121098345) (lf 8121098345)) (node (lf 3539291) (lf 7305793455477668479024) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 1008889888475185176) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 1008906378532012060) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968260804) (lf 9150566961834990714964) (lf 114362968260804) (lf 114362968260804)) (node (lf 132506789224625) (lf 7969741118750436147220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695919) (lf 100064886734902) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1053934678895444008) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 7305577260705321746440) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260685) (lf 6125039693076896153626) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 1117012562409111563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120623145) (lf 1008922871206674476) (lf 8120623145) (lf 8120623145)) (node (lf 120410617757850) (lf 7674728314962298044424) (lf 120410617757850) (lf 120410617757850)) (node (lf 3440955) (lf 7969786163542802956324) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 954846689523875864) (lf 12819095707) (lf 12819095707)) (node (lf 5302198343) (lf 123151745351738) (lf 5302198343) (lf 5302198343)) (node (lf 16644907176) (lf 7674584201973245181964) (lf 16644907176) (lf 16644907176)) (node (lf 3424615) (lf 7674737355146901635140) (lf 3424615) (lf 3424615)))) (node (node (node (lf 92919001391241) (lf 9060286492) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 954875276826345500) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893198023) (lf 9372063002007264231514) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 5903651740395191353366) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 1116992772475125814) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 8855392010868080934952) (lf 1450033) (lf 1450033)) (node (lf 5973368903) (lf 7674521149379438624776) (lf 5973368903) (lf 5973368903)) (node (lf 3162395) (lf 7969741122048971030554) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233353) (lf 756688302966538264) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732412989545260630046) (lf 1117024657037197356) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556769360) (lf 5682263784414951669772) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162443) (lf 7674611237864660615206) (lf 3162443) (lf 3162443))) (node (node (lf 123705863905425) (lf 8265060162915189489688) (lf 123705863905425) (lf 123705863905425)) (node (lf 48933166964745) (lf 1117012562409111610) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071985919098699946) (lf 8560172032700990390284) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3424627) (lf 8781695125257353756746) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8265096191712208519192) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 1117021358502264890) (lf 57730333745221) (lf 57730333745221)) (node (lf 925805) (lf 8781541968785162420236) (lf 925805) (lf 925805))) (node (node (lf 756688309946753158) (lf 119852807454727) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121808009) (lf 1008922871206674460) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 9372063010803357253738) (lf 1958095) (lf 1958095)) (node (lf 8121032793) (lf 7010456384819777716246) (lf 8121032793) (lf 8121032793))) (node (node (lf 14027202705) (lf 116557561364538) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 9371927866530652176424) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1540279456575832086) (lf 6051225685288554807304) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3375389) (lf 7305703371390492999706) (lf 3375389) (lf 3375389))) (node (node (lf 119307280507029) (lf 918817891967795224) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 954863182198292534) (lf 12819292335) (lf 12819292335)) (node (lf 15101272225) (lf 6493920523659648335884) (lf 15101272225) (lf 15101272225)) (node (lf 3440973) (lf 7305766428382346068006) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 3020234789) (lf 9372026936926361485336) (lf 3020234789) (lf 3020234789)) (node (lf 99739700883462732043010058) (lf 1144030862041055304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332567638062) (lf 6125012668180596998164) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81000833945388945089052676) (lf 92368305455144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831861283) (lf 1144046255204073500) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085573325) (lf 1044925281758674980) (lf 123709085573325) (lf 123709085573325)) (node (lf 210015244730430) (lf 8781397859094644441110) (lf 210015244730430) (lf 210015244730430))) (node (node (lf 7748434236364146507923) (lf 119856096297032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100067571941522) (lf 1080963973643681836) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 6272631650169745866760) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162411) (lf 7305649331493499338784) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 8633832914803465977880) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 8265060179407863906358) (lf 13356277955) (lf 13356277955)) (node (lf 7047012391) (lf 7231799293808627335180) (lf 7047012391) (lf 7047012391)) (node (lf 3424599) (lf 8781695105466144456742) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 819738704125280280) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 116553870049308) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388921925) (lf 8855392030659290234956) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 7674566191972782178324) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302673) (lf 116557292929068) (lf 1302673) (lf 1302673)) (node (lf 59926672416805) (lf 7822239234749645635624) (lf 59926672416805) (lf 59926672416805)) (node (lf 745555) (lf 6493884492663606050824) (lf 745555) (lf 745555)) (node (lf 3482023) (lf 8781532967083465801750) (lf 3482023) (lf 3482023))) (node (node (lf 116558434312324) (lf 1144026464867303500) (lf 116558434312324) (lf 116558434312324)) (node (lf 135802505322663) (lf 131948912115756) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454554264) (lf 7231916385199915925512) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3391797) (lf 7010510435711887654948) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 819738699897421848) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 9150593966940080570422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8121098345) (lf 6125039685380314759180) (lf 8121098345) (lf 8121098345)) (node (lf 3473761) (lf 8781695110963702595632) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1630343) (lf 1116976279532273688) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 116553870163996) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 7969786154746709934100) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 954863185621057590) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 981877083783888936) (lf 7449600047) (lf 7449600047)) (node (lf 1531270608053633044) (lf 8781316786604770230280) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 7674566195271317061658) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768329) (lf 1117015860944044043) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115739) (lf 1008926169741606956) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114603679) (lf 7674737322161552801800) (lf 17114603679) (lf 17114603679)) (node (lf 3244351) (lf 7674728330355460833316) (lf 3244351) (lf 3244351))) (node (node (lf 1318945) (lf 1116976278525132824) (lf 1318945) (lf 1318945)) (node (lf 13356253318) (lf 954875276826345530) (lf 13356253318) (lf 13356253318)) (node (lf 13355992209000642732106) (lf 7305658327697637818380) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3441003) (lf 8560226106682844512324) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 9371900836136794882072) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 954875276826345544) (lf 48933703852041) (lf 48933703852041)) (node (lf 892973) (lf 5903633724897170210836) (lf 892973) (lf 892973))) (node (node (lf 352267) (lf 123154631229468) (lf 352267) (lf 352267)) (node (lf 792726454291169416) (lf 1144030862041055260) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192783) (lf 738667312957390860) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712122600) (lf 7969714098252183502870) (lf 16712122600) (lf 16712122600))) (node (node (lf 1812111379) (lf 128649974464523) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 9150638995239772962856) (lf 16174686383) (lf 16174686383)) (node (lf 6510288981) (lf 7010456377123196321800) (lf 6510288981) (lf 6510288981)) (node (lf 3522845) (lf 8560145018799807512602) (lf 3522845) (lf 3522845))) (node (node (lf 88520954912905) (lf 1053925882802176024) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 1080963973643714614) (lf 17114325151) (lf 17114325151)) (node (lf 15772442819) (lf 7453151215494289850380) (lf 15772442819) (lf 15772442819)) (node (lf 3211601) (lf 8560145025396877279270) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92370051022980) (lf 92362869375004) (lf 92370051022980) (lf 92370051022980)) (node (lf 120410416455883) (lf 1144034160575987784) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203907735759) (lf 7231817312605183361044) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79174300680324) (lf 1053934681110429736) (lf 79174300680324) (lf 79174300680324)) (node (lf 129204361715875) (lf 92363808931880) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085556881) (lf 936856482887630916) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783935) (lf 7305703369191469744150) (lf 17114783935) (lf 17114783935))) (node (node (lf 46731190542357) (lf 128652189450312) (lf 46731190542357) (lf 46731190542357)) (node (lf 303125) (lf 112155286781996) (lf 303125) (lf 303125)) (node (lf 66526963769369) (lf 7674584199774221926408) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309867) (lf 7305703374689027883040) (lf 3309867) (lf 3309867))) (node (node (lf 981871590588432522) (lf 819738698689380376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13624729795) (lf 8043735279319965663286) (lf 13624729795) (lf 13624729795)) (node (lf 196819561267238) (lf 8781325796003048243212) (lf 196819561267238) (lf 196819561267238)) (node (lf 3277145) (lf 7674728333653995716650) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074117765) (lf 83571943997464) (lf 11074117765) (lf 11074117765)) (node (lf 819750800968704134) (lf 136347495268380) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12249124497688531386436) (lf 8855446073854818779212) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992464) (lf 6272631656766815633428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1433739) (lf 123151745122315) (lf 1433739) (lf 1433739)) (node (lf 11068532857727317475340) (lf 8855256902879259574312) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 7674476113383164837896) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 8781541974282720559126) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 1008922874092453972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161190) (lf 981896874993221676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1558312547387064346) (lf 8781442887394336833544) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3522869) (lf 7231889378995314442276) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 8264961083723387158552) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 9371999931821271629878) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047028777) (lf 7305631306099873546252) (lf 7047028777) (lf 7047028777)) (node (lf 3391845) (lf 8560172060188781084734) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79790579942186610048679940) (lf 2953019399) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766629) (lf 116553870278684) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7969876226739257507860) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1144006672785145896) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 6124994647185017716744) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195157) (lf 6493992588950267789338) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 1117021359777448042) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751532957909018) (lf 1144034160575987756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123159933730974) (lf 7674755336560062316552) (lf 123159933730974) (lf 123159933730974)) (node (lf 3547567) (lf 7969885242734605287460) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884652048) (lf 981868287690866712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 981901273039798330) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 7453250294686092181516) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375473) (lf 7674755370644922777670) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 9371927857734559154200) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527523827993837576) (lf 1080976068271767624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 69826572574827) (lf 7010438369321756573716) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1400971) (lf 136348770959388) (lf 1400971) (lf 1400971)) (node (lf 1044931881915957384) (lf 1053965465221333020) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192777) (lf 891795197846405142) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007723) (lf 6493992586751244533782) (lf 1007723) (lf 1007723))) (node (node (lf 10403094675) (lf 136347495383051) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 9372062974519473537064) (lf 16174686353) (lf 16174686353)) (node (lf 6510288969) (lf 8559982879317617229832) (lf 6510288969) (lf 6510288969)) (node (lf 3277089) (lf 7674737332057157451802) (lf 3277089) (lf 3277089))) (node (node (lf 720660063086346376) (lf 756688303235072024) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564849) (lf 954863182198407222) (lf 1564849) (lf 1564849)) (node (lf 7315431461) (lf 8781316788803793485836) (lf 7315431461) (lf 7315431461)) (node (lf 3375445) (lf 7969876236634862157862) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 83564762955787) (lf 2483101701) (lf 2483101701)) (node (lf 11074289796) (lf 1008898681950502940) (lf 11074289796) (lf 11074289796)) (node (lf 129207314784459) (lf 1144037459110920264) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144046262788374734) (lf 8559982885914686996500) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 385041) (lf 100059182366727) (lf 385041) (lf 385041)) (node (lf 128654337392778) (lf 1008898681950535720) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 1044943973456347206) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3187075) (lf 7674701301061115166742) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 136348770959432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228309015) (lf 131948912001068) (lf 4228309015) (lf 4228309015)) (node (lf 123709622493337) (lf 7231871349203642138632) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522861) (lf 8560172043696106668064) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 954846689523761176) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 9150539923744552026166) (lf 15235375299) (lf 15235375299)) (node (lf 991337) (lf 6493947545257412608012) (lf 991337) (lf 991337)) (node (lf 3440987) (lf 7969885246033140170794) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 954846693215076376) (lf 13221798021) (lf 13221798021)) (node (lf 2751782949) (lf 918834384642424860) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 9150666036628746534988) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 7305649324896429572116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695879) (lf 136347495268363) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 954855485616898088) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 6051198663690790535176) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 8781587010278994346006) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 1144030862913814612) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 450601) (lf 1117004865827602476) (lf 450601) (lf 450601)) (node (lf 14698569883) (lf 7969849198544423469064) (lf 14698569883) (lf 14698569883)) (node (lf 3277113) (lf 8560054952304818077732) (lf 3277113) (lf 3277113))) (node (node (lf 12819112095) (lf 9371765728147973521432) (lf 12819112095) (lf 12819112095)) (node (lf 116561924366468) (lf 112155286896698) (lf 116561924366468) (lf 116561924366468)) (node (lf 16644964585) (lf 7231862344203410636812) (lf 16644964585) (lf 16644964585)) (node (lf 3539301) (lf 7969930293024530235454) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605869320014209030) (lf 100064886702108) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 131948912115740) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448519) (lf 9150639022727563657306) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 8560181044298291658772) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1080963975187660854) (lf 10805715085) (lf 10805715085)) (node (lf 12819226791) (lf 8043735271623384268840) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 7231799291609604079624) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227927) (lf 8560027925209495666714) (lf 3227927) (lf 3227927))) (node (node (lf 1677893641) (lf 1144046255204073483) (lf 1677893641) (lf 1677893641)) (node (lf 34638576148527) (lf 1080992560946429996) (lf 34638576148527) (lf 34638576148527)) (node (lf 139652608147614) (lf 8560262102494514708488) (lf 139652608147614) (lf 139652608147614)) (node (lf 3408201) (lf 8781695104366632828964) (lf 3408201) (lf 3408201))) (node (node (lf 123705863954585) (lf 1116976278525247512) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874311) (lf 1117009263874179130) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857656139946) (lf 7305793435686459179020) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506545) (lf 8560262136579375169606) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 8338730055520019054755) (lf 9371954879332323426328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50033081294923) (lf 1008922871206674504) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 7674521155976508391444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 24740957888517) (lf 92368305340456) (lf 24740957888517) (lf 24740957888517)) (node (lf 32438747504683) (lf 1080992560946429980) (lf 32438747504683) (lf 32438747504683)) (node (lf 101553310987325458780586000) (lf 936836691678330912) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25502367852) (lf 7453232285785140805654) (lf 25502367852) (lf 25502367852))) (node (node (lf 12013723795) (lf 112159246352456) (lf 12013723795) (lf 12013723795)) (node (lf 483379) (lf 954863182198259756) (lf 483379) (lf 483379)) (node (lf 5973286937) (lf 7674566185375712411656) (lf 5973286937) (lf 5973286937)) (node (lf 3211559) (lf 8560199061995336056858) (lf 3211559) (lf 3211559))) (node (node (lf 972865490711117960) (lf 7527028270378879615000) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12752126112) (lf 1080963973643829302) (lf 12752126112) (lf 12752126112)) (node (lf 195720318058532) (lf 6124994649384040972300) (lf 195720318058532) (lf 195720318058532)) (node (lf 3490133) (lf 8560181054193896308774) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 756688309610414104) (lf 4630618117) (lf 4630618117)) (node (lf 3691323431) (lf 100059182366748) (lf 3691323431) (lf 3691323431)) (node (lf 8634004080183119200394) (lf 1117024657037197384) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144046262788145326) (lf 6272613642368306118676) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 647215) (lf 4832198663) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 1144006672784916520) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 5682227753418909384712) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3260675) (lf 7305793441184017317910) (lf 3260675) (lf 3260675))) (node (node (lf 954846693886673028) (lf 1053954472319729740) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015642841255) (lf 116553870278700) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 8560036922513145774088) (lf 123159866671256) (lf 123159866671256)) (node (lf 3260721) (lf 8781541979780278698016) (lf 3260721) (lf 3260721))) (node (node (lf 1279039888305635340) (lf 1080947480969183256) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5167980613) (lf 9150566945342316298294) (lf 5167980613) (lf 5167980613)) (node (lf 7584161865) (lf 7674539165976971395084) (lf 7584161865) (lf 7584161865)) (node (lf 3318163) (lf 7674728336952530599984) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1008889885857349643) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 1080963973643681820) (lf 57727649128487) (lf 57727649128487)) (node (lf 936861435992506508) (lf 9371927890719907987540) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124957392) (lf 8560036929110215540756) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7600842271574581133446) (lf 100060390408199) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 1116985074618155048) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 7453151213295266594824) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 6272613645666841002010) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 1117012563684425818) (lf 1253401) (lf 1253401)) (node (lf 335897) (lf 1053958868151468076) (lf 335897) (lf 335897)) (node (lf 15101288655) (lf 7969876220142187741192) (lf 15101288655) (lf 15101288655)) (node (lf 3473723) (lf 8560081973902582349860) (lf 3473723) (lf 3473723))) (node (node (lf 1302683) (lf 981868287690752024) (lf 1302683) (lf 1302683)) (node (lf 598087) (lf 128649974579258) (lf 598087) (lf 598087)) (node (lf 136355549880488) (lf 7969732107153134878732) (lf 136355549880488) (lf 136355549880488)) (node (lf 3457383) (lf 7969885260326791331908) (lf 3457383) (lf 3457383)))) (node (node (node (lf 6198790635083801870468) (lf 9328721948) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 981896874993221660) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695947) (lf 9150639026026098540640) (lf 1695947) (lf 1695947)) (node (lf 16712130743) (lf 6051225692985136201750) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 1144014370239397942) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672361) (lf 9150539916047970631720) (lf 62125695672361) (lf 62125695672361)) (node (lf 5973270551) (lf 7969669054559328321544) (lf 5973270551) (lf 5973270551)) (node (lf 3195163) (lf 7010528444612839030810) (lf 3195163) (lf 3195163))) (node (node (lf 5972959257) (lf 83565836730392) (lf 5972959257) (lf 5972959257)) (node (lf 11732696719070832541726) (lf 1144046255204073516) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 193520556769312) (lf 5903624713299868942348) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195211) (lf 7231916401692590342182) (lf 3195211) (lf 3195211))) (node (node (lf 15100813465) (lf 8855355973274968883224) (lf 15100813465) (lf 15100813465)) (node (lf 57729259986953) (lf 1144034160575987770) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194667) (lf 7453376395475658784780) (lf 7584194667) (lf 7584194667)) (node (lf 3473779) (lf 8560262142076933308496) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 8634031073187070640152) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1144042956669141050) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194637) (lf 8781559983183671934988) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 119852807454731) (lf 1138699) (lf 1138699)) (node (lf 128104984289445) (lf 1053958868151468060) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 9372063014101892137072) (lf 1712209) (lf 1712209)) (node (lf 206716307046488) (lf 7305604289999667413014) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 7674638256168252833928) (lf 119852807700491) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914660876304) (lf 8855446054063609479208) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 188022394503190) (lf 6125012661583527231496) (lf 188022394503190) (lf 188022394503190)) (node (lf 3391773) (lf 7969786158045244817434) (lf 3391773) (lf 3391773))) (node (node (lf 88520954929289) (lf 954846689523630104) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292319) (lf 981884780365168694) (lf 12819292319) (lf 12819292319)) (node (lf 15101206689) (lf 7010429357724455305228) (lf 15101206689) (lf 15101206689)) (node (lf 3457357) (lf 7453340380972290916390) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 335909) (lf 9372062965723380514840) (lf 335909) (lf 335909)) (node (lf 99740291179273090748661770) (lf 1053962166686400584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735787) (lf 6272586620770541846548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81000834017446539126980612) (lf 918826692289069096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 1144050653250650140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132505178595533) (lf 792724802137096230) (lf 132505178595533) (lf 132505178595533)) (node (lf 1720444884832075838) (lf 6494019608349008805910) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1220629) (lf 123154362794056) (lf 1220629) (lf 1220629)) (node (lf 417829) (lf 1116992771199516716) (lf 417829) (lf 417829)) (node (lf 48933972287513) (lf 6493992579054663139336) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195179) (lf 7453223284083444187168) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 8855193843688383250456) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 8633995060882726027318) (lf 13624713411) (lf 13624713411)) (node (lf 7449665575) (lf 7305586270103599759372) (lf 7449665575) (lf 7449665575)) (node (lf 3473751) (lf 7305703380186586021930) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074084997) (lf 819738704393715736) (lf 11074084997) (lf 11074084997)) (node (lf 6715398561535624495238) (lf 123151745122332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913457) (lf 7969714097152671875092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 116553870049291) (lf 1433745) (lf 1433745)) (node (lf 59926672416781) (lf 8043600163634562908200) (lf 59926672416781) (lf 59926672416781)) (node (lf 679955) (lf 7231754255613330292744) (lf 679955) (lf 679955)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 136347495497772) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 7305658340891777351716) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 7527091320773662916632) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289283) (lf 9371954895824997842998) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584161865) (lf 6272613637970259607564) (lf 7584161865) (lf 7584161865)) (node (lf 3490145) (lf 7305793463174249873470) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122313) (lf 1116976279800709144) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 123151745237020) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 8855491114249139077204) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 7305766418486741418004) (lf 1007667) (lf 1007667))) (node (node (lf 2214731785) (lf 954863182198259723) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1008898681950765096) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522401300) (lf 5682272789415183171592) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 8560009910810986151962) (lf 3293455) (lf 3293455))) (node (node (lf 2214797335) (lf 1117015862219309152) (lf 2214797335) (lf 2214797335)) (node (lf 34638576050203) (lf 1053962166686400556) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114554575) (lf 7969885227341442498568) (lf 17114554575) (lf 17114554575)) (node (lf 3277119) (lf 7969876235535350530084) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777241) (lf 1143997876692008984) (lf 53328528777241) (lf 53328528777241)) (node (lf 13826056326) (lf 1080976068271767610) (lf 13826056326) (lf 13826056326)) (node (lf 13355992209000642732074) (lf 7453232280287582666764) (lf 13355992209000642732074) (lf 13355992209000642732074)) (node (lf 3457387) (lf 8560262135479863541828) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8265123213309972791320) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 981896874993221704) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 6124994653782087483412) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 128652189450268) (lf 614411) (lf 614411)) (node (lf 1044931881915957412) (lf 1008926169741606940) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 53331750395977) (lf 936825696562053132) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712122584) (lf 8560009908611962896406) (lf 16712122584) (lf 16712122584))) (node (node (lf 1812127763) (lf 128652189450298) (lf 1812127763) (lf 1812127763)) (node (lf 11879653521) (lf 9371999924124690235432) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 7305604282303086018568) (lf 5973385289) (lf 5973385289)) (node (lf 3178785) (lf 7305793443383040573466) (lf 3178785) (lf 3178785))) (node (node (lf 119307817394325) (lf 1080947480969052184) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551833775) (lf 1116992771199549494) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772442787) (lf 7674512144379207122956) (lf 15772442787) (lf 15772442787)) (node (lf 3244369) (lf 8781505954281794551846) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 100064886702087) (lf 1089541) (lf 1089541)) (node (lf 11275640994) (lf 92363808899100) (lf 11275640994) (lf 11275640994)) (node (lf 129206509478091) (lf 1053965465221333064) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203907735727) (lf 7305604288900155785236) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918813498284261508) (lf 1080956277062172683) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95668988559498) (lf 918826688060948520) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 972885279906660420) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114718399) (lf 7969786155846221561878) (lf 17114718399) (lf 17114718399))) (node (node (lf 5704458261) (lf 131950455947336) (lf 5704458261) (lf 5704458261)) (node (lf 169328146415636) (lf 116553870164012) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426767385) (lf 8560027915313891016712) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375405) (lf 7674638256163890004000) (lf 3375405) (lf 3375405))) (node (node (lf 119857371897994) (lf 83566776385560) (lf 119857371897994) (lf 119857371897994)) (node (lf 14161600707) (lf 8265096208204882935862) (lf 14161600707) (lf 14161600707)) (node (lf 196819963920422) (lf 6051225687487578062860) (lf 196819963920422) (lf 196819963920422)) (node (lf 3293529) (lf 7969876238833885413418) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13221601413) (lf 83572212432920) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 139646432804892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531386380) (lf 9150593979034708475980) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992432) (lf 6493992585651732906004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1695883) (lf 123154631229484) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786243596) (lf 9150404808059149271080) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 7674755344256643710998) (lf 3260681) (lf 3260681))) (node (node (lf 100615582834835) (lf 1053958870366240852) (lf 100615582834835) (lf 100615582834835)) (node (lf 1107989974220161174) (lf 1008918473160097836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1558312547386998810) (lf 7231979435594699227144) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3178809) (lf 7305676355290286866468) (lf 3178809) (lf 3178809))) (node (node (lf 4228112407) (lf 8633895965198249279512) (lf 4228112407) (lf 4228112407)) (node (lf 112163408068740) (lf 9150666024534118629430) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642313) (lf 7674566187574735667212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424613) (lf 7674737351848366751806) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760533807327459983364) (lf 2953019403) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 119852807815196) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 9372026969911710318676) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7453376399873705295892) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1008906381418037302) (lf 5436088337) (lf 5436088337)) (node (lf 11745452199) (lf 7822338313941447966760) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 6272568599774962565128) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227925) (lf 7010501423015074758682) (lf 3227925) (lf 3227925))) (node (node (lf 5972893719) (lf 1144042957541720170) (lf 5972893719) (lf 5972893719)) (node (lf 11585104749883086422042) (lf 1080987063388209196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139653010899102) (lf 7969930263337716285448) (lf 139653010899102) (lf 139653010899102)) (node (lf 3178821) (lf 8560181053094384680996) (lf 3178821) (lf 3178821))) (node (node (lf 10625756950164884619280) (lf 1008889885857742872) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 57729259987013) (lf 1008922871206674490) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407411962027) (lf 7969759128750899150860) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408241) (lf 7969930297422576746566) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 8634085116382599184408) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485877768) (lf 1117004865827602504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523751535) (lf 7231799298206673846292) (lf 8523751535) (lf 8523751535))) (node (node (lf 1663115) (lf 139647305891868) (lf 1663115) (lf 1663115)) (node (lf 1044931881915941000) (lf 1080987063388209180) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750363153) (lf 747685507328426016) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007707) (lf 7010501420816051503126) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 136348770959418) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026295952) (lf 100059450884140) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8120967257) (lf 6051252706886319079432) (lf 8120967257) (lf 8120967257)) (node (lf 3293473) (lf 7969885237237047148570) (lf 3293473) (lf 3293473))) (node (node (lf 972865490711134356) (lf 6715371531134182948888) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564833) (lf 981884780365283382) (lf 1564833) (lf 1564833)) (node (lf 195720318353476) (lf 5682272791614206427148) (lf 195720318353476) (lf 195720318353476)) (node (lf 3391829) (lf 8560172046994641551398) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 83572212072472) (lf 4630585349) (lf 4630585349)) (node (lf 11275640964) (lf 1080956277062172700) (lf 11275640964) (lf 11275640964)) (node (lf 129207314800843) (lf 1080992560946430024) (lf 129207314800843) (lf 129207314800843)) (node (lf 1144046262788374702) (lf 8781343814799604269076) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 647185) (lf 100064886702124) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 1053934678895329320) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 1044949471014486096) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195139) (lf 7969849206241004863510) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235091) (lf 954875280517398604) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691307031) (lf 136347495383084) (lf 3691307031) (lf 3691307031)) (node (lf 136903762026649) (lf 7305658325498614562824) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178801) (lf 7674737335355692335136) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 981868287690637336) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 9371900852629469298742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 860233) (lf 7010456379322219577356) (lf 860233) (lf 860233)) (node (lf 3473755) (lf 8781541985277836836906) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 981868287690473483) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 954863182198259740) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 9372062994310682837068) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074417) (lf 7969732111551181389844) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433759) (lf 136348770959404) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 981877083783774248) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 6493920521460625080328) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195149) (lf 8781623039076013375510) (lf 3195149) (lf 3195149))) (node (node (lf 819738705199775878) (lf 1053962168901124186) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 450585) (lf 1144026463994478636) (lf 450585) (lf 450585)) (node (lf 14698504347) (lf 7305793433487435923464) (lf 14698504347) (lf 14698504347)) (node (lf 3359035) (lf 7305703376888051138596) (lf 3359035) (lf 3359035))) (node (node (lf 1319071) (lf 83567716024344) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 116553870278714) (lf 1630279) (lf 1630279)) (node (lf 136355549880488) (lf 7305649320498383061004) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359079) (lf 8560226103384309628990) (lf 3359079) (lf 3359079)))) (node (node (node (lf 92918464454789) (lf 3892543499) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046766601) (lf 136347495497756) (lf 7046766601) (lf 7046766601)) (node (lf 1712335) (lf 9150666044325327929434) (lf 1712335) (lf 1712335)) (node (lf 1728691) (lf 7674755343157132083220) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1080963973643681803) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 8265096200508301541416) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 7305586267904576503816) (lf 117112082825364) (lf 117112082825364)) (node (lf 3277079) (lf 6272640667264605274138) (lf 3277079) (lf 3277079))) (node (node (lf 5972893717) (lf 1144050653250650123) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 1117021358502264876) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 8781623031379431981064) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 7010528451209908797478) (lf 3457353) (lf 3457353))) (node (node (lf 15100813471) (lf 1143997876692123672) (lf 15100813471) (lf 15100813471)) (node (lf 44535120453641) (lf 1144030862041055290) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857655943338) (lf 7674728317161321299980) (lf 130857655943338) (lf 130857655943338)) (node (lf 3359091) (lf 8781623065464292442182) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 9150638986443679940632) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 1053958868151468104) (lf 50032947060803) (lf 50032947060803)) (node (lf 8523735147) (lf 7969669061156398088212) (lf 8523735147) (lf 8523735147))) (node (node (lf 42334217674757) (lf 92363808899079) (lf 42334217674757) (lf 42334217674757)) (node (lf 32438613270563) (lf 1117021358502264860) (lf 32438613270563) (lf 32438613270563)) (node (lf 101553901283135817486237712) (lf 1071944680499691552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2089087) (lf 7674593214670058078230) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 112159514787912) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 981884780365135916) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 7969714090555602108424) (lf 8120901657) (lf 8120901657)) (node (lf 3227943) (lf 8781559990880253329434) (lf 3227943) (lf 3227943))) (node (node (lf 1269787) (lf 7822176175558769311768) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1116992771199664182) (lf 4765294659) (lf 4765294659)) (node (lf 1603340847951675428) (lf 6272568601973985820684) (lf 1603340847951675428) (lf 1603340847951675428)) (node (lf 3539285) (lf 7969930279830390702118) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483200005) (lf 83571943768088) (lf 2483200005) (lf 2483200005)) (node (lf 3691372583) (lf 3892674588) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478226456714) (lf 1144046255204073544) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1144045712696787118) (lf 7010483405318030360596) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 81605370723245044590002182) (lf 9060286508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403964965) (lf 819747495050919976) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 5903588682303826657288) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 116558434312338) (lf 1080976070084001868) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015642841239) (lf 119852807815212) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554264) (lf 6494019600652427411464) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309873) (lf 8781587015776552484896) (lf 3309873) (lf 3309873))) (node (node (lf 1279038238836817932) (lf 1116976278525018136) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5704851525) (lf 9371927874227233570870) (lf 5704851525) (lf 5704851525)) (node (lf 7584161833) (lf 8559982881516640485388) (lf 7584161833) (lf 7584161833)) (node (lf 3375457) (lf 7969876242132420296752) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122439) (lf 1053925882802143243) (lf 1122439) (lf 1122439)) (node (lf 2751782921) (lf 1116992771199516700) (lf 2751782921) (lf 2751782921)) (node (lf 114362968260748) (lf 8634085149367948017748) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507124957360) (lf 6494019607249497178132) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1187857) (lf 100064618414134) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1144006672785031208) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 7674512142180183867400) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 1144034161448697946) (lf 18143619768341) (lf 18143619768341)) (node (lf 991273) (lf 1080980466318344236) (lf 991273) (lf 991273)) (node (lf 17114603739) (lf 8560172030501967134728) (lf 17114603739) (lf 17114603739)) (node (lf 3506491) (lf 7305766427282834440228) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 1008889885857628184) (lf 12819095703) (lf 12819095703)) (node (lf 581699) (lf 131948912115770) (lf 581699) (lf 581699)) (node (lf 136355549880488) (lf 8560027917512914272268) (lf 136355549880488) (lf 136355549880488)) (node (lf 3506535) (lf 8560181070686570725444) (lf 3506535) (lf 3506535)))) (node (node (node (lf 684626317392527492) (lf 112159514787868) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318121824393) (lf 1008918473160097820) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714443) (lf 9150666047623862812768) (lf 16040714443) (lf 16040714443)) (node (lf 17114783927) (lf 6125012669280108625942) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940553) (lf 4832313355) (lf 14026940553) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 9371900844932887904296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5570617367) (lf 8559964864919107715080) (lf 5570617367) (lf 5570617367)) (node (lf 3244315) (lf 7305676349792728727578) (lf 3244315) (lf 3244315))) (node (node (lf 5972893705) (lf 819738698689249304) (lf 5972893705) (lf 5972893705)) (node (lf 11732696719070832476190) (lf 1144050653250650156) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1585320401054597152) (lf 6051198665889813790732) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244363) (lf 7305703377987562766374) (lf 3244363) (lf 3244363))) (node (node (lf 15100813457) (lf 9150503878454858579992) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852101) (lf 1080987063388209210) (lf 48933703852101) (lf 48933703852101)) (node (lf 893035) (lf 7674737324360576057356) (lf 893035) (lf 893035)) (node (lf 3506547) (lf 8781623070961850581072) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p36888 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456a889d1130555407e04a901ea2e30124814516f85e618fa2a4c54920411b9607d807e817f1b9405f516d820a11d406e5023898a408a8b5c1050deb11dc06e46e38516020236fc057017e015c36f86e3101e200436486f500da05341288331048d419e02b9066a2d3018c1f35167a25a07ba8a6c3a32299459602b817904be01b40028240a2c70b6c8635161820a457a3bec8110ef9457e04a82e701b910fe04b843ea2bb03dc8ad4441812e11028adc06305d203728acc5770945455e23b8574a2ab0cec86a42c5858a40828a9c6131875454601880a6a0cf096c1829067218d453e8a780be8f171e2c24f50cda19a02fa8a7c6e30d9a01c2374c6e9017d45362f18428a2970adc17f51498dbe02fa3fcc0bf0dbe203c8854723902e1fe433546dd81461b74391514780ae095c01a806ca28b0d9c1bd51438d9a1cea8a0c16501ce096c16a90d580ae43b43de87230482003400290d4a1db015c36886f921d91d9e3f48766a27f196c18b50d9801e02fc86c86b68e5b1ef4396513d80c207840aa50f7a1ee02fa370c6e1017d44ee176865ca27344340f55137841608b289ac6cd0db144ce087814c854f0d9c1535131898a153285cc063217144be04682a68eb3205c3ac512da1ca1c4a395c7e90e551b763de86dc950f07f42c546c38d861e4a4c6c98d025604bc543498d940e04cc4c6512b85d2091a894c69d100a205c40a407d818a034403e46c78d8e1e7285cc2e92171449e25e857c8f67205c3d948079012201a373c6e7017d41963d487c910551e5e40b87968e4b1c9483282fea24b09141a6512389561982890c1db0725447e1b089cea23b0c7c1bb836ca23703d485f4821904620843525119830e020a88bc47901b944560228082a1e703cc8795113817e43643935111901e1c92835c04720d5443e400871ea21b1c4c366c8010d99442e39b83048eaf208c3ab510981b20e4a883c72721d20c0a36bc8110dad44168618302a04319ac34e90210fed440e35291018d3a408441050ffa02a1f2a87ec599219f19ac86787caa1f7204439350f9838a06d405f80a521ef1b7c40786d4a1eb03941618302a1e7024402180ac8d8702fc36186e8a1e31b8c05f50ef88fa15d235dc16b21810636022818c8d6b0164074827102d602fc36f86e30d6a1aec36486f521db01b4001814ca077011c81d50eb8dae43a6408873880fb011403e50e7812e11cc06e473f8e7e02fa872c8010de91cfe372905f02991afe35f873ea17f024485f46f1901e1bc2871c059006a039c0b290c180da02fc86086c8a1c31fa438050d1a0ce0bfa38dd0d10e35437e0e5814c80ff017c03f50dd901e1c6a86dc05f00f91bf640886fca1b3204437050cda19a1b9a86bc1eb017e430438741af812606ba37bc6f70fd21c8286ac14d00da434e37890d1901e1b22376c71110221bb2867c8230fed08de04a8236a0ab025c82a50cd8482432e35f87228fc7205c3f150c98e4602fc35f86e6846f0bc4159422f845e005c11b41b1812606c2863c209048106c608d81b0a18b0bfc861c0bf0e6e430640786dea17f012c05650bd818a42ee0638392a173082c123408380be020a3f8c64f0d8b1b143f846a38d46405e80b8686a16f012481750b5890e116a859c093036142c629584950b9e41da3a3c7470ead42be10a82170cf11b1e363880ca15b01ec0cd50ab83ce15f2854c5c10d0d429e0d081ba8e8b205c3a250a5886a117a851c3dd0a01428606d8572a13f19f4347509d841e00b284dc57d09821f0c3cc84e08d4b1a4c352474790461d0a108c69d04221d1a84cc61707ba3fca3fdc7fb0cd5425e2578660a12b1c243ccc8090f31424e33d86b0a1231e543d8c8230f61423e2a6866b0f6a20243fd508d8a02422e3ca87a190461e82844d0830cf1421e4048746a10b0c5418680dca107009c0148590a103146483fc14b0a0541f617882ae8edf0bbc15844cb8986132c1e2800f0ede203c359507b886a116a83cc6930d42193441088230fd941de343857b097b201c40487c2896712cc06484bca0eb143c839c4c109bd41c600a8029079941be6fc82c31f7d41b610682aea0d7017c1448082a06b0eb481a5069a0d235bc1fa8d66a0d341846b883f91ac9419e38d9065901e1cda3b1c80f0ec5418e06480d90401418620583f31ad1063602f80fb031a01fa82fc7e90ded417606780d50059416e30290598b3e415e34e87cf0423202440c420f841e084433c43e180ca11ec1f0505588fa1102829c67b0ad50fa603283e8a0a31974331904f85da413624280dca09711dc824c1d70ad9411e07d81d3030e0802822c0fb00be064c03f50438cf61a3a820c587207f11dc25d503d80be03f41428080a077017c1448080a07319ec2ea503785da18f281ac09708f610ea813c097074e409a819c4750adf01941d283e28ad715bc06c856aa06311d425d502f80be03fc040502d83ae161c23b8570a057017c812502980be03fc03f502788a611cc21d502588ea0f82811c697084218042a5869d0f6240864118812a03f0bcc159501d84260aba80dc8050f9b205c3e650198d2e10842a85017900640564118820a02714e434741ad824606b2808c5170a223182807c4cf09a200b2806c21305de093a805c697098a152a804c515091e400a803c5170a362e62802c491092a313a801c3dd0825) (ReplayFast.packedGroup 6 0x4840d552158eae1c12909c2f120d944a634c8813063a1d5c1b74f87a2521a1a759c31d06dd3a767598e9d066e3e1a908c477096203722a8c4c30aa1483e1789120a41b023c237877aa417024407a80dca413005411652078b5648163ee87f687070d9c1c15203887e11041d38462a403075c08186f48dab1bc436a4fbf806e03a413a840900e1381e7038fc3080e3eea703c3f107f63efa6fece070b4e37f28ffc043015d47f6176865908f218e2759ce9d1d6547ee08d91828aab076408d81aa835b15540d651f9850e44fa8fbc335029947ae07e804923d547d60e881aaa20f0adc1039106a19b022c02d82e1039a43328c3c58f230d47ce19d918e87630ec41d78678a227023416e8367222547c619d91330dee09028f7c25f22c547b63f387b50a9547ae1458080a37f07148df51e9840a451c38d8240a3cf120c1f451e58042056a108c211065d42fe07b90bea3c701840ef80dca3c3004c04051df8c4e17da8eec2ed0cae0c5a8edc33322c545d603091748df7036c25a41a586ce0b7437d9111034a003415541a586ce07340d251d980760af48ebc0a30db61c540f551d585d6078c8b5504d83c641328e9c0fd00fd474631480dca39f044c0ad51cd804a0fa28e5c3e302a947260238080a38f13bc8e2c3a907a1470e0ef8154a383005403f51bf806206d489c51bda35e0daa8dbc485236d46ee240856ea097151c825504d85f241328dcc48107cd1b6637786d8a36f1abc8d551b5866e437a8d9c31d06d546c632085d88d7b417c35e51af8eae204a8d6c02b079d46a68d486d08f171dec3c551ab85f218f28d4c6bf0609469e198815aa34b009c11a51a3841e08d28d0c6cd00e1467e241856ea33b120c06e510785a6441c154519b8c0a1f228ccd0570b39465e19b9195a2c61bdc86f51938f5219aa8c8c7b10a9545ee0798080a2db07140d980332271116607c8459015d1c9604682b70e4945961b08842a2a3434c0364725840e1c921d4c3ab075219e28a6c06d21a6437a880d1010d41452640c91418f8e15ea88ec1030969440e0898154a1f3011c03f50e384b20902868c16521bd431e07c80ac86970d2c3388352a0d31a141b146df80c61b7a833c05b21a11c961698724a0c3006486346dd81121b72265c0e321f1132626484ca9047011403f481f81ce459240ec2d520cd206e0e390e28e030b7438042a7811a0a9a40bc2d706092056047914c90231a4c881480f8b6241a2404c1c722f51b8e03286e2900301948b647fb838e45023f9c08922a11fae34c911c8d471a4c35147e9881a4182038c05700e101b602b806c80e7015c039406f80ae01ba03ac05700e917ae34a85ea8bd31a542f445e78d2a179a2f2c6950bc9153e34b854e8a971a5c2a541a581160692120c05b0481029e04480a68553023415441a78116069a0d4c08b0351028e04480a2884f023c213414d80b20532212c08f0849029604480a48153022405442ab811a0aaa214c08f08511a8634986a086d71a641b545518d2e15422a6c6970a990dc634c837086df1a641b7436d8d320db2353c6930d4d1f9e40487fa8fb720243ed47a590121e923e7c8090f9d1f2640b88148f07205c3c14707902e1c1a35cc8010d711eae40087aa8ea720043a946ef90021bba3bdc80f22911ace40786b28edb203c3bd47618eda1d823a6c76d0e991cd63b687348e1b1db438647c78f921f1a3dcc7c90f711ea63e487a88f3b1f243ce47898f921e223bcc7c90ef11c2e3e4870a8fc31fcc3f347dd8fe61f723c3c7f30f0d1dde3f987768fa31fcc3e846c190461b023ebc8230fc11e4e41187d68ed71dac3c947bd8f7a1faa3d6c7e90f591d563f487548e2b1fa438a46b790221ada34ec81f0d39206640e869c902b205434e481390261a723ffc81b0d391ff640c869c8cd71ffc33547f78ffa19aa360c7f70cd5003e360800e8d7b1af400746b98d72003a35bc6b7001d1ace359800ea273039c02b9138a31f0d9c0e682dd06f5458e02d9162a1bf043c02c90dea2d311d48b4512b80c644aa898c69722611dbe04a876ea0fb025483e506d812a41b2812c065204940c607f9030a083040c820443b812e10ea059c0910165091e0318246887b025c21e424f80c6093a125c063049509260318248849b018c12642af812a0aba158c09505610ace04a82b2a03b025480e42b5812a0ad20a9c06102a50566030815882b701840ad408580be0212057c091015d02c604880b082af01840ab415580c205520d6c093035906ae04981aa87cb01941f243e780ca0f9a1f0c3ad07c1463607f903aa3170124822500d80c640328c4c04301e601fa89cd13900d9461e2c6802c8e671fcc399518581ea02b604880aca30701840e9818702a5460616b80ed05fd1c9639282a8a1d30ccc38f4701811a07341b3870103491c9e8748726a25b44b40f55145851208b2899c1cd00b60cec899504b8b0e412a863c02b04690f8e00d802907c51cae0eb858504011c06155872b0e011da63de87688e3f0b8402d81cd228a1c7c863517f8396435619b90d48e3f1c7c40087649d3b0ccc19a8e9c8f031dac3c046fb901e1bea868d0c70542434236ec2d501ca431c15c86dca2fb022407282c30076028a8bdc10b02be05328bcc09303ba45aa8bbc029002a0f42040c05f010140f6023903ca2eb074c06e5173890a)) (q (ReplayFast.packedGroup 6 0x4c48f283cc91d31f3c3ad43cd9286254c4b380cf019a03040488025002602540118935079a12d424783bb11d23eb46fb824705720af47de82791ec923a624783bb11c73e4c19b8ec0916f024c04892e525620cdc73d8e0a914f180495d487f892219321edc3db1b5611146d243db888e11247604087819e032c043856c87b30084009839d1b8e050c09d85370d22066c8f584f0853f195425d429d819a008c127408782621a648f280cf0196025c04992c310ea1a34347850b0ab615cc25f869f1c56021c46788c3116e027e30584932291021e346868f1c56033c0608091004a004c25a83cd010e220c4a689371246028424783bd1bed021e715850b013e183434c808710321e743e392550af6124c099887e813f142c18f86991252026e8c990a2810f009400983cd012a008c043893f123e174c49e8231114e0a844714087819e03040488087004a004c04a802301260fa425a83cd013621f449880a10ba608c445283c3044a375204dc3bb091e3c447608fad1fb637dc0e5810f00b20a7414f83d907b6027c04d90d8916f033c06680250026008c46488c311a6174c1e9824711320fa446083c3047a0f747c84875819e032c0dec67b0ae504c645b813111de06f447592c311d21a6430688190f3a143426084e1026621d2471c3bf044a3d320dec1bd10e920be935857c837b068445b860d0d324b6a098c12911f622dc8f280cf019604c42a381bd0a661af6347867b0ae906f64748875034203040108013012606f433d868f0a72211c09e807f025a33440b58e0a837b151c06780cb0ae904c643a80cf0196025c0108013012a024c47592c30abe156c33786730d1e14e4941813d0bf225ba094c69923ca025c0498edd254e0d64306887511de4bac474812911d6157c2ad88fd097e144496788130f921ea480a88050a021a842d08686825323a4306882f0d32024404380950126068434e88130e1a1ec42a88e2b11c6028420f8db31b2e06fc0de829f026204a435e8808a5d7183434c869d0e9a0c741b088470a6a07f40cb812725d308a4197494583fa065a49ec93d1dbe2512973d0150d4d38ae04b8091004a004c71552e59b2e0cdc6d852e3866a38fa970c66b25bf1e7426f52d38f3a19aa953d2a71dba1a6496983590c1a23a440992c30f6223ac96ec1a122614b6e40987b122614b6633685f8a5af0f3c27b52d58c221a9a969cedd0a464b3c3ce8097012604cc27084bf09860d642ad88eaa5a318441b986b0a59f1a6430688189dbb0d6445b4e2b87a211826e3cdc71c560d9c76e520d8fa21d226ccd2bf036606dc6cc47bd8f7a1b9a885d20d22154b361148daea56b38e40da8d7ea447488c34e4edd8122024c95a8e2a9cf706e473d4e3d812e0244255845e92df371c15080cd0196255c2af839312de38aa6e3c0951dba371c0da81b71c79371e76e8091012a360c0d98dc6a5970a8471352c98122025404981a101423bac6da82b71b654b1e21085e4a58b130c27052c3812e024c95b52c1a58204ac0998854a58320dc0978882a57f382c6bc81b51c194af6260851309c1422e0a58513025a140c84584e0a5770a8421085e8a5731d343cf4eeb812202540498daf1dd60ae477652b7899a156a95ad2b10676382c73d81b91b2d4ace018806ca56302440498edb1c4a06e46d852a98ffe1b1432644b992e6259c06780c10122024c4a184b925514abe34c91af06dd4ab630182a106de179c955c7e10eb91fc63f887fea553124c0508dbca5271ffc90cc7d10b2d3b760488095012636cc76e81b91c4d25be479837712dd257e4af837711d546f690c85e68ca31ffc36286509dbf025c04a91de9c7f1a648de496b8c0a17fc4b54e2b8122024c6e4ce2b252638fc0db8dc89c5738ac76f52a786b221d2952c4bb08bd4a8e36384e0a54306e40d98dbca53f025c048845ea53b48ac26f529b8d2e1f2294cc6270cc14a5e3438805252b1f342cc51e581964792715ce2b037236da949c1b3036a361a948c2ef04260922947d0d302994a36174820b04f20922945caef077a2b8a944c7c9104a1a9a8dec603054246f2943c219043619e2942c20b04fa0922941c5850ae51ace02d82050d654a06080927f83ae037293ec48307cd49ee32d8475096d49e6173906ca4ef18142cc52759042200a939c3c3077e2472938c447088a3622937c6c5101549b66c8816d1af1003e3c0800e9d9b040c07a8d8e9d373b2c76685a31d351b6e87086db014949ae3e38818a4d3025417880dca4cf042c0878d7aa4cb032406386af0c7544be16982ff0e4e44ba154c2d3040e0adc154526381b60324930c249002e020292fc649060949760ec811b02b5496e174827f062d49663e88598a4af0cd475052558982143427052538b5649463c987ca828b13040a2524f8d4a15f4926c7c71055051628686a509c21e644134115822a06aa09fc145002a04fa925c4cd09e14926299923ea48f13c4922c66f0d1d490e2cb83d58f9e1f921e5c3cb00320f52329c7ff0d8a194a920c229059948fe26684f2a47b1f342cb523b899a13da91cc3110cbd48de3ff87e10bd148d625592338622198a918c4350ab548be255858aa45b1384915c79d103148a63858818a44f1f042bd5225877213c2911c70d037d48860ed81aaa43f18bc06e521d826606fa90dc3b908b548663f087fea42f) (q (ReplayFast.packedGroup 6 0xccc67986af1f013e26032806100be23b40a583dd19ed3e062d38d009ef73bac0ae853c9e9b181441741bd837a1a327a2c35711bd216e42d849510c53bd67a382671efd06f606a80d103790a7e14f8eeb81aa03440de868e99d305bc674429f81aa034414f85729d77383475d81731dbb059c6674ebb80c2383402f8eb599d2058c6694ea98036004409e4e0d82f205d40b58e0c9cf70e4c1ce4d1d8d4a450441548818cfa1a32419c16502e238721a9c88110650a7e14f8d1d0cf61a3406a80c300ca018c03085d309760d4c7458f991d8e0cdc73d884486a7035406184bb01a208041a94e8b87ba213268ecea50f4f1e9c1ab835510751e9e422835d11350d4e030805f06a633ec0b38d1c86a705e40b58e8a853f142c29b867b0d1a16c406a80c300ca018c00f801106a612ec14f85d30cb60f443d38d4d1d3e228445483dd077e3e4274fc0631d3e09c41358f429d3f018c02f8d3104ca348a6a6c011003a08ca3d3cd4d07ba3a7c45484c1077e428c20987770f4d3a7e032805f04b2097c6a34d4d80ca017c450825904be35342d38d4686a70354068856d06a6424c75483891d3d3aae3029020911f223c91347bf8982428c2bd87a10f7d3aa633d868d00ca018c02f801f00223aa47d18f991a723aac75a83f107a23e4a75ac35511413aae031805f1a7201947cc801f0022174c1e88f9307e2248449792730c2641ec4954ea980ca018419b8ec70b4e3b5274fc8df07ba239446f8065003e00441e88ea886a719ec032806300c2007c00886af06a63a7c46f88e507a20f74754c3bf1fb53a7e0318e9f066a0cdc7c44e9f80c6018474f83331d690a7e06a80c3053d3a9603180611cf70e241a54e3f8516021270bc16b21a938563398677043937ce0c581549bd313c40a04dc7893a36de8d0878e9b4b01240414d99a0ba0fa222bc45719df0e9c21d49798392435a4b7c10d036e069a4afc67f0d6109ce139830492af0ed433c4955818603041d38053005925260c081549287014c1e7493d88fe17b41da843c92731ffc3f085e48f731d7c3dc854c8f6f1f843db4937a406117a498c7d70e8520ce419813310a12206095812f1101246e030815500420372485c0630492008c06e4905935a02844bf48dba47a201246cc697063e068484748b7877e165a44bc1d524d1223e30285c711070efc91e487989b6167243ac43508c111362db860b0b2e11343c4c7890fa51e1e30780a10ffe1e1c228486b8a6a48fa430c04f01650a7617d864e826314dc34741298d261a5448d8edf121d021e0438129122e0d6446d4129810e22ec46d80cf004a004c011829d025204c443a868d10c2174c118889d12020fa4112823d07ba3d1a430c8bb10c2244c48580cf0182024404a89010976125419b8f7b1bd20ae415e8f81050e3d22430c9131176033406080130046227418b823105fa089411e8f4287b30cd47a24131810e04a406780cb02620f36961856c8263021c43c88db053a22ec8f28021002624140a18091012a04c40998e0f1af2384419982b91c2a0e6470941318122024c6cc88b68253236c43c81290a6614e448286bd109504a614e88db23ca033c06680cb0042004c348868f0cde19ec49b863f0726246c487861f0252052c42581fd032e0e740cd91eb09e2050a094cebb06663a92043c131010e04a414e83cd10c21a3c49b83d911a1218643885330a72232442186bd8982422a1ecc5e123ca033c06680cb0cf618fc1c988d90c3e0ddc75d83371f1d0f3614e91e5019a032c04a83d90d7a223c15088610d1e19ec1c9889706ee0f32430c0c10042004c04a85330a7204f441b807f029638440ba8cee8d7b03040128021002624dc34785330a72220c09e883710fa01fc1e8814b077e385c0ba8cf487b30a748f280cf01960f642a381a10d7a008400985330a7204f42c288b687b30a748f283d912620a8443089370d1e14cc715886a926f025c04a92d890d747940488021002614e409e886b129224e442c80a1025a052c6bc486ba3ca0334065855f072616146e34861812e024c4ab92c30ab6253c25f866f21161a3c29c886087b30ddc49b83d9012e024c2af855b12aa12fc337908b0d1e14e44354937a58614cc821895e87b30dcc14e80250042257c26b867b07b216143474931853a0c7c8f280cd019602541b5875b0f320f341c9867b0abe1a3c2998539129221641e9c12d25790f367bb83371d5104a604381310252235c44a83cd07a6257425cd2c31c550f4e44a81a11c7a235c0098023012624d42ea85b7046a08a477a43cda3ca033404880230126250c05083cd12ba068412792e4879b250c06680cb0122009400992c30abe254c1e9839312f20f0c1bb8df2810f04c418f812923ca025c04a808711ae0f34961895d1262250c25c896d054210849718eaa897304a40438131063e0f3449892c312ba235c44a894323ca03340658091012602840d08d9709720cd476f83931b6d24c6961895d11ae033c06080970122004c04a8023126225b42fb845f0976196444a8235034208a4775493191ae180c15092c312ba4abc0d0889491df182481043cd8252021c1e6896712a6235c49a852111de1e6c3e8860d077e16dc2cb48fd8542180c2f348ef91de025c04884df07721182477c097012612fc261855b12b923ae18f83771c7d0f36094808711ae) (ReplayFast.packedGroup 6 0x1ed29b8c4a726df11fc330536da626066a9b5c36106be26929b4c3dd0b5117ae30f85eaa6cf1f9c3f285e8a6cb04cc92a5363877e41d261bc617186d4d86285868ea6bf1854351535d8fc220a4353535b954604cc63653598fce1f929abc6170d4d4d561798660a6a71a4c7c35351900a1a1a9a7c35906c20d7c4cb534d83ca0e7291bc6950bfe48da911c13324454d2e3028c829b8f03ac6e3534980aa0f3a9a3c1e102b5444e0e69112a2ff097c8bf46dd80b61b72978c17925e1494e2d992529c2f097c70b427385ae09ca226c3bd0899497e078925e87070b741c151f185c247c28aac0ff10452076074881ca2a7121c8a94fa3821a4552053c03b014d32fe1fe8cbe9f133e247d153458bfe22da93dc10524f54a0e0eb9282a3f304148fc51f7839e47da8b6c17122d90a9e16e82a6902f03b440b481588da205298ac27b262908c602a8230a5fb119c97e534383264bea97bc2e925ed4bd60ee92f4a54f0774953534181ee4b928c9c039232525260e98948a67f17fc2ce525b81fa496a93bc5b324ed45ee17b824e9013016440446e381fa1b8a3f9c0e10fe504a634c81288087010c8bd41ad83ba06b280ec2ef20394cf67d98fad07e2350a99dc04d046910fe21f843d099a4ce61d384f6a66f022c0468eb2a66b121417980dca667124c2bd53318d261ffa997c50d09bd4cb634c87fea65704bc95e53298b621a32993c38912bd4c961b9895ea6471fbc32753218b7208943068598a63f0ba4126531d8416092a98dc6050b2d4c660b28950a62f19dc1a85315808e44da85cc27921714c4e0ac91cf03394c4607c80b0a3030adc8c0530f88fe0bcc2f88638a61b081412a8240a61712140f186af0ae14c26028814298a318142ff860b18a105de0bb8ccea2a70fdc9394cf38c2e454a2dfc5bb0b7e2baa407ccf3101d3bae6798d710fd235d2679ceeb19e54c1e0998144a60b0f0c1df8ae0a25b059c08781b501c644b2981c20505c209028ffc0f323fd08c6143820d04614c060ee8114a02f405c35052ff93aa0d6451352fd8742111421251d9817202d40da91d88edf084c3b751a1824615648594ef59dea096c8d052fb81f6021297cc17901ce01b297bc281049944b60e3912d23ed4bd623e85570ae14bce2c684330be54bc60e49138a5df025c0308349068242bc33c83b5005918de105824e8c6b18d406d8636a4a749dc30b9252a5db19b43398281215e4bae1748248a5cb013c05652e399c205ac70f52db8a26146428f8c62a5b3012403f52cf8d7e0bfa71fc0fd1c7d4aee3058596a563130c26f526ba4d61602957c5470ad94a9e2ab90b2a3af06e407191d6a4e749cc20184091fe149ce7ed840f1fbd47a60e789509f6f0b8c16d8fb6a343095c7ab51938372038c0525155807206dc09a5141826a1bfe37786fea1b3034400d81aaa1af00e407186d8a1ab0fac67d4cbf87ea32fa84dc01b0022050c29a813a8d870cec3fd40a78586029a250c6c30941423e1028240a117185c2d446c78d8e1a1a82ed135228d3e8e7d18fdd08223f7a7d1c40708123fd27c4c3f107fa0fec7f34eeb87f60fdc1fe8ffc9dc748342cf4dcd84ae47a2345c67b0d1536ee0b481c703dd35b615c82c31a4934ce15e8d3e9a0735b42248ccc99e733cc206840f1fe933ce7f784111fe132fe1f78d5a997b17fc2cc44cb8116132a4a8c2e122a9007e00f801107a11b660dc86d89297252c77181b71b99252e0dc81b31b7524ae21a85f2923b0e8c21248c5918a334c65d81b519a123164628cbf036e340a462c1b9036632f245fc2290c1a167a36cc0a50db204d2454c32d0b3521ce33d868c90b707940ca429f99e63bac14f806500c6017c008801d10e614dc0de885b10763a2c11982271e8e21ee12f8d2a90e706f44398eeb024e21ec2d8850b1152248449785d30982138445088bf0f3618341129258915321cc093829f10f6007c00883d100ca017c00e891d12a20f742e988a9046223141128f63080634aa48eceeb0a162472493c4c1214521ee14f8eeb10e6049c285887b124e252c48ec3bf0982138c3ca88e58f42428a43dc01f00220f440938487092a124c490891d24aa1e6c3e886c50c0a19042d880d501a2018c02f85d924ee087c14682fb0c9e184c495907b0ad921ce439829f003e004443d83d11ef521ee4398cf31dd6142c030805f109a249c490819503ca426a439ccf3053e21cc472887b053e0194031801f00220fdc20183d11f21239601980eb0d060194030801f0022097c03686cf0eaa0d8c19b83d110f60fdc2018ebc90b7174c42d884c90e721cc43dc921026621ea439ccf3053e0194031805f003e0044439885110b6174c41d83d1077e355c69a82590b4e351432b8d6090e7018402f81951f12018402f801f0022346443983d119e921ce752806300be21cc19b8335072e34ca439c873026623927c4c29f01aa0344032806300c2017c1f58cf71a6e0cdc2b98ea5077e23927bdc0651ef63e061fb84031cd13dee032805f1e8b336c1f58cd89d77018402f8eba99e733cc7528d1981aa03442b94cf39dd60a7c03280611ef633cc7a283f7080605d40b58e1909de3af2679c15d01a2030c031806100be33cc676816704023462679cf8119e6237a7c0c1bd02ba0a7c7c4849519e623d42e987a699e7052c06a80d100ca018402f8cf70ae6)))) (q (q (ReplayFast.packedGroup 6 0x3e1aa8cd51b0a1e5462a8dca0d0a3a3092a8cc51313ed54368ee9092aa175434289950a8857117c901842b20a9545ea8b85250a5226c2a8bcb3d0a5e26d2a8ac51b0a3e26c2a89c5110a362cf2a88c3bf296d543e2619494aa1b282c28e8c22aa17143c4fa4cf59d8233d41fb8ebcaa130d54a83c35713514f0e11493c2aa0b0d645c9550384522c92922d24509e554061148227157553fe23384a0a9fb0a5487c828ea0ff131483f54ef878653baa7dc4c50d8153e63099368a9ef08a45bd506fa0de3d9aa4ad495102553d6114831b21f953ce0648574a9e3433c93b54ef877e305aa76c3c3077e303aa68c5b30c26534280cc4ad094a03723dbc7b7203153ae09384f2a9d3079489354e78bca1edc2a754e58c964412a71c79509c153861e384f6a9bf419428154dd8cd21532a39c36128e5536e2da8598a9b317fc94b54d78c1a17fc5bb54d58b6a43f2a69c3bf173d534630687c910264e943f787d70c9e0adc2f35243a486179aa67c0f10c920b648824b5d8c1a17fc5ae54cd8f42200a335c31b0cd54fb611493eca9970f0c1df8c14a9671314a5954c587865312a59d4b30a9946468c887caa9934b9c3f654c7a5a61392a62c3bf1821530e1ab8a1ca98352d42b654bf8f9e49da9f4c5b127d152f61ab8bb2a85b089ca1654bb86361f9a447c521111d52e63bc87d296eb17fc5ba535da6ba179aa5bc6952525223e24a888ea96b121484954b3a876140aa58c7b70bc94676032919ca95f00ac26b54ad89ca52ae9c78596a95316dc2cc540f8a42503a5a8c5ff16a1529e3d887caa94b0ec41f454a387864ac4a50d38f0b3d50361e1940ca93f145428c89eaa93b143c28989eea93703242b9549981b212d2a4bc3dd1fe942d620d90b4a7a31f0441293d0a437106c90d54958f6215323fac7c70fe9524e249848f184152463c987eca7cb4f942ad548f8d261a54642548d88fa10f2363c6c720e9522e1dd9074a913130c2a654878a46149429489eea90b0d645ca5483978a14845cf548186b22b22a3fcbaf0a4a2e62a3ec477085a116aa3dc47d0ae54a9604880970182033c952547789824a72a3ad4770a1a145ca3a52dba8ee143428b92db141551dea3d851128ed51ee631851b183951e6257845ea8ef143c61954758a2a308aa39c359135951c60aa834aa8df0dcc1ce546d85f60e72a35c54309e151a630a9016a8cf147c28d89eea8cb03242b6546385c23732a30c6970d2a31d2a2fc46128bb03e425d545b81b615b2a2cc8f906ae2192a2bc359223d51561d3843ca88f0d64a2354538a6e1a42a28c36113814bfe1b092fea89f1d8c387534ba696180c2fe8b7aa89b17fc5bb860f18a5512e28584f8a8930d645df509989224262116c20f0459511e1b089cca7ff1a5c9ff4c8d81423232a22c22920b1510e1ee908aa88308a42ce543f83ce20baa1ec50128771e943da4b758c0a18345ba543983ce06eaa1bd20d0b3129263068a48a86b0c2c1465429845250a2a19c229044e2ad2a18c0f70cc14efe9df85b52485442606d9108a85f172c2959296a037406c343542d84522acaa15c40b080a0fe47ed54298ffa508e84387cf065e508c2ce542786be2aa24a1c4cd128550961ac8ba4a7b712ac9ed494389e248fc1d38942a8470ee409384f6a843049ca0fc50b09e55076266941b80aa506602884f6a82f0d5457c54158ba60c44147541396b64c8457b54118c1a1f22a07c3bf281b165c96fd2df0fa5502e2d888728aa30f0c2a8540987860efc6095407825e13829e8c6a127a215eaa02c521077e137aa01c127065d0ca640c90210f3a0ca427054018c3e1a829ffc4c325394ff61ac8b20a7f70f0c91e53f986b22ca29fbc0ef12f14fd6594814b13812af61af8abca7e70d6458c53f184524e929d3ceeb274d4fbe3e78598a67f04cc9dc933ea7674ecc3e953ed844e2af2895c01722554fae33e834ca7d3142c34553e786361b0289dc61f26d13bae89d86628f531f1c3d4879d09823baa9f2c66f0d194f8e0978982a7c30d6452d5387a10e1e649c3832ea7bf1e7499553dd862219829edc09908c54f6633e93c0a7af12ac32e53d586260c2c06e53d38ba621ca9e8c487279f184432e53cd890e184433053cb8f9e4ca42cc53c9809a02ca9e3c61124714f1626084e092af0ecc4ab53c386b22c6a9e0c5d30d194efe30f85e4a77b11fc06e4b518c1a182c5a8444f890e113a9ddd20d065d4ee63e987d50e9a1e749dad3b5065d4ede2da8686a76b19a427253b38f3a139a9d8c3b50b21392e71b8e4b036a36529b7c47326dd4ebe91584e6a75b04cc91653ab898248b29d4c3c320e54e9e23f863ea74b1a542ff93a3a0ae166249cc6950bfe24e290ad215266d4e86229847309e2133c2668440a73f146c343539d88e612ea9cdc35906be2b32565c35f159549ae349926aa673025c016813b267112f62be84bd0d0d32de65b905aa73300a400c8140a72f1f849c95395803208ca9c9c5ff0bd14e46272938f8f3a1f4a9c6c67f06994e2e2dd86868b9f173c34353898c2e16ec35141b183b206c29c3c66909c14e1608184baa707171432753818b664dfe3029292a6fb1254935537b8c2e1a829bcc50b213d4dde30b8c66a12304cc09789929dd7137c28083eb0af5203e4078eea8aa3130c2a8909109bd236e1df88daa6eb01541e85373a10e) (ReplayFast.packedGroup 6 0x1fbc30b864ea08f466c54b4591946a16bc54c818109f62a5c82393e1051a13ec2d7859106e6299c54c8a970b8a29c428d868726be1a8c4028a950c221d642fa82992365411e54c85c50472185c2d587dd10524dea27dc3110b5e2a6444688ed06b20d8452d898b2b5e56b427d828d00f616441b9838514ce03743ef8a950c3e17fc9ae82a1148d16461a59047073913ee18895ad0b6222344768239048a090c1418591152a13ec1b983430fbe03740fc819b20fa142c2fa86110d451f7e9b786290be513ee1ce81f901ba407427ac6290be9060651a85af1532223447686730cea19b41ac836114b6262c0c087df06a20d340a8838514ce0c7427d8a9706220a3403d818b030629c406e84f50a364dbc52390f3150a41bc23094c489f719d4336834d06e6171434993572712209441387230fb613ec84547df946a16bc54c85b5047229c43ef868710161f748e2c3dd0b5916462da861f0b561f643e68cbd0452291a0c0c66d0cea19cc54c888d11da0ee41d595a9152e0c448e282430b22471c122834f073a053c0c4818109e600b4a3a8a47055e013c6f751c7ab5e0a0c1888385070e0d0c8e381f901ba4dbc314901d0bed471e0ca819b00a6471a8e2c31106a20a340c58183009213cc8e255a98cda19d42e295a8ab5f0c44331865f051e0a5c23c82f701fe0374ad6c1f32b570e1c1ce55a98c0a185c2cb87cb202a1e4c9ab85ab06e608e41a655a78fba20a23efc51b14e116bead38a970622174c33185af0d220a5c24387df0a16019c53887790b6e0f7420b55a78c0a1a4c3ff86170b6618143e887dd0d8a165c845864d07d629c22d7c3110ba6505432f82390c2216bc1ee8a70ab4b0d2c1ce95a3a08e0a52ad0d35721fe49daacfc7c90fb1567602a8df0a29f015c8a7559ba15e092aaccc27b0416091a8f7c33723dd1bd607f805f03c61bd2acac0fb0b15346604a82ef01b9086e15982af043617ca404c11b254d1b568c986d5101125c607f85832a5d24ce0b881651c25226e313865e81ab346414f889b1d4a23e41aa88b12b2e346414f889b1d4a23e44b888ed01aa030c032806300c224cc25d84952b29565e031805f00220074acb489b9a3223b41ac835f113523d631385f49137018c02f8011003a3a9444d88df216223d4acbc311046a0a32854c1e5215156561ee8ec7066e3e62ac9c5372085564668c8ea52b0a56441ab829f10c9564614f88f8ab1f03a4038558d86ae23e2ac5c01b002204eaac4c06300c20d2aac3c22924ed56161ac83611089560e18e836c9f0b0cd47c2510da21a01baac0c3f11fc9449e82b92baa15314ac89390a892c704cc273429d8d8a0a72360c699063a1b02476c29f12c60d64031806111da0d2c47680d501a20e242b9557f803600440a152a3a5461a1aabec1e3072545be2f8848500560c8410d84410aa619e4354916eaaf74a1c158525f85b2497a1c1c1cd070555e62ff85e4aae317fc2f3511f8bfe165a053c0e5014d2ff63498bfc980f1a4c603494982262522833c67d2025152634b85488e7f016439f42a38546419a36cc0390db14276199930284e70b5c37386bf04e541c6201803700dd2eee023909c91e323c4ab8911f0a162e6c2998bb109822eec3d190a2827b41c409e511faae2447c2c555778a3e1a1aab8c8f111e7160c82148f197960d845cd95710b06273cab98bcb0a36447cab888f311e217041ee85632aee0f9c1ce8ff50cb61774184856522d555de1c6956701fe4db2ab8d571139d55d68428660aae355c45e595738cf6404aab8d11f0b16142c29a8bb1173613045dd956f900a42a25ddc7970f66157c5dd92b10a960ee41dd841b08b62e9aab5c103222d447e88f85852ad61a3aab6c53509e555ae33d911f979607f488f521f8c5a487aa8dc5bb2a3555a61769280aacf0e341c580dcaacb14d40fe858b08ee15940ad819b216e01ec06e838b2a930c241ce5275a4ea1a1a31dc0d701b218ea7c4cf891aba55246ba5563819615caab0c2f70cbd557e3378671024955766f8855aaab70a848d9555182e2057c67854838cea19b41a7547fa8fe520a7d4c4cd09a242ca7adc62b2aae19827a9c2a1059124c649885e68ddb1bb409a4c078d321a546034bfd8d2e1a645fe4df1812e55426f7cdef1f5237c415e8f5a9bdf3d4c15b82c31bdd3d4e6ee82b91ea5556623b857285cf0b9c159555785ce0bb42fa555585ce0abaaa9c2a106d55266062949883b307640aa52e3a5c605d40b18cfca413009c9045551874e00b2aa7c3bb186555361af83611355552e1d9843aaa8b047c0ad51c386a2470c1a6547fa8fe14acaa254f3818a53caa9fc2f5049151eea3d855a9f830be431f4fbdaa7e2dfa6a5cd4b1f7a0fc47e0554987de359aaa3c4c50982316aaa2cb951732148c5cf55338cc654cc32f54678a2e519aaa1c3512a83047c33c553f990a0a84605553d8bf218ac157553b9682148c59e5531864254c222cc04f08b154e65a38b710a422d82a9bc1e1033554d606380c90c7d54ce23c84b4aa630c8c016552f88ee12d2a96c2f7049114a629489eb0a5a3072294c5290a4627baa95c61f180954a626290a2aa3f19dc1a65483a9062ed2a4fc50d293d4c2e985951eaa4f19f4a924117822e046433c552586460d32a91c31d06362e22a90c1d72415547e0f0834aaa3b0824889551b8c0e)) (q (ReplayFast.packedGroup 6 0x9c014839d07120d1c1a194f32a86156c1e7843527613676046808b1b65365e16c90c324bd296610382b7225d1bb66c28d7f0e4a360a36ed3f501422eac0a58a008db3042c376463b80520f3a22cc02b00522962003c1e5001a03fc2c585350092020c12880f309de13a429980fd018a031c2bb839d1b3a001c22c86af0c760e4c191812488b3198422c81c702ce499c0f782e70e2e1afc36c86dd1b0a363c92f8d948dbb06cc70546d99b7a36d492f8dc088b336ac6cb8d791b4236b40d981730c92263a003c4d90092003407f80f301fa07942c591bb09d213bc29a808304a236741ce853301920314063805f0aee116419883930abe1ab43578661000e1b741578da319de37ac36c81b9007238440b981f09c231c4c3778357026937ae02c81c70dda384404481e5036a392c7148e311c4e11ac6f546dd83ca15dc26c90af041e1b743768e11036a392c71285a71c5d368e22f8da3085538460b38e0b86b22642376c1c702be06e401c86ed03dd1b7670881b90072382c0e281ed0e261bbc0b98134800f07941ce81091c3642bc107800688b3012400680ff01e603f40f2858b237613a42778535010609446ce839d0a66017c22c81090c76198470d86dd203a0834003c0071c220434705c32d1cf9001e00380891c15386e0609339005a156ca7986ad0712296619283a88dbb001c08480890092020c12880fd01fe030402f802b14b21ab45dd90af0dba382e0e3810b021e38a47188e371c4611ac16194ce94b3094406480c5018e53cc1c9855b0486368c21f84430baa1b7436a810f1c4a38dc2d18e348dbb000c70881b9021a3a0474186dd1cfd18ee07e80ff018a031c060804900be1abca7983930ab60e9c6f89531048645bc1a891b70cda18ea22cc049001a03fc07980fd03ca162c27484ef0a6a020c6ce839d0192031406380c100be29641d384590d5e0e4ca9881251be2090c8b78fc1236e17b431dc66320d6087222cc00d01fe03cc07e81e50b1613a427784d9009246ec29a80831b3a29641ce80c900be15dc3308e0b20fa407494386ad08b218ec708ce191c42169c7074e0b84a215dc26c8da32406157c22c80890c76387470c8e131c163844710805d08d207146f5c2b9299d18ee0b9863a9b4717d433a858f024a4ce252cc1e5073a031c2bb845f0ab653cc35783890cc2086c2fb88f108b21b640dc8a59204629526cec0c5035e06ac2ab802908be0f3a173c1c705cd1b6670e8e1b1c26384471084470c920ae45a9463b8db206e44c1898f2132264a22cc1c702ce0b9e8b3814c850b023416982b7218900360f292d9001a1554980939e801b079496c815d001a14d42c590b708ee017c2bb8deb04fe0c44184828505ce12dc22c83310886114c31d808703063c7c06e81c303de1c4436b8da31b3a3a4472e83331cfd3a461998e909b3b0ccc6ce4da39d0a368c74b8e5d836a00ec0524deb80be0e746f581e31d3a3c7c1c284d102b6065a173c1e525b2057400685350b1642dc23b805f0aee0c4417384b703de114c0e481c50c76060c78f8e849bd711dc02f839d03c63a7478f86f5099a065c8f283890ae90b9e389910f03ca4b6429a858b216e094423b804900be0a2c1888285096e116422183c708a64094173863b030604dc78f834b010e37ac0168203048216941708eb09bd73a649818eb88c7714d42c58477032e21ac27981e10aea19cc08f915f0bf2056c8fe932685cf1c4436b87130ea6057417390691d463d2c0c1832d1cb90b9e7508deb0306464c72d400d83ca4b640a385350b1642dc9cf8137038e094423b805f0aee07bc38987110e1e439488782e721be0534004800d1e3e0e7413f831106120d2c25b9179010e0f1c2299565204a40dc77c8059043618ec7db82e305c213f47ec4ef99df213f477d463b84821dec31d8ef89e3f13b40f181151d3b078c23b8f1f08a63a7278fc1e308ee3c7c74ec55b0aea559c3579327010d0b9e96c81470a6a162c9cf813709da11dc02f833105ce0e740f180872602559474e84531e3f250c8134e9d8ab615d231dc46d08e23c7a173c3310efa051c85b847700be09fc1888309096e110c1e38453010e559437a80dd1d3a40947c283a308da109c2f082e70c760cdc19a8f770bc63e3a7c2c3371f094e7e29a81969ebf03fc0424e679ebe0cb4733535f802a44629aec21305de091a03ec11300fa054a0ecc11b03b1055e0ac8157018a4702929c3a729194816235857aa38f044c0ab519b85ee0932263c4c70d6d127e233849ea0df015411a5047825a139a53fc5c50c0a4a5a1dac6730ab60ed4a46459188fa10ea26dd2530666568214ec39d053a202a0c0c181146a1a4c533831d0b222a5c18884db1532174c9ec865f14b618441ab898b28a629c454283dd098216dc476d2050b51136e188821f111a23b41ac836114b6262cad684db148e183453f8663208e197a53fc21f0b6229c42cc87d10a36202c9db44db862256b43498373070a29fc2d88a7109b620149cf44db863a1f343a287230b360cbc25f84db0772049c27b8a8494ff0c4444688ed0cc6197c23c861101ba1a9c2578a47104a29c453f860d0f9a16dc1de859ea08f0e74ab582452b4916462c88a668b5f1a4c9444591843e291c304927709f71f449964181946a16bc54c818109f62a5c2e2859105f62a5c3028693208e) (q (ReplayFast.packedGroup 6 0x7b438887190dfa1dac0d3849d0a8e110c2238cdd053711f4677417b81c6001c04e81e5107205ec14d817913050a6e2c182c119c2333c0b4898282f70b9c81981e501c6001c41c809d011215dc15181c503da1c4c388870f0dae0f7466d8031014a028c2218057038a160c23b82c109e648fc7398e192a9605ec0878e6f1312107c20e86b90ef6080c14d82d1055e3982160c58303c213cc2688154854740cc6e3409d836a06e4160809d05463452173c5831b550a8e160809d01c6001c0da893303ca13bc1ca84ed00a60dcc1dc857726020b9c8dd8113027605743d78d131a16343c72e83f91a1a1a3c7058d09054641bc682826505a60bfc39c86d714b2029cac188e925750a8e68590af041e341c1468d0504b21c9452c8abb06b20a8a705d28720f934360f1834726d91ebe0da80e300621ebc1fd8f0504e201b436786d10e2a1afc0f780b905fe0ae41618eff24263bc23d7c031036a038c783827100da1b3c36887150d7e07bc05c8e2685cf4c0423b8053036a038c0f2819b1a1a04ec013810920fa0b9c01887af1e0e3c0413882b905a601b46ddd14305fd1ebe0148d0d07f61ebc1f486208f5f00c40718dbb0e261b340368251241240cc3d742e79a1a038c6738d131a1634241738dbb1cba0b4c38b86bf06aa0bfa686ce0b1a2605947444933813a0b04071800703ca0e74719930108ee13b42778053020a06d407181e50aee40cc725813b02ba066c03081e12626457c19890671cfe24cc32d84b708a6177c2ad82810aea1a7c7408d0d07f63c2a740c1c91d02513c0f74e8187020b8416e8ef69cff038c78b8d0f1e12104401881c91e3207bc32d87130d9a4be412885de9c974c040da80e30212044c31081c702ce07bc72587131e1239f687291f69c97071c0da80e303de1c4c87284fd23ee3c2a719c2c1013a06e40da8d1581c6001c8198d151b8f334471783fb0b0638ca68acd151b5706b42794d158b060b02499c93307f60fe468a49339a260ff479147af9a1e3bc478280310f5b099c036462199ce3a241fd8e86876b1c540f7409d8c4213bc02980e3000e15dc98083b5013914c60f08389070a36ac8f143b5836a057409d81131c1624ca04ec09d0d06038c00381b503ca18842779301058211dc2bb85311c221b2c36786d70e2a07bc0e181c9038e1ebc1da8e85073a1a14030810522be3c3477e865b096e110c3f985df057a0a1c77743b589de4c0423b84ed00a61eb409b819b00c2473c1c4833f068e0e142ba8dab075219e480c802d0b1e0ed23d7c1b51c951eb64278dc7109a40641ac8385138914c604e80e3000e06d40f2862109de4c0416084ed00a6344c2988373073a1a0c3428d150cb617523d5c373269914c668683951a1639744d8835903360d7c58c8aad06860d1c8d1828c813b038c00381b50c4213bc980857709b202740ae8e4b0a621ebc3d587ad0d7e1c4c36781ef017207247088d0d072a342c72e8b4705fe419c1aa8b189cbb0ae41618d0924263412725c0e31a2600c403786cf0da21c5435f81ef0172072478583951e0e09c4713c2ff05720b0c78092131de53846018806e813b13bc02981b501c604ec013811312660274705c17b02d2339a04ec4d9136214c404e87ad20de1b3c114806f1a0924ce0718d131d1200c40e38165221a07ba310c2c1037206d4071800703ca20e449984f30a1614cc70584ab0c42389c70889b11c5308a453f4e279c2227ca705c1b9036a382a70dc0c501b212da705ce111b8f27a405089b0926707940718007107206e40da80990aee13a426881ad19a238cc018817b00de1b3c38a8dbb03de4afc0e18154907314d40ce463b88e65152160c0e3000e07942c5853309de14d416081b9237606d404c863b0b8207740d7855708be38444ff80a1137d20ce1fb8e188c7706e40da86219c2227d2160c0e3000e06e40f2858b09de14d48dd81b50aee0b043108e2f1c6233442e08469006205e44d8835f0142371a310c1b9013215dc0ee81d9035e06ac2af85570212117c310863b0dbb0f7466d463b8372038c31d8e1d10660cc436e463b87ee38647378165088e2802310cb490142306230ec0150c7517067178e3107ee3342163c31f06d90b0670d861d01c6001c0dc81e50b1613bc29a81b50aee170430882c1073a19841b989bd10220d6416389328b8307942c5850b1c16170480b42c183ca162c2858e0b2ade07942c5850b0a6a187470d8693036a15dc3ac87c906be18844f182c11379188607180890cba0c442d89275202e072417281ef0e1e20e4310877a9c37038c00381b903ca162c2778535036a3842705c61d01c6001c0dc81e50b1613bc29a850b036a382c70d85b10d0e20143ac8e1113ae26c4160c31d05820dba70dc1b9036a38444f9866306be384e188899a9c2305e46d681d919a1382e3498f87102616c480a86a10c2219746f5c36113e518760f2858b09de142c07180070b7606e4071808924ea405c9a981c90c3a186c32186090c0e337c3f9805721ed20ce41982e71c3937060ee81aa926738a40ee81d9035624cc709810905cd36f60f081589b6b05cc6d64cd7872a0a32499c9332aa2335a3a3c31d065e1d1c1b64dad83ca383476e4dab819e4b0c2ba4da380aa46b4837400d86860e72003c1e50092003406280ff01fa162c2748535000e07640ab81550646) (ReplayFast.packedGroup 6 0x43614f86630cba3bac31481bd2502346c08681dd0ae504362f08d0f27ca10d42f88d4104120f2c277857319b6078c08681b30e02354209ac1bd0cba18a477586631a7e4a042078f3724e60a7c2f08dc70756136427784e90ae615ac73881e103c607740b880331d8e3f3c2ad8f15021617c40d98fb3026a069437543ab837a19743148eeb0cc634fc9408f371dea3e641e584431df23dac77d83d100560eaa77dc0e700a6013c7388dff02e241748c943ab87a20eac1d3953c9df301541e8802b20dd371e0de865d0c523bac3318d3f2502103c79b92730a66371c7cc8ef59102093c754c01700560f426e3c539081e098c6e34e8b933e26ac26086a120ca428a6e3c0e71dd60a7c0bc868d0cfa36f4abe8ec723d23f3a0dec29f00be0184031806501a606f46e38ef5101e14cc29c88811d521614abe8ebb1d1621147c28ecb19ee103c7634ef5837a3bd477bc5330d213bd66e38663037a1a4429c884d1d523bce1cd8eba9b8f06f4345c5830d210a7e3458edf0c4e371c32e8583053d3bbe0fe839c9dcf144428b894c9dc7130428884e092131a5c34c89089a7f16d469f4ee188421804a58854a9dbb033cab14e4f857a0ae47274ed98c7a17da758c5b107fa49ca757d2b51c453ab66e18ed9036e38e26e2c0cf01964b0c299856c929706dc6e24531929614c2661ccc3198b3ab466082b719893ab615c82bd1a4d3a862d886909d3b03048f04d3f810e16c42db88811269349604b80950bf1330e6618d25058634fa192c02b00520c922f2c6010d2a131421094bb0fca179274cc02909a63a266e0855a9d0f142c8214e85a5224bb42fa4e838c0a4e0a3f9d1350fe53a0611c85aa9cff2724099897e9cdf10bc2f94e61890645d272ec55720911e2630584510f12167a725c35f1589392619693a29c87433c2cb4a9b83022a6a720c13314ed38ee2ff94b69c6b2a640998c629c6704bc5454e2f804e093a716c62f0cbd389e67c865c9b2f03c46cb4e258c021084a734e19863a3846150836e9b971a4c1bb92889b8f189c32e8cd10cbd36b68cd931f0cbd36ae1a59525227935b61128cbc9a930ecc2a984409a670d341a881df2a86055268ac4cd09e6344e980855a9a1b0dcc1b54d0ba47a4d42684c0172359341e02580b299fb03ec1004cf9890a55a2678c5bd29f133be02b805900ba33da673c0a504ce36ea670d5ad0712257c1ce81f9243d33468ea909295e31304352850d29bd29661138aaa9267130c1e192bb08424642444c05309e121c683987af898242323d6c5b30c2e41e239cc4ab08b51c660dc81b31b611c46337951e8ddf02340458f028dbb142c2d886850d222bc236cc4850c711ae617982b08d6711d41f34651877a4aea310c5d30d2117462e881b70366372a2e8cdb903723b82298c5311b1513b62768d808b8303fc81280250032037404083852a9116fe71681b51c8114c672181b51c5d13b671281b51c7510766c083f98b4e362a173ce491b2606d471a41f18b6a07c2160c1b9036e3b9a0f8c1f115d6171c58841f183e2173461e41f18ba216fa0f6c22911ad029601a87ac813b09d403a4039806a01ba003c0e3000e00e427781ed013a028e0b3817902fa33f204ec1e501c6001c04e803903da15dc0f887130e221b5c17383f9083a13bc2c584770e1e1b3498080a3014a014c160819b027625f4013906f013237bc2768d2707f63d5a276c2b91ada0fec7a742c183ca038c003809d007207b42bb81f10e261c4436b82e707f21074277858b08ee1c3c366930101460294029819b073a04ec151c02720f902a6013813a814b13bc2c5810508ee0a8c0548443014a12da151c4ef024e0ee4052819b1302263c304831d065e171c77140a58b16196c188819b0d2226441af897a814700ec05180a508860a8c08284b70622066c111897a854700ec051917d011213b415182c11a1635246a3901d021e0e8c3598d3085470af410f8099054640746f783fb1f4d13b67578cf107f63ab220fc025079d10760f2803909de40cc2c543f981c607b40f2803909de001c0cd809d13050b9e0f2803909de162c0298453074e0f3a151c03b1c2201b48a38ef507f63e0a0f6c1e5007213bc2c584ed00a60274071800700c2044c0f081ed012e114c1d38df10c76163c8e795310cf20d1c1ce955722d507b60f084ed03da04542ad41ed89de162c0f0811300c2121c02981ed073a0bec09d82e705461844176916b111221c444886970c1a1942151c1e108ee0a8c9b642e783c2018423b90850cb2021c151c95f0ae907b6277858b03c2044c23b8053027607b41518385239d0b0601d917d1a66028a151c1e100c2162c23b80dd26da0e24a7941ed818214c4043417b82ba05520b9d287055d00e60bd817301c6001c04e817b007213642bb86d903da079441c81f10e261c4437786d7026a3e8c05281090546160c89e8cfb19ce111c9538cf88547162c6d582c119cd07b626c857701c605ec36c803903ca001c41c809d02e207c438986cd0dde38440368fa306be2644299858b213e36ac8198dbd0c4105ee0f280e3000e20e404e817b0b1614cc0f682a3237600c41fc817905cd0fe60e281c70b8207644198e1c85cf44e41af89908547038c003809d03ca20e40bd81ed23761b720f6c577130605e466f8dad2376336c23480e303b244f46688109038a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c03a45c1829e0544030833108ca17046c5846d08e236346ca809701ba0bdc17982ed1b02360c6c282590e3e40a69538d7aa047062489e43a980c602940368d7f005e082c01b802d07523622395c19301f61caa3c7c3dd0f1d3f660e181c7038a35e46bd818b023605523c7c0ef07460174233808f00be408c6c28fd31fb21dfc3c790f10392071c0e28d871af235ec08d90290f1a41466c8818b227940a604984670c8219246ca904d24ca178421485470361408e243841b23d6117493880fd051640ec0408ae11afe005c12a92eb1b013f667e9910f1fb207240e381c51b0e35e46bd925d06620d0c6c0930d04b209046bf8203008e45127eccfd308ce0e8c077805d011e1dec370870f0e6e1df47ec8d7f20d640ec7db80c7018a03242bb8f570ada36042a38259084a124c1824fd99fa60174047846701de1dec39b82fb03ca09946cb83051b2a0e7432091b69fa70b4416982d51b063604109828304913ede0ae81ee9f4f16946c94f8f9f1e3e766c085a71f093e3e7848d8501e2099c01a80710da21afc7c18f85890a36527c1cd8504ce03c416c8e8b0c924a4418182b71b051fa606487e89eef35e402c8d8305ea3bf404080df01f603f46be8d85038e09941424f57841609ec1244f4f9e3e365479bc5a71b020a0c9a18d9109fa35e4791c1d3030e4d7c0aa4f1f890a3c8c6bc81d31e3d3c8e27e8d910326462c2c29049247614f278fc0fb030e05540ec8159123600546bd833105da0be417982f72052436c6c28d871b0636046c7825101e208248664f1981d601c278bc5a11b29128e078864b09453c2e2d08d95090a16847858d949e1f0bdc786c5a51b013c2e07d84fd1af216940e9818712360bdc6c04f0987ee0fcc1f58cbb1e0f36448c58d889e0b09fc89580809e0705441a74f0182ce437a31dc4530c753bfe23b805f01fe0be4357904d1a7e364c32a863c9dfb11b42348d8d1b1e025c37a4efb839a155c6bd4ef987c2362a77ac3e11b1920264048d7a9dd7361c1cb8d7c9d6b0aa474ad01d1b053a2e6c28e8b1d1b16846c94e8b85b203c412883f70b4e3604324827d1afe00d48d480709cef169c6c04e6784aa35fa72fc11509e5384e06e921f1c1b11dc3304dc78626198c07f82969b6f36dc6ae83f71fc536de1f583f11add2fe634a8bf88a5314a4a43852f0a5628126dac60d0c162d5a6d0c60b1365358e15091bc9a3f358c1264ce999d2347c0b58e8c99d305fc6744d9b9b360af415b8da09b37366c15c8e949ac718dc14b4d3da1222832662ccc51cbe360c1618e4c998b393c6628d8501d21bb2522cd3d025604bc5224d3d936a04cc4be4bf98d2e1a645fc4d0f9a1e39dc2248d8e9a1f112c2228d8c999303ac6db849e97c7176c32e47e980560fa23c6c4690af20fcc25146eb888a127c2f1878d0efa109a35ec0530285127e222849e8d17267c099897a8c53012404041bd837a3d2c13b8d22837b09ac1368d3c826b08a4590403f8d1a00fc14f868b0269057eaab862b0cbd04d6337847720a615cca4c81dd246100fe01f8690821f1a4c34c8be2807f00fc32e86290c22198c77581bd0a16043c299853902be220435088270d2604d44f589c5098252ea09ac6a1104e1e9441287cd0d7a248c5ca907f1836158406e831302691af63cb932a82bf0a7c61289f711022e8435e8a78821f043c285803f0cba1844331829f0ad641ec0af8537053e1bac61a89f71832182c5f18699105e079c53c47018c161f220afc50b053e057c375c6a1104a1a4ca0887c902e3182c59d415f984a306426083c309be1e6c3e892bb0b720c445764135967a4c84571410f8cba18a414f810f03ba15cc08781dd02be1974314829f02e215d2087c10f0cc600fc346867d0269115e7068db51d6904d609a89c506ba0c44560413586ae0d54709410f853e04d4057403fa3720f7401f410d87ee0fac6af403f8cba18a4775829f007e3fc4086880f1ad249cc075810f02ba14e429b8ef50ae63e740f081e303ba3b2c7e98f1905c245fa087c03f037a19743148eeb0cc604344078d6924e6057c9408f3b1fe21fa4308829f021e037418984571dea3e740bc825f1d15115e299857287570f441d3845e82bf004c0128dc507a1043e01f810d1ad249cc06281e103c6075c0ee8ecb1e323cec7e9912d25ca380a086c03f1fe219743148663053e03f408683110109043681e810d1fbe1a4405785390ae6077409a410d9ede0ffc7fa8191065a39d201fc65d0c523bac33181bd053e34fc940803f01fa037482681e103ba04340af813520f647fc08741358d1a1a44337853724620f2a087c135021e10047e38df51d7a44b4799410f9e6e043c7e741a588023fba0afc0af0d21043607e903d00fe01140249189026a043479b84011e6504d678a84011e1d0436733810d0802043e763912d1bfd04366fa912d1d7902be29c856a807f06f432e86291dd6198c69f9281053e190440781351aca346c20080ef1aae00fc2b585770a6653cc2ba8ef5209a070c0f081dd1a6e35446778cf71a1e0b8404580af225a3322057c457009e02bc6b1844329fd00fe14f86630cba3bac31481bd2502346c2a38171021a34dc9468ef51a561364277857319b6070c0f081dd007e33dc687810f02be06cc8a081a682e3198c0de85330ac2414407b8171086a0f2a0b8c45f0795) (ReplayFast.packedGroup 6 0x84c1bd808b017e0b5c1728d851b2a09fca96437b837e1c1480a87571d660dec1be82e50d4113fe0788d7d038e01740a6800924ce02fc04981dd05ae0b946c28d9501fa45ca088c0f11afa03bc0b381c71916417c38a814d21be07ac27f8111037e1f9c3844205866a081412a82e10482164e390910f20be43c4004814c86030cd40788d7d02ce071c1808d81040a0954170824123e21c846bd876707021a7c0ee85832ab10c0607883730602362413690b6860303c41b991a9073a196c92d426d84fe0e72078ce67060209ec6bf826d1b1603c42c98d92860303c46c993431b2209b46c58e6709fa35e488c80172a5a3c5a136c30104a203c46c980fb04da47246bf43019cce03c46c98d3f01f61cac0e981870dca36241808d8504fe0ba48ad9343100211ec6c8845d1a1e1b72180c0fb01e2364c69f8e670e5639846ca864709023c7c733827b1afe3c1c6c382d703a603c46c98d3f01f6017c06e8d19048a360c8fd82b7040e35ec1808727054d398617b8e609e3f3c8c395ce671e0e361c0788d931af21cac2408d911e6e0cd478f4f379cce017c07d81d701e2364c69f80dd05ee36548ad8d8505a23c1c6c387530e761d3c3b181d7039e0cd41c0925f0d3e363c2c385728c37186c8154f1f82de41a2733d0451cce364479b8f1f1b153cde79b8d809ccf36040788d931cce3bf62d28d8a9ccf41142418e6701e2364c69f80fb1dfa35e40c3917521f20bb41474efda08a03ec7a78efd00fd3d3e6c0904522f2360c2418e6704a203c46c98d3f02ba3d3c6c2919705da35ec0e8912aa35b467c6c551919b1e460e8198d8a8dcb0124372504581e2364c6c085a31b29399e6c08e671b2a03c47d3c5a31b25399e6c080fb1cce36149a18d911e6e362c8bc8d83010a3d3e10482d501e2364c12e815d030e35e419b82410e421d548344f3781e23e9a733c0fb1cce064c0424e679b023cdc1cc8e669e6f03c46c88d930d220e646c3833304c21a1456740f181e23cdc6c54e679e460d2a078c0fb01e236041418897a25e186e00c808081e303ec81d8d7f0472225c6c382e11cce09441458d8506664274390910f0eaa1cec30d8d9522f2479c6c18019075a0adc03f904505fe061c6c880f11e9e35e230dc0fb207635fc7338251112e361c84e910f0e761c843aa828b1b0a0ccc11c925f1b1e460c6bc861b1e9e36428c1c0fb207635fc7338251112e361c84e910f0e760a2c6c2925f1b1e11d40e9818723953d3e0a3816f06960d8c2c390069ccf225c6c3823901f64d0c3148085010236446c481870032399c6bc834b06762b041ff90251b1d3cde79b8d951e9e11a46c7865520813c2e9868d7e9e0f03ec8c8808104f60a0c6bf8d932306362c2c9c5931e163c1a8c8c047009235fc6c49191050646a62c98d92a323005ca9f518380be03ec0ea8d3f05ea120406e48978902225a876c3e9074a362230dc1cf05ae1cac65d80e91c2e05ac1388d8121da1da435f8381060a1a7c320901d1b06023435a84650c36365417b863ca2ff479c6ca5179890603ec02f809505e649fa8b7d06d1afd3c7e8228efd8032479a44bc8971b163cdc6ca82f91dfa3c7a44bc05f01f6225c6c1903b1afe45fc1458d8505b60814128823903aa45bc120871d21f60aa48bc8d950bc63bd28bfc05f01f6075411c80810026006406e82f922fb36541f4841ca2f30be48f38483004a03728b7c33101f6360419b8d792306061c8e0516786ce06a28b0c2b704ce2ab28acc1c70392451e6bc83431b0d450e08e95409037015c40d877b1af207140e48d7b1b0e0d0c92e4039820a363c82980df01fa32ec0808d7d2286360404680c9018e00e46c587e90492093c128881b05ba361c8a2c33d068a529201cc1011afa03f465d8165038e023402b81051b1e037c06480c507ee00e436486d30d9a1dec3b583b105be361c6ca91b70d5e19048ac8572a287071c16d8e16a28305740b281531af144e61fe8d92a26f17bc3b751359c2e3602078cd8d1b1e03c40778d851afa47ac14593431b1211749388d9107fe2b82733c0471ccd44be93183e8a25b169431e86571b2544ae02f80fd01b93c0619883431e0235e2886c3f707f6363c2c18d90a1ef1dec0058240a19b022c40f50c380aa44da84cc1051b1e037c06480c51b1249c483884030d921b4c3b6876b25fa12742a385770ad941e63598d8a927b072404682dd017e1d9c8c7881f835635ea38dc5f105610ec604682dd21e1053e0a8806102ba0cc4232833f1976053c6c890790762362c23684710e3636346ca8d81012e0bdc06e43b188ca0f9a0a7d065067e32ec232815100c21acc6c5846d08e236346ca8583029e025c2b9856d1b0219fc2a9834105ee19e406e893d0bda12bc36c433f83160cfa0a7c067017602f42328487029e05440ae83310762361c84c8d7d033a160c2b9869f07021d94366910f103d426603090231d9a1c6c6c8507f85aa0b6c6c291611b05170623c86af0b0615ca1d8c15100c2119423684711b1a365404b86af209a15cc2c19078867f061c8298d8f0b82361c19f83470762362c2388efd05f236521d8c3b1204941e682e819d01fe41968298d8ea0bb3b34829c46908ce1c7e77a8d8a8b83170407f819c8b8317040ce471b816e02f423283fb08da11c46c68d95012e037417982ed1b063614104825b0482)) (q (ReplayFast.packedGroup 6 0x1cc7308d811a32360c77fc08d056e4412730c6550db91c9e23b80ff03aa36442c184bb00be01cc6c98d3f01ba1c9c1868d848e4f364c393847701fe07546c8858309760bec32f472780be11dc07f80731a7e07546c885830976487c2b941d581fe11dc8dc8d8b00be01cc0ea8d931a7e03747878e611b25075607f84772372362c02f807303aa36141458e9d01ba456c15fc2ed04ef1b746c041d5a31a35fc07f84772372362c0788d7d01da075485b8251050636042d38d951dfe19546c384bb039242742bb82be83ab0bec07f8477237203c402f807303aa363404b80dd04ee365420e86f985ea0e7213bc0f105f63bfc1ce41d5a372362c6c483ed1fa603c46be80ed231a35fc07f847700be01cc13281d51a320a0c6c182b7155907566c5846d011e01740788d7d1b0210746ca8eff1b0e0724864909c81d703ac077872680e701cc6c580d907cd01ce0ea80731b1e11a413b8d8100b6070c0eb8d7d01de078c0ee8d871af6499c170833b011643c439f910f02ba059465d82771b02031487c80851afe094498146f7803201fa039c0731b2609dc6c080d90b4a39f21dac2af1b050afe1da872080e701cc65d82771b021bdc6c282d5057d1bde06280d7051644fa15fc073197603c46be82bf02ce075215fc1d503ba35ec0f18d8704ee360419d91330dee09dc6c0807319764634785407380e6078c6c341d183a23632039c07303ab07846bc41d1875a479a039d17904ee360419d82e1038601cc89b8d7d01ce385a039c2771b021be4865825f04ee360419d80731b26070c06b8951260603a46bf91f91b0901ce13b8d8104c60afc0738d7d03a607440ea8d791af6361c19d9179226e47c482f80050d9e01ca88cc65909750afe13b8d8104c609dc6c081c303c2078c0eb8d79057e361a38dc71b1b190afe98c8d7c84ef09dc15f8d7d01e2074c8ba8cba9e6f10241fe8f36857f09dc15f81e5223232ec13f81671af2077c1ce511982f209de15f82771b0a0a0413f91a91b2541a606c80c5097509de13b902b81da03a4393cd7d01e232ea13bc2770e761b348158cbb01e20bec0f1839c84ef1c9c15f827720d235fc8068d8305a6452a834c20b04fa45ec6c98d951e470b64791502b857e40ac6c9828104fa36146bf80e9014940ae15f82772056361413c8d7f006a01ca815c0d901d23efc04e8d8907fa3ad62b78d8a8e4f0afc75a8cbb0e4e09e413e8d851b2603a481586c91f7e02746c4840f07fa4642815c2bf0e4e09e419886f1226e56aa393ceb519760afc19882771afe00d488c8d850502364c03986c90de240ac393407380da01cc075840907fa363c79bd1831b111c9e75a82bf1afe44646c282811b2632ec01a833104ee070c37891371afa039c79b92f91af21b3c0a887150eaa07bc83483630aee1c9a89bc1d303a235e486f8d7aa2333ad465d8035066209dc074806d0d921bc48158e951b0d40ae0ea81df03b635f48158d789d2b03a416b8ce7056e3a5275ac2bf01e209fcad54e7d87ce362a393c6830a86364215fc1e1057e4702386c1671af90afe0628017010235e465d82bf0e4e35e215fc16b238235f40ea8d8703a2499c6bd82771916080c10582131afe360c1b38a2d03821c3434e82bf054e39f43944727997609dc07381650e4e36548e0820b042635fc6c1803500da1b4435f8eb51b0e3cdc8c091188e4f32ec0b280e703861c7c89b87270002000c01a873f1afe0b6416f8d8524f2360a393c16504ee44dc07381c30e4e01b4004928e8e4f45e402b82770386039c89b914d218235ec17281db1b0d09de13b8251018a035c930427781ae32ec13b8d93250a1c9a13bc2771975470606b8248a35307840f181d71af23cdc6be51199b2644646c2517982f235f40e9917582d635e238fc47108de1c7a8b9c281073944de19880d70499446606291dc9e9f4a446c14f37997609dc6c383351976039c79b8d7f006a45347a75045a4fa362a815d0d11af53c7e78f8d7f19ce0adc7bbd00d1b053d3e0ee8d7a9e6f0794946839c9e47191c1824f1f83ca42e41ce4f178662093a783c5f51a913ad61098d83041635fc0158023003a479c6c584fd1b22121482686af03c600e494185c1020d3ace16980391b09399e0ef815a9cc33c5c6c5472b84fe4baa393c26b1afd1b962428f1686030944141828104fa32ec6c28d7f006a0c046c583f71e321b2488884851b0a0bdc31c85e11d690c0601a8487090615bc1808d890bc2100c78c86c922221db41548d83261e363468784670742109a180c2f7090618e2162c2831d1904461808d8708d21b946c082f502220b146ca85a11b260a0c93042c58dca36040a382c51b0a09fca969291002e3dda162c469022203c46be80ef038e017402f82851b06025482641118dca36040788d7d01de071c02e8c8b01fa361414281111b061cf4948900d24be0a0c19e83451b2a364c89b864b0cf20c1c25f832705891b960788d7d00be169c2d28d951b261e3c6c6872701fa361416a86e526191c9e04b904c8dcb044439044ff8602361c27f8d811dfe1b762d38d9489ff0bd427f82831b2634fc37a44ff85ea03fc930437d8602361c128825504ca36046c282f501fa4982180c30103d6363a102c017049107ae02e80f11afa071c0b3846901de08146c08335022213fc37c90e50ed21c4c1d881eb1b06) (q (ReplayFast.packedGroup 6 0xed627f8d8b023635e400d8021004e01cc232847108d236546c782f72ad645ac12780dd01fe3cdc65d4383823635e404581cb016a0164717437f88ea363a1a3c25f1b010a9e15380708673096c78782a7800a090208fc7030ed247ca08dc029054e36548ba811f054e36541768d8505ee360412c82f91b0e0bcc6c191db023e0a9c6ca82f71b02016c08d8d7b05f2361c1798d8306ce08241768d8520560ce406d808b016a0424014871d221e43ec37e90f1055606a423685e106fd0a9e08f83471b0a0ba41538d8086ff151c2208d8c868f047c06d80292272042408d8d7b023e0a9c6c082f51b0e0bbc6c18367067240ac04580b5068e32ec02b8471017e43840d485470ece09c417d837f1b2e1a7c6c7902d07390d1e08f82a71b020bd4078946c854f047c06d8029054d0ce608f80db018e046c6bd8029003600840e68d87209a0bd48be42a787d20fe208fc11f1b160e0c1f1411f823e36541da8e76823f0ce4010801b00e60e0c06e80df054e361c1da8d8100b6046c6bd808b023e047405a802922ce45fc2f091811b1a0d1c8bc86790bde0e4c6c183310412458c38e910f21f61df487882ab034646421a3c073054e0d1c6c351818bda0d1c33c517fa2ce0e0c1538fc11b0d459e15386af1b0d0ce61c18029067244e61f48d8a86730ed46c086dd070600841da8d810672364c1538d870d5e18f432b82591b090d1e35583470725444e12f8cba8a9312046c54383876a36042428d9509020fe2153d139090a0a9a19cc07304ba098c6c2912b19750a9e010801b00e603748bf90e12272454408d8d7b039a0ed46c0811f023a0424014802722f20a9c6c69183056241546c1854722cd0a9e014913923ce362c8a8811b1af6022c05a81cd076a360402d811d023e008400d807301ba45e437487810dce1cb48bf876721c2042401383a323020ac431f8d830d3e08241b38383054e444c0d483390c0615228c0c05b00e617842148547235219e42f79180a3531aa42ba51918bc210a41d19174a307016c2f085f1230354746c1517980e6479c6c584691b1e45e42368d8ca2f345e425784b1291a189c2b9517fa272454408d8d7b039a0ed46c0805b011602d405f90530052047408f9139023635ec0e6808b016a0ed46c0805b22a202fc010801b00e6119406e873d1b1e45ac07f8d851976096c182864123ce362c2368d8d22f318e431e85ed0d5219e28bad1e71b15454600d802100e6037c07580dd08f2363a89ccd95076a3c066c08e8d8052169c1f28d8a9c5f1b9c3b4918e876b006c0108073076a1ae606f80eb01ba11dc6c743b589fe362c02e811b1af638bc1a18d87039a047408f83490cf20cc404580b5076a36547468d8f08d21b9c3b48027231e360c2f786b89d1b046c6bd8e2f06620d0c6c384ff1b160ed46ca801b004201ccab5847901ba041400643b580ba073404580b5004e11c43738769231e0ed2379c2c519763a3474544ff80520f92151c27d1afd02d601382d1054602d412742df81e209fc07f807b1afa36146c781670c960fd44f940b980e6053427e85731b22161438640b586460cc48a88d9505be362c8ba85e1054602f405c80b505a20424014801500360084013824904a243246c282d305ae360c6c385ef0be20d0c1a286791b1a35e48078123074635ec89c8cbb01e209ec6be8d7f1e0213f43798d910efa13fc1e8842724e2363a89cc16b029a453482f80350d9e35fc03a92852271454616f8d8b05460b4401382d91b0a0924746c2811d191cae0b5914c85bf0a8c05c80b505a204240139179066245fc6c383431af246046ca82df05b2360c6c292791afe09243958251197605ac01a91510299460601491e6a2ff00a4172917ea2f30a8c1688e2ea2eb0a8c8ba8d9505be1dbc6c15175890a0a8c168801b0042009c03980dd0562360c1698d850c720c4c12442a39b020b846c382db0546360a83fc2e31b2a01cc23c907ea2bf1aac2f78678a2974c3c6c1513780560f92899c07302b53cde6be80df1b0a019c0838165038e0cc417b807304e243dc0a6905f0d9e01d40528f371afe44169428d92a1ef04240d59266a19301cc1408d931a7e4324187915aa193120c372c6e51b150dee3648763039e0dec9784fd988d60b948784f0f84b6563a785c5a71b020a0494846e3890601cc176912b002634fc3718d929dff34fc6c94d499a9236041748e6185020c5a6a4c2bf197611a4075805d00e6169c6ca848505da18e48db85e11b0e35248af80dd1b06024c10491131af5352617080611af2073c70b42bf80e603c41458d7d1d3a1e3c6c6847d22b60afc895428585da1b7213bc0f11afa1e3c6c6847d012e01cc1428d8501fa456c32b8276850b0a14393c72704ca35fa393d03b018e4a1412c8d80850b3f4c32080f11afa3f6423480eb00ba0a146bf903b20d6031c0c592851af2360418283370e761cdc88790f6850b3f4c32080f11afa1e3c6c6846901d6017402f82851dfe360c3938d950b4e360414192908e4f031c23e85f12a6a3524354957a850b11f404b846901d6017403980dd0e4e36042d38d9505e60a146c1472780e6346417b8d831b2a023415b94ce83ab46e46c580f11afa11dc07f81d51b223f642c184bb0e4e463432d8d7f1b0a09940788d7d0cb6361407686551b2a0b64238918d1afe190407f805d00be) (ReplayFast.packedGroup 6 0x4046be81051b1e015c06f9159036209ac6c9806d05021b3494890531b060ec401c9146836304146c781011afa45649468d7f00ae037c034807304de103c03a86cd036235e41a18d87219a3f6489e8d95029e43241d88f4e8363037c0828d8f081e4a346bf826f00ea1b2437881011afa0cc401a803921be360c1bd821320fa361a0d4c06900e613f46bc834302b505a612d82d5205601a403986cd221e01d419c815d24da0cc40a94123806a40ac2d380711b021b24031911100e60aa42d38d831a323602090c1231b0a364c32a8479090e04840638ecd01fe35f465d81691b0206c46c181a905aa05e481583311b9a45ba0d4cd851afa32ec6c081a91af201a489941b1824636142438d9302423b346be80ff197611e432a81691b0206a46bc806900e6469c0918d8505aa09c48158611090e322c8b1881d221e1cec17f82bb255106a619b87fa82d336141388d7d02f2031c81592850c7235fc2f086ed201a3cdc74a91468243361432a847902d236440d481210c7906a681582d105f20bcc17b8d871b063604199825922c6443c86e873b0d920bfc15b8d7f231a32ec0bf8075080e0fec8d68d8882d3195423c81688247364c23c81050caa048c0b4c58309750496140890a8247364c23c8655206e048682185d4823f01a40398154817b0a0489b8248817748846bd40b988de169c6c0805d0eda4444047806900e602e46c188150bc6151c05d8d8505d20a04124820305560d9c8598d7a817740ac3bd81cf039a35e40d88d7a817311bc2d38d81011e0bbc7859291250a361474582511afe40ac6c7881b1afa121c766876d00c601cc23b8d191b06412c40a40b780e6018c36886bf1a7e03748ad82f71b0a365481582751e4502d665d80b7017602f405c80bf00e602d408dc2ed22d502fe03480230026009404b8d8d08da36646c540b980c644d205acd7d1976361405a846500e6037405c8d81017e3cdc65d8165016e02f478f40bf9afa32ec2328073016a1abc2b98073242246da05cc0b7017602f470b40b585ee0be46c086c31b0d01a60398021003600a408d8d7909fe362c08f8d7b0242048c034846508e211b42348d951b1a363c2ab8441087617b433c86a9205a4bd46be85832032364417b82ed05f205a46c08d851b0e07543618cba80d302e46c084ff1b1601a481581a9050a3612034c4ff1b16046c6bc84fd1b2202e46c08069038e073c6be8d8707f21b72034c11b1af202e46c0833700d2361c27f8d8b023635e427e8d91016a042413b83831b2a04941fc870d0e7d01a627f8d8b023635e405c8d8100b202d4084833b04ee0e0c6ca812521e21b8439f86cd221e05742d283dd07be364c0349303054e0ed46bf406982ba02e46c0811b1af20164084801504a208ec35b8069017d0ed68358cba870702e478042778172360427f8d8b04ee02346c182f30db909de13b8d85018e02e46c0811b1af2016405a8109002a43c439f910f02ba3a346ca82f31b06458c128825b21b632ea13bc0b91b0213fc1428d8a817f020c65d40b981720bbc6c182f71b2a023405a82e91b0a40ac08d8d7900b20bd46c381cf0dd21e0413b877b0e1e1b9c3b480db00e602fc6be81cf0ada15d42bb869f03de052c1c04277823e35ec27f8d8b0a8e155c40a8d8c817f02e41778d83011a02d41748d852056046c6bc805905ea361c0e786e90f020bdc6ca80db023e35ec27f8d8b09fa36442c283e3209236342a38814817309dc27f8d8b004e02e46ca86f3049102e608d8d79070605240a581a9023e35ec09084ff1b16016405a8109004e0494242824f017e417c05c86af0cfe0d3a1c1c1a9023635e405a8109004e0ed465d80f11afa071c2128d95024a0e0a212c4ff1b16009c1628248876b046c6bc8277035202d40848027076a0e0c0e381cf1dd50fe624286af25050f8e23e8e5c876b13fc6c583f7023e35ec0148073011e00046c6806f08fa155c21d86d30ada110c3b5857709390e0e78b873e84ef06a408f8d7b09fe362c08d8d7900b202d408480290036008401380731b1e480423b8d7d01ba071c07f8cbb02ca13f46c885830ada151c2ab8d8d011e0e8c37086df0efa00dc01a84251b1235fc22193488353006c01080730d710496013808d011e1c6c6c1411f823e0ed46ca81251b02046c6bc81cb016a008403982ed22a206a48958e17197506a61da8f84823f046c6bc81251b020cdc6c2811f1b0e0ed46ca811b1af213fc6c5801b004201cc27e8d91090a41348db86af0b824a0c6c7810704ee198a08fc11f20560ed46ca81251b02046c6bc81cb011613fc6c58059016a006c010802700e606a437086e707061df43b48d83090a0ac406e85e10be236341d184290a8e53cc34f8380835313fc6c5811b1af2006c010807308ca11a406e8d8f01fe3b3465d86c31af9047e81583b51b2a04946c0811b1af2072c27f8d8b021200a403980db05f20bcc6c38d8306760d9c08f8383035211b42a38d8d088218cc2ba43b59e02049600d802100e60494075902b1b1e3614174916a824b0ed408d8d79024a0bbc17a8d831b0e0cd41c1412587c6365408d8d79033e13fc6c5802700e6093c12483230de604946c784fd09aa364423b85830ad90f8e045811b1af2072c05a8059033e0ed405f905f2abe13fc6c58109004e0bdc12783310646121405c86af069d)))) (q (q (ReplayFast.packedGroup 6 0x190408f8d8303d6403208fc2d3023d07ae031805b05f6011c65d80731a32084c7c78d7c80b7016c6c2417d88a612da075c047222502f61fb8f1880b7016c0758d8a80b7016c6c980bd1b1e49ec81983e108c102f60238cbb00b6364c0be82871afe00d412880bd08ca11ec2418d8d1b2a09dc078c4870806343c66483a11e32184c364876d084d02f60238cbb00b6364c0be82871afe00d405e8d8104a201cc2b78d8908063c6436490dd213a361c17580f081d7016c05e8d8102fa0c240758d8f062235246c941d582aa35e20e8d1411af907262378403074246c4375417d817a360402d8d9302fa195c1868d950b4e362c039848101e105f602d85d91b2503c603291cd01b903ae03981211b2a169c6c58475239a200205ec05b1b260a0417480bd227e363a05ec05b1b260a049488d8300e603ac6ca82e9121602f46c5804719764bb41fb847d0bf236342f1804719764a346bf828104d62ba2075c28123b9016e0238cbb1a7e016c6c0823b0dca02f61748047197602f41bf405b9a7e01cc2d185a51b2a362c176919c80b342bc124404780b6362c0238d931e1a05f46ca805901e235f417b919b252254b47ab91591b06005c6bf8081011a016c6c5805d008e364c06f80fd01fe36146c782d3056e09a423494e480b705f46ca805900b603ac6c087e92a5903ae0238d9302fa36543718d8500b603fc6c7864b05aa09740e487910d7e03aa0e4c0471b2605f46ca86e31b0a016c07f8d8f0c9640ac24183e9074a0eb46c48d8d0802127a02dc17d1b2a120c0238d931a7e017c03980dd01e235f40be8d9505f2361c0e482f31b0602343718d85008e364c17b8d8104ba016c168902b00b20a9c6c7864b102e1cdc3bd846703a105f60238d930b42362c2d18d8100b205f406387e9049105f60238d9300b216846c585a3112e360208fc2b7060501660238d9300b2361413f8d81023e36543718efc823f011c6c980591b0a09fc2d18d8080b3011c6c9817d1b2a34fc02f80591b1e03fc039811f08ea037417d80f103aa1be46c041d5808e3e9a0bec0471b2634fc02f80591b1e03fc039811f08ea037417c8d8705ee36041798d8304a201a4874881e823f01646c78d8b01fe011c6c98d3f00be01cc2d285a11b02365417b911680b346e46c580591b02047c6bc827b1afe011c6c98d3f00be16840f58d951b0e41346e382de823f047c0788d7d00b2360413d8d7f008e364c325902b04a2062c6c891b91b161e343c886bf04520c1a088cd971b2901660238d930c960944034807305aa01646bc817d01d61d043b58df31b22102c251815b067e0552075d02b060901660238d931dfa03c46be81c705aa016c0238d930c9640ac12880590ff2119c77a4059811e3bd2023c0f11afa011c6bc8059038e07546c780eb022209441458283051236146c08d7f02ce3f4c19b930d0e42443c865905f0e2a1cec0a681ef060a002424686e6822309bc0788d7d008e35e40b381d51b1e03c46be878f1b1a01a4088808b205104461428d85057604444cd820520d636041298d7e82230a146c28fd3008e35e402c80f11afa071c0ea8d8f01d611a487890e50ef61c3c0888d950f1e363423f80731f6e15dc2b685730aae1abc93391f71b0d0aee0ea8d8f01d611a40238d7900b203c46be81c7050a36147e9877b0e1e1b9c35f81111b2a1e3c6c6847f1d3a017c034807307d636241d38da51f6e15dc24a856d0ae60c142a986a904ca2eec6bf4111808e35e48dc8d8b022213f46c841118222362a142c0f11afa3a740ea8d8f01d6011c6bc81c700b203f41428d9508d640f4040808502ce35fc00c81970222362c8978d81066e0b8c2c9930c822307546c783d702221072142c1d51b1e03c46be80730dc60a146c5878f1b1907560238d7901e235f40b381d4854f03fc30d41efa05607ba142c47f05da44aa023c06900e605541428d8f01e246e46c58d7d0f1e363415380471b0a03f415f42a79afa0714404428582ba0752023c04704df46e46c5404780d201cc02383f31be63642023c04702fb03c46be80690af24142023c0f11afa1e3c6c6806902fa362402f80491be2080c7e9848700e609bc887815b02aa0cc40c5804721c63602137c0eb00d201cc389817b03dd05f603480731be603c46be878f1b1a11a402e8fd301d636442bc817d04de07bc6c087170e1e09642d386bf0ef60c146ca808d0c82452a137c0f11afa36442bc878f1b1a0fac243804781e20a0c04b805f00d209bc1328d7f041640ec023802d018e020c1d9959925de065a137c58b15cd044616283d7050a062c6bc81111b0a498c393826e822303f481e8f051afe0cc41be8110850b0b14102426f9b1639dc2d08d9301e235f43c78d8d012e192416c861100be11a402e80eb090e01cc162925f0d7e08140c58d79038e1b9caba88ae840b021404180c7040904967ce8d8a817b4a346bf8035024a120c23d8d951b1a02f46c9840f04de19146648277a3763622092c03900e608ec0928efe847701cc01c915a817f039c198805700d201cc11d8d85127a4194082807308ca02fc8ad423b85f61eaa109cd8504e205e48ac8331205601a403980950f56361c1a18345067a35e41d486c90de243dc0a641b18d921bc486f80ba807304046be8179251a35fc03481b1201a360c01c93471af106c69468d7f006a) (ReplayFast.packedGroup 6 0x11c65d803700e500260388d87001635e400280c3008e32ec034808d011e00040048d831b1a02946bf820d2b3a362405b80730d921bc40b591f6816f001406380471976094412d82471b0101ce00280df008e32ec0348073024a01b476681d0814b361c0238cbb001635e40b58047197600240058d79039e001406f8335014901c60388d86814b053486980a480e301c40458d7b00d201cc0d5406f801635e40028047197601a40398ecd00dd01c60058d79039e011c65d833100e21ad46c24071800a037c0238cbb00ae002c6bc81cf21e24394198806900e60404037cd7d21a2207a02dc05b0ef61cfc364800320e201bc6c483f71d69016e00281051b1e002c6bc80df008e32ec04680091b060534118905f1b121b3c838400b800a037c06380c1008e32ec034807302b60554198815d00e236140058d8106860d241a08d8705ae09c41d486cf0da21d5435f8363060a016c6bf85bb2209016e0ae80471d2a32ea005c0711b0a016c6c5806900e6056c0aa814f02ba0cc400280df0192011c65d805704b60b542d380b91b2a363c08383f703f602fc03a81690d924374120857300161abc8788d87039a207a038c05b1b1601a4039815b00e2361c1a18d81000a032406385a71b2a1abc8964071800a016c6c5806900e6056c0aa815d0662037c0238cbb007236041708dcd1afe169c2d28d951b26195c14385d88073001402380391975016e034807302b605540a7815d000a03240238cbb00b602fc2b786b3020e426477a405b80d201cc0aa8005008e016c766819c80b701a40398155000a011c038805b1b0901c6023848700d201cc0aa800505f607e4083405b82020672002c0b71b16120405b8d8b008e32ec0388d81022200146bc81cf1b0e01cc03292691b06052c36490dd23dd00160918d8f023e02dc6c5806500b601c46c082d5008e32ec12d806900e6056c198814b0d9243748b182411b06001404a83e10ade03746c68d8905e603c46ca414b8246363c05b8d8b008e32ec02d80711b02096c09290ec8223048c6c7811f016e362c032805b00e2360416a80471976096c81580730222360c0a58d89006e100c092914f0d92023c00590dd1b1a090423d92690666361a0a5c0b71b160e9405b8d8b07d202dc2a441118246363c08f80b71b16016c0388d8105aa011c65d825b2056015c04690f10d9a04946c483a523ce0442092c03708063c62091c0b720f1047e38f8d95016e411205fc18902a902de0388d81016e363c05cc5a70b4a04846ca40b787ae016c0388d8105aa011c65d825b205601cc2d3812507ee11a46ca80b71b06025417980dd00c235e405c883100ae1dec878914f0d92443c00280750296090205cc1cf017e361a05bc0711b02011c65d805b05aa11a41fb85a71b2a0f5c0928069041202dc6c382f9017202fc6bc91e30126025c6bd8d8d038a0e8c6be86af20463f040b485e10e521dfc15581a3085102fe17c8073039635ec04990d901b902e60388d8104120234234804719760fdc02d82d504b640ac02b806900e61dec87886c9221e01d4120815d0296075205bc0711b0208240468469008e32ec1fb805b05aa096c815805700d201cc05b877b21e21b2488780750482057419d81d4816f011c65d83f700b601c46c082d504b640ac0348073039e35e405b824121ba1b240bd8074816f01c41998d8080e3011c65d805b2056048c16882f71b2a0bbc6c180b91b1e02dc6c583f700e235fc17d8e8b2186362401b8271008e02fc65d40b78172363c09182ef1b060bdc6ca82d101b6016c8158047197602dc2b78d8907c200dc2018d8d03de072205bc12300b602e46c782ef1b060b4481580471976364c2078071016e35fa05fc0bd0da21afc92f4071806a099c15b8dbb00e102e609182ef1b060bdc6ca805b2056011c65d80b91b2609d432380bf1afe441c08f85e10bc61cec6c686cd0c763efc6c440bf8172364c05bc20b00b6011c65d812305ee365406d80cd00c601a405b8fbf1b12015401683a50b42362a05cc0b922d2362a05cc12305de360c04682f51b0e0bdc6ca82d100b640ac0238cbb00ae11c405c80bf1b1a18ec1d38453204e17841e78efb00aa1b9c6bf872d055102fe09182ef1b060bdc6ca805b20560bec2f180bf04a209f437640bf82460bbc6c182f71b2a178c05c805b20560bec0f590c30dd902e609182f71b2a0bd46c382ef1b060b4402d902b008e32ec6c4803707e207bc05f8d8d01721b24138807083df40ac0238cbb04a209f40388d7f0da20adc96740bf808e32ec6c483f102460bbc6c1805b017e4c748b08d7e817f011c65d8d8907e200dc09182f71b2a11c41778d83011a0bd46c382d100b602fc6be82712056011c65d914f1df64c9c81641eb808e09c465d412380c6016c0238cbb00e607ac6c790e71b1a07bc6c58271024507be0f58d8f00c601cc23a80dd004a4092091c1eb1b1e018c02d8073083611dc68c80dd1b0634fc0908d950bc607bc69f81211b2a364c23b805b008e32ec25d910d02460a8c45241ef9a7e04846c98d832056190488385f71afe09f445641eb80c601cc0f58d931a7e037424086e483d746e46c5805b05f6011c65d8073250a35fc01a8267017a1b4435f8f8303d63e1448541eba372362c02d82fb250a35fc0238cbb04ce00d405e86d10d7e3e0c6ca902b0602)) (q (ReplayFast.packedGroup 6 0x3cc236dd217211206aa369d1891b4a3d7c23146d18956198a366c5ff15b51b0e3618a65025e2602361c1330256276a35dc5ff1791042e08590d68d7318144fe46b78c3a3a2235ad18908c518ee27392b90509186e95c832e8c2b131428045ef898a1a1ca6685008bcf52e420945c1826e04e401645a58c164fea162c5b30589168628787a8821b0fd4086459388623a622bcc6031ea515be30287ac8aaf07f441c454b81ae516a2a4c46d12390b6608282d88a0f064441141838122457203ec18300f913fe0448d9c89fb1834a1444a38c1a53d224fc5ff281912762ff94ac891b1a54a6844838c16528a23dc60d248111d62ff93be88e70ad4a85447186b254221d7c5ff24850e961d283af09ed11be1f0903308bd119e4b786ff1f45119609d813f00a6492a223c1f3073905f6239817c8853155c82a44278cde4c5a038c0711b6e0fec1f983ed1ab501c60388427080e0ffc6b244279fb610346ab407180e23f72212c2f5049910762da851107510fe62bd90b50a950f8ea5c900887af1f2424a9226876b53a434343b38b6a18347c343b18c2e0aea1d6c7770f890ea6a5590728743067c2ad409d83ae0272092c60702490e0e29984f286ff0554833815a86fb0efc1bdd4ab26c50d26aa291cf09e50d1e1228638868b0684a4a4343817a0f3a1a0c6090ff90cfe1e58e6c867b16dc30590570ca10cee2db85a8867315942b190850d5e487c0ff839c80e301c47f7430b8cee0c840d5955c860f0f44027845e86071254801430184521662177c599241a0a1216fc6170c3e320a16dcc870c26321216cc47922310b4e30f85aa85a3159c2b480dc858b4decad3908a857f17e42f982f30c790aeea64864c856b146c28f851113d50aae71386628553527ca4e8c1d0a3a2812104c4ef0411026604c8d9b1b3d0a8e9049308827b014c277813c850b0c74197427b869e0d4417a805884ef0a3413ac2f5049d09be5938355157509b61bb8b3684d31a6418f872284cf143492742638c1a08a494a417b8a1a4ea20bbc17b02ed0986a658c21077a311212ec5152291096e26684351a2613da123c5ff2a2108ee3c985a884631a9441287590f6653741b640eb88fa03aa109cd5b088e3562105c3db1d7d0826029939907a1026604c8d9b1d260b0c753403d806200ec01e8d28840b4c1494541ef85860ae47a041eb81ea02c20eac6990f91074630a95708397189c99341c9830e0d2a0dec473087506c6136834a835307e485641a78bce4aac1b5417fa452429a0bdc261037900162db800482ef06f412f82551a5d016e02d85cb203505be01582af056a0bcc97941698cf6176a0b2c43523bd053e2918f86829b163c02340e3807a038c0da86db034d052e0c89154829314640a48506824b124c32641238bfe46f2090c6270d61047e1858e2c822318ac8e8410187864aea078c3c909ed03ae1d38440817f124495440bd8052006409d40bb825e04ac54440b9825e04ac54140b7812e018c17b93bc816b025c23e927e814b04ac55140a3814638740ba8cfa8147058c0b58cde813b418c2b940758cde19dc1a7407383b2150c33e834e80e336dc2018d6680df041481f406b814633a2034c31d0bfe08a470c82a1248206dc197405b8b96167a02bc1e30ae5011e21a85f88073116c8638460806f1a5ca8740358cea19b41a6400ba5c605bc0bf817680130ccc1c040058b6a16cc61e40038c6a18f423f85f88003000c19880091b02002c6bc8001000a00d485c8d7f1d66360c187935c806b000c19880091b0200046c282d31eed000e0058d79008e32ec02b8d7d02ca000400280df00d200d46c2810705b20b5c0018d951b0e362c09083fd0362027201ac00900723602004c00100d20b846c380bb001635e419b800105b6360c00280c320fe363c16a8d850012011c65d80571afa059406f91b5229a417c01b80350d9e36246bf80750462103c6c94009808e32ec1a38047001232ea02bc001000a04046c282d71b0e0b646ca82d51b02000c6c581a907f23642001c00105ae361c1698d8305aa360400280c9228a4032000c00500024174000804700b6001408380031b1a015c77c4003801635e4023846f0005016e0008005020a419202bc00b1af20014023846908e2363c7668003816a3652000c047197600046c0800300130944138826b1b0a35fc10592ea8007002c6bc8047197605ac001800b1af2072c6bd800900d24882001c0090002360402d800b1af2001406f80471976015c8608003006a1cfc6bf83310171016e034808b017500060238cbb001635e40b58009000201bc364400181d6001406f8047197601b4035800100b501be378800b1af201a48da80ba80d700140058d79038e35f476680df008e32ec83880751b123c248dd8d8a80b703ac00280df0192011c65d80570ef61b2403a83dd1cf900260058d79000a037c06480471976015c6c381cf0012361408281011b1e35f40b2806b1b020cec4a882631b9a364c02d8d7e80d7002401c8d84801301c40238cbb0012099c12d80b71afe082c6c04009800a037c0238cbb00ae002c6bc8d87039e0024878910f21ca1dec3648071019201cc6c480a51b020cec4a8833900de01ac05e8eb4814b01c40238cbb014a00d46bf80b984160014063824e814b002c6bc8d87039e011c65d8057000a037c00486ba80e7) (q (ReplayFast.packedGroup 6 0x2f8433d85671202157c2b48bdb029a1c8418390930e4e18cc64e80dd123a03dc852430780161a64ab3839901ee3274852891c829b053400586990d2e2f64087855f17b615a434a8bdd01aa2f842b389010cca184431986af01ba0e740fc89d70a3215f43e187a50fb642042818b81028e22041a585b11d01053634b869917b2043c2af821317be03545f09093264e0e5c64c8c9f0c92327425986970d322f64087869517ba159c1f38c9b0b4e325c806814d04e9084e00586970d322f64087869517ba03545f0867b0ace24040e593c10c4e04845c08ad30716559c11e824d062a325c900866081ab002c34b869917b21a545ee810f0426189c183866d0be610dc480856901a90c1e00586990d2a2f74087869717b2084c48081210ace0e3406ad08501aa16c444d42138d322f7c2dd80d482830d645c040d58d2e1a645ec810f0abe2f6c28b84bc80cb14445eb4063860e41ea02fc6990aee13645ea891d09660f2c1e18cac803f27bc2af89f6803b04148ad401ba2860552008c213198d002e06a8065003600446bd800b0a660d442c18141003e0d4c687400b81aa01946bd801d00c6427c347866f0016017c1c18851098220eca0a87a6907703540328d7b2086002c4348693213e211418d886300c34dec391882480bf03540328d7b2b15002e06a80651af6018402f801b002204ec005435181aa01942998d7b06a10f6609d84f286a35644032806300c2213449084c106ba0d5c45088df1af219f47528351125e043c18c8eaa878b0fc47c9401d8022007411a417999fe05e474740c387b23a4474b406580ca004400d8d8702763bcc1e280110036361c09d806300c2561475284270186142c2798d488187018c03080c306960dcc03283111b0e360a1e2c0110036361c09d8d8710ca019403180611d760e641a5958c873f05ac0b38d2081a70e7c1e240c39b0e030a068c6652545030e47c883e80cb019406988b10186004400d813b0a1623e475d839d10ca20ec1b995852b2e3a946c140c381a2030c2c482009163034c45881fd01a922c6030805f032a426c06a483f9a9a22c2069c06100be006c00880d3107e04ec005886481a7034c41fcd5901a9034e47c80d30186018c030805f0036004409d8d691a9a0d4c005828d015a20fc428884d20da14943b44d698036004409d8d892b21019647c806300be019406a8d691b1222c4146805f0aae018c03094591b02109c27b4d8980be155c03180611a9a0a346c084f7084e56126c0c01d20dd35a603280d5003600446b4813a9a9b0d8441d4065aafe018402f8d4d00ca14ec0cc40659a9a0194030805f0a8a002c6c4884c9a9b018402f8d4d1b0221342a0800a9b03019402f8d811b13007c0384d818a823536030805f03fa0652687c06500be3dec7388e6b07e2337a47cc35f04a235341aa8d0f1b0223e26c3c0d503fa018402f8d5921360652300c601258d36163d892dc9b072194431938910d136061ca95889a1f343c12f8e9e875f0a841d74d7f877e4d8c6bed38f263535ee29c8d589af3030c03186210622174c29c94fc9ad314d46acc06100be07f40cd4d498a3e14444284d3d824e0bba693c79b0c0a16cc90c4d198c16449a687c05f1d3e095467cc2591a4d33a619a83331d451dee3bd8f8c99930efc65dc4c125c1322e2fe86130c992eee2d98596940b1f2c3ea87570e6a1d340344981877a0284247878892df0ef43c349518b7216dc575410d821a35c4ac08ff0927b146c5a0410da2a604346b4491d923a2f542498bde923b123c24a8be684af173412b490b81f6064c31484f890ff0d844dc46078c0e21fa457d11f07ab0f54abc483190623aba456c8ad036e06d472248ad800206cc6e748979812171c5f048398b9617141ac8b9c90633ab40dc81b31b5d207e39a8578903b0284000481ba15e093a0d2c3ef0349205e7f38ff507d63ff240ac9630266186a404cdff1fda11247ed48018aa611f4aa5455188421542269c67907b71354269802c84170f6c1058da908963b3a3fdc50b2665046608c93088eef075c2c544158d2e4dfa12bc7d10eee1f742cd841504ae16b23fcc67d02611fa61428c008f73182c82c47ad896219823d4c6930d32302a3c8d01118fe1434636478f8d32546a3c6c09526690ae67a88ddb05723d6237fc2270dfd1e062c6858f0b810f6619b83d88eff14942918b408ef70cdc75c476b8cc203fca9747698002398c15c8e648e83143c620473f817604cc4c7473b8e76144c28889d28e77272428f8bb48e6f393c000472d8b66321a394cb2706ae26fa393ccf90d611c8608284ba85bf519c619851913e90b6e16f82da8e3f12ac331845f01ee1c5a38dc3c3276604020d6c1ad260213ca38bc45f25ca116a38ac60d0c162d52389c0bd087d1c3e867870d8b6e1942381c07b05191bfe2dc859a8dfb145437cc4c501351bce2db83dd0f961f4c3c9877906764f3480146f1a5724b1236ec6dd1009029e05390eb21e91bb629192c485830b046e881b31b7d107e009841e8dd7101c1f68cda8dd3424469e812b15191b9e010813a8dcb00a400c81428dc7068426182c78f720b1a118c1a104611b86528813317091b7e07092b2817302e40998a028dbb1e5c962464b8c9604ac719464b941604cc4c840a5814a288a323d1af0fd519163228f2f0c8e3cfa322c64b0c8a) (ReplayFast.packedGroup 6 0x2d1c08782290bc521961888ce090c7017c5ec8b2b14c6183426193ac90a30d841ac89c4907712ac2c5842b01ea461438b801920a9207e30685ff16851b8e02f85918ffa201c9db436586ca3084302884486cb0d9433d859118522f7c41d868f103e142c5ce8a7503421b8c19a94b290772f7c5a289f3063a04bc114832f27be1d2a2c8c36500ca017c3028591063a1304810481f90e619ec8098389264e530406b80c526163984ad6471b84521bc619787490fa249da2f1c6f105091646302867b00be2f6459584c30b22275c34790130a162f6c1fcc81310324ffc3d887c707720fe22c8c229208621cc28585b1280e49643cd454d903e32f21b2c3651842308c2e2860500be2cf411493ef06810d96002836489bb17145ef436586ca13746158c3d09860c745a3822900be53c226ec365060e30a42618b4514ea08a40d081330a9a4dcc1424369963208a445f8a7f09ba0a121b2cbdf060e2f821a8d21b2af108665ce85c5173d019610c806510a20d446098c0f17aa30342ff8365172622042d8886286cb130c18e805f10760da43f386110bc61d6c686909286a3019410c885106a2306c2c88bd686a3002c032821910a20d441b2892510ca220484f93270b62142c32b871b19c202e4537486586a20d941e1860b00be2e5c241c4c10b750d961e1860b0cf64f041b28ae910ca2e6c440909f0b62142c241822516852196261805f0b75214633d80d58c4e048442880d4903f207c3ea485185e2086c426c8011c1520ee18f91ec8f4f16e49bc849e8b770c7c97093e91c850d465ec836517b903568ef80d511e9019610c8065181e2f54606831d0986305c1a88c1306d21844993950486d3017c3f387e52ae20a8459d4351982e130c0e58b9304d2201428893b680cb0864032860b06a2306c61594ed08390d461b483510b23307c2c89327172a0c7c262805f0fce1f944538b3c8b23307c3088551898a3b821a8c05f09860d4461c8ee10c224c9c5cf8b47063e4d644534415863e2e7a1b4c1cb06d2521461143698396189c305805f0786130c1a88b9f063e390c2d8923912a10d461e1860b08390b2e21084c3078615449d492e10f360da49cb406597c22f645eb83c30c16019210cc2190596304c60a848d16750b2e10c82cb06a2306ca768c27281638ea1a8c219059610542c8836506a1164610c8c510596307ca0484c300be3a1c94e441597ba2f5c5ec8365a81624ca165c21918a2017c1658c0f17aa20ec60642cb84320b2c60d8bd7183e0d46210923705422cf2165c21918a20f0c428841d1879086616588650432308430588448433182c10c83c306a230a45dd87d30f3a410c28593a886a30f0c305859104310b2e1658bd4843300141a8860b06ca086460d805f063a131481042198432182c002819f10a20f0c61485970f961ec4a444365800a2f5c5ec841517bd08662dd884d04310d4e01394ae85970b2c5eb406580ca4ffa10cc00504320d4660b8c15060e303210cc2190c160d4425f805f0f4d0d461a98bd685970f0c1a88bde8433086416583650b75219660a8c0d0c0a16cc431cb3b14d620fe114813305dd0d9623e843b003200ac1b28c1b17ae2cf453680b3046a192605081a125990d96305805f107e30a4a76905717750b2e1658c17182a30342e283078c0a017c2888f868597086481a805f060e182c02f864905961754002860b0796017c261885117be098478983651f6121461e1835085971754002860b00be0a642f8885118421a743ff93810e6a1f4493b821f203a2cf49908ae3051e0bec329844b059521462ea800507960f0c7ef8feb203a169c7cb44158786105210cc219109a16ee60a8b3b0c1216ea426c05f060e182c41f8c21108b2cf42ddc05f0b7520fe30583c30b233a1c9ff42198432017c2c88c0f17aa30546068b3b0c1220ee26187a7863a40822c8c3cb00be0c1c305805f000a17542c8864998422cf42ddc7ff0fa2561a2c8c05f09860f0c7d88f1306a60d961b48e4286a70f0c20e8be0843308641a9867b21264a1c31982ae86a7017c1a98c17181a2cec28883b286a7086402f83070c16175400283cb06ca0d4c5eb8b3d034202847898f1d1b7e11149888f2086cb182c1e580050baa29b41a9c4c307863f34789835100be2f7c1b28e4286a3017c9c04307983630a4a76938084330bc4157821b0432457a14ec435236e17da11ed4ef1845084e0059186821f390461140d58b1a164202fc6990d2e043c5ec805f0abe2f6a02fc6990d2a2f74087805f01aa2f840e5814081ab002c34c869517ba043c02f81cb17021a5c5ec8627120219ec9e090930ace2b4c1c5838d047a09348428661194e1bd41388c8880bf035408786990cce017c33d8b2b14c6079c4eb813117ae04cc92a879f0e9a4ba202fc699021e017c5ef8be10a2e084c1c4814084271a64087869517ba1a5c5ec82130d6219b4495421381aa079434d86110b760a749c5414d8d8a51b4327405f8d322f7c5ea805f060e2f8410985170299084e087869912be084c5c04307821e19ec849861126c24ccc3e286c52816049202fc699021e0e245c086ad04264d8434c810f07122e0410986ad17aa2f7c33293330f861e94840805f13ad084e34c835917c1053630885bb271649bc092405f8262017c5eb40d58016084c34b869917b2043c34a8bdd01aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d140a6c22905dd007e6a680650b8a564c34f8605029a298c84f8389264e220428594b50c2216c402f869d0ffe1d34362864f05f60e740f290491e9a007c5ed8b4102563566114828494c7564c4e28b9900be20643e390430a1642aa0a6c05f14e2294c84f8389264e220428586110b62298c417932d03ca05326a6c065193617126a4c12b05dd3486187830901b924962af89249a1f0e24993811b073917162e28ce38246017c34e874d17be0c745a28229065e001472445c58246017c3ff87d10b8a30bc93b45c586b201940918ce31a1e171402f87ff0d8a0d7c6908389264e18442428e8305f6111c1ce81f903fa35246ac80dd0c663534574848d1559356601180132586230449292a5046a4b2448f4d4d87120e7499382f70baa568c1a54d4992022cac06e93f10c662f72690c5c500be1ffc3e8869d0e9a2e0458c8229117e0a1453f83b9024e512a687c05f0ffe1f44ac38a4099c7338c6f58c3c99c7017c3028ce30d3a1d3468789f5025630bc1428be09a1f017c3e488050ffe1f442e295772b0e26c2686c3611389340e36c86b099c729dc1b0898299c31f2c3eb957099a329dc4c1852d14e1332e00d834a994f0a849c94c9f81e221920b1c16b02c6338a393c1d302b117ee1cc87268897084c2fd4445841605ac008c0111a0611142258cca993b0e240438920993714cc8214c9984522ab264bd2d905193226149828f0092474a628c325294930be1148b46985304cc9f14c1f83ce3d3260ac56309051e3607b80b08017002c3c644d38016134a1edc00b07b51e0600587808e4f002c39345c180161702185c00b06150ce6005833885a3002c16842ab80160aaa609c00b27a902d600580b48223002c0884c0f8016439a08dc00b02352f5e005904e94d7002c709493380163382497c00b19a124860059566923b002caba48f98016487a46fc00b1be121a6005901890cb002ca98486380164ce2403c00b24d11e9e005920a8b77002c90044dd8016413224fc00b23a9120e005908481bb002c06e402d801600b21b2c00b201d0c1e1e189e8824718343028b4480cb048c1b2806514da0c1c241860d1679120e33d93c115c616e4113859906aa2e5459e81cb140a307a032c12306ca19ec9e0830700ca157c4038483103e127c26e800b1102427c99384b910c51376260805f09ba16e418e822721f91376260805f145e2b049f381330f2a495224fca71185e2b9c5a08a052641120e260880700ca048c1b2855f0cf64f0418384830a1a13740058881213e4c9c2d8853d0cae338448f849f1259137640384dd0b75120e26e8c2f18222b9c3d38482900f01940918365039622840b890430a1616ee260830700be16ec18e835525c20f0c5c945bb82460d9433d93c1060e017c10285bb1581120e02f94c509062e621b2c12300ca017c1b288691142307c2ff855f0ffa201c432486980ca048c1b288a10abe0c1c4348c33187229dc09992550f361e543cf87330eae1d340348b4690d351d443448a18c4e10d40b2892b043619b4178812086cb0c1c0328365181a182c2af81d5100a21966119475276d0d9643288a128ea2d44371823d06ca2d1a450c3cb02460194313855f28ea14ec0b8883f0dc6305c11e8b4714ee02846fc483fa62250c405841718c1a05c226ec60b0bfe304a20ac3c308390d96306805f28ed048e0328365024630842af8b3d082a123460f44159842017c26e93808247048c183841514ea2d1430688730b6220fa20ac06502460d942af830700be181482188730a1616c420a87fd0f32237c450925502664fc453948df8ace237c1dc907291bf10d4a2f907a91434d945204415968220fc53843658246017c43283651842303460e86052926410c285914886cb048c02f904310e6142c2d88365182a181426093ad14d50d9630583c329564ea2091c30700ca017c4508365184630f4302855f186651d426087c9253a1f041dc857b090e41ec61c8b470542048c3089327082a3aaa1b2c36518421444002805f1f0e18345a248a191423084611836590ca0d92450c3cb10ca12cc4508c17187a08f461984930a7651d47f148a190ca017c1b28c1504c21444305947686cb51d41b248658abe01921b2c6050b8a017c7c3430780ca2f5c183867b06ca4f04569855f17b6298c59581330b4b4c843e9879d24a90d96183867b17ae019402f8bdf0c0a4ca41b28bd50abe2cac11493f120b22f7426ec3b920f621d42b3945c86cb19ec994855f17b64d841e18605247a1f04999430797ae019402f8be1060e157c5ed83591702072c5ee85ff0b6a053a183cbe117ae2f7c26e8306821f16949a8406580ca0d9408788df10ca228460d8a6d172a236626288d8914321940328365021e228446fc00b039622041c49327296a18bc32a8657073a548449b48a18cf64f044508b9706aa2b92450c8a106aa130c33d93c111b228ba450c67b2782294c4508ac0916322c41aa8357133522c6560835d1389228658c92dd294e4c82432c00b06ca043c33d93c112022b4c1aa8b811102427c993833910c7195c670853c8767130c097861b280d043e1b2810f1846002c491836106b20d7c4f58b9510ca2b8a087c06506ca043ca3a850b0956162c0fe8472821f017c0878c2b07662cfa087c863021e0d941ac85e3039621a640f86e28bc72c6430686e2821f) (ReplayFast.packedGroup 6 0x38ce28a851d143538be0968e269c5b16dc713c3bf27664d1270ec61f187d385e1508b609c27123c62a4df985da18e26f9c699245937c61df94a126c537ae8319384916f1ffc3e888b698774ecc5dd4c37986e30ea1a8c7cd0fc60d4488f4ddd8b2621926edc5171f0d374688d80ad095a162a6e7c2f70d61339e1df841c821f14440874bdd898a4f9a268cc130cc10ade15b8ce683eb14d427c81f512162f720fac53509e606740cc84d103ea056a6e6c6951c85372e28d89e89b8f146c4c14dbf97ca124c5f7473f963a4b1458f44518142114205dc73f01762822228c49108a1322e24a8c8a9b77007c6124db785d2093a6d4c3a507c9367609384bf09ed25462da89508bdf145c2f74d9b88fa3c1a5ddc6051775365e26794e0868b1a641a24d958d2a46f20bfc69902fd097634b825c86170c8c18544a38d2a128a170c4430409002617080089b273ea472f4d9185023a12673c0e919cd1dfe3bf9538920317fca0746bb8c0a1aea3bfd53b0efe14ac5ad443d8f0a240421e4d8f877e0ef44fc4d8d877e0ef45f24d8b8a3614446124d798d2a23c46bc4d8986c2271a5c5c6990d2a2e2a6c3c4c50689077e9b681df0335360e0998ee29b0307f40ce4d1f833a044c0cd494b86362e3238ccd1f052913b6276871912963b6a56dc6990d2a2b6a31bc311052e0a54ab08636920b24144e34d7b8c1a17fc5914a498bfe29226bcc6930d2a2f326b4c359155135960508ddc94c70c7c5314d5792423f0265fceb1197e355c2008d64867314d419c4d6386b22b026a6c13f0001343618e881499a31a0c0204c418d06172c0204c39848a53f2617c3911e05309e33a827a92bf0e3c317895e836306c40ca4bdd833a42dc2c54bd981ae031418b46538a22194a5a1c24501b92cfe25884a923c52bc634c8bf68c8f0e1c3234a73849254b4186865e94df12bc25380dc93db4f5c25593a70e3d24b62e5801e90b711dc32e4267828a2bc41338127028e216a492c6e30e2d17a61888d3f0b62198c91c84790bd1240623e8784918325241a548bd80560aba10dc21b0bed22260cb819b008a40ba43ec4b5223a04141ce48218a6a2a1a40fc1950c5213da3c2c4cd1a251cbe241865e8e27031406485708dc70314a4d4679899a19e2334c04509ed194e28b8af68c8f05441a5449f893e19721b2c36509e613c41e385c086cb133c1b285c1079213e230dc57303ba156a2f4c4b101b9178e44484f2889f133422745c583c603722a7c485264d14b6187839c889f50748d14449870e03721b7c4c10266186c27041ad86b251fa020c01f00be01046208b9f17c206b45a3860d102501061ac8041200e178a108c60d288901060208b8114a6007c5d082111a1a0d7c0fe806515822e5c188946f046108465ca805f063a04cc58c860d0452084219cc1fd245d010600f805f0082310461e8b9f17c2181410cc813035b0ddc4104065899a0192020c04106b20862032c1fd0a6a06b42c5855b128610d49d0404180ca0d6400f8ba1173a181402083731a1a0ce41b4d00726a50ce65ce805f03fa14d42c5839d090e0bec3294041973a181402041d18342191a0a0c2a103a1019600f8065290a05041ac805f173a0864302869d0ffe1d343e8836880cb310461e8b9f17c2181402cc6171b9501064088ba0803f019400f80410cf6564c9e08c9b0672072c84f8389264e2204a5a8dc50c5e195c32a839d03ae41243d384cd0db6156c1b7859308c60f24432805927d50dbe389948c8673007c02080650cf64f04ac988b0854b04841c5838d0c4e0b341ca8a6a8083010400f806517c22d1c3068a77185e0c74152833918720a8450285990b62254491c8611255a55c40d087e518561334a11433994ee2f840e588a1173e236461542cd862a425a152cbe1063a29dc5a3860d182e02841528c390c4e0b3461584cd28461cc43c2847b059e0a6417d91df0cc2106c22742cd83962e7c46c8be0854b0c74050860d05420b34152872f06de1f5c0cf81a10bd230ac20d92b6854b18343ad875d0f9e1ccc3f0859d08f611242f4406986ae27d2020c01f0082183440f81cb27e5010600f806500be0ce4020852d0396153c40987ff0f921ff43ab8733100a421c152866900d24b0c2e2406980d2309a334c8c1167e171645382df276d0a964808bd9114e0a922a7c01f039629cc520887d14de08a42da88a719a25362296c04100ca05041ac852c8743106c1d0452d80be2e5c58c84cd09930c7427e42a597b6275c29686e28083007c02f85c5124a072c9938611125a068440987ff068a1ec43ab87d10cd2153c1b7808f008208a4a6d4041917a2d0c1528e250b6a165c26480410b3124b600f93270c22072c02f8a411ac629ca492cd4d0b8b007c0a081cb17ba16d49f88b2a8673007c2e2892d124a0ce2496c3590abe2e5a2e2c9ed003e35a40e5833910fa38f4460891f0b8a24b26b4c9ed1a9b4fcc02f831d04521314a6a4a6385424d9a2e2c1a1098a17124f6c901003e050419cc339264d229e2b38569090624ca3dbc543247d17163db88a6803f007c03285c52b2627b41ab89f293db007c03285c52b26017c3028a631a9a0c6c40987b113ae4b744f684cd09fa26c26a6c357003d298e00f80650b8a564c1ab898282db02640b68cc2803f007c03285c52b2629d44f98b9d024604ac44085b117be)) (q (ReplayFast.packedGroup 6 0x3e9a7d4c6991bb53e9e564852b15813e8e0fe8ee69f2f03f40428629010214d47cb4f9d8aca30527cbc13909f13e561ce81e30ae939de0fb8e769f1f19842c587771f1b07fc0884e1b9042386c23b84b701fe07f429a936c8f0702f421e44518f2e1e0c3e493530cca017c26f8b63151a11446244f8b8d064bfa7c4d21728f53e16024828c9f074a1c705955507391fce1cd87f3051a063427947f38736462c146419d8fe61b7a0ccc19d0332074c0ad4f81886a24ac15f8eb71eff11e438b4f7d87ba30827bdcbe717fe40245ef4f778c16183458d4f598c161834557441595fe10545794f5795fe4c845b143bb877621c27a9c353215d0e4633f80d70722340a7a8c5db0cbd3d3e06294649dc707ac988858a824b2abc55c8125156933866708cbc87473b8c558400f8746003c2a44f49980214345fa4f458c6618c406e4e11863e3842087caaf021e2ac21adc35b16393d0e2ff90209e8308949d14e258342389268cc3c31a313aae2628eaa9e7f145c28f89b89e6f194c584850d15f9298e3018a6296631a5c34c8b309e632acc96e8aaa9e5f318c1e18c4e9ae3125412e4d4b8a7a427a679cd4b1ae233ca4eec6970d322772791d5590e2d13463138edf14de1342617c67f185d3c7e1df801e89cb13042724f1da97e1ff278cd0af1b9d3c5e086801e9e1f0f7475c4eaf80fe50d211eceaf047913d627a8ea49e1b090c12288c0930316dc4c04f0b8ce6163496b4e8f8cfe44f41a745d196c2311c0508a8a8b7f17442df80009b9f093c13a8dce9a6f14648554291a7921e3487980b101660a440638017049d2fe634c86951809232e80f82370d6123260ee81ae918734dc74748bb8aca23e2189c3131df50b2e5fc8def1192230c46888bb0596232a40bc1110be9084e40b817082df084c0b7802c8e071c0c06e438f8cfe0e3c8924beb8d261a643328beb02022fda784c68328e93c1e24282be9e0b18345924b358c0a183459a4f03a44a2eea780c6970d32147c4ee4e938c0a3a4a77fc60b0c1a2d3a77ec9431a293beea9a87ac9df31a4c34b8c7a82030f0c9c881009deb036c1274161813205846614ef38c1a18145bd46b7a4a61ada753c3e11d4e3ad60158eb49dd714dc3104307860e27aa770c82305253a8e306860516dd353e6a78ee11d45353e7e38d4f07f63f2a773d53726d93b0e0c68ec29dc3101c1f68d509db718143068a4a9d9f4e742304ecd82b60652761d1550b153afe634861f18e13aeea958c0a9d7316a492885989c2f31a470b8bf49d673acc30f937690f31ffc9d7929d0fa221e274bc58d02df05bc74b4eb7818e032431e4eb58b1a3a92759cc6f0c2631aa6b9cd7307e610346b54d739ae60fec7f94eb18d26440267acc6f0c122d8a40bc7150a4a2d2a0d2c1a5285633d47f283f31fbd06960d288169697182c3068b4a834b06947f183f51fb933d61ff83ed1fe100ce67a80329b6f18143058c5485270a5c6db829285e717e417985f29d5f0ef41df8c469d2340147484ead80f654ca396c5b50e5938ee0688f869a4b34940888e808b97172c71d46b98c161ae26aacfd51aaa0fdc7e8478592861e12753c3e923ce0f8406d821a9d4b54f42f94439805210e2751cd5507e23f4274fc6970d322fea74ecee712a614344b34e99850e0a52460c2af000510e621c8e88850f0a1c13e88c107393a5e21985f89d2b1814305860d16a53a4e30689bc9d17000c5ba484f9d860fac7654445812e02444278445123d37fe24a8dfe9d0f467c4074e85877a0efc5a54c43877a0efc6214e718b8e2dea390c40b0e4137fe6ff826b04be3d226ffcd2d04aa34e26afc3f11ed534ee7428d3a9abb3a1c6ff4d5b88ee12da208c3bf1411102e06d80c9062d10166af8d5d082210142058d5a9c6739c471983f108063f3a738cfc91a9e0fdc7e34cff9d1633fa6bacf811cd60fc47384d7188060fdc7dd4cdf9e8a337a6afcd5d1abe101c1ff8d709abf357c2068fe49adf545c5b08527137d35766ae8d6f0802100c6ba4d6f9ade10247fe4e91987a305c2498c329d1f27cc4f4849313dd3a3620d844c9d173b4c2018ec29c6735441f58d528897386c2254d379c66286424889fa89eb13d421d4cf5866e20ce67a88331a6d38ee2e38a229a6f435467b42df9a6e0b7a1e2c3c51a5132fe28d8e3a986f32fc61b4e33891e12544fe4d37a8ce38ca69acd3707da34d2743c3371209112e25b8479181e033c2254e859d0a34e42038f929d0b10341ff8d348007000c2fa42f385e60aba740c5f50bee025c1094d5d9fce3f8c2078d5c9c5f38bc4ca4e7d80a60f42717cab7145238bc5584e7783fe23e269dcd3b1f2a100c7cf4e659cca34e41f98d369ccb0fec2068f989cbb397469d4e619cc20cdc1998eb69cc3495c7c54d459a763e6c1fb8f9e876f3df41f88f7e873f49f41db4179873e05e2019c0331a89397e7f38d751f12100c3598ffc9cbb3e541f88f9a9c3b031c70e4e4fa21241a485d84ba9c3b035c100427184e209ac12f8f429a5334ac69683eb1a5135166a28d3887ab0f5465e4d459a6a0fac69b43c584be00ce019840307ee3e42019c3c51f3100c60198031000133ce6a283eb1a8d32fe6798e1c821b32fc0864e4582d633d4419c40307e23b1a0bac17502d620ca704ce090806103c6fd4e099c1210246fb4e418a3a26fa71dc51d1351) (q (ReplayFast.packedGroup 6 0x343498557067a2d022abc6930c16255a18bc52b19a1043e2da810f1b6a0c5c5ab841d84524a5a18bc10f1b6a4a5c1148b4904270ef4685410f821e3a549a9410f821e4d4a0d2c36113f5043e188800d207a371c082d5ad1fb5003634181a50426003420e810f07124c9c77782ed062e041407e88210bbe007c1e591b90219043e20e800d042607f4087882108ee155c7ca8bd90ae9155e29a878510d512a69a993ed252d043e006810e883b003410981a5083a0e242b293271dde305432b8659062a008c0098021004a02041e78d991e2d10760d28213001a1074087c35f0b6a08140878a3b15be4fb46c58d0d15fd043e7ac8693288a043a20ec1fd104214d4254888902a23f644a18574801b084c0d285b5083a1b1c00683890aca157c46493270a9e3bbc500861105f60c2406e89091d2a1fc4469893f122622443248958801b0694109841d0aae16d42e7850b1fe60032363c78d1585173e74a88388aaf07f4410853508ee218c0cd855702a21e142ba441d842606942da83112b5a3bbc1b983890b9e2b0c36383cb102210746248ce7183110766c59019149e324420e8b62992308a40508dd49587341c8ff8fcc949f293c53c88438de622fa41ccf87252e0cb45f546c782e22d2c158c3bf0d8d084e10982b11d2a20e42af835f06c225ec4cc89a1098a0d1241cc5b52a9a1a4c1af8361132a26744d3822920b60ef44cd42b184260694158883889930e3c06e42b186c2157c4ee83891402153c2b285b505620e3c06e891b1086212c03a84c885633a541584a0183fe14b2441cd87136d0b2e1dc929285631ff43e782b11a3226ccac389fc85632824ac389b48427069441c855f264e072c308821306be0d849b5899913422674712897a8427069441c895f0aca072c1c482b1264e157c341831104260e740f585851cee11cc16548398b6a20e4814903d06c2220c34993532a2a255e11493a2910727dc4e0899314020f7411483bd014237548dd8dd6907316d481e868307961504239836126a604fc37489f71b1e39b2183cd8f060d0e3e1c4867f264e18cc122838f1995173e410853509523bf42ba421386220e242b2854f12be0e740ff8585123601d41a141a5834a084c41c42918a4a33420d2c1a5269e084c34185d7052214d4771835f06b235a45618a2b0a5f08a40508dde8523069410986830bae0d7c1ac8aa9158a2b0c1148ca51a3106960d281b58a3633420d2c1a504261a0c2ea8291036a20844ab8d5a836b1a0c2ea8e9506c23e1c6488359120906960da850b04261a0c2ea8cd1079614bc292845112ae356c8dc81a488a30d644e441b584261a0c2ea829108a2372c0fe855f0426334474a85cf119206d22e7c5cf1f0e201434b869911062fb20dac3cb04c237ec79a8f691e2606d41148a4a9b97084c34185d5027e372c7b9832d1cf1372e341854088a33a549a98cd10d0e201459f8dcb203211426e5c88318912cfe1ac8fbe92af01ec187829690c703fc25b4415861e0c2404380dc803300ac014801910c5084e6208213082a18b44ab934f010e2cfc2b28482967f07f43bb49578622021c73b87778d5e0e7220acdcb269e084c34185db0eee142c29a84148eef2cfc32c8777090a255a59fc1fd073a162c04382f9167e22226e5c311042618446e58eef05f255f26e5cf8b1b8e3ac2109c6830426372c043902a9b97084c341934f03fa372c29a88210952222404381e11ea1372e1098dca9fcf0954102441586be10526e5c68300820d7c28d841484270c44109904b073a25be2c3866084270c444b781fd1dde0dcc41f87ad1b96142c10990371fcd084e34180410a4a084c4088b6317ee415611490538d324e8a6e5c3111dde0dcc8848dcb0a6a078c93a88071bde4fe26e5cdcb06b24146594904f86b208a45c88bb714c2413618e836e9b974d4c6e3c3591eed25be7c5869306221a0c330848700824134a8a8dcb12de371a826cf8b207a4d4a1a1c4f30bc60d0c278504b8f5a19842548c9c8873133421c4d9b8ce6366a37ec6970df941161c4938c854b3b7c1524d7f8b8e35fa485c18d1215038e0e280e2a07b0d846d0503b83f20e7281bc4cd062219842c1878509e540d63068a44a05b0c6c18e8abea057158c2b28f5189063d423c1c3c3267d1ade26686b70f0540a64308d07016248eca79501f87363e3a303c6170c0d40661e183bd1b750d6e990835a882b3d6420a8f5926a5255e331808709050c961928956a0231e3498886629b4318346d046c78a4a1b1a807c4770b154026925923b0b82150a5f8c6990d2a2fc2802c4c10d8102e627392b1025e02e44c44c27900217ca3b7c673184d0ac63b782b1004e51c221ec27f03350e9e68a923f24960e9c21e4ff3861e356c5434f8983ee56aa6c9c4cd1b25372628b851b186906a62668f890cf100360fe858b08ee12dc07f81a9001a0a32276c8311b922314a3184ec9fdb074c1a547838f0648ea7f5c34b064209227f3c58b1fcb12a47ca4fdb8ae6556424286609fb314d44108d1522ad3f562a18d149fa70724146438f8cda19d41c4838f1a0509ee2aa827a9f9b07f4146800d032907260e4839c9b27364ca3d4dc78a3e371a6e5c51f1b953f2e1af89a69f8f0e741a581fd03ee05527dfd35317a12e1e34b8699170d0ace2a582b29f6f146c5714fb186be52027d3c35f06b2) (ReplayFast.packedGroup 6 0x139a448d0ef0e2d14462888fb690170f747b747f1873a063c0c48075193e0d3a3b8c3bf10291cfe10f92968ddb0d847e542338046004c119463f8b6a4d4a1e3c0d701b218fa1cfc3c725e610cc1cf46c7a53204840f18a6e81a33e1c94b832d01a11afe01383210486470a35dc04907a11a8e78385f285ff2f641ce40d381a60bfc35f87708ca70d7c329452b80564e52291c38d071629aa05bcc4106b202da0d6cf451cdd043e21a8d14816f06b480381ad016e14ac0878b871f0d043e0d68523016e14ac35d810f203624b2295c10f0c1a053c6bd8b21162e228418e8b1f0dfa334205bc1ad016e2f1c5c883171f51148e0d685230a562e1c94b87fd0f3208a4196873e8a5718345908b17163a28f458f81330dda36143ca45238a4614ac35146bb97163e1a351cf870d32199437092a3170914ae6bd86050d36043c4508b8d176629746c184c1063a4b4a291c0b717221a647c383178c1a2ca20dac4351fa906b60da80b70a4606d4087852b010e06b40fe8535104211dc46784ad062e1594351834911110c5e05b83168d4715944908685882a3bba18bc14f167e38a459441ad810e0c5c5c380b7021e3e2c44681ac8a570c5c5c380b7035a043c715888d20a1149629a88212742345218bc1b5016e0c5c291c8910bfe35e47c34369882a0e7218bc10f086a157c7c58b291742146c82785351a290a463639020836714d42c540b786b202dc1b480b70c1a06cc18b8b208367183405b814f0d0e200c80a8b210d42509c83b8611090e4f7205bc1b506b206cc05b810f05222b2c9a781fd0a6a48bca34939a852306cc35186bb26a506ce08780b70d2606cc9a781fd0a6a48bc0d641b3821e021c349862b035b053c7c340b7852206b40d980b688a318347a041b38a56148c7d840b7816e0a440d98686852306b4087934f0a560a449cd8cd10c0a149446d8686852307f434184ab245e142c80b8611122506b63f881ad021e1fc434283610a1612ac543829108a11fc63f883591af64d4a351c10f0d0e201418884ab27ba1844351835106e63bbca2b41ad8d0606b23f8c0b70fe21a0c0d981ad0d0d06ce40687c7100a1ecc3cb869328220d640d947f1810e043c3158685836a1a1235ac31d045204cc19746858d0e201405b8359029e21fa315c311095619847c78611076a142ca3786a28a570d6472540b786b202dc0a781b526a5053e3028f04816f043c05b934f029e0d6c1ac8d7b0d090d6e2558817150e18442859016816f0d640a780b719a235ec34987ff1f0e1f442958bc1026a32f205bc311021e1a7c34184ab102e15843088efb0e2e10b405b8fc11dde0e741ad84730d0e20141a8945686b71334340844f051a1fcc35a414f86b2043c31586830fe23ec434994270c1a053c1ad87d110163e9c343435b821e24b41ad8ac48c570d64087869f062218ac349868312b218343ff8f870fa224b4a3f4959821e1a7c188862b19a21a4c58b8b21063a14ac34388050e4612fc918894b83ba3f6a315c087102e15841da862b1cf524fe114893b86360dba496c25b0772165a489d3dd17c50f662a183d8919f12ac80f922e912323c45e6488d8956189c94c85650ac60b3418680dc90ff1f2494a8229166121ae2558063886a018a41cc7ab0979205e25585611c7a0b343308717085a120a0d9ca3d16422c7458f85230dda52240d9857c8fe310d42ed871e876b07dc7c6410f86b2043c3f8800d174a087c5c98dc7285d043e2da810e834b281465e410f8fe2003410f81a506b2371c5c1859905de1f2c09383b5021d1fc6620860b001a087c0da92968f1f01448d2813a8f130c744a543d58c220f523c2cd1f26111b763398c268d8f0c9c9d145cf82661b74343452f8142375a1dac6c1097e55b2180c01f183104966c68bd4821f29540998ba2801b043c00686830a5e16d42e793270c220d7c7ac83b50d8e175c0928699194a08a455541258ffa1f243e787ef06020492363d3270c4e2b6c6ed43b586be0ed427d8ad88b9f043c00685b51b8e0d7c1ac8aa904523e9c94b452f821e0034341852f03e23a541af84a90a2e173a342cfa726a514be087800d0d0616d41af8f590952173c295852e8c930c04558452f8bb62ab45178ae1202214ba2e7c3b51616107e3e8933085e3035c1788816876b50cc2cc417186b2270a087c171021e084e28d801e834b0d646c44171821e24b408781711d2a4a5c11481a516a64e2c40281d516590696109801e82e305c40878311003e06941c490a90739069600f82131b8e0692109c60b042505c60068171076a2d3c7148c4c876b05c40068eff083a2dbc3c78b3282e305c4087800d06220ed449d893328490ed600f800d077a107c49983b4883f0244467888d083e32421dac3bd27c24ff411480a1117e1e24243929906b22f045028b88834b4f0c94b4171801a069474a81710b9e4a5c1148361137a26bc1d7c699013d06960878311034a0ebc1c483b507390ebe81e83ae8b9f4a5c1b0822913650ebe94b822928e50696087800d1dfe511c99381cb0c22007c1d783bd03490ebe1d783611372285c4ef8a050b2d0ebe54a8a67075e291a0b8d297045221fa087c10f0d0a05c22abc229191905c60b8800d021e145c6da8b730452414c6014171821e155c2e7852b0d262cec0b889568b9f155c087800d0a3630422abc10f0a2e)))) (q (q (ReplayFast.packedGroup 6 0x25c1098fd884f3004c0118235001a38ac96189090b2103463498956816b02d402d8013004608d4715800c816b016c06780cb0799016e02d80b50c1a09e405a860d0bfe034402d85b5037651441b08da11d2618ac4dd40b5816a0ac402d82b4816b016c2da82b10a1602d419182791e02255a191c0d1045e003402d855f24963454087954d0772106c23a936a816b0ac428f805b01a206ec158850b016a2ff42da8957135e220c4be40b5899a492c91f8d150bc611940138235001a114c2c581ff016a09143f942b18b6a0ac4254805b04f208a406893270712153c2b28a7f0dda120c73b839c856316d49a9805b01a206ec1bc945083774c9c1c4854f0aca280445d84c881a3016c06885ff0c1a3cfc0dd945106c23a4c0e589ba837716d4343880500b6034430682790bfe0d846d08e9313760c444d881bb056226d20ddc9af137216d4343880d0f8e25f40dd89b704621eac2be41bb8d0606d2068c05b037614a40dd805b0b6a0d8446d80d1136906ee02d85b503760c8c79f836113ba255a191c1bb00b616d41b089dd1f0d06ee02d8683037619fc1c485690f6e440c1a783230a86119213cc35f06c226520ddc1bb00b6519a0ddc5b526a6016c2da836111b6270202dc5b5037609e4117800d00b6183425e833906b6544c28b435b867216d42af835b0745016e0dd8279083a14942888279083a06ec117800d0a4a07f40ae85b50d060cc49a9805b264e0e242a785651192184477784831a1e0bec5eb82ed0bbe037c07b80fd0856118c74b83b91cfa3aa4124923d02ee13b43f78e83146d14960fe88210a6a11dc44481511a1e15d220ec1bb04f208bc0068319083a14461af8510883b06ec13c822f001a0c642af85b526a6016a18cc535021e149213cc1bb00ca09e4306951304f206ec31f80650b6a0c6441c85cf0e0d0c6613c81bb0c7e01942da83a30d0e20143cb85ef06b60c621d1c60d0c0a17fc6da8b7916fa164c4354279837610741d1850b0c7e2a1c23b8278874706ec1d1863f8712153c2b28d211ddd173e18884ab29e63bbc21ec4dd27b910760dd806503fa10742858a870aba15846908eef070a21a437a800d0f0a360220ec1bb0abe0e8e2da9353037601944ac43798b6a1072032c1fd104214d423b806504f21594687427983fa3e542ba864702a210f20ddc683037609e41bc860d0efe0e8a28bc35f15622acc2e78a28874716d434388050f2e18341af851707450bfe45382fe86f306ec13c865306f1145e558813314510bfe1c4854f209215b439f82fe86f329540dd85b5252e50cc7d48a5884f306ec13c860d06f20d7c28b4379837609e425e860d02ba16d431f873f157a1a1c1bc88050f660d7c798473fa64e153c39f89330ada3d3c19091dd14e6191a31fc1bb04f212f430685ff045e00342da8683099a229c55e8687100640541af8ab724621a842ed81dd2ab24f3a13cc1bb045e00342da82790a160d94190863f0e7e3724349835f12ae145e28b8ab48e7f153c617856c8c7f06ec117800d04f2142c1b285b5099a492c1dc863f125a372231fc3210cfe42bc82242798c7e06ec13c873f037609e4117800d0b6a12a499383890a9e24cc0e590490ada3d3c32c893702a242fc03a881e8e7f16d425483890a9e412417f856c84f306ec52a8abd114e007c1af8ab921622ad20ddc6830e7e18340dd877f04f1014602882349073182c3068b4b169a173c52147078c1a181476d8b690b9e2d7a18cc60b0c1a2d2c59d8e8511510ac61df88a884f306ec39f860d02ba16d415883190e0e09e218cc60d0c0a1a6c2da93270712153c30890490ada0e743238c2f062208e418c8b69098a481a158c1bb0e7e16d41588687100a1e5c2f78105862204122f7c60d0c0a3b6c6c18b5e8563229c993838916ea18cc43f82d084f32d8c1588b4883771cfc30681bb0a2e24f20ddc73f02ba16d40dd82790bde1c1e34388050f6618341bc8707062220e45b292dd166520e641c92748e0f18343028b3525ba2da22f7c60d16e62db42f783dd169106ee2da873f099a2a5446f8687100a1f34306886d03761c1a436c0d70c8e0e1c0a895ad203a520c1888e8a8e0f1334a3d811524760ee42cd41bb8b6a05741bc84cd043e0cb400685930376191c1c3815103e6090c2e081b0837716d434388050e0e51ec08a819f0aaa06ec0f281b106e649d21bcca47147e21bc436837891bf183430285ff1b6a2de45be92310622252a39fc73f11be3c2239fc5b526a61cfa43fc1f90a591cfe39f85b510fe4d424acc5b512b11cfe46f85b512b2229c99383890a9e15a4690839d03f23d141a3873f1fa5237e5338aab11be2b0c34f869304a2145c54d8b651b0e2cca561c6930b6a255a46fc69f0a1648fc09b84cd0bc6492c6c98d150c8e090c46f4aab955609e46e44aab952a3722533c63f14ce2aac13cd3270712153c824856d073a191c0a88c2f0622090c13c834703620c8c006813902dd2aae53385b517fa29546ed8b7294cf299c54ac67f0712153c2278569001a34842c987f11fa6090c1b24a678b6a29545b98ddb0d322ce252ac5b511b5016e1af93ed15da2bfc1df805a949f10bc10d44bd8c1a18141af8ab886f31a1c40687c71006405435286a106f212f42bd920527ed256694b88db065a38ec5b1492d8d264a4a46dc60d083922a63e687971152) (ReplayFast.packedGroup 6 0x56ac1c2886929e62242329c4cd24623e04087858503b219b4a418f83053919365fd814d16d518ae811834e8c4b1754002854305be12cc1ad8ffc8bdf184404f45cf8452027a2e0c6990d2a2782235c67d0ce619dc699433b83b2078410942e3a1fa3674177414987ba165c3e587d30f421e4c3bc8149067616b480182e308d6189424b87bc87c7130c1f14525877e2eea1f1d2e125620c9c194c79b0fa2166a094c5b7048d04062db934524a244ea04fc5b71e1d01961de83e30e1900260048d3f0122004c0118093001a019483381fd122e22540f6823511ae20c43068d3c80cb002406780c1012e02440128013013e4f6433e813109760f4422e8064813f0034004809f12e6040449a409f8012003404f89168203259c28a8129122e0c7437e895d258633244a9409f8c0a1a6418e8eab12ba4b0c4a98e9d0651002604f90670012003431f85c106223bbcad683850bd217bc08084ab0b9e14941e64101847a02d41bd8c1714ee04cc26081008bdf0c446118b6117ea2a2c30681a5095231a4308821b27ba1eb460745c18012027c31f9067001a3bcc0028291852200147798c7118da308c30b84a8834b08a40d244a989522d822dac5b7168d0a462da83bf052116d694986930e820d345bf45918a1e32ea216c42d0fa5155e2db85298c1a255a292ce9700c5147e3c894f715464134604451784520dba288cef318da2d845fa85b320a9132634e874d020a0efc2db9292820b2f845a386b514ed027e082809e886330fc9838a7482df1a4c578409f801a002404f816f110216c42648ea3086235fc148c05f052110c67518b6f086230c2264c4c908df11bc1df84ce887f0efc21f44c989c60ea61df846482df14eca3a85d5000a32e40028ef3116e133c61e409f813e220484f85b10a1605bc993801f0c220ea47518b5b095308a478743a9803e16c41d483c38c0a12542bd87f50c990ea67be8b5f0c1a08a475c43018d320f5a0b7c3011d4605ba180c30106f31814264822924ee1f441bc430196be31bc068c60d01a109e634993a283931a4c8a4416f983a31845ad8c6507ba08a430b8eb8813f14eca3a85d5000a31b461182790951019600680b500ca027c13083c3077e0904180409f80ca00340b7909f0a1622042d880b507510196006816f213e142c05a851104c2027c00f806507ae310a04fc2610392027c60e4511801a05bc44085b1016a165c3e987d10ef212cc1e59293265a32b46df8f7a82df12cc1e5853b02dd0d36114834c89db08a45a444e380be2d140918956899f16cc02f86050523130414842318462322a264cb3d03622d8a25ec04d218d0ca62608328895351d429d8c6318460f7424a8e5f1fea40c47fe4475843e34f2237c605050e20643ce84c1265d1196290843f87ba21c2218c2291be110b63ce84e288570f842378460874743fc5dd43798ffe4cb43498bf6869b21e433292df0b390a1e332805f280a171c6be427987ba46ec7fa42418d26185c8804231a92233c204fc05f013e3032101c521124d07261df83bd188631240d8c4950add05be11e947506b63f8a09ccf631eca0fdc69441259f263c448ca8fac80cb1a4c34c9019024900260328008826f00149494009801a06c400483112b5a24cc3fc8203026e0f341c282451fa6072474c4137862256b44998139026e1fe43c0816f0fbe090c118807b0392201c692423182de090c08a82130f520c4414a828d050e0dcc1d1860d149a2dfc59b823116d5080e18895ad022a24cc3fc80b504260cf2004c1b1027200340ae825106620d8c3a790dd0ea21df413c8009040619fc99383890a9e0d1c1a683911bba15b2101c7f90c6a0b6c22187f904a20cc400285d50ad6151c8dc8ff90a923fec218842d0b82080c12186471f4a348412082d51f8909e60d881370272002413c8e9702de2194215427986f215aa004c1b10ff200340ae825106620d8c3a7876304f21a7c1c49301001110ae1219044801312cc1ad80050baa3f5c790918f039a00247dc901d1f4109e60d8813901661fe4006827887470a341d1829484f33bcc0028279056906c608281b0879b29bc158953512250ac653780dd26e21c5a082c311126604120d8c00d0ff20ac49a583cd0362523c002856b059648ea1e6c2b1079a19fc99383890a9e0d1c1a68711087e191c90b855b0ad90f3600687f907990ac615883112b5a072c7ed42b1856210ac0d8c3890a9e11942b6904902a206c2232c54f071219fc6cb923f0ad234843f8442b856210762b584350dc640fc38b42b18ff20034259835b05624c9c00f927d0b6e17541ee8ff0856315ac00680b505610e7e267839e879b18d425980050baa0b6c800835b9d2231fc7098c3c867b3be440987b106b60cf453b8c2b1b0e2f821d1c21f008f16c49d1400b9256011c91886e303ba002a1bcc7811f010d6e5f48a8125ba312a191c67f01a909e6349805f04f22a9c6408b7f18ae087c4c042b58ffe1f44949859904522d541de8b46856348ec1dc8da310c209e43ff92930fa216dca208b4684f31a4c5538b7f0aae315a109c4cd28f502d674a93d90e29016e5fd955b18e9003602d8013004608d40068e2b00b602d48b2860d25860d8448488591096361c41b40b580b6004c0118235016a003471e82130c0a18344694213816a016c0098023046a003471582790196)) (q (ReplayFast.packedGroup 6 0x5040aa82850e921d2c3e8870b02de429ca548c2a82df52a453b415584522d1c5b58e410df105061a886b6826f01cc9ec800d001200641888f8900ea0e1439f84b11f1e04dc2a0413d84522d1c5b083bf07c504de1888f8900ea0e1439f87ad0c2217a41b993d903760294142813725ce1d0a052c3111f1201d41c2873f0f5a18442f493d9037608a44df8b4701e60f7411d8b550f96194203ac3111f1228041ce811112dd01ce03a8009003206ec0068ef3027a523c40987d700e60554052812b154e29a454f814114990556006800900ea3bcc00c81bb027a523c3fe908702de05d40aa81a91ce204120aacef302a905be03a800d001200640dd813d291e3bcc3fe9087062605840b781a984520a1444b416fa91e3bcc4ab416182c22daa09ec075001a002400c81bb027a029432581270f5205bc1dc938082df13dc33786730cee3c34699413d80ea00347798019001206ec0b787a90ffa421c0ba81a9027a041429385ca8353003477987fd210e05d445b810482df002400c8075037600340028ef30f521bb49d186530c9a08a40b0c7a9149a361c59b413785de302a03ac019213e14cc44085b1001206ec00680750dd240d43498e4880eb427c299850b110216c40dd807516ea301c9d58b75026d01d684f85330a1622042d881bb02c201d405a8beb275501d633e86bf110206ec332807482c319f435f8881037619940dd909f0a6605bc44085b100ea02d409bd3a30ffa1f6c1148b5f16c6510c59e407583763e2484f85331d2e1a1c1da857480e7287c51389e5144605044df401980320024006813727b2192c09f807302c201d20bacbf51ab22d820b0d3d90c960c4409f92db0a8a058433f93270712153c465895f003e18441ce81d71cc629bc3d38e170556117c3b483bf0b62106c4578b7682c34f6418881610b6248e433183c72a6a30e45374161a9ae05565fc84c91d7e12a46114137803200340048d4b026d01d696d854500e905266ba8cde827b3bcc3fe93af210e0efc08241378c9604fc96d854503b1045e064842f1efe086a039c0190012352c29f92db001a04fc32580731c8e045c26084e10f3e1d3421f8104822f282c63181e7151501ce00480730396027203ac23d067d01ce00490631c3a079400c8d4b25b614fc09f800d0c96324c03980750cfe15a42fd86bf0a221e9c157851f0ed23d345b8407580120272039c019001200346a5853f25b604fc3258c930ad6072c77993ab0a21006e00d908302a9006603a838707120064039867d022e133436d8212822f01d41c4856a80eb01cc00c867d27b200241c78009003222042b5833b069602748b940738bc2006433e80090d7e427c28588810b624f64128800d066201d434f93270712153c8dc801f0c660abc09b8569089e01cc1688d21096602d406f852d01f603d40a49103027a520c7198cf31066045c16b81cf07021d943b387530e7a0d8c1048304829312cc266801f23721a7c91d83b90c3a44f40d58e8909fe106c0a48cc502c2230c19682b8829333bc25981a902ea05245b741a9918611344d941378a9e0e249939049091615b203ac01927b2107400c800900ea0e1c33e856b0352084c08a81ab002a3c2a03ac88127b201d41228281073a418c248843a80eb4f641c8834b06761d0200cc0190012003403a8311026e06d433f83890a9e257c1ce81d70b7608043d3846328f224dc1e4830b0aa60f648418678836b0c440da8385070e0f320dac09d073904de188855d026e0e242a79049073904de2ae833c80eb0064004800d00ea19fc1c4838e80eb4d2c5fc82db10321ff43e487c70f9e209403a84cd0f6e344c20d893918fa287c69b8a9e80eb0b6c3508c85190e31ec3968cbd064e3aaa00cc009001a006409b80750622075cad54075826e0e1c0da8e9f0ad619fc74b8ef303c201d41a78865079203c42f1804b024e142c23184870ffa45248438b7104521fa209bc1b5026e0c440e581d3070a1c4c39f41d383960e748318570826f06d474f813706e60e2477987c9104a1a946408aa7144e321c28c8c1e826f06d438381b51d3e04dc7798e9f0de904de77983b9026d0066004800d0d6a1c441c38625062256ac0e980750696520c121901d1d4a006427a474181b2035c21dc63d043610ec015858d11811cfe06e811126de086a388c00d0d6a1c1c19ec0b506791c1e2a7856c8deb1bd478687110696440c27b46f58f9220943fe87cf0ce6520c88184f707724a4c2ce872d26f653da376c00505691ad6004855c89230cec248834a8abb150c77e4491a9063c321c8d52728e10d46500855d01ba3484122839d1f8e009c00a80ad046a161c64b84628627002435b855d03760d44188881706263e241588fc1048a3f1c0138015046a3aba1a8c00d00121adc0dd82db000a0e442488373070a0e1c3538869104a0d441318b76892317542ae8a0109223e245a194fc892315742b08d2087232dfc6428aa7034a302a1c7cd0307220e3a245d173261501ce26692310ad2485c03942098356055427f8cef02ea08246798e331066391416b81cf1a52330c862872509164cf20bac0a3092a05d42488cc3169d1a1e064842f094a1c5a332c309072a0a0401a88c0876b160c03141d9800a175473c40f3862212ac33083b5073a199426e84cd086a48c4689947903b203cc22b4665873a) (q (ReplayFast.packedGroup 6 0x1724004835d044e177c11789bf05fa3d747cb8bd9081634bc0bb818322b600746ef81ff1ee23ca420180071ed1025e00c8009001a2c440f885df001200640068605045e2aec1148095994a255a023c35d137e279417e81d5264500f61ae8a22804b0d744fa401b8a8600660238009003608cc00c90671a7e033c06680c1012e0244012802100260254011888101020fa41e880b5007a092403986570cb63a0422e822716a216643e9879d078a24a4491817b123d02d669f88ab114a0efc9b1879b0fa222fc44c40478ff2006600d8047003219f43478533016a032c010837f019a025c0118009007a05bc12484271d1102d61ae8854808f006c004883d113a427c2858047115604bc45283bf0c7608a444c40479b8a427a00dc67d008e1a3401e80b9016a1a3c29990670012006c0708009045e16c4079835d079604fc11780631b420c1c7298df1185103ce00488170352158432b95350da60ac417b807281c316c4004822f044e0d744da89db130e27ac30681a5013e281c30881a9107e0f2c4fc8307192102e60048047007a02d433e90670d1e14cc34685b10a1605d405c812d01c218347ac81a901e504b61dc8205077e1ce440b81a919322ba420d83d481c305d4070812d2956139a070c999063a03820d4c593076905d64cf8ad5156228c430682291a9102e65148a2f12f60efc09784c1085a22fa05ac047007a02e405a816f8012006c833867d0d1e142c2608bfd02ea0efc0b7417589be1e6c3e886fe82df0d744d889d726420c7486740b58cfa011c833868f0a661a3405c85b102ea05ba00dc67d20ce15944af83890396006c05a4175844e1a5c262835d136a276c306831d21f902e6023800902ea19f4346868f20ce16c4299850b01723264572899b15a60c741d940b9877e02e43cd87950fa21e842cd9529285905d633e868f0a66142c0048af515c61a5c2628ad5063a026a0b7c35d1405058611393a4828304a4587413d8c0a0c0209bc87b0b59041e76784b2808f002400c8881027a002400c8107026e427c33e81310a1622042d885d9008e05043068a4716b641345994141828205565388bdb209a30720a0cdf1028105363e9879d26c505061178a8517de2bdc5ad941307ba06943e587d505de317c3c987351d4e16b4792825903720b3a023d09f0cfa04c42858881008e18340a08a41167a413459541418a1616c40a083bf11521e8c10141418c1a1a6c098850b16ba2d2c597831d013602bc37184bf086a1c5c7c186550bed011e33e8131110216c400480470d26050402f4047808e22020a0cdf117ee2a347ab8b63063a1f2c502806507ba027c37e879318d631242d6861118ba08e416684350c8e3c8a09bc67d026222042d88137027b0bfc2ec4137a866089c64c93ed0d2604dc306859508ca2ac209bc7ff116e1f4432441078012006401e82ff03e60e6c7ed41059346266c032899c80eb08a455b4019a13e00f400c8075020a14f205ac67d016904164408657061a4c9c33e8009020a1dbc2b58679072a3faa082c67d03c2006a05acfeb069d01d603a803d073a0e2405a40f39c5e2ab2070c063133e20544bd4019807a220433e80e1061a195c6c8846b02e60062070c03d039601d405ad5ab1fb501d684f80091c3a0e5c33e807504923fb41c84075804e0c84315407380e609c467c8d2280e7099412a826b1a61018e11482271329016e05e83a4807b220400485d8806b009c1908e8e80330e542fa8d910069002600680090032004c010803d10ce245c44a813b0256024400980950046024c0f688d7046a20c47268e230e6e0d9c1cc8e50807b4f6400c80cf019a032c06080250042004c00482510662427c1f4807f0a16016c299813b12360f4496080630c724c9c06680cf0c7225ac0488001002600941e88d3f0046024c11a803d00e601d461b8e271d6501d667280e11c6e38843958ce480e734fc468814d121d018e060801300fe033401080951c56112c0a4844480b7006406693d9019e016c31c93271db9016e00c809700420254004805b071244f4a4185f880b700649ec80cf019a025c04a8ed88033002400c807327b2003402d864b024e06ec03194d7065a01d40b793d9016a04ac5538a77153e187c04f40b593ea16dc052ca1f034a264203aca4d025626fa031c3111f124f640dd8075070a0e5c2f4873f096253cc7c784392476142c1dc806301e626fc42189f480c740a41e78049020d016e03993d9001a002400c81bb0f52018ca6b88190ffa1e74843805b27b205d408281a9077e4ed202dc00d001200640398063014a4f64a6b81bb0626016c0b7822902c102969ec94d7037605040da8229166d018e03993d9001a002400c81bb0f520c447c4807502aa0dcc1c281370e7e183405a84b10f5a2dfc2da8e97119e1844353850b104a1d1414280a5027a018c5b5416fa7b206ec0b741b5a7b205be5f08ebb013d05569ec8b370376302c1888f8900ea2f841b983850b6e1cfc13187ad104a4b5202dc38506e60c741888f8927b206ec0aa82850e921d0c3e887572b060c441e6816f0d6e068402d8b6a82ab4f640dd87a906223e241e686b702a9050618893d9073a07940a081a9050a1d243a587d10e1616740b783b9047a4f6c0e041a9a7b208a45a385b516c22ddc6b78e2682830c441ce81e5063a4f640dd87a91f12) (ReplayFast.packedGroup 6 0x8842d8805f010a0c6c11580d3059627bc299801f13d627dc26082d0859704b42d882b100be14e429b8c1d0982007c16b40d3810a0884069801f13ee14dc2678dba81a716c402f80d2845704b416e82b1010a16c4115423f8562048e09182408457410c02f860501a608ac3e593e7098213146128c2d0596492a115d04309da49da069c60506aa0c6c9bd8617056a0b14168856f104e1f2c3f684c10926126c3ed8bbb24ee193c2d58229045608fc06942dd8d1e19bc82182b1025a021411085b105ba0c0418289f686031a3c3379043025a16c400382b10bb20c0461a8305856a1f2c78143018d1e19bc82181fd09e2208423b8ee7051603fc7ca817d1a290b7615882dd0246211216ed043056204b4042831b0b62017c26082d785a216c402f812309da43f2042c2210b62001c02f88dd11c2271404290432b26142c5ca84c100be2c6417f8a52844316c4003805f06ae2374470801f010b2e849bd86170c0a209441388290f9a1f6c3629277211616ac3278327044208ac1ef80850e46131c38e412d800e0ac416b812d104a20ac3cb87c705ba0d5c1808ef726562e52180c00706ae2e6469b8a5285bb16cc13189b0825b0b5c43982b105ba04b44fb42ff8c124eb216ec873000e0d5c9bd8ba085af514c1588123099e211215ac617202a1e4c15a935685a3185c3f39207104e0ccc9ab42b5866616aa158cce30562007c1688c31056a0b5c2188c2085af514c2d884e285a3017c0038b9d06360b4415890130d2219bc2d88b45024608a487e859909821f54610874d28060e0a168c53905630ac44f942b5803e30fc0038b9d06ee2f7a158c00706ae2e720d3c377034d03ee07d862885570aac136c00704d90aae1af80071ac509b65cf835515d5094ea838ace82a709b4593408585aa094c8474083810a020c062801502a50a4600380b684f7181478e425b84b62ed4593827b179e22845e986930c1a08a4a69919884b72c9c13d8bcf11422f4c349825b07721834114919884f7190452f827b178a2f3c3028291097e13345da81330a1a37cc5c7429987464dea148cbcf05220ee49c08699171d0a4691881dd033e10d447d947d20f621d424380f90c0a03742b78bd30c6617dc14c9129171d09ee13d8bcf0c0a157c1208bd284f710d4255871f08be1c5c59385b101ee1eb45cf861107ba08ec3e5860d045252a213ccc5107d109c61aa8bc4841f0d4c107426ba12615947a242659aa20fcc6a942598cb224ba12acf4f2a5d05060a08afe8493021407f9594848b031c37d424385d6424a11ac50f141108ce212919b212508c646281c107ee14c2116c3e707ca032437b405b80b60f92109c3dd13ed082616c892e840311e431e41ff845226fa0ecc027002a08d20eac0bb0c2e1ba20e9c07f25b219a20e7c5bf0a620fac0e0c8ad1dca22b49508e30837354fca969092836b0f741dd41a987ba380a0c1c0fd0c5103be1f086b301dd02fe2de8617017d05d63ca87a1124d05be879878d27920a5a04ac50d012905465888609157504b69bd89f2822332147de8d9481e710d474440efa376116a065ca6f08bd02e6a0095a722750256261869707f1024e266941d045902462de8230808f14842d082030f7e20ac3d187a5092e122435086a50f2e1f0c31192550afa04cc4bc401b8af649349bd4019948a182405d400d846a41bca0c4009895624da003c0190012003400380930026008404888b304660d741138867122e006c0fe88951062049c0a1828525861d0c6c2895c803700340048019000e245c4598227046634fc00d88d7008e072c04b896c808f259c69f8095008d006e49a89671a7e033c06089730bbe12ec24a8f70800f02e400d800700320024006801f0aca153c993838903fa08bca808eef1a1e3e74176912b17ae20840f885df1a5e03dc7b880cb07ee10ac7b740e1a772167a05cc00700360064004800d01de2544a80822f03fa038405c40ef803200240f88009000e003400c801b01c23bcc14840e183fa14d4410888908ee05447ec85750632250a05cc5db01961c7c4f680b907c23dba065c23d07963da205cc05d1e5219042bb84430da21c7c9eb86870956120c1ca85f11ee2070c0ee8f611eaa1bbc077846905ba128205ac1110cb9006e004801912a2006a052c82d0d49025e6b682a10f9633843ab8611264a46ca00dc01b000e0064004800d05fe025c64080d116e1025e17f8097008f1ea4a8080a50c1a293459b8b61063a011a052d5012745025e17f80958f5254042b584cd012a535c9d140958f52025438a82b4812b002c91886750cda09ea023c50d06dd00f60998afc804b2d840998a4c8037003400c800900365404779822f0bbe025200ed23b0ad5006ea808ef320a62cda003c0090032001c006801b003a0d742e689f4803b26a455d8a3904521834095801d162a4c9c0e58611161a2b74150893105090076349869d0e9a0a1456e401b800e002400c800d00360d7411389bf003a289c0e580a513c90076306827880372aec51c80d1162a072c58681a515b9001e0068019000e00f400c835d001a26fc2e486050036289c9938611008d006e2e486930c0a255a003c009001a00640038abb045e07c411485df15d632fc7b94007800e025c00680190a160d741138a0b13ca0c7401283bf102a2642003c00d0032025c00d8025007a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b46a340e781d2039c796433f87ba0cfa193c13f1cf10c1658683551795059e0b383b28603001c1c942d387ba2baa14bd34108bd07fea0095a705a506a611382291551069e52f8355147105ae34984c1298d059e0ae8166829f02fc051814f06ae001ca238a1a829f02fc051887306ae28740a7837713bd053e05180bf06ae21cc50e83551346053c0b58a171372069c4ef416b817e0d5c051868d0d2227bc1ee850b0cda19bc1aa89a310e6287403f8a1926ae16f441388290f4a1b1430a8607141e002c4fd407f8d1a19b40518007062218dc33187df01fe01fc25a414f8c22185c91c8a18817f028c00380bf029e0d845e280a3000e053c4398bc70d262c8409a860d274616dc5cc414f835205ac30680bf0146001c1e3814f1eee0c441c8416b82d602fc0d486910a161a4c00381ff06ba50fc515425d800e0d7456041ff83521a440b5850b0d26001c0ff8085163250449e841ff82d6028c05f81a90d22142c34f8693000e16dc1ee806501720b140ff803f0dc601fc5d341ffa87e29720d4c29103520746003860d164d06a60038b2702d61a4c11493a30b6e01a20b7c25b177905ae003816f0522074439481a902d60c445c7889b179608a4a6b80bf00d252a4502817483a3001c0b7829101462f3c3128007164e08a42468bcb04f6096c34b8bbc8353001c7c58bd282df001c439816b02de2f442d986050d1a19b45d08065012212545d58bcd1f0209745df416f800e21cc594860d17424f1c2e7416b817e059c439835d064d02fe00380bf000e028c4e6887313aa27140b581b113a105ae003816b007e273a0b5c007138a21cc4ea85b7017102fe05b89d28147001c0518291017e274c3488ef7138a142c21f89c8817f0a4405180bf13221a4477b89830a1610fc4c340bf814602fc0b58ef702de27a44fc8da10b6e0df20b7c16b0d22142c77b887301460c6c0b781a9137a145c50441a9807e27b20b7c16b01463bdc320808510e605bc4da8a0d0c12185c2e7416f8c8235fc042416b81460a4405f89ff076648d4511831b03fe05ac0b7855f14261a5c0bcc4c529e105be4df8a2714461a4c302831b0682421c3e7832f024e27d42e588bf077248ec50981d113c905ae14880a3076648d4511864b0de102fe14880a3017e26fc77b89b1136a055ea45879b0fa21c3205fc4430522028c0bc816f017e055c51183110142110c4fa83bd02d6198c258917121f232420b5c2971b4641846fd8cc707fa38248128df482af05e4221816f017e028414880a302d627d402d85bd035102fe221817902de183c05088731dee04fc00086e9067e1a4c19680bf0d22142c77b81790142110c0518007127627ac50483dd0c6e40440ab822d1b4e375c19b93151bc905e618086930c1e0a440518355245605e2180c29101460d54129c9a910e626aa0bcc9a91dee266ca45899e82d7192c6a6416786ba001c9a7825282c7001c1428b8e81470d841ab816302ea04ac0b3813f000e1cec5cf854107ba028c739416782c605d4003835702562e7c02d83dd0776058c1ab8007173e0f7428e830100b6471c0b584ef02ce18dc0868bcf0b1216f40bc41678602016c1ab8163000e2e7c28e83dd238e05ac277882322aa063418783050cc60e740b38bcf236e191479d416b9d9205ac0b38d67031a3ce2180c35702c6001c9a7835d159d05d61ab800706c2297a0b1c0071dee04fc1ab816314a6295c1ee812f01460eea0b1c0071dee04fc1ab83b502561a441e483c50a160f740518e750b7a2ecc0ba92bc8147001c8dd822d0d660f9c1f2927d01b603640158159049e028c180816b02c6100466c43c99dee0d5c1da86910a16001c1ae8ac502ea0f4a1e3c00706ba2aa21e2c13f000e18dc11683dd077716dc73a43b5827e001c042833f06ba2b0458c83110c6e1b448c4881d17250ece003934f08e2274a1d2c00727350e8e3309093059a129c49043918c6e01fc07f866281e308bc039407fa78218842e986370cde14f403f882301e10e3e287843e8397185c52e415f9cce065a04bcb5b02be025c1c08c6082bf1a645f74097800e2ebc04b835918c5025e0e58bef012e317c0038311129a18849e085d30cda18dc0af86630fbe03fc0a583e7183a14f439f83dd0326111c0ed8a8521e614c204bc007175e025c4758c648397072c0038bae83970d5457b4097812e072c1c78af706aa2eba1c7d3d3016e318a04bc09727a60a44631409795ee025c1af8c62812f317c11188730b620d545d7809717dd0e1e6328c6116b61a4c1c0c22904f50dfea108afc834f180c150831f034d09c61388b0886cf161ca9743538c3615aa1a8c48501b90d3e3028812844b0bf411285c90a990cfe61489eb025629b219eca310256267a02ec50f124d003e02e808f001d0cee70a83da866313340794327800e0d5c568432188a6409c0be84b31a120f2c30e89552491000e31a82f7201a000a16bce87080909966aa82d704c90c6652f813317690c4e09980e0861711dc2e24305860a0c2c4278ed286170fbc1fa8ec0860b3b2c76384011d790c0667f830119da168c6804301881e102476040a9802e02a216ecce90ef50b5e20683fb1f9d0b467328d448597001c043422b8a8e15aa110cd210e0502160428041800e0102034c00710a2001c0348b9e825b14e454340d3800e22c2042c2b1025a) (ReplayFast.packedGroup 6 0x10b4310829d03aa0cfc476429d8d2218842d89043213e07f46c0894500f60a2c1ce812d06e6399c243900f004e41f47ca84b7053a2dd41d882b102022a72216c05b084f07f4202406180c204cc0e58427085a0d540a2442d8266072c1d48355030110ae1aa818a884f188415883a9152d01860e5831b09821a4c03041cb885a10ac84f84270266072c52983f91479109e21c842d0d261a442d8909f084d10e6347866f29d5095e12b879a8857049c9228691085a16c484f842b0d22174c2168693213e10c60998a2b14a613041ee850f04ae1fdc18e86e0885b410c3478127213e19bc530813309e62eda215c693084f14a458e43a78b6616dc15841fb9042455c7ec93a1074d06ce0fd84ad03650bae47c80dd0d620bac330424385da090a20ec3bf158910260038ac887fb01548d1436797322b242e6835d139a14dc098866f09e6049c59083d9054b18341774297816e2f1414b8bc30b6618141528bc720860f641778a5b025604cc4e68537012d0a96349827a852f02dc5e285d3164218345cc85ef2471094e05b8b26839314540e44203804e00841b2917682e3080c0b882970d1219f44e1836713c60a949e383fc83ff094c14389e702e20a5c33e866d047240340ff89e10bea184435095a70b550a5e14b83fd850e279c758860d135d0fe630685ce852f0fe4308817106ce278c14b87c10f9a10241fe865e88130fe41b389e302e20a5c204865b0d1910263e087cd02e20d9c4f186110cba0ff62e9805b264226ba14bc9d90c220a1c4f3861f13c20d9c4f182030a160cc41ec857b090e19841fe8435052e41ea1fec287066215aa1fcc33107fa0f62101c20313c60d9e19883d900d2125414389e70a2a006a101c1710d2205c42e9805b213e080a198c28713ce1a4c1298529029a05c2143c28707b205c41988c9b13b50cc61c78068850f0d9c4f1828713c217f42e083b300d10a1e1b389e30c0a05c433d8069050e2764198936107ad0cc6034836713c605c433d89dd01de35fc1ee89db0662001c01389c31b7a373c64a833719510a1e034836713c618141298443077a0fe43e287ff13ba0a1c4ed87fb1df90d9e1b389d907fb0194034436782e24f4c1b385c104a6016c22889ae86cf05c42bb867b1142189c09081e30716293c2b642a586aa016a129c5b700d105c64f2800702e1080e1aa89c2829b01a40f489bd1d26080c4da814d077e171c2cb420380d207a44de85c71d2614cc84f89ad0636080c3e585970772491a101c5c70f26510c4e0855f136e1a5ca7d41e98146174c02d800706aa26b2034c1c7056207a44f8806901a601fe2e9807e83d3034c0348007010a007c9e08621138a174c4fb866f0636028c2ff861f0a7a26c435082292846209a082c3bd077e0c1c0958a7a80c701cc02dc1670406142c02d869303d1016e03182a500b6267c68c899c80c7080c2858ea080b70a94101850b028a16dc08283dd133a25ec02d899500c608bc771852e8407094c1fe8409054a26744bd868b020a080c4ca8063045e3b8c6b2425387fa1a0c2d882530b62053c34985b106ce0a944ce870127a10d9e152899d0c16062c1b3824113550d9e1fe868308120a944ce860b0d3e0cb4129836709f62662204c2a5028a001c4cb831b133a1c343ea874d00c60cba1b3c60b0b620d9c2cf42a5932a2664114860d052226a420489ab0cf60c7420e89a3084e062c9e5875b0fca0f8c15289a4884f1a6430690430a160f5c0a2441d863a1a64114855f1342131420e94f1031510764bd855f1342068433d88c9107a223464d89a511961a2c09f92ca88131a4c4ca80630c1a1ff43e794a902890ff614889a886cf0ef40a242038a6604120f4d0431355062e2048b070316049c0f4820315f507a61fe81e91572564ca298b130b6203420c5c3a51622001c566836706ae062c4d3436795f610245838a3705e304cc101d2550f2a1e8410182b083d307a44d3418b8a6e4912041c18b0105033606682f08207040c1b3404b80963742207c69514c510362ff8dcc881307a44d381fd07fa101629c90670b163b9c8178889080300549a343fd874a2c42172c12b287107a61ab80071599071e3208084828b0aac1fe81450a72034a0a2c01f15da2b9c517840115c604cc1fe850b113e228c02f84c12756051492a87950f2e40543d087c10d42140c2be857b240a0b940e381e90c861e2c2218f5888030ff4155853701a50ff615586910b62017c1fe8c9927450ff63068aac87f31f4432843f59afe025a1f9c69907b10fae21f809687c723f4968955287b7001c1aa8bce87b30f641f98c0087b30f641f583db0d220f8c2ec43eb800e0faa1f9c00707e50f8e2d885d317fe2f6c30283e30cf6300ca2186932b3d0fce1ac8b8887d72e241f58b8907e60d6460043f38ba61a441ed83d887c71a3c1edc53707e62f6c04b868907c61e6c3e883f507b5095e1df825687eb4f042928bfe87e714dc04b8bdb110221cc5c483f30f2a4d8a1f9cc030d26025c26093e687d70d5456c43e397b60f7e9b1809687b30f644ef43db800e2b641aa8b8887b3001c1ab8b8887ab2ddc3098b7a879f02dc32543cd800e1ca21e4c229164d0f163098a20821f043c2b543bb8ad223e2032c5b700c90ed634c83b38a2a0f5a1c8c4b3191d0df633d8540860b001c18240ed86aa2ef2073c0e71a36)) (q (ReplayFast.packedGroup 6 0x13c40a0406b80a6427c82186910b62174c01685d30b62034405c8ab680ab174c2d88aa901a22b42029d09f20861a3c34885b10ba619bc014802d044e0d540298bcd048e039a029c0d1274a2c8a016c145005a0d545cd402d844e17fc65e87d106aa4cc45d040298006018434885b1213e00a40168b250c1a08a41778b8c805b1a448dd909f2086174c0168029077201842d8822f0352166c3e587d50f261d3414285b117022afc1ee813680530ee403086910b62410c84f831b06ae0d5401485d3005a016c0e5806b03321af40298145045250cc9f680b900ca01d40878aae80530c6c1dc80610d2216c40148053a776166a014c0030d220ac41ab831b077201842d8868f0cda410c1148b7d137a1a4c0b58b5f04922dbc28a809b25263a545ba8f81098a2da2001c00300520ee414c402da3d603ec3148021a17a0e72001c02d2086008400194c32086190401491bb0042021424a83dd0a2a038c7f740038006071c28a802d0042410c030831b00a9000e0108029237600b43208691213e014c00181df26da0e748348bd90502027c042833304c9000e0298021005a00a41dc86910b62410c0f2800306aa0514585849506060eb42c0400383e60794320868f0cda1a44821909f00d606640ad80e9201a09f414080030bea446c6f78b73180e3d32074c3971cc1027e168808480d7080c30e4053805a00a4030869100a603ec0c681870506396c19b8e1e80a71a4401491eb004246ec016831b0c820184821909f067e0e7488490bd097618a4141808500a6125402ac71b16e5014e7f78fff0b4e3e7a010c029237600b432080610d1e19bc34890430042014c8f580550492109c777812d00f6078c8ab917702fa3a2202acec300d5014e0108029237600b40309043213e012c0358053238e04ec01380551d920cd419b8fd104ea3e6a035ce7300ab0d5c109402180521904347866f0d22410c01080550bb20a240259519070604ec013906e8097427c7d1402180521904348909f004207f41248ee722ee47ac024814302be3bba010c68f0cda19bc3488641005217648dd802d0b62410c84f9519013e0e0c2f18343009600842c5832122e21a8c035899302260cc2010c13b0042009c2d8818d01d24034127828105ee17d40a6816d0a3a2d220a6c99303fe044e4e081a5144103a60fb8641051a348425284850d0e02146b98357078900b63029043213e018434885b1005a0bbc5c8402d84522ca2014c68f0cde410c84f8029005a2e842788d7f176d039e2788bb6805b190404283dd058900a60169043213e190404284950a2a0f740738fef07ca0f9c1d8802901b23e7c0ad83371da1039e2bb80e3a0d2556203cc693056a0d3a038c50f278900b6348864106aa0d5c073802d010a16c49bd88270fb64da2016c0710c820214030868f0cde410c27883f501d200b409f822d2a32084c739402d8d220a24141828b0c820214347866d0ce2410c84f81fd067a01e40968eef23720cfc8798477010e3e5443182370a8e110c2c98461043a10a4016810907ba3f8478d8f3d01c63812074c0610d2216c4821829d07ba143c260823b29c5039e347864106aa0d5c0388085063619bc82186170c2613c41fa80e706ae0c6c506951913260dbc114814c81cf410c19e8eb315422de4287851680e3190404280610d1e19bc348909f00e20fb430c8613237202141f6819b01ce080419985a71a9e399c0898e690dd639ca073d00d0bb209f414080e907ba34ac6a38d4119b61c944a480e681d30a0413e82b71c0e0fec1f880e91f5e1c947b342b784fa0a0470380e9056e101c7d587251ec50ade7da87251ed9066e04283ff040240341ee819b080a3ed476483351a9e109413e8281056e3db20cdc08519ee336c19a8d4f04ea005c0138de9072e066a202d00d080e0fec7d58ebd066a353c212827d05023d8c15bc2b71c0d0ffe19b85a71d9233dc2038ebc8403397469a840707f63e42038c08500c21a3c3379043213e18d493e8eb700e2080423c82f905da0bdc25d84b7073a353c27881c5066a0ccc09f87271c1d0fb61ff83ed1fee3fa41f88d7687db0fb47f083fb1ac10fb61f684071ad50ffe1f286b307ce0ec401480d91a76056c19b8ec51dae0ffc76a43b187ca0f9c0158ef4867f0e7488491aa867b0714096847710c5092604f868f0cde13c4348904303fa20840cd900f064247ac68a8f94847f072c34885d30491072e34885d3084d071684f81fd1dce1a3c336869120863e04343840505163e5204fc68f0cde0e0c84f81e1239d0186348833d0c4201840e581270b621a3c336866f20860c6c04f81c509e6025c11f8091867e31bc0488c6b0dfa3e0462e433f836202e46338f810dfa31620e2c09f067a188403090430872071211fc23f1849071604b8085038a06c40328c48838b0194622409f824e1a3c33784f30d220cf431080610396410c84f808506ae0cb41ee809f03fa25146c08a87201e4974144828b21e61acc7ca8ef11bae3c942a381c508cd027e0ea9035013d0cf603081cb0d1e19b43378691208610e414e833f067a0c6c2138145012e16c405c8af900ca1bf4577800b15e90cfe1aa81ca853b0d5457f40618396410c0308133053a0d5451d429d80c204cc821862114f235fc55240618982018434984d90396049c34885b120860c6c099812f06aa) (q (ReplayFast.packedGroup 6 0x242066c00709aa55140ca81190d7a02460488033035102961ce808f0abe03f4052853b2a1a21ca052c39d01fa02040228015000e065c2b4815a811f001c266839d011e13c40c18ee6811f157c2b392c30ad2120c39080cd018e023c28381832475023eac985dd237202142668007011e043440f92e524ba08c405240cdab26159c9618569090602142af8721000e093406e912b01ee023c91d8195237649740ad8231241217740bb8a2b06b228e2052c291034d023e26684ef1a260f842ee810c811b1a643028007005a280c05b8c5b0006142c29c8c1b07ae025a045c02d011326fc0b886990aae01a2038c0cd0615008600380b7004100fe80584c507ba1454a1e40218042039c00185330a7200fc0168852807f000c2858539007e00b441a403f807e1c243cc8133278900fe045808924390086010803f12b6023c8058021007e1eec3b09337122900fe045803f00e200b489887bb0ec24cdc4244071807e00b442b403f8006022c0448537007e251c48393370ebe1c2c90e8886807f000c29b803f0f761d8499b803f0f6a1e94481805d11fd00fe047900a804301c406980210006142c01f83d912321a4c04680a5120614dc424943f10ed02960458089244621da046c609117100fe99b87570d320d3c010c0e3004225d4488803f000e23da01fc08b011a0c7c1bb83710ec20292010c03f0006174c3448ea7004210d407480f30caa2492079c2cd125602b4339801501e503a60478089011a37b422f901d0caa37f46f34021845e022c0448007004203a480e8101099a0f2c0878db91b623f9c6d7410f89aa19cc907855923ea17cc32b839c820305cc186824526a903a6117808b011e02240468db31bda374c2aa85590352367cacd83371bc100860f5878d004202c2071c08f011a038c4b483d912c24cdc3ae87e10bd5038e047808d01c648dc48640e381c6022c046912881c7000c045808914924cdc3af870b243a0b945ae85371082180c42f40d380e225dc34988d501a61a7439a80e281a7183446a407181a601c4073c915266e1d7439988d501c70224046847a80e3039c074807101c6043c0734071822619ec0458089026201c499b875f0e16487400388e680e319ec098808b011201c2074c1130cf6022c0448357020204c4074933700e3240c099921d212a01c2074c089011a03a2080c089011a0404424411390ee043e044808d02034cdc074c75d0e6611ea073c86f0116039cac988411172485417240e78116022407481bf01ce1c22074c133118d039e3cc808b011206fc3828757266e01c2071c02d109101c647f80711205034e4b288cd1116000c285822901a6022c0448097026648749c3870881a7564c016885c8173004c373409b870a1122016c357005901ae91e8774805b01ac074815d017e01ac08085d3017204ac2d88007005a2e3404d8229162d00b6080806b01a603ec00380e700d60574016850b017e04042e980b9025616c400381e70d32043c30280e2821f1a649be950305dd04060ae80b9025602fc2d8835d000e2afc1e381a90549034e05c806b06ba001c074810101a62afc56283d309821b043ca40d382ba02fc2e980d302ba00b4285812b017e16c40038605021e2e1417782291639043e1df8d7d208d04060ae806b0a7a00b207dc533000503a60ae80bf04ba174c04240b980d60d7400380b91456057405f85d3010a034c016850b0a6603a409783bf187503a60038a5681a7001c001850b0a6610fc5d940b9800e034c05c80e7826a0a5a05cc15d00d6034c05c80bf0ba602140038a5d03622982071c5291649034e1ae8007145502e61ae8007145601ac821850b02ba02fc00385d3010a294452d813d14b9027e30283d680d705d40ae83610256001c05f85b100d60f2430682ef171d026e30293a30cce1bc2048c1391a52100c6af407583ae0d42035c29107990156266915680a7075c67e404b8d2e2f72014c8f92125002e73f812b025e295a001c00b000601542158053005a002c0019043056200a42878515070e012c19e8b5f1d660fe2014d1b90016000c029869100d60ac41ee8055063600b401485b10d1e19b4821909f1fba09840488387009607f40e2828b067e3acc7fb406b8006002c1588055063600a41df8061995e164202ac053001600a4001868f0cda410c84f8bd117660ac41ee850f077e04047ee8bc907c249f42f940538052491a016c0290d1e19bc278800300160ac484f8053005a0d5c11a40538006002c158802900c2427c09f8e6d08220efca5e402d93a2144c5d9400b80521a3c337800b00a600b427882a8805b014c016822700161a442e9802900c21a3c33784f1047e04fc1178e5319aa101c0694053805a089c00586910ba600a4030868f0cde13c409f822f1cad00b600586910ba6016c0308029028a1a3c337851d06ae427c278813f045e06a472b400b8d1e19bc01481cb0d22174c03085b10cda410c84f802d045e002c029805501a24c843e9879d06aa2e849b180e680ab089c1aa8b1907ba14548dc8f6c80a7014c99083551641014e11387d30f3a0d545cc836707bd002e2e985b100aa0c6c0059433156a0cbc30694368017174c0a2831b00a616c406885d3028a019437e8aaf00162aca029cb0b00ca1bf4579800b160900b6347866f00521a442e985b12086427c016805300d6) (ReplayFast.packedGroup 6 0xd541ae8007017e27542d886930a5226b2052c35506ba001c05289d5139a001c1aa835d0006271429989c90d2609444d6822323720f74218822f027e3952052c00306aa001c0498539012e2c841118355000e000c285952306de296a03ec00706aa0d744e9807d00b9024e29b800280fb0944136835500fa001c11385cd02c22f2c12d8ba9077a1ee203ec699014901761aa805d00060944003829104da024c28a850f04e201f45da409384a201740018291000e089c13685cd11f6024c5da80af00fb07f441081f51dce01f444440af80ba000c128829104da02bc7b9856b0a963d3c295803723920f94185880e815f017400182510bb5024e128805d00060a44113826d0b9a07446f8405d8182001c28580930b6202bc29b853906aa017404b8b99044e0efc194936280bb16c4003869700ba02d62948b1880bb001c02e86fd063a2e1202ec0070d2e094402e87a30f2e10c496240af8a160304128800706aa0d7c15580a5098a297c851943b25b9024e1288291015e5404136800706aa07442e6811b04a20a44057809306aa09b42e6800704a20a4447d9501045e15ac2a58f4f006e0e3418580b5171e0acc5e580d31ea9024e0608093015f21cc0574093810a094414881f101260d541288291000e1814113811904e2046e29a8df1176904663028d70821f109498f839c81830d54003804706be2ef2023c00700062e5c01689cb0a7214dc5dc83a9175900d6010804680531a7c046802903ae0e34849839d0cae21ca014c69f011a00d4383810f005252d41ca869f011a00d4383810f005211dc060410f8d3e023418a867b278200d4383823301fa16dca1680c1095e03fc06a8119021d030608d867b11921a7c04693c1006a1c1c11980fd0b6e50b4117800325320304098810f0fa604643ce804303224d8c4188a82821f32f45b393211601030608d867b11921a7c04693c1006a1c1c119822f01fa46e406080431b4a1b4c88a81cf021d0306039802d134100d608d867b0d3e02349e08563202600d401480c109620c541ce811d8d5e2472014cc9d010e00a208dc0030b0a1a7c33d808d278208bc001870704664d0c04385fb00e62b1c1ab8063134207e42914119845e01cc5808ab31466281456b41138a2a1bca087ca8f00ca29f2086c02d1405040608d892e806b0e2401a408d820204340468d7f01f9043608080fd18b22da41df80030b6e22fc28587d30f3a258c548408d811a2fb2080c02d020204344db822913ba09ea086d59301d1040608685370201043682180e8820300b450840fd803e03a2079ca0306ae2eb201ac67b006a06e46d540e981fa30b2073c3dd01d22c1407380f318b903f60748b05000e0d545df40f384ae4d8a074c0fd18f203cc63d80e9000614dc6bf8c5c81fb03a40798c7b01ce3bac9ec8c5d177e0efc18d8bfd197503ce003944881d300b450a40e781ce142c28d909f18f5039e07380b718f5039e285800281870a44567408f81d22c0a01bc06301e602940478e9f0186024c00380e704e203f40f28101160628e40a881a1068a05fc01b882f097e0dfa080ce9f000e03a41aa8b2714be18241a2817f105e12fc093941f063103f604780c301ce0e745ec840b0ad9039e03180f3011e001c05280e7014a059c00380e906aa2c9c52f8223034244c43da908702c6049c0fa831881e7030c04783a506be001c1ac8ac7155228ac55f84c50c120d12061c291011e018c0b38007010e030c076c0fd01c6111c47c8e0d0ad9030e003931f000e018c04780a50186039e5818acf11b228e2061c063014a023c74f80e702ce001c04380fd01d2131400382712a0208bc07680c3164e0c742dc860d21f9030e00380c303c20d22076c00706aa03b2073c063011e039c07980e881fb07f47ce839c81e71314285800706aa2c9c99087cb11ca007a076cbb5164e0c642d240e9800e03b2073c063011e001c148950116062b3c55d8697098a0c6c306895121f9038e18a903a80eb1ac424286550cae111c1ce81f905d5018e016800710e6410c849919b01c6195c3178087073a08bc03a934303f2018a071c0e3296a023cab9856d17b2111a071d093000e466ca5a808f005a016c14383551396211c4e88227135a08bc4bf88c9044a0bf40d089cf1dd23bb4319825f17b244ac68240d3854209ba052c007171e0d5456e409387b6062a047c0a50bb2024c04781f3059607e405288f9019b424c2ed40a581260294047887303f2157c29d80d328ea0332069c007239248241518198819b254414895011ee50296049808f0abe001cac992c3121607e405280cd0d620eec2b3919b270a021416b818901a5033635480932b2646e404780a503e6242c961855f0ace1cbc9c280cd0109034e0038951052208bc16e8177159d03364a882912a0208bc6978f7107ee3dba052c1f9258605a435883bb0bb9024e047855f005a001c0b3805b25f6000c33d90930a7a466c6e285fb012601ca047c55f005a001c047816700d2016c00188730cf6424c1ce83550a7a38fc8cd865705b227344e880931bfd023e047855f000e029407180cd10e6034a071c0072126034e29d8ee6819b02940038087073a023c2af82ed25ee0b648ee865724fa0314042936d019a14ec34480d3032a49740ad855b004e005408e84d30bda1b62069c007239e0a8c3728e7d000e)))) (q (q (ReplayFast.packedGroup 6 0xb0c6fa411d8cf6001c081828c822f410c29c812c81e71a5c26280f2821b1a5c07ec4c51c8503ce4bf831b1c8503a62af802881170a4404540e7a836468a068c0db022d02de0f085351289023e1de801e806b171c00f4029800e007c01a85c7016e00a45b58e9f0a5100d60148035016e31da01ac035016e00a45498c5b011a2dac306822900be0c4a046c5b7003d00d605b8029011e00d4014808d005a04d4044408d806a00a40458311104207f47f2403580522dac114860d177a2a4c047803501d24cc43e88047a952007a01acb6b006a31d434f80fd02ce2fea01ac54b06222dac114860d0636189c10d929911363a7c5fd90270b620b8a014c035000600a429c850b008e00b44c489cb14220c6c1b7822903d1011e00180290a6614e40864035800600a429c853301e600a4320808d0982000c28585390d2600b44c482ff136d00a60688093003e00d401480e90d2616dc2948b58806b00a407480d101ce007c1df815d008e04744428034823b04cc01480e9063605aa073c0d10126007c5478bb9012e0c6c0998029077e05ac07340d181a200a407440d1803e00b44db85b701a1029e29a83650b1e009c00b8565036606b47a2815101b9021607f8583207d01a616a80a680bf0efc00f40418522540200fc05d0082000c285801f028a017c5a4811d012614e459e8b41098201a42e993d927a22c641348b2a80d30ac40a2805f003e048c5a4405f810a00b40348041000614e4049850b00be174c188866304525044243922702a901d603a838f003d027e1148b7680eb01d40168a0680eb0a4463480030a16025c439801f17e201d45d8809f18ce4f4ca0b40758b620a44634801f0006142c4a7806107124c9c30883c300ea319a077c631149d0186148867b027200fc33680ef0c4e17cc03084ab27ae10bc7ad85db0aca1342030c67b007e157c09c80ef0cda189c2f983e10cfe551c030801f047a0f2c1ee8cab20ea1e549f38157175103be33d8061003e0014077823d1b6e0dea077c67b003e0f74002903900c203bc779813d07720f7465a850f28ed04f61df8fde827304f433d803f00c2007c81c800502721acc2c1850f292d04e601f867f052219ec09e80052072007c2b286ad2372058409c9501045e202a0b0c1fd0b0a11cc1e78326827b00fc33d813d09561aa4489413d8cfe0a4400f867b007e157ca30954700c2513411e813d0b6e390c1958df0827b157c1489461077e16dc272849d0f2a4f9c47840618cf60a4401f855f18b619fc5da804b0f962d8430682292952308a01fc291007e01840b0867b027a31a45fa8b611516308c0b3c5b7034904f601f806102c219ec5fc8167063604f478f8cba82cf00fc03085470cf619fc5da816902b504a618e8f4280c319ec33f8061176a2f1433d867f175219ec33f817b0f2a40145c740618cf6018404b831b027a3cbc1f98cba80c319ec0308c4700ca308a030c67b063604f429d83cb003e08f40304095954653dc1b7403f807e19ec09e867f012a2ed45d481b5173d025601f867b0d3e025409480fd00ca312a094c167012b00fc33d9547027a025c6398c4f0d2e0c6caa792e0807f19ec01f8095012e31f40948c32812b19ec01f80950cfe2ed45e5816982522e7a04ac31b0cf600fca3095470cd61e7400f86fd26c6316a01fc0950cf619fc01f8c7f179e31dc18d86fd056100fe0b4867b2a8e04f433f866d0c4e14ec00f85f308360f841ee803f196605b45e2403f87ba00fc6598bbd02db0efc18d92e082d319ec33f8097176a316c0b3c31b0dfa007a04ac67b0cfe025404b8bb518b60c6c37e8c22812b19ecaa3867f0d3e35fc07e8697012a2f145b8831b11dd0256302809482c319b4354892a82bf349c839415b82de2f2a09ec67b28e9040e7a98dce80b7000c33d858500b64f4c346813d003d016e02e805b003e040c00191b92b26064c0c483cb000e08bc1198090827b00b40ad8065003e000c285802d03ca04f435c817113fa1a649be413d803e000c2859593071e311409e8be482b7007c0ad8c4d13f6564c1fa415b803e000c28583dd02b6230cac983ea82b7000c28585b1077a179c3864151855a3a020a6cc0929ee0bba0a0c655026104de23f8136827714d414d84f0827319fc2c5837d0ac61a1209bc325088104d61888eef0d5e412a098c6b1059a2482097c1d90355016e016805a825b00b402e805a823b00b4034411b8cbe127c35841198c7e06ea078d2c32011034e316885a818324841ce4021804209ca02bc4850d5e015a05fcc5316aa0a845f440b589ba448a057cbc50a2a2e7a052c2f505d20e7203ec5390005017602e835f00f9017611380a5003e410c128806306aa0d7400380b504660174057853306ce01944e386d3072a03c2057c00713860c74821850b015e272202ec00704a208cc0318087071a01742b3822f193a0e5403980ff023902d60528227003e21cc2d890430a1619ec1aa8007016a024c80980c1017e2ecc7828df08183025ca91877114b502fe302888f076a2e1205ac0a504a2089c821850b06aa0d7400389c313a21a6430280b5139214cc1eb8366816b001c4e1831d015f0efc40a897e814b0d5400380af012602945db8ba1044e173418b8df0814b0d540038693014a16e405a40a58b860294057809306aa0d7434980070a5222d401a8b1c815f) (q (ReplayFast.packedGroup 6 0x3424060894281a723d415686270be62284356880102e50196030809f0c4e033403280d50cda23d42f9800927ba152c45e81bc80cb018404f8edf0c4e0334004831127ba152c16684a7043613443638523204e19bc01f844728d5018600f80e30072018406980cd004605bc0048189062203941dc808b0b6e1bf401484cd247611d403240e58b6e00240c483110226165a071c03900c2034c066831104a21904114801f0b6e52a43ea874d065e049c023816b094612fc27984f70a160ee43794047834a073c023815080c3038c069801f00c208a42db94a90f961d5c3eb80e502d2089c0b340e5863a0f8a071c0090332007c3bf80251c59034e2f0813c808f08a4069802901c61f3c02340e384520a8418e87310eb61f9423d85791c22554cab88ca701ca068c1ba910a81a708a418e84cd28461d6c3f28e110742329a060c54300cb13c427b8191051900e618e831b02d5008e066802b027a07e404f8023003e0a042d8900d0472021c016808901a6005c0138065215e12fc01c82290b321f2c9f3816b034a054201cc4bf02de0c743879207081a06e430883b91b3600e2032c01f001219bc01f80e302de062418e80650dfa0f740dc80290b5a159c74487d908361f343f185972af20ee430884f109ee0b340c780c081c7007c11485990f961e4c8e240d3819a008c0168089010e00ac09e801f050216c400482751b9e093c076803f01b618bc9ee887d06ca164c28580f1077202fe37985968057403447a866d0b1e373a011d00d019a047c127821711ea00ac0118061215e12fc0fc809f025205d40b3816f02d208a43c140238056033408f824f201a085c47a81f9013e085401180d30cf242bc08d8029097e1844071831d0fee1f84ab88601017d038e0ba85e502d5034e33780cd023e093c01583112472198c35580092932008c00488f91a12038ca35402b80560334354923880570334015801f0b6e047c1278217042a403447a809f0bfe008c11c8679023600a430885ab25361f62015c0cd023e093c03090af01a6008c0158027023e0fa475481230cc609fc78b412394de15a426b40cd8246466c21280cd1b59048e0918627045e010409d866d0be60f844a885db1ede3d2c2d38f748277176c08e4123813e2544020813d0b321f2c3ab805d02c240b401b83732aa60552010c1231f7500262af813b004220ec2558e3d0066022c29a80610ac6159400482eb01ea03dc3bb9122804300cc09d809f0462157c0148641037202fc0038175063a131411481b10bfe1a5c0dd94bb0946103c398875b08460b2423d95531c3203940e680208277189c118855f006608d411b8323037603542af86dd006619b42f9813b06ae022211bcedf111908d676f888d00c2157c06a42318abe00a401982310c22189c2a8809e8463157c22180330462027c06a801f0cda244c2f984871d1908c62af8029084200cc00f844d090e244a116c2290371089e1df83128393072400f4225852238d20a6c2910299056e148815a812b0a4404a40bf852202fa111c29107a9087614885d084330a4418c403d852200f2044c291011102be14880ae84270a441e441638522058a108c29105a5054e148815282230a44088402585220092107c29126b5080e1488f4884030a441ad41ff852208f20fcc29117f107de1488db683eb0a4477941f385223aea0f6c2910f5107ae148871483d30a4432541e785220b6a0f0c29103d9075e148944c83a30a449a541cf8522224a0e5c2911129071e1488952838b0a441b141bf8522311a0ddc291175106e61488b54836b0a4462a41b38522313a0d8c291128106b61488a3883530a4454c41a785222ed20cdc291162906661488b60832f0a445bd418985222dc20c1c29116fd05fe1488c7e82fb0a44643417b8522302a0bcc29118e105d61488be882df0a4459b416d852230220b5c291171d05a61488bf482cf0a44534416185222b720abc291154d05561488aba82a30a4452f414985222bf20a2c291151504e61488c6c813f0a440038bcb180a535c148809f190a523c10c409f8522027c148813d02722a7c4b681450abe0464014946117960c6c60281a1011605440bc8c82828b0a446028291027a04e454f896d063a051401481a1011605240a8c31101da007c1b994a911d20db20a4c291028a00a434c8a9f190636141a74145852201d4266831d0d3213f45bb413d8522535a09cc291060904d62668028823b189c76f811a822f1a041924105a47600a2081c50f003d03ae1d9801e80ef123c00f40338abe410c29c8533003e23cc0758077237200ca03bc8730206410c29c906b0b6214cc09f90430a7200b403b80eb0a66157c00f81051b1e08a47294105803e041409a4103a08621cc29c8077003e14cc285812d0ba600b44da89bd1d0a057a075d04300ee14cc1e5407791e601dc063810325ca117c0818077018e23cc94f855f01d60e2c135410380ee090c06390430a6623cc94f85630aca157c33d82eb08c6116c879810307c23c5c08e85d88207083c99d4077a08614cc479929f0aca158c06e85850a72157c43985b1022e46e42e98077027e007c014867b00660ee48bb913d2166115c7498007020603cc118804f01ee0f44830828c826b00a434b8211148900ce09f867b0292001c6de800b020600ca03bd18900ee0eac23141239ec6) (ReplayFast.packedGroup 6 0x1c061411d80d2116a061c32f00ba0c6c061411b9f9e3e640178fb28233020c43840f181e2027a089c009000903f60b3813302d103c60f38d9481df02349d140ed811a14a2071d00f00e5029e0c48021032d028602e815480f3153c99383890c7237e41a3834b018e0e7414a818729f9001600281f1001607d402080e2800b00140fa80a101da08a403c8241030501e603c807f03ea001405080ed0452078407481190d2e00e426280831c8623b402f8223014e0662076c00b0b320bbc3e587d50e9a03b4074804b02c503b6005817b09b6058a050c1f50016053203cc3a703ee002c0a6800b03ee03b400580070142002c18d80790de208a40c180e90d2e023c07e40ed836a08b400386f1063606ea071c5990faa1d3402e80bf80820cbc18d8044816f031c18040b583da028e08193aa8143084c12982a502d5016602c816e80ff00640454059814205d200cc02d01f6028c2d880190066002c02c8e9300fe017c070407f800e282450684db1391016601680a30b620064019805880f70e741b9874702e101660038229135a26f403c89c0801702dc071805903fa07a400580198ba6028a005c0b700b207f40f48007001600cc374801906ee1b0a00cc05903fa02dc36180e3016e01640fe81e9000e002c18f80bb0066075437486a710521b144128759006a09441b58a4500320a8415d864f017e1c94ad04059816e016403e86c3016e016403e80070016291401986e900f60ddc475898d016e038c019807d0dd200b403f832d2b42263a03dc059000e038c05b807d148a00cc3748133025627241bb88eb131a01fc19695a11411016607180b7024e07a402c80b501d2130c09981cb02ce04642b281030432158c6908eef193a01ec0ca81470a0609a43d140e580be32ea05ac059016a02dc012860d0d261ffc3e8805f288102d6099815680b302dc012860d016a05e4349814500b21ffc39982fb02d203b40db80e481db02dc012860d0d261a743b087eb000e0862072c02504520b3a05ac0e300b202dc0e385650ac6348202cc0e3016e05140e381e91dde0dcc0b4805901d2046426281a1058e086202cc0b702d200943068179016a083c0038059043102d605b81e91dde02d400390bc816b02dc0f4802504523bbc0a281c7024e02d410e80b1079607fc2df8dd503b604ba071c0b7025a01f402e803d807a06b205bc12701f6038c0458055904255b405b805481c71594093800701c614d41a4894481c703ec04540df806a26f206ac03929f5024e049812c81a711dc95740cd80d20bcc01480271b81032e0478786803f104c00f40c18832007a05fc499003d02ae1f8801e81330f0400f409187de007a041c3dd003d020628a801e80e7151c2ba406d8a8e06ba014c55b005101a621a802880cb158401440618ad200a202bc5670051011600380c2808716341cf403f81b603ba017c05d21d100ae02e91968047017497c4021892a007a00ac039065d004e0bc81a706ee05a2006c487216e001c006865b205e46347af8017008a004c27c8487216e001c153800d0cb646347af902f002e004c125804300ba007c32083dd002a14542878ab1012e12ac1028020802b3db47ee8f9b1f86380417080688027010c2d880670a16064c041853700ba007c1ce907d07ba105c3ba87730f2e1e4c9b185ad15622b1419b8098801b000c07f808100263d7c0c9800d0cb213741ce400d8006001c07f8081002e092c1538f5f0a6e00bc009815d0086472400f80830326064485b89710886129c32f84832aaa070c02e83dd1d36003419b8de51cb23de47958f47057a475a006c41d1e6639a436a8df48013001c006867b0012000c9e0853702590026006867b278208cc00180230012152c043802b007e007c02b80610192036423e94b5090229ac29e839900ca117402180ad0122005473340658c52116473e91771d990186006867b010e00ac01f8057004600242a581310c4e04dc32b806101da0e3449080cb08b602ac031c45907a10186006867b278204b202bc4a7028100ae015800d00b6008c00482550eee1982015c00d0cf64f0418a868d23ba0e548494023801a19ec347800d0cf6159c2b4808709061a3400685d3045e08cc2d88057010e15a433d802300c2018c8dc801f0056002406083cb0a7a057406680df107e1dac0398205017e01cc25f9545067601940178cc3013201b43678755038a0cdc1db81ef1bc50336004800d0cf6018404385690ace0332048c22f0121030600685690cf6008c030806301810336a9782ea8183133405fc6db0ab5015e006800927a6015c01b40638cf60c94a4640618972003403084af04b2018a032cab1156e240455a406387760e8a030c0610cc2003433185d30d5e018a030d29f001a19ec2b3803f0cae04c201fc873001900ae011800d0cf6232a011c00d0cf6189c090802311ea24ac42685f28047003433d81210ce6382c006867b02420e54006829f0ba608bc0b285b10056189c004876b000601cc2858f590046564c0964023803e081405f400d801203340118061013e189c76f8065114207ac01f86730cda163c08e81210ace16c42b4907d003e304c8ef92990ed6106c243828d089a087c0068df1037d00fe450800911ea00fcaaa82af048a4a6201fc6270be610dc47a88a11dbe002410680d30242309c01f85691826))) (q (ReplayFast.packedGroup 6 0x462c01e800501f6000c29b86890026462c70e84e901ce0e6c40d828c803b00140018537002613a407d801d1c3a462c020868907fa3424127839b0519010600280130006462c29b80fb1c3a00f61cd8718805700142e98636804b174c919401d8026368c00280030a6e004c8dd80fb003a32240528d09049d007600285d3118608a40418f6a80270014001853701f6142c00e8013231238fc8358093000e00942e98135020a074c054818d22aa14b483e8463005600b44618229057100ae015802d02e226f41d789b8805726cc1ab8b1a804b00b400280fb04560014001853702e20c7434b801d002603ec8c486890b6200240038045004a18443588053010a078c957806d0192118c41188c30081004e002801d01f600ac08280130ba600f483480d2807b001400e802b020a1a5c00186890b6214dc07d803d005a05c418e80250c221ac40f1806d00864aba022c005000614dc7494043800a000c29b801d005a004c2e980fb08fa010c22d88c28087001400e80130ba6000c016853701f6418c749847d0192001c01581050b62116c020c0b10382261404780f2807b0014015810501f608aa015c005000614dc0968005008601040018537017202a407d80070f1e00a4015803984120012015c005000600b400e80430d12010429b80a90172001c3c780292aaa42fc8e384eb1e32002405e83e501f6118c461803d002a11f401c802a802b00b41878d21193a077400a4043800a0104001801d0a6e13ac05c86890bf6001c096878f1e320a32020c005000614dc07d809d000a000c29b812d000e00140018537003a1e3c2e980bd07ca13ac054868901f6471c0148281061e0c2485f8041020e118c0b9802d118600f49808015802a02ac08d8f1480830014001853701521e3c1ca8028807302ac01c8ec6807b238c4828df6807335747cc402b88ba33340088d431a5a0af44d9402984ee0e7200ec005000614dc44080130d1a21cc3378029003a0e7427b90bd0f1e02a4770401d800a004c43980030a6e03ec187802b10460072015c00500261a343378881000614dc27b80a90f1e0a4a014c00510e6000c29b80fb0139009604184c511d900566a18d3919f600ac688401381260012007c2291359002e03f812c800b001400a800b002604f404680090c82027c1288083000e003c114804703e63ae2007c18302a6187c2d74005801e004c0e88005013e1a5400a808d0baa01e401483b9004a049c0a680390c2600f201cc22900721bc201ec0a7255100a60e894b7013d009600580150026175403c808d020a00e4014400f8026009422181d1011a001c0f3800b013e1a5407887c910264a4c49c93a50fb2026420d820701aa16a4007813502120482012c01303ce075c7588110800b004c00a800b000a01fc29a800906223bbc0f181fa802700540058025002600f419c807e807b001c005802500260024068803d098a020c0f6808d00721fdc39187dd0f4616b42808509066e02ba01ec13500d20d4a009c007002a002c01285d5011a0014009803901a200a409a806902420334030802703b219b420a8dcf051d00a634b80291d56065a014c6970a51004e2ea808d0456002c2f08135005201a40ad925d06a61a8c00984850b1e17dc127920f05b90096005802507ca00f40208043000e386a021c03d04020164021803502fa05fc0fb81c8808700f410084b3004a0f942ea80831fe1010600a807f0a860b7c259820101063fba01ec08b002a0c4402c800b007a001c41080551dde021c258878100e100f600a8311007a005418880590ae6078c223403d819e036c06480d90e7d0096005858d004a010c02c85f3090a3ad415f4025886601640038116802b00540f885d703ea017402085990faa1d34117800b042202fc7b781271b51005604680150016010400485990f960174022815503360c6c0258693026a13f200ac60d0141004e06b90a08017032c005802502ce05a411480130cce080c1b74013804a004c07e8341210e001c00a400b807a002c012811f01d205a434b80a2807b00940b4811f001602d2012c699023e0c7434e874d004a00f41978229023e028c0cc403d8016089201bc00706d200da012c11f0d32004c40c879d0ffe1f44ac38199004a4952009c0950026087c00481ed023e03ba009c05d012a00f40048179023e001c0098810807b00f4a3a80c2807b00f4032800b012a017c188811f00ce198c2d880e080cf017c25585830796040c7b34065812a00b404483111dde07f402f811f03c201cc032900f0b16121c258809b09ba077c91c80670b6248f43ba81030181019604a80090b06019405b843c80e7002407180090b06078c039848527b9038e0f180e28187025402f800903da047c061834d0049030e08f93ae807b0254004819b0d26047c01e800b018500f60a484c1012a00240cd8693023e3cdc01e922c812b04e40b6831d02060252091c021022500a603480290ce61a8a061c0410185047e30680cb8332040c02f811880b30164065811f00121a642bb8201010302048a441219b8200a2089c083006a007a065c11300b206a40c48699001206cc10080ca80b300240b68059070205ba02cc00902da05d434b80e907b2124c0b7805926224f241148ca280b3059c02c800902da05d434b80e907b2124c1c8411f801207da061c69d0e9a) (q (ReplayFast.packedGroup 6 0x3c00080970016000c28580068017001400685d3001648ca003c02b000a001c006800f04a20024001850b0002025c54d8bc3127e2dba006c12d00ba0004004800d15fe1a4c0768ab0801b003400287950f421e6c3ee84c10022000c28580830a0a0cdc04685ac8023001402e807d0812001402e80030a1600040038ac51456020c3d79364801b0014001850b0025002e0028003001616240069041000a0004001853d0326007a006c0050006002c02e80010b120794243850b002a0034935857f0f821e5c008801380be41ca008c60d156100361ec8a35063a006a005c05d000a002c008865b073a0dcc006801f090e004c00280030a16000400a8d1d012e0f64a19904d146900560048a3b15be0c7400b4011800a002c006801f045e0044243800911021a343378015021e05dc011801d202211542538352804700142bb807d029d0076002868d0cda19bc44080090006142c81680170036072468e8f5927a21ecc230841b201603346bd83770d99006e00280030a1600040128096802f0014001850b00024fb41b78afe802b0014004800100ba04b45158a31145a28ec03e837704ce0602006c0050022002c24380090006142c000800d01fe052c8798251001e14f418885d327b2021c00d865f073a49f425384611aae0dcc17c806922421a5c00a8a9b1a3a008c0728a8c802b16fc298809105820b9a008c00500160004754906f0022003418885d327b250548bd865e8023000400591770d7a007c003812d268e0652005c005002201f400540118012001c727806f0739002600280090cf600cc01d8007002200542599069002e11dc9c284bb04f203fc07c8461003a01b48d080690db500762df85310156231200bc0050002001c04380330012005483481010cf600f402e818b1d52018c8378dcf1f09005600280110cf600f4004805d031600040038087006200ec00a91771d52018c8378dcf009e012414685fb1b82070200ac005002219ec01e800900ba062c0038087005a00c400e801521e6005c18785fb015a10040ca4017800a43cc01e800900ba062c003867b004e02b400b804d1b9e0a32013d0f3002200f4004805d0316001c07a852d032a399c01381d9005100562318014803b000405d8a0900be39aa00ac005002200c401d805b003a07040ee801500da015a00ec00500b600f4004805d0316001c8ff93c901661e3400b8028802b001402d80110cf600f4004805d0316001c043802d006607740d58037004e07641c58dcf04420072008c0050cf600f4004805d031600040038087005a00c40198003027e1b940c2818f032239f41f2804100a200a4aaa8dcf048600e418790bf08c600fc00880dd193a00540ee8fc91f263c440178fac8023036423e81150416004440480ab11c60492020c001002e009c0a14031890e00c403b803f000a19ec01e800900ba062c00080070f1200ec01888730b620bc45af8bf31efa069430686990452319c87e8eb91d2e12fc2628611023a3c6435893750d76335a01fc005007a00ec00080090006142c5a98c4517ce0c7428b403d8062008401e8605010100f600291b90d2a1a6434b803100420004019800908de01d45978229010632c465084b320c212f4034937508c100ee002803110e616c401e846f007500f6002800100122a24001850b00be41cc3cd87d1117e292a01dc00114ca181434c80eb006300140198001012e000c285803102661304041908d09c100c600280330002025c00480030a162a5c015c05f02bd0096a19836e80470c7418d8b90803b12cc00088c3060e39ac1968f648037001403e8311003e174c75640198042006a009c07d0259003e002807d00310006002800100264b94027918501ee0e7400180c5018e14dc8c484e9000e04b438c83930d123c64073828c80030014001801309d20ee429b801d22e20234003802d025a00ac1908e9302e20c7400081d9021a0482000c005000614dc016801301f600740969171000e00ac0b8906902b212cc22183211bd60174819808d090e13bc01e800f0062008c36486cb0eda1b5c000832d22da464c6ec8daf004a375a000c0050006004c277801d090e14dc8b8808d206603ec096800700560c84259844320d2056401681711bd600f40078e9300ba00040ce91bf007601bc03d403b857a44a2007c005000614dc016831d19de001c00984ef0772136428580c10eea1d6401f8cdb000233546678cdd0076003c236833506da46cc8ec84ca807f0cb4675810b198100f601e8d17065a334a01ed0690966110c02e803d000238e4114819c807b01741968f271b863c9436f86c90eda034c2a4402580da152200fc00527b200aa00ec005000614dc096801d003e00140018537005a00944de401f803a001432080130772000c29b80fb0a1600b44dc8e9301be020c010806b003d0076003802d000a00940028013003a000c29b83b9007a023402286890082263c01f80428083001400180fb0a6e004c1dc80450d1202348dd84e90a1601040738047131608a404180211ed5011e00280030a6e00fe0b88005063a000c00984e901ce13bc1dc8229117e20c43e5819f03ba1d5c36d836d007e0dcc01b4041811a183413187750082048c50e4045800a023443980430452053c0108cb6808718345128041883e22fa01ec0050026000c29b80fb1c3a) (ReplayFast.packedGroup 2 0x6017c003800100120de4000800900160012001c00b000200240068003000b31bc5af869301d9000e00280070042003400080090016000c285800f19ea00d40358112801f0014001850b0031003600280030a160462003c005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36888 : (runProg 6 (evenMask 217) (s36888,get4 s36888 0) p36888).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h50 h51 h64 h94 h96 h100 h107 h111 h114 h115
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u49 := (R u57 (R u51 (R u50 Z2509 50) 51) 57)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s36888 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7848,(R u1 Z4 1)⟩,⟨(R Z806 u78 78),Z4858,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1830,(R Z5570 u93 93),Z1830,Z1830⟩,⟨(R u62 Z2780 62),Z7018,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4082 u78 78),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1003,(R Z5010 u78 78),Z1003,Z1003⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5852,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3069 u107 107) u115 115),Z7176,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4376 u93 93) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1204 u32 32),Z5168,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R (R u43 Z2210 43) u47 47) u59 59),Z6763,(R (R (R u43 Z2210 43) u47 47) u59 59),(R (R (R u43 Z2210 43) u47 47) u59 59)⟩,⟨Z3446,Z7339,Z3446,Z3446⟩⟩,⟨⟨Z573,(R (R Z4737 u78 78) u93 93),Z573,Z573⟩,⟨(R Z1578 u32 32),(R (R Z5419 u93 93) u100 100),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6888,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3670,Z7583,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u50 (R u26 Z873 26) 50),Z4900,(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1879,(R Z5669 u100 100),Z1879,Z1879⟩,⟨(R u51 Z2842 51),Z7052,(R u51 Z2842 51),(R u51 Z2842 51)⟩⟩,⟨⟨Z267,(R Z4142 u100 100),Z267,Z267⟩,⟨Z1032,(R Z5053 u78 78),Z1032,Z1032⟩,⟨Z2054,Z6375,Z2054,Z2054⟩,⟨(R (R (R Z3232 u47 47) u59 59) u64 64),Z7223,(R (R (R Z3232 u47 47) u59 59) u64 64),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4474 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5215 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6791,Z2253,Z2253⟩,⟨Z3503,Z7390,Z3503,Z3503⟩⟩,⟨⟨Z609,Z4760,Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z5453 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u51 Z2619 51),Z6906,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3716,Z7625,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3983 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R (R (R Z4925 u78 78) u86 86) u100 100),Z938,Z938⟩,⟨Z1923,(R Z5707 u100 100),Z1923,Z1923⟩,⟨Z2878,Z7074,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4208 u86 86) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1086,(R Z5090 u100 100),Z1086,Z1086⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6717,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3327,Z7267,Z3327,Z3327⟩⟩,⟨⟨(R Z490 u90 90),Z4545,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1381,(R (R Z5251 u86 86) u100 100),Z1381,Z1381⟩,⟨(R (R Z2292 u100 100) u107 107),Z6822,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3551,Z7489,Z3551,Z3551⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4783 u86 86),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u50 Z1728 50),Z5490,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u51 Z2674 51),Z6931,(R u51 Z2674 51),(R u51 Z2674 51)⟩,⟨Z3759,Z7713,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z979 28),(R Z4965 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5771,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7111,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4323 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5127 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6744,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3384,Z7299,Z3384,Z3384⟩⟩,⟨⟨Z548,Z4659,Z548,Z548⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5275 u86 86),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u111 Z2431 111),Z6862,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3596,Z7537,Z3596,Z3596⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4822 u93 93),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5530 u93 93) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2719,Z6959,Z2719,Z2719⟩,⟨Z3801,Z7802,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4865,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5584 u93 93),Z1834,Z1834⟩,⟨(R u62 Z2787 62),Z7029,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4092 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1012,(R Z5018 u78 78),Z1012,Z1012⟩,⟨Z2035,Z5979,Z2035,Z2035⟩,⟨Z3105,Z7184,Z3105,Z3105⟩⟩,⟨⟨Z387,(R Z4392 u93 93),Z387,Z387⟩,⟨(R u96 Z1213 96),Z5176,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R u43 Z2215 43) u47 47) u59 59),Z6767,(R (R (R u43 Z2215 43) u47 47) u59 59),(R (R (R u43 Z2215 43) u47 47) u59 59)⟩,⟨Z3454,Z7363,Z3454,Z3454⟩⟩,⟨⟨Z579,(R Z4743 u78 78),Z579,Z579⟩,⟨(R u96 Z1586 96),(R Z5424 u93 93),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2498,Z6893,Z2498,Z2498⟩,⟨Z3677,Z7600,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 (R u26 Z882 26) 50),(R (R Z4904 u78 78) u86 86),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨Z1897,(R Z5684 u100 100),Z1897,Z1897⟩,⟨Z2854,Z7057,Z2854,Z2854⟩⟩,⟨⟨Z271,Z4150,Z271,Z271⟩,⟨Z1046,(R Z5058 u86 86),Z1046,Z1046⟩,⟨Z2064,Z6423,Z2064,Z2064⟩,⟨(R u111 Z3254 111),Z7229,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z447,(R Z4488 u100 100),Z447,Z447⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5221 u86 86),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2258,Z6798,Z2258,Z2258⟩,⟨Z3521,Z7409,Z3521,Z3521⟩⟩,⟨⟨Z625,Z4766,Z625,Z625⟩,⟨(R u65 Z1694 65),Z5462,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u51 (R Z2634 u49 49) 51) u59 59),Z6911,(R (R u51 (R Z2634 u49 49) 51) u59 59),(R (R u51 (R Z2634 u49 49) 51) u59 59)⟩,⟨Z3722,Z7639,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3995 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u115 115),(R (R Z4933 u78 78) u86 86),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1931,Z5716,Z1931,Z1931⟩,⟨Z2888,Z7080,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),(R Z4216 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1098 u30 30),Z5095,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),Z6724,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,Z7274,Z3351,Z3351⟩⟩,⟨⟨(R u43 Z500 43),Z4560,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1387,(R (R Z5257 u86 86) u100 100),Z1387,Z1387⟩,⟨Z2313,Z6833,Z2313,Z2313⟩,⟨Z3568,Z7496,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),Z4803,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z5503,Z1756,Z1756⟩,⟨(R u50 Z2679 50),Z6937,(R u50 Z2679 50),(R u50 Z2679 50)⟩,⟨Z3763,Z7771,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z155,Z4046,Z155,Z155⟩,⟨Z983,(R (R Z4977 u78 78) u93 93),Z983,Z983⟩,⟨(R u7 Z1984 7),Z5784,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z7145,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4332,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5134 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6749,Z2164,Z2164⟩,⟨Z3390,Z7307,Z3390,Z3390⟩⟩,⟨⟨Z553,Z4671,Z553,Z553⟩,⟨Z1464,(R Z5289 u86 86),Z1464,Z1464⟩,⟨(R u111 Z2443 111),Z6867,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3611,Z7544,Z3611,Z3611⟩⟩,⟨⟨Z773,(R Z4838 u100 100),Z773,Z773⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5540 u93 93),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2744 u49 49),Z6966,(R Z2744 u49 49),(R Z2744 u49 49)⟩,⟨Z3823,Z7814,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4880,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,(R Z5656 u100 100),Z1838,Z1838⟩,⟨Z2825,Z7041,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4112 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1019,(R Z5033 u78 78),Z1019,Z1019⟩,⟨Z2042,Z6095,Z2042,Z2042⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7202,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4411 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1226 96),Z5190,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u43 Z2245 43),Z6774,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3470,Z7372,Z3470,Z3470⟩⟩,⟨⟨Z587,(R Z4749 u78 78),Z587,Z587⟩,⟨Z1598,(R Z5430 u93 93),Z1598,Z1598⟩,⟨(R (R Z2556 u114 114) u115 115),Z6897,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3694,Z7605,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3927 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z913 u86 86) u114 114),(R Z4911 u78 78),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1902,(R Z5690 u100 100),Z1902,Z1902⟩,⟨Z2865,Z7063,Z2865,Z2865⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4182,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1072 u86 86),(R Z5063 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,Z6635,Z2076,Z2076⟩,⟨(R (R Z3259 u125 125) u128 128),Z7258,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z458,(R Z4504 u100 100),Z458,Z458⟩,⟨Z1341,(R (R Z5227 u86 86) u93 93),Z1341,Z1341⟩,⟨Z2268,Z6807,Z2268,Z2268⟩,⟨Z3530,Z7443,Z3530,Z3530⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4772 u86 86) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1701 65),Z5469,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z6919,Z2666,Z2666⟩,⟨Z3733,Z7665,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,(R (R Z4952 u78 78) u93 93),Z970,Z970⟩,⟨(R Z1950 u46 46),Z5747,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2902 u64 64),Z7086,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4240 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,Z5101,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z7283,Z3357,Z3357⟩⟩,⟨⟨Z525,Z4578,Z525,Z525⟩,⟨(R Z1391 u92 92),(R Z5264 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2320 u46 46),Z6849,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3582,Z7507,Z3582,Z3582⟩⟩,⟨⟨(R u71 Z733 71),Z4810,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5507,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2685,Z6944,Z2685,Z2685⟩,⟨Z3780,Z7778,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4056 u78 78) u86 86),Z164,Z164⟩,⟨(R u28 Z987 28),(R (R Z4995 u78 78) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1996 7),Z5788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7153,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4354,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),Z5146,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6753,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3422,Z7313,Z3422,Z3422⟩⟩,⟨⟨Z557,Z4722,Z557,Z557⟩,⟨Z1473,(R Z5296 u86 86),Z1473,Z1473⟩,⟨(R u111 Z2451 111),Z6876,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3639,Z7559,Z3639,Z3639⟩⟩,⟨⟨(R Z784 u32 32),(R Z4845 u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1822,(R Z5547 u93 93),Z1822,Z1822⟩,⟨Z2761,Z6988,Z2761,Z2761⟩,⟨Z3829,Z7825,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4886,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1844,(R Z5662 u100 100),Z1844,Z1844⟩,⟨(R u51 Z2832 51),Z7046,(R u51 Z2832 51),(R u51 Z2832 51)⟩⟩,⟨⟨Z247,(R Z4124 u86 86),Z247,Z247⟩,⟨Z1023,(R Z5040 u78 78),Z1023,Z1023⟩,⟨Z2049,Z6307,Z2049,Z2049⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7213,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4419 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5210 u86 86) u100 100),Z1235,Z1235⟩,⟨(R u43 Z2249 43),Z6780,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3475,Z7381,Z3475,Z3475⟩⟩,⟨⟨(R Z596 u92 92),(R Z4754 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 Z1640 96),(R Z5447 u100 100),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u50 (R Z2582 u49 49) 50) u58 58),Z6902,(R (R u50 (R Z2582 u49 49) 50) u58 58),(R (R u50 (R Z2582 u49 49) 50) u58 58)⟩,⟨Z3710,Z7613,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3977,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z4919 u78 78),Z917,Z917⟩,⟨Z1914,(R Z5703 u100 100),Z1914,Z1914⟩,⟨(R Z2874 u115 115),Z7068,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4199 u86 86) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,(R Z5070 u86 86),Z1079,Z1079⟩,⟨Z2080,Z6695,Z2080,Z2080⟩,⟨Z3321,Z7263,Z3321,Z3321⟩⟩,⟨⟨Z481,Z4524,Z481,Z481⟩,⟨Z1352,(R (R Z5234 u86 86) u93 93),Z1352,Z1352⟩,⟨Z2287,Z6813,Z2287,Z2287⟩,⟨Z3546,Z7470,Z3546,Z3546⟩⟩,⟨⟨Z663,(R Z4777 u86 86),Z663,Z663⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨(R u51 (R u50 Z2670 50) 51),Z6924,(R u51 (R u50 Z2670 50) 51),(R u51 (R u50 Z2670 50) 51)⟩,⟨Z3739,Z7680,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z975 28),(R Z4958 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1963,Z5765,Z1963,Z1963⟩,⟨Z2914,Z7100,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z331 71),(R Z4252 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5108 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6740,Z2136,Z2136⟩,⟨Z3375,Z7293,Z3375,Z3375⟩⟩,⟨⟨(R Z544 u107 107),Z4640,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R Z5269 u86 86),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2339,Z6857,Z2339,Z2339⟩,⟨Z3591,Z7517,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R Z4815 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u43 Z1767 43),(R (R Z5524 u93 93) u100 100),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z6953,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,⟨Z3786,Z7793,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4068 u78 78) u93 93),Z181,Z181⟩,⟨Z997,(R (R Z5001 u78 78) u100 100),Z997,Z997⟩,⟨(R u71 Z2013 71),Z5836,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7168,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4362,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),Z5153,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6758,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3428,Z7325,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z563 28),Z4732,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1568,(R Z5309 u86 86),Z1568,Z1568⟩,⟨Z2472,Z6884,Z2472,Z2472⟩,⟨Z3658,Z7571,Z3658,Z3658⟩⟩,⟨⟨(R u96 Z801 96),Z4849,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1826,(R Z5562 u93 93),Z1826,Z1826⟩,⟨(R (R Z2770 u118 118) u125 125),Z7012,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3835,Z7832,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,Z4860,Z811,Z811⟩,⟨Z1831,(R Z5571 u93 93),Z1831,Z1831⟩,⟨(R u62 Z2781 62),Z7020,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4084 u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1006,(R Z5013 u78 78),Z1006,Z1006⟩,⟨(R u71 Z2022 71),Z5869,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,Z7177,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),(R Z4383 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1205,Z5170,Z1205,Z1205⟩,⟨(R (R (R u43 Z2212 43) u47 47) u59 59),Z6764,(R (R (R u43 Z2212 43) u47 47) u59 59),(R (R (R u43 Z2212 43) u47 47) u59 59)⟩,⟨Z3447,Z7341,Z3447,Z3447⟩⟩,⟨⟨Z574,(R (R Z4739 u78 78) u100 100),Z574,Z574⟩,⟨Z1579,(R Z5420 u93 93),Z1579,Z1579⟩,⟨(R u111 Z2485 111),Z6889,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3672,Z7584,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z875 26),Z4901,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1885,(R Z5670 u100 100),Z1885,Z1885⟩,⟨(R u51 Z2843 51),Z7054,(R u51 Z2843 51),(R u51 Z2843 51)⟩⟩,⟨⟨Z268,(R Z4143 u100 100),Z268,Z268⟩,⟨Z1038,(R Z5054 u78 78),Z1038,Z1038⟩,⟨Z2055,Z6383,Z2055,Z2055⟩,⟨(R (R Z3233 u59 59) u64 64),Z7225,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4476 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z5218 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,Z6793,Z2254,Z2254⟩,⟨Z3505,Z7393,Z3505,Z3505⟩⟩,⟨⟨Z615,Z4761,Z615,Z615⟩,⟨(R u1 Z1672 1),Z5454,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u51 Z2620 51),Z6908,(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3718,Z7626,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,(R (R Z4926 u78 78) u86 86),Z945,Z945⟩,⟨Z1924,Z5710,Z1924,Z1924⟩,⟨Z2881,Z7075,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z319 71),(R Z4212 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5091,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6719,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,Z7270,Z3328,Z3328⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4548,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1384,(R (R Z5254 u86 86) u100 100),Z1384,Z1384⟩,⟨(R (R Z2293 u100 100) u107 107),Z6824,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3563,Z7490,Z3563,Z3563⟩⟩,⟨⟨Z705,(R Z4799 u93 93),Z705,Z705⟩,⟨(R u50 Z1729 50),Z5491,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u51 Z2676 51),Z6932,(R u51 Z2676 51),(R u51 Z2676 51)⟩,⟨Z3760,Z7714,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4038,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,(R (R (R Z4967 u78 78) u93 93) u100 100),Z980,Z980⟩,⟨(R (R Z1976 u110 110) u118 118),Z5772,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7114,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4328,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5128 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u58 58),Z6746,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3385,Z7300,Z3385,Z3385⟩⟩,⟨⟨(R u28 Z549 28),Z4666,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5276 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u111 Z2435 111),Z6863,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3606,Z7539,Z3606,Z3606⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4823 u93 93),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5531 u93 93) u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2735,Z6963,Z2735,Z2735⟩,⟨Z3803,Z7808,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4866,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z5586 u93 93),Z1835,Z1835⟩,⟨(R u62 (R u50 Z2789 50) 62),Z7037,(R u62 (R u50 Z2789 50) 62),(R u62 (R u50 Z2789 50) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4095 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1015,(R Z5019 u78 78),Z1015,Z1015⟩,⟨Z2036,Z6031,Z2036,Z2036⟩,⟨(R (R Z3118 u122 122) u128 128),Z7197,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4396 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1215,Z5177,Z1215,Z1215⟩,⟨Z2242,Z6768,Z2242,Z2242⟩,⟨Z3456,Z7366,Z3456,Z3456⟩⟩,⟨⟨Z581,(R Z4744 u78 78),Z581,Z581⟩,⟨(R u96 Z1588 96),(R Z5427 u93 93),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6894,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3689,Z7601,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 (R u26 Z884 26) 50),(R Z4906 u78 78),(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨Z1898,(R Z5685 u100 100),Z1898,Z1898⟩,⟨Z2855,Z7059,Z2855,Z2855⟩⟩,⟨⟨Z286,Z4152,Z286,Z286⟩,⟨Z1049,(R (R Z5059 u86 86) u93 93),Z1049,Z1049⟩,⟨Z2070,Z6603,Z2070,Z2070⟩,⟨Z3255,Z7232,Z3255,Z3255⟩⟩,⟨⟨(R u26 Z452 26),(R Z4498 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u26 Z1296 26),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2259,Z6799,Z2259,Z2259⟩,⟨Z3522,Z7416,Z3522,Z3522⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4767,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),Z5463,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u51 (R Z2635 u49 49) 51) u59 59),Z6912,(R (R u51 (R Z2635 u49 49) 51) u59 59),(R (R u51 (R Z2635 u49 49) 51) u59 59)⟩,⟨Z3727,Z7660,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u115 115),(R (R Z4934 u78 78) u86 86),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1937,Z5730,Z1937,Z1937⟩,⟨Z2897,Z7081,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z324 71),(R Z4224 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1100 u30 30),Z5098,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2102 57),Z6725,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,Z7276,Z3352,Z3352⟩⟩,⟨⟨(R u43 Z503 43),Z4562,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1388 u92 92),(R Z5258 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6834,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3569,Z7499,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z716 7),Z4805,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5504,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u50 Z2680 50),Z6938,(R u50 Z2680 50),(R u50 Z2680 50)⟩,⟨Z3775,Z7772,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z156,Z4048,Z156,Z156⟩,⟨(R u28 Z984 28),(R (R Z4991 u78 78) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z5785,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59),Z7147,(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59),(R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59)⟩⟩,⟨⟨(R u7 Z341 7),Z4340,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5136 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z6750,Z2166,Z2166⟩,⟨Z3412,Z7308,Z3412,Z3412⟩⟩,⟨⟨(R u28 Z554 28),Z4712,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1469 u30 30),(R Z5290 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6868,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3613,Z7547,Z3613,Z3613⟩⟩,⟨⟨(R Z779 u32 32),(R Z4839 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1819,(R Z5541 u93 93),Z1819,Z1819⟩,⟨(R Z2745 u49 49),Z6967,(R Z2745 u49 49),(R Z2745 u49 49)⟩,⟨Z3824,Z7817,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4881,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1839,(R Z5659 u100 100),Z1839,Z1839⟩,⟨(R u51 Z2826 51),Z7042,(R u51 Z2826 51),(R u51 Z2826 51)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4113 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1020 u92 92),(R Z5034 u78 78),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2044,Z6155,Z2044,Z2044⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7203,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4412 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1227,Z5191,Z1227,Z1227⟩,⟨(R u43 Z2246 43),Z6775,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3471,Z7375,Z3471,Z3471⟩⟩,⟨⟨Z590,(R Z4750 u78 78),Z590,Z590⟩,⟨(R Z1605 u93 93),(R Z5443 u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u50 Z2576 50),Z6899,(R u50 Z2576 50),(R u50 Z2576 50)⟩,⟨Z3696,Z7607,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3974 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4913 u78 78),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1903,(R Z5691 u100 100),Z1903,Z1903⟩,⟨Z2866,Z7064,Z2866,Z2866⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4184,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5065 u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),Z6639,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3317,Z7259,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z459 26),(R Z4506 u100 100),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u28 Z1346 28),(R (R Z5228 u86 86) u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2280,Z6809,Z2280,Z2280⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩,⟨⟨Z653,(R Z4773 u86 86),Z653,Z653⟩,⟨(R u65 Z1703 65),Z5470,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u51 (R u50 Z2667 50) 51),Z6920,(R u51 (R u50 Z2667 50) 51),(R u51 (R u50 Z2667 50) 51)⟩,⟨Z3735,Z7668,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R (R Z4954 u78 78) u100 100),Z971,Z971⟩,⟨Z1951,Z5748,Z1951,Z1951⟩,⟨(R Z2904 u64 64),Z7087,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4244 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R (R Z5103 u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩,⟨⟨Z540,Z4584,Z540,Z540⟩,⟨(R Z1392 u92 92),(R Z5265 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u111 Z2332 111),Z6851,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3583,Z7508,Z3583,Z3583⟩⟩,⟨⟨(R u71 Z736 71),Z4811,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1763 u114 114),Z5508,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2710,Z6947,Z2710,Z2710⟩,⟨Z3782,Z7780,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z165,(R Z4062 u78 78),Z165,Z165⟩,⟨(R u28 Z988 28),(R (R Z4998 u78 78) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2007 71),Z5821,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4356,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5147,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6755,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3424,Z7316,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z558 28),Z4724,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1553,(R Z5297 u86 86),Z1553,Z1553⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6877,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3652,Z7562,Z3652,Z3652⟩⟩,⟨⟨(R u96 Z790 96),(R Z4846 u100 100),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1823,(R Z5548 u93 93),Z1823,Z1823⟩,⟨(R (R Z2766 u118 118) u125 125),Z7001,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3830,Z7826,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5664 u100 100),Z1871,Z1871⟩,⟨Z2833,Z7047,Z2833,Z2833⟩⟩,⟨⟨Z263,Z4130,Z263,Z263⟩,⟨Z1024,(R Z5041 u78 78),Z1024,Z1024⟩,⟨Z2050,Z6323,Z2050,Z2050⟩,⟨(R u62 Z3181 62),Z7220,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4420 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5211 u86 86),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u43 Z2250 43),Z6786,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3498,Z7382,Z3498,Z3498⟩⟩,⟨⟨(R Z597 u92 92),(R Z4756 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5450 u100 100),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R u50 (R Z2584 u49 49) 50) u58 58),Z6903,(R (R u50 (R Z2584 u49 49) 50) u58 58),(R (R u50 (R Z2584 u49 49) 50) u58 58)⟩,⟨Z3712,Z7614,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3978,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u51 Z921 51),(R Z4920 u78 78),(R u51 Z921 51),(R u51 Z921 51)⟩,⟨Z1919,(R Z5704 u100 100),Z1919,Z1919⟩,⟨Z2875,Z7069,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4200 u86 86) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1080,(R Z5071 u86 86),Z1080,Z1080⟩,⟨(R Z2081 u100 100),Z6713,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3322,Z7264,Z3322,Z3322⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4528,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1358,(R (R Z5247 u86 86) u100 100),Z1358,Z1358⟩,⟨(R (R Z2289 u100 100) u107 107),Z6814,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3547,Z7472,Z3547,Z3547⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4780 u86 86),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1723,Z5484,Z1723,Z1723⟩,⟨(R u51 Z2671 51),Z6925,(R u51 Z2671 51),(R u51 Z2671 51)⟩,⟨Z3741,Z7705,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z4959 u78 78),Z976,Z976⟩,⟨(R (R Z1971 u110 110) u118 118),Z5766,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2923,Z7103,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z332 71),(R Z4316 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5111 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6741,Z2145,Z2145⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),Z4643,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u28 Z1403 28),(R Z5270 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6858,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3593,Z7518,Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R Z4816 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u43 Z1770 43),(R (R Z5525 u93 93) u100 100),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z6954,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,⟨Z3787,Z7798,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4074 u78 78) u100 100),Z184,Z184⟩,⟨Z999,(R Z5002 u78 78),Z999,Z999⟩,⟨(R u71 Z2016 71),Z5837,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z7173,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4364,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5154,Z1182,Z1182⟩,⟨(R u43 Z2191 43),Z6759,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3441,Z7328,Z3441,Z3441⟩⟩,⟨⟨Z564,(R Z4733 u78 78),Z564,Z564⟩,⟨(R Z1574 u32 32),(R Z5310 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6885,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3661,Z7573,Z3661,Z3661⟩⟩,⟨⟨Z802,Z4852,Z802,Z802⟩,⟨Z1827,(R Z5564 u93 93),Z1827,Z1827⟩,⟨(R Z2771 u125 125),Z7014,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3837,Z7842,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z5582 u93 93),Z1832,Z1832⟩,⟨(R u62 (R u50 Z2783 50) 62),Z7021,(R u62 (R u50 Z2783 50) 62),(R u62 (R u50 Z2783 50) 62)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4089 u78 78),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1008,(R Z5014 u78 78),Z1008,Z1008⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5871,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u28 Z3091 28),Z7179,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4384 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u32 32),Z5171,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R u43 Z2213 43) u59 59),Z6765,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3451,Z7346,Z3451,Z3451⟩⟩,⟨⟨Z576,(R Z4740 u78 78),Z576,Z576⟩,⟨(R u96 Z1584 96),(R Z5421 u93 93),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2487 111),Z6890,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3674,Z7598,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u50 Z877 50),Z4902,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1893,(R Z5671 u100 100),Z1893,Z1893⟩,⟨Z2849,Z7055,Z2849,Z2849⟩⟩,⟨⟨Z269,(R Z4144 u100 100),Z269,Z269⟩,⟨Z1041,(R Z5055 u78 78),Z1041,Z1041⟩,⟨Z2058,Z6395,Z2058,Z2058⟩,⟨(R (R (R Z3234 u47 47) u59 59) u64 64),Z7226,(R (R (R Z3234 u47 47) u59 59) u64 64),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩⟩,⟨⟨Z436,(R Z4484 u100 100),Z436,Z436⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5219 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,Z6794,Z2256,Z2256⟩,⟨Z3517,Z7404,Z3517,Z3517⟩⟩,⟨⟨Z620,Z4764,Z620,Z620⟩,⟨(R u65 Z1689 65),Z5457,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u51 Z2623 51),Z6909,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3719,Z7632,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,(R (R Z4927 u78 78) u86 86),Z948,Z948⟩,⟨Z1925,Z5714,Z1925,Z1925⟩,⟨Z2884,Z7077,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z320 71),(R Z4214 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1089,Z5092,Z1089,Z1089⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6720,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3335,Z7271,Z3335,Z3335⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4552,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1385,(R (R Z5255 u86 86) u100 100),Z1385,Z1385⟩,⟨(R Z2294 u100 100),Z6831,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3564,Z7492,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R Z4801 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨(R u50 Z2677 50),Z6933,(R u50 Z2677 50),(R u50 Z2677 50)⟩,⟨Z3761,Z7732,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z981 28),(R (R Z4969 u78 78) u93 93),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1977,Z5773,Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z7124,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4330,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5130 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6747,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,Z7302,Z3386,Z3386⟩⟩,⟨⟨Z551,Z4667,Z551,Z551⟩,⟨Z1459,(R Z5285 u86 86),Z1459,Z1459⟩,⟨(R u111 Z2437 111),Z6864,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3609,Z7541,Z3609,Z3609⟩⟩,⟨⟨Z758,(R Z4824 u93 93),Z758,Z758⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5532 u93 93),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R Z2740 u49 49),Z6964,(R Z2740 u49 49),(R Z2740 u49 49)⟩,⟨Z3805,Z7810,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4867,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R Z5653 u100 100),Z1836,Z1836⟩,⟨(R u62 (R u50 Z2790 50) 62),Z7038,(R u62 (R u50 Z2790 50) 62),(R u62 (R u50 Z2790 50) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4096 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5020 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2038,Z6047,Z2038,Z2038⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7198,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4407 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),Z5188,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u43 Z2243 43),Z6770,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3458,Z7368,Z3458,Z3458⟩⟩,⟨⟨Z583,(R Z4747 u78 78),Z583,Z583⟩,⟨(R u96 Z1589 96),(R Z5428 u93 93),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2550 121),Z6895,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3690,Z7603,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4907 u78 78) u93 93),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1899,(R Z5686 u100 100),Z1899,Z1899⟩,⟨Z2859,Z7060,Z2859,Z2859⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4176,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1062,(R (R Z5061 u86 86) u100 100),Z1062,Z1062⟩,⟨Z2071,Z6611,Z2071,Z2071⟩,⟨(R u111 Z3256 111),Z7241,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z453,(R Z4500 u100 100),Z453,Z453⟩,⟨(R u28 (R u26 Z1302 26) 28),(R (R Z5224 u86 86) u93 93),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2261,Z6801,Z2261,Z2261⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩,⟨⟨(R Z647 u78 78),(R Z4769 u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1698 65),Z5465,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u51 (R Z2637 u49 49) 51) u59 59),Z6916,(R (R u51 (R Z2637 u49 49) 51) u59 59),(R (R u51 (R Z2637 u49 49) 51) u59 59)⟩,⟨Z3729,Z7662,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u115 115),(R (R Z4935 u78 78) u86 86),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R Z1945 u46 46),Z5735,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2899 u64 64),Z7083,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4227 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1101 u30 30),Z5099,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),Z6726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z7277,Z3353,Z3353⟩⟩,⟨⟨Z514,Z4564,Z514,Z514⟩,⟨(R Z1389 u92 92),(R Z5260 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6838,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3570,Z7504,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),Z4806,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),Z5505,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u50 Z2682 50),Z6939,(R u50 Z2682 50),(R u50 Z2682 50)⟩,⟨Z3776,Z7774,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4053 u78 78) u86 86),Z162,Z162⟩,⟨(R u28 Z985 28),(R (R Z4992 u78 78) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z7148,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4342,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z5137 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6751,Z2171,Z2171⟩,⟨Z3413,Z7309,Z3413,Z3413⟩⟩,⟨⟨Z555,Z4716,Z555,Z555⟩,⟨(R Z1470 u30 30),(R Z5291 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6869,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3620,Z7548,Z3620,Z3620⟩⟩,⟨⟨(R Z782 u32 32),(R Z4841 u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1820,(R Z5543 u93 93),Z1820,Z1820⟩,⟨Z2757,Z6976,Z2757,Z2757⟩,⟨Z3826,Z7818,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4882,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1842,(R Z5660 u100 100),Z1842,Z1842⟩,⟨Z2827,Z7044,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4116 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5038 u78 78),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2047,Z6207,Z2047,Z2047⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7204,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4415 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1228 96),Z5192,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u43 Z2247 43),Z6777,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3472,Z7378,Z3472,Z3472⟩⟩,⟨⟨(R Z593 u92 92),(R Z4751 u86 86),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5444 u100 100),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u50 Z2579 50),Z6900,(R u50 Z2579 50),(R u50 Z2579 50)⟩,⟨Z3707,Z7608,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3975 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4914 u78 78),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1905,(R Z5692 u100 100),Z1905,Z1905⟩,⟨(R Z2872 u115 115),Z7066,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4193 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5066 u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),Z6647,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3318,Z7260,Z3318,Z3318⟩⟩,⟨⟨Z462,(R Z4508 u100 100),Z462,Z462⟩,⟨(R u28 Z1347 28),(R (R Z5232 u86 86) u93 93),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2281,Z6810,Z2281,Z2281⟩,⟨Z3534,Z7466,Z3534,Z3534⟩⟩,⟨⟨Z654,(R Z4774 u86 86),Z654,Z654⟩,⟨(R u65 Z1704 65),Z5471,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u51 (R u50 Z2668 50) 51),Z6921,(R u51 (R u50 Z2668 50) 51),(R u51 (R u50 Z2668 50) 51)⟩,⟨Z3737,Z7669,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z972 28),(R Z4955 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1954,Z5750,Z1954,Z1954⟩,⟨Z2910,Z7088,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z329 71),(R Z4247 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5105 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6734,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7286,Z3372,Z3372⟩⟩,⟨⟨(R Z541 u107 107),Z4588,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5266 u86 86),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u111 Z2334 111),Z6852,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3585,Z7510,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z739 71),Z4812,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5521 u93 93) u100 100),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),Z6951,(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,⟨Z3783,Z7787,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z166,(R Z4064 u78 78),Z166,Z166⟩,⟨Z989,(R (R Z4999 u78 78) u100 100),Z989,Z989⟩,⟨(R u71 Z2010 71),Z5833,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7156,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4358,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5149,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z6756,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3425,Z7318,Z3425,Z3425⟩⟩,⟨⟨(R u28 Z560 28),Z4727,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1564,(R Z5307 u86 86),Z1564,Z1564⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6879,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3653,Z7566,Z3653,Z3653⟩⟩,⟨⟨Z791,(R Z4847 u100 100),Z791,Z791⟩,⟨Z1824,(R Z5549 u93 93),Z1824,Z1824⟩,⟨(R (R Z2767 u118 118) u125 125),Z7009,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3831,Z7828,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z859,Z4888,Z859,Z859⟩,⟨Z1873,(R Z5665 u100 100),Z1873,Z1873⟩,⟨Z2834,Z7048,Z2834,Z2834⟩⟩,⟨⟨Z264,(R Z4136 u93 93),Z264,Z264⟩,⟨Z1025,(R Z5051 u78 78),Z1025,Z1025⟩,⟨Z2052,Z6331,Z2052,Z2052⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7221,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4470 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5212 u86 86),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u43 Z2251 43),Z6788,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3500,Z7386,Z3500,Z3500⟩⟩,⟨⟨(R Z598 u92 92),Z4757,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5451 u100 100),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R (R u50 (R Z2585 u49 49) 50) u58 58),Z6904,(R (R u50 (R Z2585 u49 49) 50) u58 58),(R (R u50 (R Z2585 u49 49) 50) u58 58)⟩,⟨Z3713,Z7616,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u51 Z926 51),(R (R Z4922 u78 78) u86 86),(R u51 Z926 51),(R u51 Z926 51)⟩,⟨Z1920,(R Z5705 u100 100),Z1920,Z1920⟩,⟨(R Z2876 u115 115),Z7070,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4205 u86 86) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z5072 u86 86),Z1082,Z1082⟩,⟨(R Z2082 u100 100),Z6715,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3323,Z7265,Z3323,Z3323⟩⟩,⟨⟨(R Z488 u78 78),Z4540,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1378,(R (R Z5248 u86 86) u100 100),Z1378,Z1378⟩,⟨(R (R Z2290 u100 100) u107 107),Z6816,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3548,Z7473,Z3548,Z3548⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4781 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u50 Z1724 50),Z5486,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u51 Z2672 51),Z6927,(R u51 Z2672 51),(R u51 Z2672 51)⟩,⟨Z3756,Z7707,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4023,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R Z4963 u78 78),Z977,Z977⟩,⟨(R Z1973 u118 118),Z5767,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7105,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4321 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5113 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6742,Z2151,Z2151⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩,⟨⟨Z546,Z4644,Z546,Z546⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5273 u86 86),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u111 Z2429 111),Z6859,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3594,Z7520,Z3594,Z3594⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4818 u93 93),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u51 (R u43 Z1773 43) 51),(R (R Z5528 u93 93) u100 100),(R u51 (R u43 Z1773 43) 51),(R u51 (R u43 Z1773 43) 51)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6955,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,⟨Z3789,Z7799,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z188,(R (R Z4076 u78 78) u100 100),Z188,Z188⟩,⟨Z1000,(R Z5004 u78 78),Z1000,Z1000⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5848,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3048 121),Z7174,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4368,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1195,Z5155,Z1195,Z1195⟩,⟨(R u43 Z2198 43),Z6760,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3443,Z7334,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4734 u78 78) u86 86),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1576 u32 32),(R Z5311 u86 86),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6886,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3663,Z7580,Z3663,Z3663⟩⟩,⟨⟨(R u96 Z803 96),Z4856,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1828,(R Z5565 u93 93),Z1828,Z1828⟩,⟨(R u62 Z2774 62),Z7016,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3839,Z7844,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z817 1),Z4864,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5583 u93 93),Z1833,Z1833⟩,⟨(R u62 Z2786 62),Z7026,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z194,(R Z4091 u78 78),Z194,Z194⟩,⟨Z1009,(R Z5017 u78 78),Z1009,Z1009⟩,⟨Z2030,Z5872,Z2030,Z2030⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7181,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z386,(R Z4391 u93 93),Z386,Z386⟩,⟨(R Z1208 u32 32),Z5175,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R (R u43 Z2214 43) u47 47) u59 59),Z6766,(R (R (R u43 Z2214 43) u47 47) u59 59),(R (R (R u43 Z2214 43) u47 47) u59 59)⟩,⟨Z3452,Z7349,Z3452,Z3452⟩⟩,⟨⟨Z577,(R Z4741 u78 78),Z577,Z577⟩,⟨(R u96 Z1585 96),(R Z5423 u93 93),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2489 111),Z6892,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3675,Z7599,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 (R u26 Z879 26) 50),Z4903,(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨Z1894,(R Z5683 u100 100),Z1894,Z1894⟩,⟨Z2853,Z7056,Z2853,Z2853⟩⟩,⟨⟨Z270,Z4148,Z270,Z270⟩,⟨Z1044,(R Z5056 u78 78),Z1044,Z1044⟩,⟨Z2059,Z6407,Z2059,Z2059⟩,⟨(R (R Z3237 u47 47) u59 59),Z7227,(R (R Z3237 u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩⟩,⟨⟨Z440,(R Z4486 u100 100),Z440,Z440⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5220 u86 86),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2257,Z6795,Z2257,Z2257⟩,⟨Z3519,Z7405,Z3519,Z3519⟩⟩,⟨⟨Z621,Z4765,Z621,Z621⟩,⟨(R u65 Z1692 65),Z5460,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u51 Z2632 51),Z6910,(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3721,Z7636,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z964,(R (R Z4930 u78 78) u86 86),Z964,Z964⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨Z2885,Z7078,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),(R Z4215 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1092,Z5094,Z1092,Z1092⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6723,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3337,Z7273,Z3337,Z3337⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨Z1386,(R (R Z5256 u86 86) u100 100),Z1386,Z1386⟩,⟨Z2295,Z6832,Z2295,Z2295⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),Z4802,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1743,Z5493,Z1743,Z1743⟩,⟨(R u50 Z2678 50),Z6934,(R u50 Z2678 50),(R u50 Z2678 50)⟩,⟨Z3762,Z7769,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,⟨Z982,(R (R Z4972 u78 78) u93 93),Z982,Z982⟩,⟨(R u7 Z1981 7),Z5783,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),Z7138,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4331,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5131 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6748,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,Z7305,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z552 28),Z4668,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1461,(R Z5288 u86 86),Z1461,Z1461⟩,⟨(R u111 Z2441 111),Z6865,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3610,Z7542,Z3610,Z3610⟩⟩,⟨⟨Z771,(R Z4825 u93 93),Z771,Z771⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5539 u93 93),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R Z2741 u49 49),Z6965,(R Z2741 u49 49),(R Z2741 u49 49)⟩,⟨Z3806,Z7813,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4876,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z5655 u100 100),Z1837,Z1837⟩,⟨(R u62 Z2792 62),Z7040,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4108 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1018 u92 92),(R Z5029 u78 78),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2041,Z6083,Z2041,Z2041⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7200,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4408 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1225 96),Z5189,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u43 Z2244 43),Z6772,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3469,Z7370,Z3469,Z3469⟩⟩,⟨⟨Z585,(R Z4748 u78 78),Z585,Z585⟩,⟨Z1597,(R Z5429 u93 93),Z1597,Z1597⟩,⟨(R u121 Z2551 121),Z6896,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3691,Z7604,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,Z3914,Z35,Z35⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),(R (R Z4909 u78 78) u100 100),(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1900,(R Z5689 u100 100),Z1900,Z1900⟩,⟨Z2860,Z7061,Z2860,Z2860⟩⟩,⟨⟨(R Z295 u78 78),Z4179,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5062 u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,Z6615,Z2072,Z2072⟩,⟨(R u111 Z3257 111),Z7244,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4502 u100 100),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R Z5225 u86 86) u93 93),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2262,Z6804,Z2262,Z2262⟩,⟨Z3527,Z7439,Z3527,Z3527⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4770 u86 86) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1700 65),Z5466,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u51 (R Z2639 u49 49) 51) u59 59),Z6918,(R (R u51 (R Z2639 u49 49) 51) u59 59),(R (R u51 (R Z2639 u49 49) 51) u59 59)⟩,⟨Z3730,Z7663,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4004 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u115 115),(R (R Z4936 u78 78) u86 86),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1948 u46 46),Z5736,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2900 u64 64),Z7084,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4228 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1102 u30 30),Z5100,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,Z7278,Z3355,Z3355⟩⟩,⟨⟨Z522,Z4576,Z522,Z522⟩,⟨(R Z1390 u92 92),(R Z5261 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6848,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3581,Z7505,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z722 7),Z4809,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5506,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2683,Z6941,Z2683,Z2683⟩,⟨Z3778,Z7777,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4055 u78 78) u86 86),Z163,Z163⟩,⟨Z986,(R (R Z4994 u78 78) u100 100),Z986,Z986⟩,⟨(R u7 Z1993 7),Z5787,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7152,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4344,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),Z5138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6752,Z2177,Z2177⟩,⟨Z3415,Z7311,Z3415,Z3415⟩⟩,⟨⟨(R u28 Z556 28),Z4720,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1472 u30 30),(R Z5295 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6874,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3632,Z7550,Z3632,Z3632⟩⟩,⟨⟨(R Z783 u32 32),(R Z4842 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1821,(R Z5544 u93 93),Z1821,Z1821⟩,⟨Z2758,Z6978,Z2758,Z2758⟩,⟨Z3827,Z7823,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z4885,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1843,(R Z5661 u100 100),Z1843,Z1843⟩,⟨(R u51 Z2830 51),Z7045,(R u51 Z2830 51),(R u51 Z2830 51)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4120 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1022 u92 92),(R Z5039 u78 78),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2048,Z6299,Z2048,Z2048⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7206,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4416 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1231 u86 86),(R (R Z5208 u86 86) u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u43 Z2248 43),Z6779,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3473,Z7379,Z3473,Z3473⟩⟩,⟨⟨(R Z595 u92 92),Z4753,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5446 u100 100),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R u50 (R Z2581 u49 49) 50) u58 58),Z6901,(R (R u50 (R Z2581 u49 49) 50) u58 58),(R (R u50 (R Z2581 u49 49) 50) u58 58)⟩,⟨Z3708,Z7610,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3976 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4918 u78 78),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1911,(R Z5702 u100 100),Z1911,Z1911⟩,⟨(R Z2873 u115 115),Z7067,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4196 u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,(R Z5069 u86 86),Z1077,Z1077⟩,⟨(R Z2079 u100 100),Z6683,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3319,Z7261,Z3319,Z3319⟩⟩,⟨⟨Z470,Z4516,Z470,Z470⟩,⟨(R u28 Z1349 28),(R (R Z5233 u86 86) u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2284,Z6811,Z2284,Z2284⟩,⟨Z3545,Z7469,Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z4776 u86 86),Z657,Z657⟩,⟨Z1706,Z5472,Z1706,Z1706⟩,⟨(R u51 (R u50 Z2669 50) 51),Z6923,(R u51 (R u50 Z2669 50) 51),(R u51 (R u50 Z2669 50) 51)⟩,⟨Z3738,Z7672,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4019,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z4956 u78 78),Z973,Z973⟩,⟨Z1957,Z5752,Z1957,Z1957⟩,⟨Z2911,Z7091,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z330 71),(R Z4248 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z5107 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z6737,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3373,Z7289,Z3373,Z3373⟩⟩,⟨⟨(R Z543 u107 107),Z4636,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R Z5267 u86 86),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R u111 Z2336 111),Z6856,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3589,Z7515,Z3589,Z3589⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z4814 u93 93) u100 100),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1765,(R (R Z5522 u93 93) u100 100),Z1765,Z1765⟩,⟨(R (R Z2714 u114 114) u115 115),Z6952,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩,⟨Z3784,Z7789,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4067 u78 78) u93 93),Z179,Z179⟩,⟨(R u28 Z990 28),(R (R Z5000 u78 78) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5835,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2963 121),Z7158,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4359,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5150,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6757,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3427,Z7320,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z562 28),Z4731,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1566,(R Z5308 u86 86),Z1566,Z1566⟩,⟨Z2454,Z6880,Z2454,Z2454⟩,⟨Z3656,Z7569,Z3656,Z3656⟩⟩,⟨⟨(R u96 Z794 96),(R Z4848 u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1825,(R Z5550 u93 93),Z1825,Z1825⟩,⟨(R (R Z2769 u118 118) u125 125),Z7011,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3833,Z7829,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,Z4899,Z864,Z864⟩,⟨Z1876,(R Z5668 u100 100),Z1876,Z1876⟩,⟨(R u51 Z2836 51),Z7049,(R u51 Z2836 51),(R u51 Z2836 51)⟩⟩,⟨⟨Z266,(R Z4141 u100 100),Z266,Z266⟩,⟨Z1028,(R Z5052 u78 78),Z1028,Z1028⟩,⟨Z2053,Z6347,Z2053,Z2053⟩,⟨Z3211,Z7222,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R Z4472 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5214 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2252 43),Z6789,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3501,Z7387,Z3501,Z3501⟩⟩,⟨⟨Z599,Z4758,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5452 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u50 Z2586 50) u58 58),Z6905,(R (R u50 Z2586 50) u58 58),(R (R u50 Z2586 50) u58 58)⟩,⟨Z3715,Z7623,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3982 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u51 Z935 51),(R (R (R Z4923 u78 78) u86 86) u93 93),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1921,(R Z5706 u100 100),Z1921,Z1921⟩,⟨(R Z2877 u115 115),Z7073,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4206 u86 86) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1083,(R Z5088 u93 93),Z1083,Z1083⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4544,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1379,(R (R Z5250 u86 86) u100 100),Z1379,Z1379⟩,⟨(R Z2291 u107 107),Z6818,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3550,Z7482,Z3550,Z3550⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4782 u86 86),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u50 Z1726 50),Z5487,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u51 Z2673 51),Z6930,(R u51 Z2673 51),(R u51 Z2673 51)⟩,⟨Z3758,Z7708,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z978 28),(R Z4964 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5770,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7107,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z334,(R Z4322 u100 100),Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z5114 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6743,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩,⟨⟨Z547,Z4648,Z547,Z547⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5274 u86 86),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u111 Z2430 111),Z6861,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3595,Z7532,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R Z4819 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u51 (R u43 Z1779 43) 51),(R (R Z5529 u93 93) u100 100),(R u51 (R u43 Z1779 43) 51),(R u51 (R u43 Z1779 43) 51)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6957,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3791,Z7801,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4080 u78 78),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1002,(R Z5005 u78 78),Z1002,Z1002⟩,⟨(R u71 Z2019 71),Z5850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3057 121),Z7175,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4375 u93 93) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1203 u32 32),Z5156,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u43 Z2204 43),Z6762,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3445,Z7336,Z3445,Z3445⟩⟩,⟨⟨(R u28 Z566 28),(R Z4736 u78 78),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1577 u32 32),(R Z5312 u86 86),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6887,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3665,Z7581,Z3665,Z3665⟩⟩,⟨⟨(R u96 Z804 96),Z4857,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1829,(R Z5569 u93 93),Z1829,Z1829⟩,⟨(R u62 (R u50 Z2777 50) 62),Z7017,(R u62 (R u50 Z2777 50) 62),(R u62 (R u50 Z2777 50) 62)⟩,⟨Z3840,Z7845,Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36888 ok36888)
