import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s37878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1008892084880637976) (lf 12013887651) (lf 12013887651)) (node (lf 14564335815) (lf 8486340038001930223660) (lf 14564335815) (lf 14564335815)) (node (lf 1876069) (lf 7674476113383164837896) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 1117009263874179096) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8855464075059188760628) (lf 6375989319) (lf 6375989319)) (node (lf 136905372803301) (lf 7969669056758351577100) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 134152566636692) (lf 8855256896282189807644) (lf 134152566636692) (lf 134152566636692)) (node (lf 121510330671253) (lf 1117004865827717196) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445818464107210014928) (lf 6125012669280108625942) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 32437673615379) (lf 16107266160) (lf 32437673615379) (lf 32437673615379)) (node (lf 2105535) (lf 126456051843126) (lf 2105535) (lf 2105535)) (node (lf 6510321755) (lf 1103490769484300296) (lf 6510321755) (lf 6510321755)) (node (lf 761917) (lf 8191246172719034187814) (lf 761917) (lf 761917)))) (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 16107044888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1044953874766020804) (lf 8412724198492798189612) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9003074085041038983332) (lf 7453178234893030866952) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 3375461) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1035953265466703896) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434573) (lf 8265096208204882935862) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 7453340366678639755276) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004497941) (lf 116557561364504) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 8855392004271011168284) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441748167) (lf 1035944469373599828) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 7453340372176197894166) (lf 2007251) (lf 2007251))) (node (node (lf 10478164998020038606860) (lf 1116991672963498036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235375299) (lf 126457528238156) (lf 15235375299) (lf 15235375299)) (node (lf 1008927826794610844) (lf 1103486372377247766) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 2105593) (lf 8191264189316566958122) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1409392645) (lf 3162431) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 98962086723608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 9150404814656219037748) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777095) (lf 7674755336560062316552) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369155862660497452) (lf 126454307012636) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 132506252353741) (lf 8486511180285328752694) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211047) (lf 8781343814799604269076) (lf 7584211047) (lf 7584211047))) (node (node (lf 954848892909928580) (lf 954848892238331932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 9150620974244193681436) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 8412724221582542372950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007253) (lf 6272631660065350516762) (lf 2007253) (lf 2007253))) (node (node (lf 6375596055) (lf 1026932874287022156) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 15033172058) (lf 15369609413) (lf 15369609413)) (node (lf 1008928926440472734) (lf 1103500667102363686) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211529) (lf 8560181067388035842110) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 1008908577555300376) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 8412670159695316156468) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870067985174806694) (lf 7305577262904345001996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 7822230220953321111580) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 9150611983537613340730) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 8781442893991406600212) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963857191810515078) (lf 14228217940) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 112162266251316) (lf 4094074909) (lf 4094074909)) (node (lf 136903762043093) (lf 8855464099248444571744) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577781975) (lf 7453232293481722200100) (lf 16577781975) (lf 16577781975))) (node (node (lf 1843357) (lf 1035945571368353878) (lf 1843357) (lf 1843357)) (node (lf 12027736550504854511622) (lf 6862999537914772619308) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15101321425) (lf 1103509465208782916) (lf 15101321425) (lf 15101321425)) (node (lf 3227925) (lf 8560289163674697580624) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 1116978477548142616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14564253833) (lf 8265060173910305767468) (lf 14564253833) (lf 14564253833)) (node (lf 107598678058756990325784612) (lf 7453151213295266594824) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 614411) (lf 3490135) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 1035945568885194776) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 9150666023434607001652) (lf 14027448523) (lf 14027448523)) (node (lf 1117024664621465828) (lf 6493947545257412608012) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1812127763) (lf 85771235328024) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 9150422815860589019164) (lf 4228309015) (lf 4228309015)) (node (lf 9003002017000365523092) (lf 9150593979034708475980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445818464106941382832) (lf 6493992586751244533782) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85232590957989897410068490) (lf 16644137080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 116560715481146) (lf 4765294659) (lf 4765294659)) (node (lf 6510321749) (lf 1103503963624030216) (lf 6510321749) (lf 6510321749)) (node (lf 2105565) (lf 8560199068592405823526) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 918828887084204056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874766020744) (lf 9150611975841031946284) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 61029942616103) (lf 7453223270889304653832) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 3506533) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 1117019159478976536) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 9150539923744552026166) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7315497005) (lf 7969903243938975268876) (lf 7315497005) (lf 7315497005))) (node (node (lf 83417800140907063963435012) (lf 9328869400) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220062870) (lf 8486466129995403804700) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415303) (lf 8486511196778003169364) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 8781505945485701529622) (lf 2023603) (lf 2023603))) (node (node (lf 10537361549) (lf 954863182198259723) (lf 10537361549) (lf 10537361549)) (node (lf 55531042021443) (lf 14227816532) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338135) (lf 765696606900404250) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 7453340386469849055280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3309887) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702001000833034) (lf 1080962874132037656) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 59928820162629) (lf 837768492777685044) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608413863) (lf 8191327221019652587528) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 6715389547731715719196) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 8855473083357955145782) (lf 15101206673) (lf 15101206673)) (node (lf 16175194319) (lf 7305649324896429572116) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 11543863340) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 102266124582956) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287348821) (lf 8486529212276024311894) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 8191102050933888303130) (lf 8121147495) (lf 8121147495))) (node (node (lf 1564831) (lf 963886877818667092) (lf 1564831) (lf 1564831)) (node (lf 15369543813) (lf 16643981402) (lf 15369543813) (lf 15369543813)) (node (lf 53332690018385) (lf 1103489672657010736) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 8191264200311683235902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 581639) (lf 3457357) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 963882476215304216) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 963869282344288308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642343) (lf 8191020978444014092300) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 8412526031313100505116) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 8265096220299510841420) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 7674701299961603538964) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13745439023113) (lf 14362435670) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 123157382692916) (lf 4228341815) (lf 4228341815)) (node (lf 15101272277) (lf 9150666047623862812768) (lf 15101272277) (lf 15101272277)) (node (lf 8121147497) (lf 7969786163542802956324) (lf 8121147497) (lf 8121147497))) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 8412526040109193527340) (lf 15503777987) (lf 15503777987)) (node (lf 1859683) (lf 1103500669920936016) (lf 1859683) (lf 1859683)) (lf 3293463)))) (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 12482723864) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027366537) (lf 954857685043019820) (lf 14027366537) (lf 14027366537)) (node (lf 128108474425509) (lf 5682272789415183171592) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1663115) (lf 3490139) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 125351037190168) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 918834385582129206) (lf 13893198023) (lf 13893198023)) (node (lf 15235375275) (lf 7969732107153134878732) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161191059) (lf 1138712) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 8412634117704157593628) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775720983) (lf 9150621000632472748108) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 7969741119849947774998) (lf 974947) (lf 974947))) (node (node (lf 711654513434574986) (lf 819754097556504628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13356277955) (lf 126456320278586) (lf 13356277955) (lf 13356277955)) (node (lf 6241820701) (lf 1103463281961631756) (lf 6241820701) (lf 6241820701)) (node (lf 140753864851676) (lf 8781650069469870669862) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1008900880973791256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 7527091336166825705524) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 56631493189671) (lf 6494019600652427411464) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046286980976582794) (lf 3457383) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 100066027552796) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 8855401025763917086774) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941677) (lf 8191327223218675843084) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626131) (lf 125353654517784) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623129) (lf 1035913683048022044) (lf 8120623129) (lf 8120623129)) (node (lf 118211661586583) (lf 9150611997831264501844) (lf 118211661586583) (lf 118211661586583)) (node (lf 1108019663920054450) (lf 8191246163922941165590) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14832345229) (lf 100064618561590) (lf 14832345229) (lf 14832345229)) (node (lf 11953940565910645915652) (lf 131955623329876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6376087639) (lf 1103492970386636836) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 7969903263730184568880) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 100061598367768) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939109294114947084) (lf 7822338320538517733428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695883) (lf 3359091) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 774704903854850076) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 8265096210403906191418) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 7453232284685629177876) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 12080734260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454618) (lf 11543461932) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332287348761) (lf 9150621006130030886998) (lf 53332287348761) (lf 53332287348761)) (node (lf 974935) (lf 7453367395972985421850) (lf 974935) (lf 974935))) (node (node (lf 14966579355) (lf 1035944471588290644) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 136354475212896) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348688) (lf 1103496269726875696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293453) (lf 8191291226307494019142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 1080976068271767576) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 8855401024664405458996) (lf 1695823) (lf 1695823)) (node (lf 1621361844068098150) (lf 6051207673089068548108) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1187981) (lf 3416479) (lf 1187981) (lf 1187981)) (node (lf 4094074917) (lf 6863008536317934354460) (lf 4094074917) (lf 4094074917)) (node (lf 102762974726248130400632852) (lf 9150539935839179931724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 8191237155624174780436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972893719) (lf 15033524320) (lf 5972893719) (lf 5972893719)) (node (lf 12819325111) (lf 136351522422836) (lf 12819325111) (lf 12819325111)) (node (lf 1117015867454570708) (lf 1103464381204840456) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9445854497302812360920) (lf 7453277330577507614758) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6644097059) (lf 774704900767711256) (lf 6644097059) (lf 6644097059)) (node (lf 118211393151171) (lf 7822239236948668891180) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 1103512765085892696) (lf 1876195) (lf 1876195)) (lf 3244315)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 737304) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638143185) (lf 8265105209906579554348) (lf 15638143185) (lf 15638143185)) (node (lf 9003074085041039229124) (lf 7969669054559328321544) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 1026943867054456856) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 8855355989767643299894) (lf 16040714439) (lf 16040714439)) (node (lf 129757540335786) (lf 7453250294686092181516) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 12013756563) (lf 100064886702104) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 954848888949997596) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 8855401042256591503444) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 7453277321781414592534) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 963869285632622644) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 117661435084876) (lf 13624729795) (lf 13624729795)) (node (lf 15101304989) (lf 1071933684980760588) (lf 15101304989) (lf 15101304989)) (node (lf 210014640521278) (lf 7453367404769078444074) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 819754091852234776) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980291) (lf 8264961099116549947444) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 8781505937789120135176) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647185) (lf 3342697) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 117658213859356) (lf 1450033) (lf 1450033)) (node (lf 132506252353743) (lf 1035927976699183158) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906676941) (lf 7453160227091591118868) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 10470088732) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 8855446047466539712540) (lf 1531963) (lf 1531963)) (node (lf 135804116066455) (lf 1026938369496268886) (lf 135804116066455) (lf 135804116066455)) (node (lf 958549) (lf 8560262110191096102934) (lf 958549) (lf 958549))) (node (node (lf 2080595991) (lf 1035927978913873974) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 125358687682646) (lf 117111747289283) (lf 117111747289283)) (node (lf 123160269340878) (lf 1103509463061299236) (lf 123160269340878) (lf 123160269340878)) (node (lf 3482023) (lf 8191291214212866113584) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 1080963973643681816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 9150503893848021368884) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266394310) (lf 6272559594774731063308) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (node (lf 3959857203) (lf 9150359765465805717532) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 9150548933142830039098) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946281) (lf 8191120062033862934548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488019) (lf 12483387450) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124085) (lf 131952938975276) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865689) (lf 1117015860944044122) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986667575) (lf 8191264180520473935898) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302685) (lf 1008923973335646294) (lf 1302685) (lf 1302685)) (node (lf 56630151012419) (lf 131956831289446) (lf 56630151012419) (lf 56630151012419)) (node (lf 15101321437) (lf 909831586185822270) (lf 15101321437) (lf 15101321437)) (node (lf 3260687) (lf 8560226109981379395658) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188959098322862084) (lf 3375445) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95119232770189) (lf 1008922871206674456) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1116991671688183860) (lf 7449747535) (lf 7449747535)) (node (lf 15638257893) (lf 7010438364923710062604) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456905) (lf 3539325) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 819740900128636956) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330785941) (lf 9150548943038434689100) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507057856689) (lf 8191327227616722354196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893705) (lf 15435874315) (lf 5972893705) (lf 5972893705)) (node (lf 12819292319) (lf 117659958689846) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955625001034) (lf 1103475376321282056) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1153058410180968664) (lf 8191210143922015158310) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 15235063971) (lf 918820090991050776) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 8855256905078282829868) (lf 14027382981) (lf 14027382981)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363)) (lf 3391773))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1026906483658555416) (lf 15235113123) (lf 15235113123)) (node (lf 15638077639) (lf 9150422824656682041388) (lf 15638077639) (lf 15638077639)) (node (lf 57731139018789) (lf 5534689829625983565832) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 106507) (lf 3359063) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 117653784674328) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 9150611980239078457396) (lf 7449731143) (lf 7449731143)) (node (lf 16175145189) (lf 6051225687487578062860) (lf 16175145189) (lf 16175145189))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 9150404801462079504412) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 8412724216084984234060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107210014896) (lf 7453178242589612261398) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 50031738740763) (lf 16643981319) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 131953610063926) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 1103492968507588616) (lf 6241869909) (lf 6241869909)) (node (lf 1711431637323710524) (lf 7674755353052736733222) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 16643981336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882010476680) (lf 8855446056262632734764) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3391845) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1080989262411497496) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 8412670160794827784246) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194605) (lf 7453367388276404027404) (lf 7584194605) (lf 7584194605))) (node (node (lf 46731190542357) (lf 117656804573208) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 9150539909450900865052) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748119) (lf 1080980466318393428) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 7674701301061115166742) (lf 2007219) (lf 2007219))) (node (node (lf 85837127663780156267462668) (lf 918834388870463542) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 131955086458956) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 909809595953266710) (lf 1826911) (lf 1826911)) (node (lf 17248952545) (lf 8560199070791429079082) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3211583) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1008905279020367896) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 7527109350565335220276) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407277777063) (lf 7969903241739952013320) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187979) (lf 3342703) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126800) (lf 131951865233436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 9150593966940080570422) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927759) (lf 6125057704176870785044) (lf 7449927759) (lf 7449927759))) (node (node (lf 954862087519248530) (lf 963856091493089308) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 9150666010240467468316) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061472918) (lf 8486511197877514797142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007221) (lf 6493992588950267789338) (lf 2007221) (lf 2007221))) (node (node (lf 6375858207) (lf 1026932874555457612) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 15301640282) (lf 13758931077) (lf 13758931077)) (node (lf 122609909481630) (lf 909820591069544490) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227913) (lf 8781541996272953114686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (node (lf 59926672416811) (lf 1035930175722176536) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886822541) (lf 8486457135990288580660) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 7453151215494289850380) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 7896017197248293535772) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9150666026733141884986) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 7231979442191768993812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870385950048390) (lf 14362001415) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 116560312827956) (lf 4094009373) (lf 4094009373)) (node (lf 15101272279) (lf 9150612004428334268512) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 7453250307880231714852) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843345) (lf 123154631229530) (lf 1843345) (lf 1843345)) (node (lf 98531217821735768159698950) (lf 7527082324569524437036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101305049) (lf 1103500669249847366) (lf 15101305049) (lf 15101305049)) (node (lf 3162391) (lf 8781650092559614853200) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286731) (lf 3260711) (lf 286731) (lf 286731)) (node (lf 10773348927598900822020) (lf 11543085080) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15637995657) (lf 8412634126500250615852) (lf 15637995657) (lf 15637995657)) (node (lf 107598678076771388835266596) (lf 7674512142180183867400) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155211) (lf 3359067) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 1080981565829988376) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 8855274924974350483510) (lf 14027448519) (lf 14027448519)) (node (lf 16040878283) (lf 7231817308207136849932) (lf 16040878283) (lf 16040878283))) (node (node (lf 10134659219) (lf 196615) (lf 10134659219) (lf 10134659219)) (node (lf 3691307031) (lf 7822338307344378200092) (lf 3691307031) (lf 3691307031)) (node (lf 9003002018649834291348) (lf 8855464088253328293964) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445818463007429755056) (lf 7453223278585886048278) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102815008792731) (lf 810742500255236140) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 12482986042) (lf 5033730115) (lf 5033730115)) (node (lf 6510321741) (lf 1103509461182251016) (lf 6510321741) (lf 6510321741)) (node (lf 2007277) (lf 8781559997477323096102) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335435) (lf 3391797) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 954857684640038936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874766004360) (lf 9150620983040286703660) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 65427989127239) (lf 7010510420318724866056) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 6346382602072256233604) (lf 3359079) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1117024657037197336) (lf 16040468655) (lf 16040468655)) (node (lf 12396716465226540220432) (lf 963870381855916086) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1974509) (lf 8191264172823892541452) (lf 1974509) (lf 1974509))) (node (node (lf 83418980732527781374738436) (lf 123154362794008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 9150548916650155622428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 8855446078252865290324) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 7453367393773962166294) (lf 1859795) (lf 1859795))) (node (node (lf 14832345243) (lf 954863185889493046) (lf 14832345243) (lf 14832345243)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690001951) (lf 1103492969715548186) (lf 53332690001951) (lf 53332690001951)) (node (lf 3187075) (lf 7453367408067613327408) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 1116991671687872536) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 8264979113515059462196) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143526599) (lf 8560262102494514708488) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 6862963500321660567580) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 9150620988537844842550) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 7453223277486374420500) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650343447) (lf 12080021511) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584825526706189451290) (lf 112161729380396) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426882133) (lf 8855464093750886432854) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 7453250302382673575962) (lf 8121147479) (lf 8121147479))) (node (node (lf 1826975) (lf 116557561413716) (lf 1826975) (lf 1826975)) (node (lf 125908377247941) (lf 125359358771296) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332555800657) (lf 1103490772168654896) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 8560199081786545356862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3490125) (lf 1122439) (lf 1122439)) (node (lf 59926672416781) (lf 112156226453528) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 8265105214304626065460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642341) (lf 8559955859918876213260) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957257) (lf 3219847) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 8486313007608072929308) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 8412670172889455689804) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992432) (lf 8781505944386189901844) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 1106010) (lf 1677910037) (lf 1677910037)) (node (lf 4228341791) (lf 125356405981236) (lf 4228341791) (lf 4228341791)) (node (lf 136904298930389) (lf 8855473108646722584676) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147481) (lf 7453340379872779288612) (lf 8121147481) (lf 8121147481))) (node (node (lf 2885984291) (lf 1117015861950873696) (lf 2885984291) (lf 2885984291)) (node (lf 14430101703) (lf 9150395803058917769260) (lf 14430101703) (lf 14430101703)) (node (lf 6913040483) (lf 1103509466014089296) (lf 6913040483) (lf 6913040483)) (lf 3326231)))) (node (node (node (node (lf 548899) (lf 3195179) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 13690830872) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143173) (lf 8265096202707324796972) (lf 15638143173) (lf 15638143173)) (node (lf 125909316706469) (lf 7010438362724686807048) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 126450683035672) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 8265060179407863906358) (lf 14966972619) (lf 14966972619)) (node (lf 130857723248842) (lf 7453232280287582666764) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10403111059) (lf 98965106622488) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 8486421093999130017820) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 9150666036628746534988) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 837756402579759242) (lf 837768496066019380) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 13624713411) (lf 131953878499386) (lf 13624713411) (lf 13624713411)) (node (lf 6241755165) (lf 936825696159399948) (lf 6241755165) (lf 6241755165)) (node (lf 7449862207) (lf 7453277332776530870314) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 1026915279751708696) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175256455500754599946) (lf 7822239241346715402292) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61029808136231) (lf 7453250292487068925960) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 102265050841116) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 9150548930943806783542) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177957) (lf 8560262104693537964044) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 126452897726488) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120606745) (lf 1116978477548650524) (lf 8120606745) (lf 8120606745)) (node (lf 135804653068487) (lf 8855473099850629562452) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 7674755344256643710998) (lf 2007157) (lf 2007157))) (node (node (lf 121506572181645) (lf 100064886997046) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758931139) (lf 136353669906516) (lf 13758931139) (lf 13758931139)) (node (lf 6376087631) (lf 1103496268921569316) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 8191264192615101841456) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 1008906378532012056) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 8265060178308352278580) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 8264916049926136627228) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5839167571) (lf 8486457139288823463994) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 6494019607249497178132) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 12214919222) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155389082) (lf 123156845821996) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426882073) (lf 1026943867054456922) (lf 66526426882073) (lf 66526426882073)) (node (lf 974903) (lf 7453376403172240179226) (lf 974903) (lf 974903))) (node (node (lf 12819095703) (lf 1117009264881107028) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 126459138850916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 1103500667773452336) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162383) (lf 8191327255104513048646) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3244369) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 1117004865827602456) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 9150548929844295155764) (lf 5436465227) (lf 5436465227)) (node (lf 1621361844068098148) (lf 6124994649384040972300) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 4094074901) (lf 7527091322972686172188) (lf 4094074901) (lf 4094074901)) (node (lf 102762974726246480931749908) (lf 8412679180088710447180) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363561) (lf 8781541973183208931348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893641) (lf 15301927012) (lf 1677893641) (lf 1677893641)) (node (lf 12819325103) (lf 102266795671606) (lf 12819325103) (lf 12819325103)) (node (lf 52233044189259) (lf 1103466580228128776) (lf 52233044189259) (lf 52233044189259)) (node (lf 1153058410315284712) (lf 8781442903887011250214) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11208532131) (lf 810733698323546136) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 7896026213243641315372) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 5460866824533992112136) (lf 15369789635) (lf 15369789635)) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 15033171992) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14564335753) (lf 8412679162496524402732) (lf 14564335753) (lf 14564335753)) (node (lf 9003074085041039229092) (lf 8191029983444245594120) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 1035951066443415576) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 9150503894947532996662) (lf 16040845519) (lf 16040845519)) (node (lf 130857051963562) (lf 7969759128750899150860) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14161240211) (lf 102263641554968) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 8265096193911231774748) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151174) (lf 9150548947436481200212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13651122103079349665842) (lf 8191147084731138834454) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 15944730714125) (lf 98965375369268) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 13690945612) (lf 14161600707) (lf 14161600707)) (node (lf 14832804045) (lf 1103492969312894996) (lf 14832804045) (lf 14832804045)) (node (lf 210014103650366) (lf 7453376411968333201450) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 918833285130780696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 8412535051706494795828) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777123) (lf 7453367386077380771848) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 62125695688749) (lf 10469720092) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206733) (lf 1080963973643976758) (lf 15101206733) (lf 15101206733)) (node (lf 15906676909) (lf 7674521155976508391444) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136348821) (lf 10470121500) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638710399019) (lf 9150593952646429409308) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061571270) (lf 1035945568885227606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958517) (lf 8781623039076013375510) (lf 958517) (lf 958517))) (node (node (lf 4228112411) (lf 1080963975456096310) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 126458199326806) (lf 125907840311491) (lf 125907840311491)) (node (lf 1008928926440472734) (lf 1103486373450989606) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3514795) (lf 8560289146082511536176) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1116992771199516696) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 7896161325630509187124) (lf 121509793849541) (lf 121509793849541)) (node (lf 8781695141208057757862) (lf 6493920523659648335884) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 6715425576528734748700) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 1035930175722438714) (lf 6107619411) (lf 6107619411)) (node (lf 62129856946257) (lf 8781415872393642328084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782145171) (lf 13691314252) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 136350985551916) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769369) (lf 1117018059967332442) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 8560199061995336056858) (lf 16712130791) (lf 16712130791))) (node (node (lf 1843359) (lf 1008923973604081750) (lf 1843359) (lf 1843359)) (node (lf 12027664488512300269574) (lf 136354877866086) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 123710025179345) (lf 1103492972131467326) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 8781587038866296668234) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188963496369373188) (lf 3391829) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739125925) (lf 1026937269984591896) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 8486511179185817124916) (lf 5302214727) (lf 5302214727)) (node (lf 136905372803303) (lf 7231799293808627335180) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751396) (lf 8264961085922410414108) (lf 134152566751396) (lf 134152566751396)) (node (lf 121510599237829) (lf 1008918473160212556) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507057660081) (lf 8560262109091584475156) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269787) (lf 15436177510) (lf 1269787) (lf 1269787)) (node (lf 860289795624386718) (lf 12214550582) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765570287955625000986) (lf 1103478674856214536) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 958525) (lf 8560145025396877279270) (lf 958525) (lf 958525))) (node (node (lf 11476983971) (lf 954848888546885656) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 9150404810258172526636) (lf 14564253893) (lf 14564253893)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331)) (lf 3440925))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1035913683047514136) (lf 1351717) (lf 1351717)) (node (lf 14027382921) (lf 7822338316140471222316) (lf 14027382921) (lf 14027382921)) (node (lf 107598678076773038304280644) (lf 6051198663690790535176) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 221195) (lf 3408215) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 1008923970718318616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 8855473082258443518004) (lf 7449862223) (lf 7449862223)) (node (lf 16712016101) (lf 6125012663782550487052) (lf 16712016101) (lf 16712016101))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 3691405351) (lf 8264979100320919928860) (lf 3691405351) (lf 3691405351)) (node (lf 9003002018649834406036) (lf 8486511192379956658252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8892402629997261095088) (lf 8191048005539336503318) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85231410240267290920763402) (lf 16644104312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17181425840) (lf 136351656640566) (lf 17181425840) (lf 17181425840)) (node (lf 6241869901) (lf 1103496267042521096) (lf 6241869901) (lf 6241869901)) (node (lf 2105589) (lf 7969903258232626429990) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049348) (lf 810742494416699416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1044949476048404616) (lf 9150593961442522431532) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 57731273482311) (lf 6493992579054663139336) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 112710479093893) (lf 3424613) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 1117018059967332376) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418129) (lf 8486457137089800208438) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315693645) (lf 7453376395475658784780) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801155093) (lf 117657073008664) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 963856088204754972) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610110881991) (lf 1117009263874228308) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651))) (node (node (lf 10478164998020038557708) (lf 954863182198259719) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 53332690034775) (lf 1103492969447112726) (lf 53332690034775) (lf 53332690034775)) (node (lf 2105585) (lf 8781559999676346351658) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630618117) (lf 3244351) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 1026919677798285336) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 7822257255745224917044) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805324288199) (lf 8191264170624869285896) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 3375473) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 136349911810076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178579089) (lf 8486529194683838267446) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503521126143398363182) (lf 6272631656766815633428) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 954862087049461892) (lf 1116978478823964700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439015923739) (lf 98967589650476) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 8855446079352376918102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 7453223280784909303834) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 1080976069815566412) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 15435874394) (lf 15369674949) (lf 15369674949)) (node (lf 1843297) (lf 1103492970789290026) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 7674755366246876266558) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1116994970222805016) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 8855392017465150701620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243941) (lf 7674512144379207122956) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3473785) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 810733700873879580) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 7896161338824648720460) (lf 14430134467) (lf 14430134467)) (node (lf 62129722695729) (lf 7305766418486741418004) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870386419851398) (lf 14362402902) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 136904298930391) (lf 8855473106447699329120) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 7969759141945038684196) (lf 16577650871) (lf 16577650871))) (node (node (lf 123155906789520) (lf 125353654517850) (lf 123155906789520) (lf 123155906789520)) (node (lf 13893165251) (lf 7822230229749414133804) (lf 13893165251) (lf 13893165251)) (node (lf 15101272273) (lf 1103509465343000646) (lf 15101272273) (lf 15101272273)) (node (lf 3227927) (lf 8560289168072744091736) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 548875) (lf 548875)) (node (lf 99517413499043) (lf 12080021528) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335813) (lf 8855355984270085161004) (lf 14564335813) (lf 14564335813)) (node (lf 107598678076773038304034852) (lf 7969660047360073564168) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1269899) (lf 3391835) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 1117010363385823256) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 7822338321638029361206) (lf 14966989007) (lf 14966989007)) (node (lf 16040878251) (lf 7453178237092054122508) (lf 16040878251) (lf 16040878251))) (node (node (lf 10403094675) (lf 1105944) (lf 10403094675) (lf 10403094675)) (node (lf 7986405415) (lf 918820091930968092) (lf 7986405415) (lf 7986405415)) (node (lf 1761367) (lf 9150611993433217990732) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 7010510428015306260502) (lf 974965) (lf 974965))) (node (node (lf 102814874558611) (lf 837764098019508268) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 123157785346106) (lf 5033746499) (lf 5033746499)) (node (lf 6510321693) (lf 1103512759717183496) (lf 6510321693) (lf 6510321693)) (node (lf 2007261) (lf 8191291208715307974694) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597579) (lf 3424565) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 963864884028997656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 9150666019036560490540) (lf 1663051) (lf 1663051)) (node (lf 65427989127207) (lf 7453232278088559411208) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7526974222789667537028) (lf 3408231) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 94568469331996) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473473078771728) (lf 8412679167994082541622) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941733) (lf 8560199054298754662412) (lf 1941733) (lf 1941733))) (node (node (lf 83418980840614172431630340) (lf 123154631229464) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691421721) (lf 1008892084881145884) (lf 3691421721) (lf 3691421721)) (node (lf 122609976631495) (lf 9150593983432754987092) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 7674728322658879438870) (lf 1859763) (lf 1859763))) (node (node (lf 10537312397) (lf 963870381587218439) (lf 10537312397) (lf 10537312397)) (node (lf 11953868503918561476612) (lf 125358553464916) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6510338079) (lf 1103489671851704356) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 7453376415266868084784) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 954863182198259736) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140365) (lf 8412553066105004310580) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407143526567) (lf 8560289124092278980616) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302667) (lf 3482023) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 7527046286976412385308) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353681) (lf 8486421110491804434490) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192058063) (lf 7969732111551181389844) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 47832447000599) (lf 12080701492) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911211163) (lf 116559775957036) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603545) (lf 9150611998930776129622) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147447) (lf 7453277323980437848090) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579287) (lf 1008922873824018516) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 126458870415456) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 909823889604427824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 8781695118660283990078) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3408207) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1026932871938015256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 8412679166894570913844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1621357445551800420) (lf 8781316788803793485836) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 8855247889082935050268) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 8486457149184428113996) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312604388730732592) (lf 7453367392674450538516) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910025) (lf 1138778) (lf 1677910025) (lf 1677910025)) (node (lf 4228309039) (lf 126455917625396) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 9150621013826612281444) (lf 16711885013) (lf 16711885013)) (node (lf 8121032793) (lf 7674755351953225105444) (lf 8121032793) (lf 8121032793))) (node (node (lf 2886000675) (lf 1080990363735162982) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 6863008545114027376684) (lf 15503843527) (lf 15503843527)) (node (lf 6913024067) (lf 1103512764549021776) (lf 6913024067) (lf 6913024067)) (lf 3162395)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 14227767320) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564237449) (lf 8855392013067104190508) (lf 14564237449) (lf 14564237449)) (node (lf 130307766132901) (lf 7453160220494521352200) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 131948912263192) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 8412634131997808754742) (lf 16040714443) (lf 16040714443)) (node (lf 130857723248810) (lf 8560036924712169029644) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 12013723795) (lf 98965375057944) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 8855355975473992138780) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470535) (lf 8265105231896812109908) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 6494019608349008805910) (lf 811091) (lf 811091))) (node (node (lf 837755303000948874) (lf 954862086109429812) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 15101305045) (lf 1103500665357533196) (lf 15101305045) (lf 15101305045)) (node (lf 210014640652382) (lf 7969786166841337839658) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 7158066364012550996100) (lf 3227961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1035922479140667416) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 7896026217641687826484) (lf 113813212455107) (lf 113813212455107)) (node (lf 65427854647335) (lf 7453277314084833198088) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 112160655638556) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 1008906378532306998) (lf 15101206735) (lf 15101206735)) (node (lf 16175177933) (lf 6051207677487115059220) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 131950455947288) (lf 117110136283283) (lf 117110136283283)) (node (lf 171527438237720) (lf 8412724189696705167388) (lf 171527438237720) (lf 171527438237720)) (node (lf 122609976533143) (lf 9150621005030519259220) (lf 122609976533143) (lf 122609976533143)) (node (lf 991349) (lf 8191291199919214952470) (lf 991349) (lf 991349))) (node (node (lf 990878240020267148) (lf 1008906381418037302) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295802051) (lf 14362034262) (lf 14295802051) (lf 14295802051)) (node (lf 123710025162959) (lf 1103500666968145956) (lf 123710025162959) (lf 123710025162959)) (node (lf 3318163) (lf 8560199074089963962416) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 12550791339) (lf 1026920777309929496) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 8486421107193269551156) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 8412490002516081475612) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 9150539925943575281722) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317645164718) (lf 7453250299084138692628) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517546408279848181766) (lf 12214951990) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 102816283967642) (lf 125355869110316) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 1035951066443415642) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798679) (lf 7674755346455666966554) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579351) (lf 1117009265149542484) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 131956697071716) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098192) (lf 1103509463866605616) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211535) (lf 8560289158177139441734) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9739988966106397196292) (lf 3293521) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 963886874261880856) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1008905279020679220) (lf 5436465223) (lf 5436465223)) (node (lf 132506789404901) (lf 6272568601973985820684) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 7822239228152575868956) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400518164) (lf 8486466156383682871372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074449) (lf 7674755343157132083220) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48929945329673) (lf 15301959780) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325087) (lf 112162400469046) (lf 12819325087) (lf 12819325087)) (node (lf 52232909905995) (lf 1103472077786349576) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153058410315284696) (lf 7305766428382346068006) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11476967587) (lf 819740897712504856) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 819749696221659180) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 5534653800828964536328) (lf 15369789603) (lf 15369789603)) (lf 3293467)))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 15301640216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638077577) (lf 9150548925446248644652) (lf 15638077577) (lf 15638077577)) (node (lf 9003056068993060733092) (lf 8559964864919107715080) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1080987063388209176) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 7896161326730020814902) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 7453277316283856453644) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 102263909990424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 8412670146501176623132) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 1008922871206723668) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 7231979443291280621590) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025429) (lf 1008905281906409524) (lf 33537051025429) (lf 33537051025429)) (node (lf 15235342531) (lf 123158993305676) (lf 15235342531) (lf 15235342531)) (node (lf 14832803997) (lf 1103509461987557396) (lf 14832803997) (lf 14832803997)) (node (lf 17249018097) (lf 7674755355251759988778) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 954862082686615576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 927853687049044106) (lf 8486322028001467220020) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608643271) (lf 7674728314962298044424) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 62125695672337) (lf 123155772080156) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948557) (lf 1116992771199811638) (lf 16174948557) (lf 16174948557)) (node (lf 15906480301) (lf 7969669061156398088212) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 810733704162213916) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638710399003) (lf 9150611967044938924060) (lf 34638710399003) (lf 34638710399003)) (node (lf 8191327264458147414166) (lf 1080981565830021206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2040053) (lf 8560289131788860375062) (lf 2040053) (lf 2040053))) (node (node (lf 6375596059) (lf 954875280517398604) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 131955757547606) (lf 125908377182403) (lf 125908377182403)) (node (lf 123160269340830) (lf 909818392046288934) (lf 123160269340830) (lf 123160269340830)) (node (lf 3383707) (lf 7453367415764194721854) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 954865381221548056) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 954862083089530932) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076843046387410583718) (lf 7010429357724455305228) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 6862999529118679597084) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 8412724206189379584058) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913489) (lf 7453277320681902964756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782210711) (lf 13691347020) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 100067638165556) (lf 4094124061) (lf 4094124061)) (node (lf 123709622509781) (lf 1117019159478976602) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130775) (lf 8191327230915257237530) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286289) (lf 1026938372113596502) (lf 1286289) (lf 1286289)) (node (lf 12027736546106338197510) (lf 136355548954736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15101321433) (lf 1103500668712976446) (lf 15101321433) (lf 15101321433)) (node (lf 3326223) (lf 8191327260602071187536) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188963496839159814) (lf 3424597) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 97318390243469) (lf 1035944469373550616) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 9150593965840568942644) (lf 6375989323) (lf 6375989323)) (node (lf 16175145191) (lf 7453160222693544607756) (lf 16175145191) (lf 16175145191))) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 134152566751380) (lf 8412535038512355262492) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510599237781) (lf 1035940071327088716) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419314353) (lf 8781650059574266019860) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 32437673631771) (lf 16107233392) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564849) (lf 123157516910646) (lf 1564849) (lf 1564849)) (node (lf 12765570287405265141786) (lf 1103486371437723656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 893021) (lf 8781505954281794551846) (lf 893021) (lf 893021))) (node (node (lf 12013854883) (lf 963856087935844376) (lf 12013854883) (lf 12013854883)) (node (lf 15637995717) (lf 7527109346167288709164) (lf 15637995717) (lf 15637995717)) (node (lf 1859779) (lf 7231754255613330292744) (lf 1859779) (lf 1859779)) (lf 3490077))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1080949679992307736) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143175) (lf 918828888023990316) (lf 15638143175) (lf 15638143175)) (node (lf 107598678076773038304280612) (lf 7010429355525432049672) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 352267) (lf 3424599) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 1026938369496236056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644900102929465414) (lf 9150620987438333214772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712081641) (lf 6272586616372495335436) (lf 16712081641) (lf 16712081641))) (node (node (lf 1812111379) (lf 1105931) (lf 1812111379) (lf 1812111379)) (node (lf 4228309031) (lf 8486340029205837201436) (lf 4228309031) (lf 4228309031)) (node (lf 9002984002601856041108) (lf 8855446073854818779212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445818464107209818288) (lf 6272631657866327261206) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 85232590831888008332066826) (lf 16643981323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 112162668904506) (lf 1597507) (lf 1597507)) (node (lf 6241869853) (lf 1103500665089097736) (lf 6241869853) (lf 6241869853)) (node (lf 2105581) (lf 8191264187117543702566) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 837764092583575576) (lf 1368103) (lf 1368103)) (node (lf 1044953874094915720) (lf 8855464070661142249516) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 61029942616135) (lf 7231862342004387381256) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 3457381) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1080990361923141656) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192721) (lf 8855392018564662329398) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315693613) (lf 7674755338759085572108) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801187861) (lf 9060433944) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 8265105201110486532124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610110881943) (lf 8412724220483030745172) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 8560145016600784257046) (lf 2023635) (lf 2023635))) (node (node (lf 10537361557) (lf 954863185621057590) (lf 10537361557) (lf 10537361557)) (node (lf 46734412128323) (lf 117661971955796) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338139) (lf 1103500666028621846) (lf 6510338139) (lf 6510338139)) (node (lf 2105569) (lf 8560262121186212380714) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483200005) (lf 3277119) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 1035926877187244056) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 7896044232040197341236) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288167) (lf 8191291192222633558024) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (node (lf 1369155862660497424) (lf 6641602571436743295004) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16175079633) (lf 8855464076158700388406) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 6493992585651732906004) (lf 16175194343) (lf 16175194343))) (node (node (lf 954862087519248516) (lf 11543830572) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11584834534455804051498) (lf 100067101294636) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1777753) (lf 9150593984532266614870) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 7453232287984164061210) (lf 991351) (lf 991351))) (node (node (lf 1302679) (lf 963886877550231636) (lf 1302679) (lf 1302679)) (node (lf 14295801989) (lf 16107044954) (lf 14295801989) (lf 14295801989)) (node (lf 53332690051153) (lf 1103500667370799146) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293449) (lf 7969903271426765963326) (lf 3293449) (lf 3293449)))) (node (node (node (lf 319495) (lf 3391821) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 954875276826345496) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 9150539922645040398388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500755045) (lf 7969660049559096819724) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3506553) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8264952078723155656732) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 954875277229064268) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 7453340371076686266388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 14362001419) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576148511) (lf 12080332852) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711885015) (lf 9150621011627589025888) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 7453277329477995986980) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 131950724382810) (lf 1335331) (lf 1335331)) (node (lf 14430036163) (lf 810742496966901804) (lf 14430036163) (lf 14430036163)) (node (lf 9445746397716005191888) (lf 1103500669518282826) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277079) (lf 8781695136252470034526) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3326247) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 12214255640) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077637) (lf 9150503889449974857772) (lf 15638077637) (lf 15638077637)) (node (lf 128108474425541) (lf 8781316786604770230280) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1400971) (lf 3440987) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 123151745499160) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 7896125297933001785398) (lf 16040730831) (lf 16040730831)) (node (lf 16040681643) (lf 7453223273088327909388) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013707411) (lf 196619) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8265060165114212745244) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 8855473095452583051340) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 7453232285785140805654) (lf 958547) (lf 958547))) (node (node (lf 6862900449933387776138) (lf 963864887586111532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97322144410151951708749891) (lf 125356808634426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6241820749) (lf 666609718516678668) (lf 6241820749) (lf 6241820749)) (node (lf 1941725) (lf 8560289140584953397286) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 94564040146968) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99739700883462732043010058) (lf 6863008549512073887796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273252903) (lf 8191102041038283653128) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 98966515908636) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 8486466144289054965814) (lf 14027448525) (lf 14027448525)) (node (lf 1941709) (lf 8781559983183671934988) (lf 1941709) (lf 1941709))) (node (node (lf 83418980840616371454885892) (lf 125353386082328) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120623157) (lf 1026906483659063324) (lf 8120623157) (lf 8120623157)) (node (lf 122609976631447) (lf 8486529211176512684116) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 14832345237) (lf 963870381587218443) (lf 14832345237) (lf 14832345237)) (node (lf 11953940561512599404548) (lf 126458065109076) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 52232909938767) (lf 1103490771363348516) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227907) (lf 7674755358550294872112) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3457347) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 963870381587218456) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114947140) (lf 9150422829054728552500) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 127008828350631) (lf 8781650052977196253192) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433739) (lf 3506545) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 7822194192156302082076) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 7896161328929044070458) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192058031) (lf 8781388850795878055956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84022336846697872777953286) (lf 12080021515) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454634) (lf 117659287601196) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769431) (lf 8855473100950141190230) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 7453340374375221149722) (lf 974951) (lf 974951))) (node (node (lf 12819095707) (lf 1026937272601968724) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 131956428636256) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348696) (lf 1103492971191943216) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 7674755370644922777670) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3178833) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1035940071326973976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 8486466143189543338036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621361843598311524) (lf 5682272791614206427148) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 9731940489) (lf 3391869) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 9150395794262824747036) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 8855392030659290234956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 7674728321559367811092) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346057) (lf 15033491552) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732412989545260630046) (lf 131953475846196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711950553) (lf 9150666049822886068324) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 7453250308979743342630) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3422871587) (lf 10469212184) (lf 3422871587) (lf 3422871587)) (node (lf 15503909063) (lf 7527091331768779194412) (lf 15503909063) (lf 15503909063)) (node (lf 15504023779) (lf 1103509466550960216) (lf 15504023779) (lf 15504023779)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 14362001432) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637979273) (lf 9150539918246993887276) (lf 15637979273) (lf 15637979273)) (node (lf 128108474179749) (lf 7674521149379438624776) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 136347495645208) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8486421108292781178934) (lf 14966972615) (lf 14966972615)) (node (lf 130857723052202) (lf 7231889365801174908940) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14161207443) (lf 100064618266648) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9150503880653881835548) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 8486466160781729382484) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 7453250300183650320406) (lf 811059) (lf 811059))) (node (node (lf 837756402512576650) (lf 954862086377865268) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235326147) (lf 116561923440716) (lf 15235326147) (lf 15235326147)) (node (lf 15101305037) (lf 1103509461450686476) (lf 15101305037) (lf 15101305037)) (node (lf 210014640652350) (lf 7453340383171314171946) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1116987273641295896) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 819754094268170292) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798918) (lf 7453340364479616499720) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 116558702215196) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 1026920777310224438) (lf 16174948559) (lf 16174948559)) (node (lf 16175177901) (lf 7010438369321756573716) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339626117) (lf 136348502523928) (lf 99516339626117) (lf 99516339626117)) (node (lf 171531867439128) (lf 8486511165991677591580) (lf 171531867439128) (lf 171531867439128)) (node (lf 135804653068439) (lf 9150666041026793046100) (lf 135804653068439) (lf 135804653068439)) (node (lf 958565) (lf 8191327228716233981974) (lf 958565) (lf 958565))) (node (node (lf 1302559) (lf 1026920779927552054) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 123159664394326) (lf 15369543875) (lf 15369543875)) (node (lf 123710025162911) (lf 1103503965503078436) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 8781560002974881234992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 12550758563) (lf 1035927976698888216) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 8855355988668131672116) (lf 114912724082885) (lf 114912724082885)) (node (lf 135805189808295) (lf 6124985642184786214924) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 3473779) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 8486276978811053899804) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 8265105217603160948794) (lf 5704933443) (lf 5704933443)) (node (lf 1974385) (lf 7674611227969055965204) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546408279781031942) (lf 12483354682) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855786745484361882) (lf 126455380754476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332377) (lf 1080987063388209242) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798647) (lf 7969903251635556663322) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966841503) (lf 117657073041494) (lf 14966841503) (lf 14966841503)) (node (lf 47834057990211) (lf 136354743648356) (lf 47834057990211) (lf 47834057990211)) (node (lf 123710025212113) (lf 1103512762401538096) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244303) (lf 8781650087062056714310) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9739988966106397196292) (lf 3342673) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577771) (lf 116554273030168) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1035926877187555380) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 6493929530858903093260) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187977) (lf 3506557) (lf 1187977) (lf 1187977)) (node (lf 93091568025196665124454420) (lf 7896026204447548293148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510330785989) (lf 8855401037858544992332) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 8191291198819703324692) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893717) (lf 15436144742) (lf 5972893717) (lf 5972893717)) (node (lf 12819292335) (lf 116560447045686) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 1103473177297993736) (lf 52232909840411) (lf 52232909840411)) (node (lf 1121531563521933528) (lf 7453340380972290916390) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013838499) (lf 837755296490422296) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 8264961094718503436332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892579) (lf 6051162634893771505672) (lf 1892579) (lf 1892579)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 15435874328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638143113) (lf 1008900880974168108) (lf 15638143113) (lf 15638143113)) (node (lf 9003074083391570215076) (lf 8781325793804024987656) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1117015860944044056) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 954863182601158710) (lf 1712209) (lf 1712209)) (node (lf 7584194661) (lf 7969786150348663422988) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 116557292929048) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 8486457122796149047324) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 1026937269984641108) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 7305766419586253045782) (lf 2007267) (lf 2007267))) (node (node (lf 10478164998020038606868) (lf 1116991672695062580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14161633475) (lf 125358016593996) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 1103473178237517846) (lf 14832738461) (lf 14832738461)) (node (lf 17249018081) (lf 7969903260431649685546) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 963869282075574296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 8855256909476329340980) (lf 1679437) (lf 1679437)) (node (lf 128108608643239) (lf 8191246156226359771144) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 1369121227842879504) (lf 125354795368476) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432081) (lf 8412724203990356328502) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 7453178241490100633620) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 819740903416971292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064422427) (lf 8855473069064303984668) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002144061571222) (lf 1117010363385856086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007269) (lf 8781650060673777647638) (lf 2007269) (lf 2007269))) (node (node (lf 4228112407) (lf 112159514902604) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 136353804124246) (lf 14295867589) (lf 14295867589)) (node (lf 123160269275294) (lf 1103492970520854566) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178761) (lf 7453376422963449479230) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 963872580610506776) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510062301325) (lf 8265096207105371308084) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266164902) (lf 7231790286609372577804) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581133446) (lf 3408249) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 7527082315773431414812) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 9150593969139103825978) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 8191147083631627206676) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819742003734659206) (lf 14228185172) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 102266661453876) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1117024657037197402) (lf 14564384981) (lf 14564384981)) (node (lf 16712130743) (lf 8560289133987883630618) (lf 16712130743) (lf 16712130743))) (node (node (lf 15100780689) (lf 1035945571099918422) (lf 15100780689) (lf 15100780689)) (node (lf 12027736550504384708614) (lf 6715425585324827770924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141302345490641) (lf 1103496271069052996) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195157) (lf 8560262142076933308496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79174032212100) (lf 3473749) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 1080980466318344216) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 8486529193584326639668) (lf 7449731147) (lf 7449731147)) (node (lf 16712016103) (lf 7674521151578461880332) (lf 16712016103) (lf 16712016103))) (node (node (lf 1712273) (lf 3408255) (lf 1712273) (lf 1712273)) (node (lf 1098977826827436180) (lf 8486322014807327686684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 1080976068271882316) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 6051225692985136201750) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 16107044875) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248542897) (lf 125356540198966) (lf 17248542897) (lf 17248542897)) (node (lf 1810525) (lf 1103489669972656136) (lf 1810525) (lf 1810525)) (node (lf 892989) (lf 7453376409769309945894) (lf 892989) (lf 892989))) (node (node (lf 15235080355) (lf 85767946993688) (lf 15235080355) (lf 15235080355)) (node (lf 13356277897) (lf 8412553061706957799468) (lf 13356277897) (lf 13356277897)) (node (lf 1859747) (lf 7453115184498247565320) (lf 1859747) (lf 1859747)) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p37878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c474886f095545de36b82c6a16342c4060517581e2037a8b9d11b00f11f763ee80c0a183430440a5171a23621ca3d8c0630f6145be3db83e0a2db1f4c06047c38f86236c41282c6a2d7018c03e516981821f4c47487bf00f10896112822aa2cf21148b0516582da42f28b1d03d058d234e47888d30e3501d60318074a2c30d0c1b7515fa236209203ac03d00e901de0318076a2bb018c01f8076a17b018c8778895101a08a40078005217943be03187c70fd243ba86fd0df045d211e45f8846a2b71bfc1695159821206e40438343061e06148a390e30fe1431600a80c1218a1eb28abc8951031455603681d50a4e05828a9c1bb010a454a42ec84b10b9454e1b78185109222543fa515183ea086a3eac7d50181453e1558700a29b016c0f9821aa297018c071809700ee452688d87cea28f04240a751458b02136c2d2857aa13701bc84d483b91e220ea8a1c8bf102d45061238097227f206444a87d0a27b022c079827d220d44ee44a87b2a2730a9c11c51378f06237c47888ee8f771eec440509b854e426a89ac8ff111b23c444648e191c62382899c7db018144c6444889f120921ee478887aa25f1d442d48798a25b0b6c1b48348a14703c485148fb91fa23ec844407f81ee01fa895c48f01bd44a624d85bea1b703bc86d512781824314409512591d22042891c0ef00fd44862ed8540a23f07b43198230a23b236c404511b91b61f0a88ac0672229446603280c121c2055a41cc8fd1071445e06d837a8f57091c40887ab219d43ae40990eb0585445601d8074a22723ac3e650038e361e0c80188d0a22344343cc510f8e6a4224886c783200623ea3dec7bd11f61e62885cff11141442630390b58e3642d4450510780ae02aa882c08700ce07b487c8247100e440e4758812a1bf437c404510180ce43e286dc08b009a02aa3dbc85d01821edc3ee47b5900a20343d587b50f7e216c86d50ff8fae03023d8c0c10fa61f5c3d587b10f7e215c86dd0db00f143f646d8856a1f7203444a885aa1f307b411550f7871a0f7287ac38d0a320f8a879c16d21ad43c603280e902da03043e987d70f561ec43df87e521df01d4001814e858b0b1406050ed812e0afc3e690eb91d6208a874c04f00fd439e04890e58912037a86ed0dd0181438e46d87e4a1c31f9486fc8db0fad43763ec9037029d0b163ed82c5104f1ed441350db800e0f72851c08b035a428a86cc8330fc723a43f150d780ea429606090a50f7d435645f87f2a1a71ec4404830b215542e685c8804a1a306e40a750cf90420afa866c8e91009432e035807e8fdf23ac3f7485391d2214a864c47500d206f406087d30fae1eac3d8886f10ae12a42d283daa18f03043f790c591d61f52858d0b10fb5064e0468192a187042c0af50c18f621f0c03e50bf8fce22fc40550bd829e01d485dc7e3217323a43df50b791d61f7a85ac8fd11a142ce3179052a16308a4857c7b5101942b61598326844b203406087b50fb5087610e801d044942ae0f68228a1530afc853c0c11042429647487d2a147015405550a1818e427e064837aa13b01bc159909b83e608e284cc06f056607cc11d48cb8dd61ee63dc88caa12f1d1c3cb90959fe61dba849c01f0066086a0cbc08d032d424624b85c2a11f1d041df859b0a051dd63a085610ee942360fe81ff0e611eee3dd88e6a11716342e7409f813e11ba0cfc17f033d42263a38798905723c441550878e860b7417e502b81ba17022e8c7830ba240ac477508588161502841c75f20e1420683c85cea0ff40a401a507d8b9e1ce4269889b10fa13c283dc7530f3141e643d902b91e22262416c783205620b283bc49f0e0141d6269905ca0e71d742b390718f4241be39e877491ab235438d47fb8ff621f6471887ca0db1234835c0ff01bd19ee39e867b0eb61dca445c8fd111541a644588fd11b9419e39e86870ee1419628d906390f2220e47e8882a0c3238c416505f85a20b2c06f505d8eb2154482dc14d0a39416638f9008a0af0abc12c50558b361ae41e58464a0a71e5437488fb11fa2312828c76f209f1734826c8e111c6226a825c73f0c321e3c281504983ee07d41aa50478a6a14b408e504580d603e403f504385f2043c09f45438732150a17dc74305f54106085813e8ef31e7c3bc503f827e00bc110503d900a23a4410484191d2210281dc0cb01b6079281cc859206f22fc3f346458c7a1914398503585be0bea819c0d101ae00d2818c69f205f1cdc306902d8f062294815c8e311e540a60fb81f90e61409e380870b0556409624d80dea047165c2355021891a407e0e585baa03b1e843bc501b8eb61dda80cc10b0281405e2cb846ea02b15bc3bc50138e7a1de22efc2ab0da9150e0488491087914f62a187270a79175e2ef85d70f2117660e581e50f4e17643c845bd87f214f222bc0910726115a2dcc5bd01b616e2808c1cb0bc2403e24685be88af115c244843ca01b1394273872f0e420bec805c219042200d2804c59f0f21401e2bc90058f06222c801c8fd11d940060fd82589fff237c451c8f1114509b62c286a904da207e3c1881f119a23d27fec6bd1ff7165c3c84ff98caa3faa7fbc5810af53fd625a84c901bd3fce46e8ff191fa23ea7f7c11b03213fb627084e300693fae0fd82ad04813fa62c085a509b615e2227c6a10b16113a3b7c7350edd) (ReplayFast.packedGroup 6 0xa4c8618ee702ea3a8407282610082066c8a04175a1863b9c7a7807f1c6e00ec7d480e9020e071c7cb81ed010a0a4c6ed806d02be0594017801b022e04543e881990f9a06f47e485270a6e3f1c3988175222a1efc3e088e911d620443ef82470252096c12e85f105de088c7b547cd807603a4042829300ce1f340ba8fc70a56149c7df917b1f911f3601d80e9020e07b4042829300ce376488a87bf0f8223a447587a90fda201440887df002a06140c390f92156091c09585ed09ba0d1419f875704c6160c801407f80da013403f4311818220647fe918110123d2c74c8f6f1c66430c76a81c700da057c0b2802f00360c440f48f6302e6066c7b78e3301d2021401d8107222a1f0447587cd0fbe025c09490d384b60bbc10d431181d2019c0dd808500760a54188817521a63e7a188c19b01d2019c0dd80850076041c14a91150f7e1f0447488eb0f521fb440287cd0fbe00540c281870132025c09584dd06820cf42c186a9062120268618295010e202475f8f471c423a3401d81ed01d2098488382469013021c861829503760d0c8a181ed1012092a8c7ce09033637fa8a1c0871d263b441308107033609248a18184a187071c03690c29ffb3ff48c0cf4d1ee2459e3f28f929ffb20640608ffd1e96459c71951738bfa00d28b3c1c71b8a3dbc036815f00361f440e3806d02be042c76a803b0362045c0b280e900ce06ec0428dc5052a459c7cf850502ea44543e28307117e293441b81e1066e1554529516781d2434e29585271f3645ec7d0431180ce370c00a8229045617b41889002a18303a403190c09ffb206406090d31ff945860749114a1a707b40e380f1010e0a54045806d02be00bc00d8103022a042c8698dab1c423afc074803b220e091c17e825b04ba02bc7a282230d5e448e2f8869886cf07b4033808700f21efc4748805102242ac1b3824aa20f019c8c050d381e2022c3ed8199015a02ac0f286bd0f4e165c3c8871f0d313ff640c80c11c5a3d1c0e3806d02be042c768803b0206006c1a181bb01d2018c6df80870fa206640c291730fe11f46078808b015a02ac3e881e4908701b40e3815e902702140f683430496204c4758843037646ca40cc7f5018120362b3875d0ee1202640a88db1012019c14a918e8feb01b40e391a88fcf09843d547e5860e21123edc08703760d0c8b081848fa31e9c7fe40c18fca03047bb8fa91e9e3e5c79081ed021206e4042829300ce1f447508261048e434c40a47d183da0a4c033830b2156202c45f88090fce236c0a7881502d6091c773825b214503060608f4d1ee23e4c78c808503760d0c14f81ed061e46c2060c295217a1fd440c8f4b1e2e3a6404281bb02120c3c0608f630f6701441ebc06b00fd0306072806703d2099c0218229101a201444a88e90fb61ecc3e887e91042030400a809b02ae0b0c1eb84a11f3610147ce4819852a021c0f68819220e3c0a40cc1ed010e019c14a830f22460c3c0f6808700ce0a541a188190495448e7468261048e206689188148feb0a540358f6f1e8e3c3c749808703760d0c08482610492206444a87f5030a066c76880f721d1451e35e8464a247236c40490aaa20f0d0c125881511b620240338295238642aa877c1bb00ce0c3c8a350218bc2408285ec04d00d6448a3f2c7e523923d3a03ec0e900f91f9687790bd1ee23dbc7168f471e1e470c3f247f3810e022c125824903d6096c8838f608fcb04240dd80e90686021c14a87f3031206140cc91c11f0e1f9407891ce8fcb06ec0318295228e459c3f251cf82de47347c251c18b6216cc88c47f380c6021c3f887f311b622fc3f28817228e09240b4825b21463b4285ed0ef23860a7c03391c11c423d347a58f0301d2021c0f681bf215642f4404816911b63afc40a90a304b6091a8e0c29f010a06ec8e0834303da46c6125881311d646c28e0d1c11f2547360e585dd03c90fde03883f6a3830a7c0dd91cca2c3092c8a1d1430fe543be8e091c90376470c8e78f711ede38b4787829501d205b48b090ef1093225442451cf83760a7c8e78e351e323a740b680e32179473e14f81bb108a473678b8e3322cb03a48b24845853e019c0dd9161108a42aa8e5c789070947267bb8fa91c6e3c8414980e902da471e0dc91c5861642f2422c80911b621128e1c30706123c3a8e0cf471e9e38847a68f03053e0c3c074816d037e42f2432c84b10c941160289044a37f12f423251bd91d21fb289dc015227620328ddc03107a546e60e380dea36f07cc10f51b587de1502893d1270495465e03391968fb31f6406051b3860e45828d8c84322c145660339158a2cf236c8b351af8202122c06f51ad820246ae24680dea353057c00d807ea34f1b8425551a5810e44628d1c8530f7d1ede03180890f6e43da81ec0632079468637082c6a33f0e3421950dfa1be03028cec2992155466e2c9900290c323ac4305199811e0a9406f5197860e08c23e9c06301821f4c47487bf00f20014112519581fa0792870c0632329215e06090e102a11f5e06087d30fae23a446d87bf10ae0f6c8cac00700f1464e07e919180de0a9c06f518f860e42aa8c6c5c50959462e12d82bea31303f406f5187861e42f28c2c4bf01bd460e01c809aa30301e48bfd11b102940f6163903d215543de239806321ed45f603183dca2f712048b451798182)) (q (ReplayFast.packedGroup 6 0x36fc3ef4dbd80ee42ec80d4845a17a38b406081c91b7e3fac4228f61007603a40b980770f8e209c3e090b7020e015c0e48dbf05221f440cc81b102520bbc2d78f0f00da057c01787cd80ae03c404581c91b7e0e0416382bf0f221f3412d8f890c2a088a2d7c03b02e603a403b87c1216e041c09482f302561f1c41387bf237a1f8c0318dbd0522021c0dc8151113e061c26985af0b060b1c15f85790d4640127f5cdbf094221163ef8ed08d871e7480945b38b660a0c10445b381e202bc11186b904111286148825d008e07ba104c3810f2107be0f582f5048e0824401881481830304181901503de2112243c0f705f3013c865426983360ca20f8c29301ca010c13388f883df030480a81f11e9607bc74c80e5060618d4719803921a23e5c74c83211c6600e40e380e505260c0c114822f03ce003c0f48f6304d623e412d82691daa042c02d81610eca0c8c17c821a84d303940dd80850526019c0b98269214a4582135c1c70332066c76a810b1fd509a601c80e5052623e4134826b0376370c03c87bf0f821f1c8de9113104e061c04c82c70e9e1b0c2d98487094242ca31ac0f70c6a3d8c7d4c051219518d6072829303d2099c11490cd219d121e2c282c7094216cc45d848683e3405414981ef01820c0c0f681f11d1a098431a824683e307b414981f10c6b205488e82288c5b447480e41f18496091c1a182611d4107be80a81ef1f52459c7a641efa17a405406090671e9638cc19081c71b8a0c0c3ef8ed521be07c40f781e91ec6015c3e8819902e600ec08380e91f2e06ec04282930126019c8b087bf0f821f1c8de90cd113e42dc4138185030e08bc095833d09aa160c316881b058e0afc351826e8c5b370c44587af0af218d431684771f363e8c2018f9ca1bf37140e387df1daa00ec07482930452434685787c700f11f7e02a87dea19303a46e2916100ee3b5401b87dea0cf405485e906701813fae7f590ab82c21d94191506783da0a4c18190ab1c6e407440390af22061f1c123825b2146419c77350ab860607b4149901d100e42bc88187c70496091c1a1825b1c42428c75f906782e64582422cfa91e9a21147c9503fa07e092a194c1070fb50c8619087290651415e87d83dca0871db419b501581820c0c7a38f771ede3dc41a1829b202a3a4c1308249102e211c81a50159eee3dbc06083031e8e06ec1a19043202a06b476850159e8e0d0c0dd904303320a6c80a504381e20a6c3f9903f902e211c1b7503da23601e280ac10722a501f6031807c91fb021486447ab85221eaa47cc08321d90896033822491ef019c86f47b788f61eda47ac29320791ed603487b48fb70a6c3ed48f381d612a2478c089233d23be034911e91d711f487a48e98106452a33dc7a50cf5238e02d903e91b701c48d748d988ea45f246ac0832305233614c910491871cf480a407980c601e203dc06300f5182639b86088c171cdc3054185810a0612114c0670451026e041809a848f021c1234187810a061a0c4c08503110f7e03483de87bb01a41ee40978106025a218c08908610f6e03483da87c701a41f143e180d20f82116c067045908c603382308457019c115422f80ce08ba0abc06502ad0546032815082a701940a9415580ca05520a7c065029d10be044842e8133020c04c444f8946113a17bc73b05ed13d639c84f489e71ce427944f18e7213c2125c087049510ce044843289df1ce42774249810e0922306c7370c19181639b86048c0f1cdc303480d8e7a2032460c06d21d122fe47188d4915f238c457488791c6221a452c8e3114922ee47888d890cf23c4433481d91e220723fcc8f10ff1005646d8014916b236c45a483591b620d2401c8db10051f8646d87e0913f23a48b647a991d21ea242fc8e911752136474885e907f213441f4831909a20c23ffc84d0ffd227644f889c9123227c4484889913e2222440c89f110121ae44f886a8ffb227c3fe438f919a0e3a458c8cd116121a64668868914f233445347af91fa1eba455c8fd1155212e42588c29173212c45c4877909621da44ac895118122de44a88b6906f22fc41b47ad91d61eb2428c8eb10a1200647588008f0723e43c148ed91ee1e0a46cc8ef0f05235e476878291a323d43c1486d91e61e0a38dc8d90e35213e46b871a8f5f234438d448790da121a1c7c84f071d00563d780148f5b1eb400a47a98f52005281ac34303760a6c1b7501d80ce467280dc10900ca4342800c06f22711dd63ae87749ffb023c82b4ff98f3a419a3bcc73d0ef13fbe39e901a9fd7016c8214f8b8e7a407221ec091087902ce04580b2815f022c057461b8e7e186a17fc74305fd20660378ff8847301bc11c424180de090211ec06f047908ee037823a847f01bc11f4259811e0962408c08f20011dc639e87708a0b1d04282415f80da057a0b2c06d02c9059e0368166815b022c05640ab811602aa058c08b0161058e036816282c301b40b046198e7e1862310c73f0c41187639f861c8c3f1cfc30f450b8e82142a283c7410a0d140e3a085028a131d0428442fd8e860bf2180c74306011dce39e87728eef1cf43bb4809811a3fba0c8c08d0321063e046818e832b02340ca48058e8640d23f6c06f1fd51f7e0d687d08f9b1b7c3738f8b1f060c4615b912a82eb0a4404387aa818303041888f771f2e07b47a780851f52) (q (ReplayFast.packedGroup 6 0x1f423080e501d23a6485e8e3288c303040e4839700fa3d2c7a885b31d323e9405e81bd08c23e82810c01307b93f6e24d828288c338cc01c80770f7e43344298293238e3c5c230801b02c2057c286853506063e6c114801307b51186719803900ee1f0485b91130f7e43344298293238e3c5c230822903ce004c00781e91ec63f6c76a810b02c2143429a83db1f353f6e7198039033604a486980969f4b38cc01c80770f7e433414991c71e2e07240428067113e3f6c00d816102be3e94802c303045d3f6e0338293010a38cc01c80770f7e227c23890cd238e3c5c0e48461045e188c7d2816100620fdc7cd847509023e748108fa09f4b11c403681c91fb63e8423b84851f3a3e9415b891120d53f6e31184710a6a3e6c23a84830c5e3e747d28fa30dea0a0a230ce33007201dc3e388270f8242dc181815f2186040c76a819b02520bd42308f628b6701f41cb8f4b1ea216cc0604fd9863a0c543984fa9852618a436f86c48fa30e3c42745b383920a4c71991c71e2e04b46e290c90fbe1f443df87c10f8e3b540cc81b1219a42dc4138107007604a417782f51ec6118411481e70b651eb615b902488c30bbc181918b08c104b60428067006e015402b805900ee3b547b18f990f82041c0f482f5216e20043d6812d07530ea41054f5180fa3d2c85e8e991ea20f5a7adc41b1f3d3d4601b804f00a23b547b181070336099c17a809702521f843e741758d561a6203ec39703da01f413080e502e901f61cb80c100fa3a347d48dab052607243ef8ebf02e605dc7108f57082a106c20f84091ea23d547ad8f5308ea38a27d4c07d1d1a36ac06081c90fbe01f47468397018242f47108fa91e8a015c0e481ed05263afc8b087bf219a449480e824706060c2c12d8fdb1e053f3e373847522f13ae6185901a9d5b09948024eab85b20d1a754c44b013136962cd8504872f3d1c1cb8f6e88bf369423a80711f5906ce07a81b308be02b2752c83911ad3a3e814821e876308ac403880f10a2217445c83b107be152c3374da588ee36940eb8fb29b6314640ab4da588e211e46d1c0df056e3eda3d5c6290c5e3edc8a08fac85070adc36a426387220fda03ec07d05060e5c06087ab039203a40f680670522021c6d2826302f205b47548e7d2186042c181816122aa40742958eab215e43e4752426383da3694074914304c6430a3d5c07d05060e5c0f68da51cc61eac181901d215e1f1c6d191608f570e5c0f682831b4a01f46d187aa9b4b03a43f3c291010e1f9a6d1c1731cc51eae0608397039203a40f680870f563a3c12d82612286057c017801b1fb1366e0de90af21e922b615b837a84c70c0c131901c88c7143431183f688c3057c017821a80fb0a0c074839703da021c060807d223e05cc07485af02da3b2c75c81c91b36015c3e881b101e203a40f6808707021eac3c8825b08c63bb401f8fdb060601e485c901c84c742bc3e3916a80fb36c413190af0f8e01f2131c05701e20724756825b015606c40cc80af2146098c12f90df011607b41488229060622b423082090e7e3694876815e915b07b41488229060a44043ab8303087e437c0748067010e3f3c03e87bf0f821f1c3e490b7104e21dc7ed8eb91b46041c01d87a9025617b426b82c711a61ebc37386e1115a235c31b858908ea12a27edc15f005e3f6608a82fd04353f3e8a9806d02be3f3c87686b90c2e1192756c1ed052243041234db19f5203c40e481ed052236c43ef91391d5a3b2c12d91610f7e4334114830302be006c3e880af0362441a7d4c0e91d5f0a4412e90669d5b03a40f6829120ce091c765881522364582141c39701820a0c1488fa9017203b40728dff1d4e1044751841d1d5a10147578ea5101e18bc1c4885d07b93ea60f680871f523f646ff4eaf83da08a4757830b1cf93f6613087aa9c530e24316c62f20ae4402250c62d10290a0e06081c901e2433c07690bd1b0639043ef8e09094238a402b87d103620e0414187909f9f3f6431786291f9e45047ed517f86060cc442182c721da209430088b50ce545f689d9100a2db0e241ee516789160fda141c28322af11840575153a1be3cca89cd0df1e16128475c4fa981ee3ea489c514b898e1c2a757c0f700d607240f68eaea287437c73e4eaf8452440418186290c5e210c7578ea50052450615b913f8932037a89cc1ed1d1f021c2d787ab04c23a3a867c397219e07b4043911fa146096c3d55115897a1c2a875c29121d6091a867c397018242f470484a11c52433c12d805701e202ac0d880af1b06441e1c091058d5e1e4287cc1bd21eb120489950ed805e045417e8222a1d30f0435c90590c31437e185901d217e406a868c2b701bd433e0f68174a167222438d50a5a2ae091a833c1eb007a091c8bf8076a02b1ac41445005808607ac04b913f048d3e2612d819921b516be043825d0b5d0e5e1cb8e9301ca09841488f891da2066c02088f89fd705cc03b4f899d26121c716803901ca09841488845857e40f441247cda2fe01e22d7c1eb0f550e5e42285af01810e561cb83950e61118e02b828308c602ba2d7c1c91f123b442508f6100ae36fc3e88199217a38b403180e9007605cc2d780771e1e1efc3e38315104e0bf418e806d1b7e015c0e487d1036203c40458291010e0ddc3e680df005e40a42388161113e14bc0de8f869f13) (ReplayFast.packedGroup 6 0x25e04b8185030e026419e826c84d709ac86147a9853e0c1c2f68f6304fa428a2f6c1e900ea42e411443d980fa0df41ec44a185ba0bea1ecc0e51c660394060807d1e963e5c07c8335208a3d8a19ac307053e07a4114880b206e20dc87783351e2e0bd44608ed481cb01f41be80e4874f125c1fb438f905a0bda19fc06d03a6037a072c4a101ca030419f8f4f1d1a00e403b83458f7e43343f9433f9e9e0a640f68307203a201c85791030f8e091c03b825b0076428c75f40e580fa03f407241818f9221dc256412b83aa057a072c4a101820a640f6808700ce01f46e683d9037637640728ea1007201dc3df87c1219a449488990b7203a4404125824706061d5c1a2817d0302099486180990f523dac773843f070e17b409584e909ae0e9c4278fbd071e017c1e9862f0c2e3f2a072c1bb1bb6376414c81ed010e019c15c80931c6a428c7738107007601dc3df87c1219a44943d490b7203a440412582470bda1d5c1a2833f02fa04ac26b87af103603947b58271227a1a74785c1b10fa30e0c3c843d980fa030425083d91b991376357869887b30a640f6808700ce3c2c3f28dd91d4200e403b87bf0f8246f4866889f222642dc80e910106061d5c18290c31dce041c0cd87a9030e026409585ed07b213741d387d09e170a647a687e51e163dac851825b20cd3d361c1913d04fa015c05786af20b21a62785c3010fca3b9c7b58ead85ea28326e6c29903da3d3479083431b9a092c0cc8815223601d403b8f0b00723ab27a6c299238d3ab689e8e7c9c6b096c13e90671ed5128603e837d0941385600d90ca8fab17c430c44a180fa03f4060807d0faa3d3c71082990942066485e8e8d1d5a41147a244a1853207b470a8e8d208a3d1413284a09c2b0a640f690db04b61286123830709411f56060807d0faa0a640f687db1c2a38dc1a182691c6a092a70ac2991d5a38543d98f6a9d970aac37b82d29c2b07b41349045090e3b2a3edc093053207b40cd87db1c6e463c48ec3430496385440b47db8fca121c77347d58faa030414c81ed123a38dc1a187db0496041c71ac8171c1238564238e34923b1f5406081ed217a3a843ed9159020e39f44608e628fe70c1c80e47d58fe6030414c81ed010e019c48e8e371bfe0d0c0dd808b0496205488190e30faa43bc2388e151e3301b48dc491d81820a640f6808700ce01ac85e8ea1068606ec12588152206438c3ea90ef08e239f40e380df06a6247276eceb91e411fce0cc80c100fa0a640f682c90fe63a8474ec34303760c1c81f47f3a1b61fc63f28e36818301f41be80c11c5a1fc474980e300723dbc7a38f771d3a1fcc3df80769d3b3d1c7b780c11c5a1fc474980e3007201dc0cd8ed11eee1efc4208e35a06a0c0c86191c29c53166c3c84dcd8fe61efc03b8003000a1f6a3f9c343053646f48928e35001e092a3f8c07d01823dbc7a38e291b4638b43f981ad1da2041c01d8e351b9a1fc271ac34303760612714c07d01823dbc7a381991b461fce716913d1ec200f4079829b06861fcc40a8dcda23601ea6d1c37d1eed23e61ba80de8fbf0bf411047ad8552075c8d647ab83ae1eb231ac141028e043c17d44eb8daa11862fb869888bf157c26f908e8623470c81a430d87120f6a060c07d06fa0302020c0410c6907c636480de81833dbc7a38f77217a3a4c06087b31ec103060f58269090e3b4203fc1eb0536041c02387db1f1207ba03ec0c100fa3dc47a68f931b9e019c14c808500fe07c471a817902da05cc7d88f191dba07243ef90c302163a74181915502c2038c80e8fb30a5642bc0de90f51f5907c67b881f101723e4c186846083e33dc47c9830d1d3a3dc414c81f0861b0c3478c81d301de022c0358f9303da021414c80671b9e1f7c76e810702ee3ec420a841f08123eac7da8fad071201243d5917c861b373c0b58edd03921f7a03fc07d1e9a3dc4060807f1c6a3e4c86f8f1903a601b414c830d01c203ac0718faf1d3a022c22f8fad06223edc319910109d642bc0d687c71dba00ec03d431183a601b418844eb85322334880825b215e02ac3e3803700f5117e14c840307f23ed47d587ab007e44041cbd0b900f50c3686f8f1903a601b40f680850532019c6e6916b0f7e1f048669125222642dc80e910104960c0c186830521863b74083803b0f520e1c2f683971d3a066c756812b01323d9c27484d7087e0e9c4278fab071e017c1e9862f0c2e3ed21cbc08500ce022c07887ab1f6a117c7d683970c66227c7db81bd0f5a3eca22fc107010a101c20183fd1f623ebc7d5845f09d6227c0be812a872f11c42418da280ff01f47c98f71072e02e403f84619d3a039c7d7841108c23eaa31ac26503dd118614c841d080a3ed47148fac872f01f47c98f711e9a0a6403f8e9d03e30f5c02780511dba3d9c0cd8eac80ff01f47c98f711e9a437c03f8f1881cb011c17a812880fb03041cb8067052601f46e28f4b010a11840728e3301d205e40b681731f3e3c5c76a81c90fbe042c74c816122aa00e42958fa11f3606f48bd40e583e203942d941f19e9642f474c8635037207c231ace991e963d440f8cf170c6a0a4c18188432186006c76a819b008205dc0f888f91f3e3d8c12d841f08363e8c7ce86e722fd3d46042829300ce05c47cf8415083e3e647d1841b08123e747cd844b1f9d16ce85e8e9888c3)))) (q (q (ReplayFast.packedGroup 6 0x1e743b94143828e006c0a14f638ff222627b0c3bf0a153d6e1d284ee9eb3140c7abc72b0c313d563d087909ea71aac3c84f518f3a1e427a7c6b30e1502be07a80ae9e9b1cb430f4f4b910223b27a3c75d20dd3d162d38f218b02173a78bc2df06a93c3e43d88a30c0a1c54277457d8b6215f2785c6830c313c0e16f82fe9dcf0b7c17e4edd8eca151276ac76506493b461e28ebf89be141a753c3c50a153a863d385e69d3b137c2824e9985ba0bfa749c5690a053a361e5861e9c8b1e9c721c7430f2138de12983549c6b17c43494e338ffa23b2716c3c5209538864478e0990fa13c26edc85110e1376609c85089b9b17d42f980349b8b1c743c84dc38ad2179a3fbc8390fed36fe12986949b5744dc3b74da384a60d3a6cdc2df069d247616c834a91d715b47fc48c182760c02427c88d1132173a423c7a70f2120b6033885b21fa42bc87f800b0455206e0459174902f006c10d481380b202b2404d11310a9200e1c687f187ba1f968d180788fc3125c0e2852d1012077c2dd47db839641b23e7c0650a3223ac81c81568f531d0c39f82208ca300fc325c0e900f117b62fb86928b6744cc424836e87b300fc1ee91a300ed013602680ac8753044c421439b8d7a11b2135c05f043e0874019813b07a509a636e86270d8907be184814e833706fc187814e825f04340e281a7031d041e10e821f05c20bf2060c0e7008a112c04d40978eda19c203ec6ad2245010612e81eb21d5005603e809700823dbc00a8e3302f205b40b98f9f1e2e3b540e3810b02c24554286852b1f423e6c24082f91d3200e407180790f7e214c1f083db0c5e0e247d184131f3100560608f9d002a039c2d940c1a08a3d8c0f484111f32030420d841d080a3e7c7d18f9b02e21db4301862f1e2e19bc86188b30606433411640c19daa05dc7ad4015a08a3d8c0f480671e963e7400a84871da901fe0428067053e06ec8584015a08a3d8c042810702ee011c17a8f9f082a3e6485e8e990336112c04c87cf0fc2200c00a83a9025d010604b807d018201fc02080e303de3a3417c81731d7d07be13482f90fca09aa020c04103de121c71041ef87360106060829900fa07bc7108ebf208a01020f7c07d06fa01f406082990fe241140f780c1217a1fc21cdc0c100fa0df424387f0872f14440ab4367807a01e2194c5ff22e50c4632586510e6101fe03f80c1012e01f418881731d7e0a64033808706fa0be47a78e8d02f205b418380391eae3c0c80e810b038e42bc8aa81611eb20d9c295913309023d4a188c07d00fe030404b8269053207b4033808706fa24740bc816d1f8e3c8408581c7218605848aa83030a563f2480e8d9b1f7d0be607e90a3035a0154140827d015a18d42cd87410fa109a61be8299102605cc77341b3a19a40720c2c59d0f2101fe060829903da025c03e807f030a06cc710837d0fe106ce0d98ebf083605dc7ab407f80fa030414c81ed00fe06162438e2106fa247471b407f80fa03040f68067012e01fc1348e211c1205dc72182f903320df40c242f981fa4734722837d037a11dc0728e3684d301f40608299208a09a475f80419e8a010485e8e8c84d301f406081b3a08a42f41be829903dd01fe14c8e411eaa3bd48228f6d00823a9c03f837d1f8904b61ce839b0e6103060608e2d1b7e025c03e812d01d6038c7c18e9302e63b448518055050206ca096c097018238b40bc8f8502da3c3c03e81731da2042c8aa8f87038e05842958f7f09023d1c0de850d00c6368c043829b01ca1f74009812990ba0f6a072c08705360d0c89340c180fa03e417c807d208a3d847688f4703d642f474982691b45025e03e80c1012e038405b80e51b8a04a471980eb01c63e7474c83111b8a0ca47b1913d00ae06c409687d086530df41944335a17208aa194c1e91daa00ec7cb8307072e08a2136c30f21de42fc114412981ca025c05c80b7018201f40948e9901ce3e748228411080a10747b18f991f363e8c0f4862f0712415c115412980fa030404b80e101ca3d2c1be8f97009a371409481b10fa20a0435780ae825344f419a8f6281cb025c07080c100fa04a407580e301ca36ac7aa8e8d04da3afc188c055025a06ce0d987d084db0df47a7803b060e0e5c80e40e5812e04a407180b7018201f4072881304d70df475040e580fa0df40728097018202dc0f690a304b6091c40a90e3223a407418190c323863b72072c07d06fa025c09480eb016e030403e826b04da00ec40980e500ae3dac17a8301141903966ed80b701c204b4785913d015603947b5426d83da3a74773426b83da3a747e24129812e04a47108487016e3afc85e8e8d00821ecc7a2412980fa0df4094412d8502455a094c12d018207b404b80b70252038413590df11823c82135c1ed016e03841a1824b102e211c4608310825b03040f6807d012e02dc0968185217a41140f7c8131dce3a840208f6a830b38dc1948e08825b04b43ed90bd0fca3a82096c1ed02533a7471b40e584b607ba04bc07d06fa0f640728f4b1b86030403e82b91f2e0a7c0dd8307238e17b478b8f63030a0a7c18385ed1ec606ec6e182b9020e00ec03b87bf0f8246f486691130452079c0948e990336025a094c03b00ee1f0485b8107025a09f489e821b03320bbc09441859daa1ea474c803900ee1efc3e091bd219a444c114800f04d6) (ReplayFast.packedGroup 6 0x19e430c45739342049c4a240818102262227bc08113121e8425289550f4224c42b984f70aea1cf44c789db13920d6c484863b0aae2492484c69d2012268a31dc5890e7213022bac7a1011602342ce8775036a04ec492832d133113de49887a109ee12944a144f78ae624c43d084f712aa455c25280d1019a02344eb85bb121115ce8d985750b3e1e3c3d0893109ee2554048808f011a01f434b8699002a26443b9863b094a263c4d185728aeb1e8449889910ee61cf43c88997127d15ce16d898f13ae27844ee835b0aea15cc3ab89b38bd61cdc8014997819e033437c837b070926463ae89d70b4e276a49fc7a1019e0334061837b05a60e12498c931127d25064a08e7f088239ea4a0c445088e3cb249fc9550a1a13dc8ab80d1019e03341bd85c106d224ee792830b1ef124c62d885a913c524260bf8f0506163d2227bc0cf005608e2260d0250b9d12962b38f46848b15bc8374081929226448a18081127e26d412289b3135616444db835b0e6a05fc3c187ff2362165c8c5434b8b2e1302122c9b30b2a1d043d389970f2102068ab89491322450c0408741094a09141a58f6d13c50d2e16d835b0e6a033c015808d0b0e05fc198834b0f0620fc1a48307061208e4780434b8d4e24c2122c9491322455c8a18081094a1d0439a833112521e1c34e82db06b6022c00c808d0b0e05fc3c1834b107e09141a4826506ca0c1c18483851e0213dc77f44a586622422040c99112e225244c89157228626fc49d835b0e6a0244045808f011a020403e918b139e26f435380950b261e0c41f89cb048902064a4899122ae450c4df893b0b22462c4a0869d0d56257439a859106b61e0c41f802d00320244047807d23160f4c8ab808b011a0254122817f0101091616d8e6f06120d22040c0950b220d6c39a88bb11be23b443588d71fe20244047807d22ae022c040808d13ce27941d589ed1d2e39ec22a8ea31d1615642a58245021211cc252817d10ad250616d874d06b61cd406780910116023c015808d0d2e1a6435f85e90bee250412086a9012a3a1446b817f22ea470e7f88796a317024404586af231526fe3c780910032023c015807d0d321cb410f82fb22b125064a089bd200613544df4e859cde0c2c742514383c2450c4da51c1910213ba8dac8810e35450e198892c932325248da9157228626428dcc59f08d5450e198891093471aa44a049918b8a0d6c39a89b7127e26448a189ab0b1223b4440889d12321624048808b0baa46e42cf89a31366135449e84ef089611040b58e7ca3731624045808d036a047c49e89b29323022c046859d036a04ec48c8333132146d60cc85c52367033406181e4a363268c04a81a093db1d344f651af8d321a6c35586d4939705fc4e549318122023c03e8930a3531afc3cb49ed8ede19ac3338091011e27b435586990bee25ea4f6c091011e27b42fb869b0d7e0da43cb519f8e8e1dba8cec72d05f5463e048808f00f9130635a84c0a31712ec235517d8116023c167917ca3071d848da4e898b2a157474e4e8792ea199c4bd4e83812a1e0c3ff81a29387254410389748983024404584c108d5265e12d80cf0186024400c808f005601f435586af043e0b4c4ae808b011e02340bf80951d063a2412e8e869283024404786a7138524f62ab892189aa13c248ac93d1282245409389209283048c0908996927b242449e812512813d0e269854d09e13d062c88759029a1534091851d20c613c2741c08b011e02347418f4104c23d0a8c0c6810ee13a9624f8da991a21ee4374434b811e02341a58da91d4945fe3d4828aa2fb1adc14448cb919623428bdc8d1114e18128bac3691365200e23d8802a2e744343cb49c380fa270a8b0c66b130145664aa832f12a1455e01480cd02bd454e35088ec936f024404786a7136d45262d3857a91ab00e403b914911a926de03e89b6a28726ac2aa89b4a2731eec2784e099c1221b289bcf4b09dd36ae39a8daaa26b0ab40fd823a89ef03f489381f320021d8c153821f05a6086c35986750bde18641be82dd0fa21cc417e832509ee06bc80c5127854e4422891c7110e2a146a100c20104061cc288fc087052244ca884c1f30475441e2ee85c0a1f311fc1c6863307c543d631983e0a1df022423e889ea1db0a7c0e190fea1d7073c1a6818ea1bf1d3c3cb50db81fa434e0e480dea19f03f4864c1cb01bd4306152827303ea096285cc0311f8a3fb40a050b78d3e3e7247dc8fb11b942c61f38034a0b301b482c507d888a110472f506d8f7223920b7ce6702de3942835d1350af5419e34d86af08794166038853ca09703fc0788e648fcb11d43f283e0a07f016c0a250398caa0902812c89d11d93fce04782af01bd3f3e2a18fcb8d5e1a527e4c1050212394a42bc06510ad3f1e02f80349f8b17e47dfc7630e613ef616686bd01420a227dbc29103d609741234fb58906189c1ee4fb3869a3ff27d8c1af0f213ebe1b882e5069d3eb67f987989f572dbc5b8866b16d53e967f887949f4716a47cf4fa18d621e427cfc7810a9241f27cec5eb0c0d3e6e269854909e13e6631c8f97915622827bbc4d31eed3e4e84084f08ef71dfc3bd85eb22113e263c085491f0f16a47c2d12f1f07173c7bfc89d12093dde2a4912f09e23dc643e89009edf16543c84f6d8b2a211a7b5c5950a053d9e3af8681028f)) (q (ReplayFast.packedGroup 6 0x476e1c4803f0616476c3df8853219a0f7405f822ea3c31cbc19351df85be0d428eec38907bd3cb62dd8f2ca3b705b403d51d98936075c2df4ae983da2ba2586c5830b22163c58651d786c20d8c5f551d58b2a14128e9ca770b0e27ea701c1771c0547463b185ef0cb1473e09389bc91d300e447450918a5a42428e6c11b032d472605f80bd045242fc0aa40ef83d20a7c114404d81de01328e3c2730c2e47160fa821e833f161c0cf51bb8bf600d284ac747212a1e528c5c5890aaa36aa8bac7a50e0d44061aa837aa18b0a7c18388f6a167190c11f43af8096180c1d75071892616fa812c6af0bfa10e434941ab835606427f3c253050d3e662f590b70d823e627f1c7250e3e1cac8468fd7854e08ea75ec05901553836706816d1d7904260428109037243124ecc54d0aa2154c69649cd8d4a18124e3c9d9139a153c4e349d98aaa152c4ec4f058c663c127eac59b0a113f4e2c184d509dd3e3681285d49f13070428c81509e7b09e4055432b8eca0caa798c72b0a1139360f482289c831b0431b4e3f8e5e1ca42a24e2f83da089270dc2992201380672084471c0124862c1892093d317bc30d49df8e561c942a049d18bd61812495c7611255197e3d287908cb7197c392865a937300e486b49958e8e1e524abc6bd015211ba3f8c2070d4e18322ddc013000a1fc228bc6b30c31035648685170ace03547c685bb00da145c037832106e2151c4b7896506ca255c3be8f8492af0d944ab89950e7216247c484c092af255c39d83590ba6257a2ddc56d0a2d0c162c0911081ab145c2b680d50b761a1428b85670cfe25944af896f0e72134c4b2895312e625dc3ac905d0bd60c1485945bb8a2e159c2dd40999012026248dc69f098116ee71780d701a616ea2e9c589098103563d0851701aa127c038806b2362159c2b68425074a145c2a3806d0ee61d143ad891b1c7e38bc2e989b90c5e05b479e49b9937227444f489df0b12134c0a691748ba701b40358e1b1c9a0c2c2e94e3f80e201b40358e3f02da3cc27e8c2211f231aec3c84f8f8eba24fa48bc12509e9145e28b891720b1145e48b85168a7b134c27745178a7a0354038806d1e6e3f4c24f807100d625bc4b285170852108c34386850cfe198c1d2897d12e625dc251869f0bd6256c30283bf1152257c440858909dd14f606a849f00e201b4035896f122e14f44b2854912be10a42118687077e25f4251895a9f1b1d7c8ab43d987120f6279ac75d125701c403684df0a81246e06b80d30eba170206ac0d520e203547c5875b0e8a198c343868512fa25dc4b986c10d3e414a48bc0d701a616fa378c231217e055a2e9c62f1371035606a879d0ba615b406980d70ace1704717891b0a8e1cf403891b1122e1dcc3948f8d12563cd437880d3018a07943c881af05fa456206ac5d301a6035c2b385c1123615b42a380d52362245c7c6c9b913d227444ef84d3231508b62c4822c9c5f01bc036806b1c5e05b478940d581ae0354038806f0c461b547c0cf351f1e3e043138f909e6b3cd47ea86291fad3cd631786331fcd24ae038806f1fc23f443178f8c923701b403584191e6a05b472345d381ae035406985d31236188c343856708321b5449a85c10d823f8a48dc5d30cfe24ca44bcfa5112d245e038806f0eb617dc32e45d38a8e035c069892b2362245c49f87290eba248c2e085d306ca41ec482889d0b9a160449345d3925601bc036893b06d2246c1a8817b0ba62264493888d228946c63af893ea317174c400c80120b945d628e906309dd459e35d82151e9b3d3417d515992a62434196894ca2af01bc03682dd064d450e038806f207b17bc32e48019106225a116c4d3045a418c82e422d824a3e6a105c1e910aa216c40090af116e082c116832f0cdd400e865801d04713de634786910cb13dde14982249e9305b48e24f2d8f6a08aa792c1e91e0b0a841154f018b3a140a77fc4a91d4740f44394e978bee1a6a745c64922113a1636885f70cb109de15682770d560b4a22ec45d1cff0e4c21e4e7ba11a08e20c4c577031139be0dc810902ad04160df810502d607ba1d0c3a10e612ba614c82308e1301741e984ff08511c1638287870e1129ee0df815693db0f4402d861e93cf158c2f390591fe92796121842d0d35278e4f189e51406049458e49e58242049c53d49e3948a2ba40918c6093c301b40b0802901bd2776037823b0056037a4edc7490edd275e26f89cf8eca1cc24e5c42722ce10aa4e4c56d211d26fe0e48ff2937b16247bb486986c621a22bac5ef0ae926de2f8824d0d2921a6354809511a221a422a49b58eca14ea4d1c2e3026a0bfa4d0c5810b4e15e24ccc6bd01520a224cbc3b7079200d24c8c01b23751186048808f08c1263e1c2895585721baa484c08122fa260448480810122022c047807d0d621a644ba828905161a5c2f4869f0572081435f86eb0c0e251645288c8921302048be8663128a242449f898112aa2622484c08122fa26044a2890912ab19a44bd4909921226224a2c08122fa25143ad898112aa26224a2c08122fa2604040894512ab19ac4ba893122b12516331893f1311250e3ad893f8f421dca498c08b011e1aec10a828a866b0cd403c408181022562492c87909ef220c28e408189ee02043d38245121303440678091011e1c943ad91ae8c7716440918f428aeb) (q (ReplayFast.packedGroup 6 0x139439850898b4e13542c482df0aaa4ccc4478901229242240bd836523bd4cce43e9331a66213c2445c88b0af54cc608f82fca5331d442d49298a65f16a491e48cf913a233a337c8b70cdd4cb62c78d06a6571e74340880ca653162c2c48c50a64f22ec47f8794a0db4bec836924ea64b17bc9385323913a173a785c6b31e154c86092893ca63f0ad411c527b8bde1872938c3ef24e13476359927a99f71acc3104ce999f633a42c5858119cd33a667485851a393efe39f85ef1f7d452626a9148a63b0cbc5be531ba18616f298cc5890b063562917c589245d4c5e176834ea62b1604692422d8b5208b2989c161064131a62d485a718d1290e9898a430aa631aa989c55b0a9e28fa988c2a501e60b4a987c35106a6023c1764c1d946e154460e530d811a023c1a9530b952e154469f42ed85d60bb401a5309811a022c0da53078b1616045354c918b16160464851f189be16748f8530589be47c2981c4a30ba14c0633b8776a5ff16a42a79263132947d61b891f4a5fb137c2b08502a5f71b0433486e88cbf1cfc359865ea5f30f14965524d8d72493297bc73f0d72402297ac5a90a9e4252979ccb50b0a324a978d02904354bbe33f8942a5db19fc7f744518946025422852eb840e40ba974c5a921154b9e46b8fa58e9e1b042d48fa4a5cb169c91e52e380aa02aa92fc5a724bd49ce3ce856d24e54b861038b52a5bf418496ec71705ed4b6e1af8ad8a5b31d8c2fd8730a5af16c42d38d4696672ccc6ac858716752cce2c0858d16654b5696a8ae70b0e31d296ac5810b1a2b9252ac33314a94b4e3a086b50b36197a968c2e513ad4b3e2d88d40a59b1cb41a752cb8d6617bc33a8618a5931d8439852c7a58e2c5c2c58b3aa58f164c2c68d089a07340c2c5858d1621340e6818593166949069209088a5231acc94841478d0e051a962c375069d327e64f85811941304660885811825485e35b921696374b142c0858716354b1668e858d1631413e827919ea5871a9c45d51c1a38222a2960c4d31a7d2cb62c88b2c813f167c04f523ba4761dba95fc33114894af609284f0a5331e5494c85cca5770eac81752b98d4a0eac89b52b7823e0bda596c5830b122cb295ac68308414ace1d58f0ea563160c2c48c7499f7160c2c7858919f54abe07880aaa55b146473452ab914a3e72801c0f920054aa645b885aa54f1ff40d2527da4fa22a2952c5a90f294a8e3af83228f5f0b5c3ab87aea29f453c38552a18ec60c9a8c0c75d0f3a460289bc739226d4a7e04981a4a53b1d841f7853aa53712f433e8700a533127c35f8700a52f015c05952958f4a1c02949c729127d0e861cf83a0a5231e743408700a51f19d493d865b0e0a474484d528d898e1c02945c5471f154a26172837106a14a1e04a92858f061ffc0d24453812a23b44358452961f1a0c30d4b0b961e4a14585858b16354a162c6859319d12c3e2c785890b222c3a941c05701594a06591859319e149fe4e68fff233d49f644084f4a4f717bc33a861aa4f3122424a8706a4ef265c30c52758f3a49ce34390129e973d2c27a52718ec21962937c5a9098149b62108053085134e626a84d31a71073e1a781cf032149ae8168606a47748ec46f52698ec21982548cfe91521499e1978ab0a4cb0cbc5c152639efe1732826c5cf209a1dba930c5b12129497e2d48d38a4bb007c110525b8782255a92cc4e50069495e20985e6a4ab165c7aa525389e6494644088a8a49f19a44ed524d878215d2925c6c10cd2425a924c325248f07340898190a48b19ac375524381da0a54854524186ca05ec1a852398cee17bc91c523f8bd6199434f917aa47b1d3c3608794a47722347f452398eb6196291bc4d5134141a626a89a10aaa41a48cf523589ce1cc2919c5b11a8548c608583269dbb139c0ad8edc9ea31cf47a8520f8f4a483a917c55509e924761ac891ca45b0b341464f558e7a3d52915c5a90b9d48a644088e7233d489e0a4851ca44b12ec2b785e6a447017c2375221879e487e10b861ea43b1cd439c8c66a43717bc33c861aa4331b0486f5217859e45d2582c35906c22c1290ac8df0edd484e19792118666283a907c2cf070948362a78a74a4170f0c2375209838a037a903c5550aae292a77fc0eb1dfd21a62c9886881cb06ec0724f998cca3e628bfc78b22fd39063a78e40a34303b48d050ed80ce43b23f2c0eb0fc91f3e0e087ce84d3120c134426d853e09b28b2c29322c91ede07587b691eb03a447a419f86ba067a7f5c03b1fd548160e281aa9fcf1ac47f35003854e400a49ec583127906260de818893af1d044eb439783820e5a87ac48321e93aa60738ea8a1b70aa486d4f4189a63d02883c1cb220d456e080915a83df06fc0f7457d89b615f28a5c7a32295445635a9114a40711ec47848ef853a23ba749c5951d25471e02f91c6a1670a9c85941d183a241c2900c1d10321255e2cf8956936f1ac44db51ff838e058285bc665216d40e615a90389f3716247cd48c38f3e230a71ac6ad1c6947360e891cc9fc718fc7f14f358ac23cd2408c2ad102147f63198f2ca3f71e3c3c38dc2a3f3128c2e651f78a9213ba137c81f04dd47d61728322a3e704947a151f18abe140a8f7c2a7047d47b6017801b044147ae0f9823ca3d3227c00683daa3cf1a7c30251e58be21ab430d5067a0ce1a528f1c0e91e59) (ReplayFast.packedGroup 6 0x116607a848908b202b400f843ca87b17c434a543b878a1aec2ba54398f8a01daa16d42d28662532a17d42f12dd248e49180d4a86f162c45d491d8d2a090c48e5435890607a482b543386662432a18c42d0d2547e62c591f8a28b05fc8a2542f8b520352a14d42912dd248e2d48922a85b25bca1480d5130950ae1e28f0aa85316a44b24f1386120c1c789502da05a2732920c5a72481509e3b29156a7b7168c47d40218eca01c4037806d002e008401289df0a821c8439793daa84b164427a54238e5a1c9419354218ace4162a0fc6b70f4a0b3c381541d90f614f2a0dc76322ad506615c8384a82f36fc12992cc9b7f1ac46df49eb878a15d24e3c50d138e274c2a489eaa44b19549dd513ba10e0882077c1e9227603ba8dfc59724493e663a78f98a3430a5c8d05165861645922b2c75d0ac93da63558f68873702a41cd4b2d8b3646fa58dcb2d1635488635e92209d1b1ae474653ed8d764fb286ec10b23fd42e601990b892371cdc48d446980ca4372233c4690f1e119aa0ac30701dd4f6e3b293cf064e4cd49ed50578c66415c78252c38e6e4b0aa09c5cd1efe1e62a08c7371175503e16682c901bd50362c2886c8acb15943b8540b8e96154c3b7540985c60bf2a03c0ff22551fee2c384d5024613c43fd819ea80b0aac86748fb91f6467aa01ca1506662d8a916c5a720f5027604e922ca803127493485b8a7ff4f0c16953fd8116024423653fb82b60c9a9fcd3bd27914fde393872902394fd62f983bd0c314fce0ad8ed4a74b1d1c9d253f18ca61cc29f7c7630cb94fb62fa820f0c354b5e0e281969ab301740a24d3fa5ae34fc6ac53e9806a063498753cb89ca0e8a99ac765266948d610c93ca9f8b0b747e24c1d983a30927cac3bd09c214227b4c6c70d293d963b092349d3f0234047835499e33a7c696858b19e13a7e2c4858f1a112c3e3598b0e9d3702449f44e919d223e5474f82651ed13a46748825d04ce3a6a748ce9104c23d929f5c5890ba94f0e15282ab0d2907360e681609d5317c430d93c300be186270cc0451d513836706817302d6386240bc02f102d4fa61c98034a7cf0b3c14653e58aaa2972755c3591d554f8e3a38daaa7c30e7c21e53df8e5e0bf29eec1f326770c9c19181d302c1273e39f89cf0e7e4f2499d53db80da00d29c8c0c72721487639d921ca74b1d449d253d9856608ea9c7c2dd2155273e16e89cea5830d6c89650aba1560c82692d38f258234929e5d00b27824f2a9ebc763277a1cc29eac6a904e14f4e1c893c0a7a31acc9e38e34a79f0c9c9e6c1170e614f2e09882fca7931d9491a519da33a186a9e3c6990d9609629e2c13100694f0e2f8869922a2186a9e0c2e105c600d27d6c747233e0d947d653bd85ce4ef29dfc5230e614ef61748034a7770ad411d4d3f8b5234fa8ecc76509ce0ba439850df96f6169c5be4d5d8b3a3fb401a81330a090cae8ec85bf0b720754195479b8f36437c6ae85a71acd46e605491b8a69726d43b2872f06452a169a58a8f0b622a129dcc5a9276b169c5da53b18ebe4ec2087c10f02221cc29c9c74727254ec617483228737167c1cd536783da03928a1c6a11b550dfe9da873f04a617c435886990d2a12549d8837f0e520244910899908724d9c17685df0cf2450a9dbc66321294ed612985f10d621a6434a84952762024421e802711f20d4c0c580df059206a414448f986e623e29d9c6b125ef1664423437f81220d541a7818b06e6037c013843d25ee0dfc4cc53b1813a0b3414452eb86be4baa9d7c49708514eb62a98a7ea7570cb4511412b8a8204ac29d53a9890e108a9d3c6670cd632129d2c74f1aa14e8e394906ea743131c214505b8b62416a9cfc3ab16c134f626a84d31a794e765bb832f16c54e6e2698bb4a7330fbc2b18426a72f12ec2b1936ea0b7136c82d488b9116235a9cac75122621e529c9c7510ea632ca835c7510b62136c8358794a723032c2e142458f3e0912680cd010b0616146784d019a4a163c680538f89aa136c68d44c3898612c406f538d8b3a14129c5ca990aa6350295fc54f2715295695f8a5518754afe19792bea717156c54353898b0632d29c3c32f066629329c2c7610e6246ee2fc91baa37f1ad41df91bea7074b6401a5381a25219629bfca1b06622df29bec3b90a1144c6898851ca6ef047c9bb524189aa15ee46f88dd111a3fc4920857aa6474c8c473537b866228329bcc87b253113de27b88dca6ef0e9428553758a9e156c54153738abe3a729b8cb770662285294dc6b525354dbe1f78420a6cf1e949b3536d89aa4cca9b5c66717994da62ac854b15094d9e35a9008a6cb220c46e5363910e14729b0c1dd01bd470e8e188c4a36b46d4279480d8cc62032945c66325154d7e45290b6a6bb1e843ba535b8b0216245d45359a3320e129abcf830f314d5644d85ce9ea3167c7a8484f8b0215444278fe89ff31d742b38ff8a6a7128c7c65351840a0bea44bc8970b9d4d3e2d385a91a794d362c48c10a697169c2d48a829ea31ad47a84d1f8b12160468f53498b12160462e5347928a1bb28c2c4af230944fe038913ea68b081440253438e164114212412d825a0fda9a0d2510c194cfe29f8541092e16fa99ec3a51e1539ee15a8e7a924b134c492533b89ca402a400c8010b994ce62ac8a1aa66f13941f383a2a533226447f9298a66b))))) (q (q (q (ReplayFast.packedGroup 6 0x41607e873f0e7a1d0ca6d8d8d020a3eac50688430e861d04a01878d0f1605cc6c58415217a3784237939e90871cfc3a18b6a820b1d0c1be874128061c7439187850f161c848a787011086072c0e381d9064a15141f7823f020a28e40918ada90871d0c39f82cf043a0df4a6d80fd0e3a1c8c3908d951b723ab46c5806b2196417ca0283eb003a006c3668545108608ec8554d9586fa03f43918d951daa3c64366873f0e8653545b54d958e861cfc8ac8a5520be199c3668b6c9b1b1cfc39e87431bde53948138faa9afb049439e8a8c808f011c6ba4d7791d236526baca17199753343a1812516c904166658dbb0616368204cc3ab18b1011ea76873f0e3a1c8c39e837d008e1bdc3448643064645fc38e87230e7a1cfc37b86890c860c8c320862301fa0aac3a1872122b2501429d8545083e104c2b181c702be037c8f6847101323ab46bb8d891afa0c1c86f40999aea36cc6d78dad02e64212023c37d01fa53b438e8723020a3b540ae832329b60a9c8c894ef008e35d48228d8c808f01b4a6d94ed008e363407e871d0e42107c85e840b1bd214ec6f180e71b2a124c0f28de7033202626c6cd871b1a53c46be4d759aea107c6da54efa9b64644153806d08e2536c33180e729de467c3a388e7113a1d0c3a094031d5a05cc01d873f141a287450d807b05e616242ea87c928da462c07588770d4a12aa756c1731d5953be0b9873d14450416a76810502e6367a842c0eb07b1367e39e87431af328349098a2299970c241838d9e820b0df4842841f1afa04146bc8d77060e101c6bb8d8d0e3e1c7439e87431b0219843198ccb242630f26bcc1c506fa1c8ca4382a704720d3c0178196820b35f4391874306a235cc0829487213635e46ba834305ea2d7a082cd8d054635dca7787e9020a35c4a78c5270f263622a77c307109242bc81a8e4d1af243046ba50858e3a1c846c387f5210945fe391802b011e00640458e9f22fe0202970d2e1179553b60bb873d144653b43a18a0ca9db1d043a194030aaa286c09394eb83c227baa74c73f14394aae17982f5255621b2a73c2531f5d42d685a860481cf1e343c289e701bd0266073943f088a0262813c7850f161c048a794d70e3a1c8481380df093214eaa72c71d0e42072c0e3853e93cf16d44f354e39a52156c53e54e18e7a1d043a18c671502048459154df8aaa156454d54dd9646049457754db823e1e343a0874326122452643c73f0e7a321c0928aab0cca2a92a6cc15f005e09024eac71d0e420fac29d848d085115ce08f878d0e7a1d043a193090ae62752a6bc71d0e4201b40388540a9ab199c5b654d389961c2aa68c1251555321e39e87431552049464354cf87d6126c29d46cf8d9e1c0a0eac6630e7e1c7c38e87850e7a1d043c5872112be2eb44b08bb30cd6199c5d88baf07de150432c853b03aa126c36780df09961c2c07c8428a99b1d045d34a758e821d0c51f89fd024e29d2853c0ed214d532e3a9836906ba45caa64c6b10bee1a52a63c25304ae087aa62c59b28cd06163a08184a987043c01a54c18e820c8c19381d3279e275c0b04f0f9e1e4852a5fc7310cc242341598313047152f602a80b2a9770b8417d54b98d76186aa5bc59b0796140a9fcd3f90069501624d9404a68f4d1c30654b58936124c2f654b38ad20f4a7b9c29d05320a447b942bf857e01d2a58c5a7132941463a585a520a144c63a891310f31516e2ce945aa95f3a242ca855d295b017428150658a7a134c832434786d20b6c1a34f698bee3da2a55c6b90c4152a62ce8508a94f1994360874f20a5529636385eca9470c1ca515407811e0ac4a0354a3853e08baa50c48323f9527e2a386630eda3e2c5d2549d8b36142aa4dc0ff0bcd526639c85911175525e72f8e571cc2120c0f4838920ad5256a498bd717ba19945ed5493a9262f543348bd2a927199c3358bd8a5e301449785491892639faa47c64304750afe8af82bea91b15a48ea50a7852e429c8d045af9cb639542d78e58a917021c14890a984ba42a2a44c291058d39ce1838e72a01f0754807548783f60ab411c41cd82260732a42c49107320fdaa41c21d236e520616e805b05f922e63148f25101e22e4336420b8c5e082c1ee547f905a0f74a3ec00d00260892a1ec6ad287951ee35b8286a8f3042c0b1547783a605929acc8f926b2366aa3ac76107de1982a39c6c921a13c862d28f2097c70ccc5f1547188e612aa2b2c79f0ac951be2ca84c70f46370a914c4d30a9648a4278546d8cd61a7ca35c7371b561c4493554698276421a612c4930879305ea348a310aaa28aa51bcc17184a155c51b54698ab615646094fc58e863f12a33c6af1ea951963608f9d28a6228c4c7c365118e263a66eccdd06d232faa31c72905f551861bb8384a8330d94a0c545f9f320c1ca29545d8b3611baa2dcfed0a05516693c86c90d25490e23b81c32485515e1b2822706450db60e1836d289d5156157837aa8a7486488590b6a8a30d7445d544f81da11dc854544d80be3a6a3cac89911fe173436e8794a3c70a4c8f150e5838a023407f90e4836306c43c851a781da469a8b4c06322d1512e0f98238875f11041d7544986164072a23c4810619511623a94438a260c328d5c0fb00d6075c8d55441811e0ab406f543f88f60e341ed420384b2080c3495201822648026d8c1c11b61) (ReplayFast.packedGroup 6 0x44d4893828a9b5b14ac76a4da780220f6a49dcf13127536865028b1f024a2baa6cfc72d0d1a44026cac4d51c4215e26c6c6ab27861b2c3814d859ee23f4a641c5910b2633b24c6d18f1319274e26f92c8931b26340478f6913a5264e09d8d84931b463c641498b931a264c1ad898a8e430f043904d89878252aa6c2c59d2611360e048808f02e936062c593529aff128c2ea4d7d89a6152c2784d738d7235ca6bdc4d5024613c26bac3c51eae3a4a6b9c59b07964ff26b8c3c52609332e2ca85691d4d26361ac835f1319322600c802b0441274e74389d2990f1e943598e42990725d48b089d29903514447f4c7f8116023c3c3828a98fb09941308ec698e71ac42304adb8d7a402253ac091011e3a5a51cc7290e5a1962275c4eb0d2d274e4e9898893ab022c047828901160064047802b0d76088414249d38cc646c448480cd019e198c8d8808f011a4c34949910081031e2c04047858f0a267e4cf8df704ba37ea4cfc26104ca389249bce550c06397a47ec0d1019e024404791ae8f1b137c2ae85408f17023c0468f168f0b37e471182671c611cce2b68f608e431ae430c471f8bde521c33046e58b360f2c7988e8c8ae72c8c2c48b3a894f16342c48b1c875b17c401882531b7e01f424a843c85771aec1e8921e8367094c7f380f3851603cc05641a9900a3b9c02d94c681cf44d47f1869481330d8c2c688ba80931a7c9224047a9da1cf43a08743008e039c2b980991aea0eb451c804918ce292c0b5817302462bbc0d48de9083e36120d4c7850e7a1d0c0f08c7d094e128c0d494e51b0e03dc0d9838483531cf43a18c590f1a1e2c203841f082635ec6b88d811afe255c237852707122fac0d48d89057635cc47e8c78809353b40738099075a1b941798a390e7e1cf43a0873303c201246f4841f082636146ef817315022a9454f84ed0d3e3e32024c0e70dca07640ee81e1008e1e141c2893729da02646ba83ad147215cc38f873d0f1606cc203841f082601244cf8721086e037c4df82b70d29267e39e8741024a2eca4a5c495050524de39e8741126e04944e9404981ce0eb451c878d0e7a1e2c232872102e635fc6c180491b011c8654f84a314e506ce38e87211ba6535c0d986e11296037a372c73d29c204940938a088367037406c8de91ba61b840d943ad9aea02640738047075a1d0439e874318ce1e143c587070ae6292c0b9812315de1d0c39e899f0e3a1e14390838503c207740ec82b718fa1eac06f84990a7631e42d3841f1b110eb6073873d0e822ecc09381250f0a011c3c5870701ce15cc39e893714121e141c281dd03b251ca04cc0e70e7a1d043a180991a3635f463940998f0a011c3c5870b13aa0264073804729da1cfc39e87410e8628e41d68dd11af600ec0b98a4b154a2a043328c870fca0fbc6e543ad8e7a1d043a186e70dca37a46c2856302e6292c5408a9f0b1229d204cc0e70ae6011ca76878d0e7e1e1439e87410f161d0c03580f7075a37a46e88563082a28e46ef86df0dca0e146f681c9056e037c24a846519e229d4641809918cd29d639e87410e660bcc7c68a9f024a34b21d6c0e7008e53b451c86e70dba375c6e980f700d6039c2b980470f1a1e143c58409082a0e140e48dcb056e037c24a84651b9e3724024c4750e7a1d0c024838907b62154428844118b229cc09283ac94731cf43a087431912534469b49d581ce011ca7687851bde37ac2b189d501ee102420a8de51bc20e141c4847503920f6c0f288550332444c70c90bd1b2d275639e8d8b129f05cc511494ba99e37c2421d15f234106cea6b90d11be1041624c8f1881cf011ca7681b3108604141978a1729ae039c50749139ffe42da073d4db0f0a0e140e480e6820b210ca6d80470f0a0e140e494ed0e86244c51f894b1472039e1bb810503c6039a4a5c3031b3d210ea7680470366536c3c2838502d605cc19983311b4e361c07b8ccb0e3a1e143c58721129614ec20583ef0e16210c6f7494b80da374c6f487850f161d0c3d585351be21c1c6f186e1234230fc412831921fa43d46e041b3808e53b439e87410e8606cc2b881e114ea0ccc62d812315c506ce0d98d9f0e860ccc1988b5c8367158ca6d8785070a07241b2873f0e7a1d043c5874306ee04140b98333129e252c5b1894d16d2048c55781dd01be11c40d9870b1f5627520d9c663083e425c47d8d85036635ea082c743141a1e141c2837729b6072439f871f0f160bcc17a8105024e287450d890d13de16240ee946d01be516451049d59baa37ac84b88fb036716b485341058e821d0ca014047a9da1c7439187410e8603f40238d75020a0bcc17a81b30ac6536c4ea837d15b631fc9098323232253a4a01873f0f0a1e2c3a18c8114421c0416786cd143e08743338db8990351b42c48a1a98ff0cbc3918741038e076476a89f5024e4e1a56dc10513aa53b40238d7503660bd46cf837d0e7a158c54f873f0e3a1c8c3a18323064a149c2958adb208a07cc212805f04412b6e39e8db70b4e2a5a4eac73d0e8204941998bb283670bd46da8de915b615cc82294e529ae03f44ea90db232237746e0830703652b6e17a8db529ca37a407e832f208a10a40d983ef224e37020d9d4d71b0e27540758feb23321efc0d98dc6820b35d402394ed0209210e39f8743274e31fc3348c80820b041439e874316e1)) (q (ReplayFast.packedGroup 6 0x461e1598d91005e04648c3873127921d841205187805e0acc326823a8fdb214c3f187ed06060c648bfce5102da05523f6c8190fda398431183e0a2f3399c331877702f21db451151638a6a39a28b0c4791cc9457e0eb85c2a1c30d340eb9454a1a33d2472b40118022004c0a890bf045542de42c885b206e42bc0a8800f04554216311862f0daa1bdc73540f980d603e406f502787ba468c8b55003810e0a6c87f4fff8bc2170270cc47508e611dc23c8e611cc639a47368e1929093f1e1ca8fc69fd701bc6c8807500ee395401b81f3007e00d41ca8e5e9d0f05e48aa8e668c5b01ac07b84150396397c204841b1cc239941c48475083e39ac4c68e870936037c14782b1056a39643168e569f530a3c1488293052e396472b8e6d03f6523a7b8ce5b01da0a5c37091350586097472c45ab8b5612b27b0c1671ca13a660f9801d1caa3a648654f099cb2395472d828504ba2d5274cc1ff03f6396410280f91cb60a1412e840b07fe39ac30e893716a9212e240884b1cd1369e6d38e5702e23a64037885910ba40dc3e48e6f02a605547298003016a06fc0e0808d00ee39747348df3056603dc33791ab0f5639ac7438e649d33369c72b81711d3237cc07480750f7e1f8c0a98155002202f41ed4e999d3219bc7ab8e6a9d3301bc7328e99090611ec2408e6d1cc639a415a80910fb53a6618684111cbd369e0b88293061607a472691c91016203c81b885d1b4e054a6f8c66f1cae107c20b8e671cbe0a4c0b8830b083a3994a22885910b640dc8578153001e08a2337c66d1cda03dc15a864304760074865466d8d7e19b47288df10cde396a70ac1bf1e2d37c620b8e5f0906180c20f8e67061a216481b90451caa37c4801830306fa39740b881bf02a937c61ea94968cdf03dc86580f7082e397c301848300d6014472a866f1cae107c733841d061a399442a90fd0dc203b48818873095612b422385c91cd2072c24994411bb73edc72c466f9bd618cc42d90af1e4919b67778e6d082e397c1c4866d0c06120c6c883db10b642bc3378e5b208a1fd472a83030eca0df472e82a31c9a395c18b8fe30e6214bc428c7931cd119be73684830c06105c72f838907b643f4439849f038e3c2437080ed234e399c25684470b8a17248388e688c0714343018e510cdb071c33646038a26180a336c0f71c2a0582301c41f1ccd0ebe1c48475131a3a1c10586031cb603b4373866f0c5e395c15a866d07b6214424a8e631b92376c1d7485181ee01ac78c80df1ca2072c956466d8c06012c1c4885510a20ebc731885d0f92216c45b8e2f1be63a1c10584951cb61b9c6f8866c9c5f03ac03c4df18c4e39b43178e57056a01bc42e87c921fa263423a806901da19446f88df301ee037c0db81c921fe0a5472e466f9c5e0f72105ce871eae399c20a8e5f0712198c07b8475208a395449b804b0416395c80190cb1d3200749dd862324f60f745b58a1d10b60ccc3374e879eae399c20a8e5f071239b413486dd1cb641147434f579eae0f542a38663093e10827abc05307ad3cc645b80969e2f0df472e4f1381da1b9c2564f0984d2107c7354ef59cce105472f4df18112398c0438e5904d2217e3478e6c8b57120c46c90f707c237c473185ab10be39a2743c627126e3ed4717d2a90cd9089603387dd044a219400984329167021c7174671883a39ac36f86330906106c733876d0ce222cc42990cd1d0d3bbe20e8e649d473a8c41291a09d4718cc24190fd223a3a1e1ee8e7780263c12738c0ed1c630a84a50484b88f611d47318e65012246aa3e1c0b50c52386c407884b0dbe26341498fa908f212147328e691c6200140f68e59055e46ac3e18df29c631b7c314829322c608aa362c6df0c520a4c44a800b0456203c42586c4912b0a4c0339133112a1b126e3c629066a371a43ac0bd1cca09a473086df0a8610fc2558fa9112a21d2712c5ad0959388e732862305260cd43e9847508f211dc7308e6d1c3239a219ac00100160cd270cc1cb092e01c43208e6b131a1b4c70c80de9c43022423987d29c330fbc9c84dfba2ca39426fcc1bf1ca214d40e64df7a2d637ca45ece5102de461a0efc8bd1cba06ec0df8e531ca248040ef81d0917b3644104485f88ea37dc45e885f21fa21bc1ee91a7071210fca488e5e9bef0a5c37084750d8937c61c68e630712397c003800d052e1b84076847500d21f748bc8877087e37c4a488e689be303b437084ad052e1724733841522d237ca134d1a1052e208442f82689bdf216c3e390e11f691f0e3e180789bdb07b42058f051cc137ae319838909060f8a6f4c2fb210e379e02d81408f371e5c3a3879a9bcb28cc60bc6a914d928de3528a288a5315642ad8d268a4314a4290873084cb14b4299908c84c30984132825d1ced098673882611e11267e60b8a368b5f16bc7698e5904ce3b122d7cc7d133e396c07485ae9bc714e43984de1a77a3b526efc15d1bbb1d9429f4dd79bae37745678125158d3776090812317c9375e51589f1024e28926eac59f08c9374e83e8eee888f374c77a84471cc9374e22584411cc537460758ea31b91373e39f874303e608826e5c05f07a5235607188d490e311046e4843190e221842184dc9888251c26e3c2a10fa53706644828a9b77100432c4db78f8a01ea6daca0d142a049c4f74db381d612b48b880769b5f) (q (ReplayFast.packedGroup 6 0x218477786471dea396414e92030f6e092419c836b0306397472991cd297d3bd62498e6321ee21743e4836f04e60d9e1b38e549ddf44d411d87cd9cb2079c14e824681cb0dbc0db8623012e37cc0728e57054e449c89a89dd04760b4c72a8e590936079c12d803d1cda0a743e6824681cb025c6f9862308ea0dbc03481b70c6639b424d82ab1fb63974777919901be396404681ed01ca394a777c29f00da394474cc1bf1e9139368578ae89c4b457472f483387fa397a1b7c0eb0cd906de0db866c84db100c73041c584e6456a0dbc1b71cae071c0e281c91ca2394c72e830f10660dbc1369037000a36da6e3c2a11b8d37c63c7870a9b4f03a433648119cda180e14b860286df071c0e28e512036394a15fc0e9052a0afc1b7825b04ba396419c8810836f025c0db49378c9208ea0dbcdf3106606da45cd0370f8a45aa45ace8b1ca9213604b816d1be50d5e23b9168836f072472e81cb1cd20d5c0db841a86af072472e81c51ca607f40fd8e5906ae0d0c508484b807a39520dbc0d90476489473082390606188c0db81cb1cd212040e38e510a32055441ac7eb10ba19ba419c1c70feb05b472847c3890611e49548e608cdf14641f0466d812e37ca316c3091cb918ae13982d28c071b7c163444387f2397a217c071131a037c7f982b30552396472b8e5b010e07b48a080e90f863dda20ac2a108e2125c24584911cd2399473180eb1c4a3882208c02f03a60c640af440989320fda1d8c0fd1cb50d064c683411cba0ec472c80bf016e0a3c080919111b6123c2448e611cda398c313838d012e37cca4383191ca205b48134341852a0a8c1a043b185220a741a0ce5b1cda04042479190830f03f478c40db88ea00f471787c910ee1efc42980eb01b639b436e8627095a1f9487b8e63092616a473440db81b611d401e8e2f0f9221dc3df884d237a214c07582a7092a126c7318e69071a43dca1f85190a2a188c31586250a1a39441a084ab0886061a1a0c62301b600f471787bf109a46f415386e3030f363c0b094d9039a040c18c8e53031239740dd8577067a0d040c3919b085d0e5e15a86d48417102c7354105871a0f72076c3091ca1025e3018e6b041639840768e67020a025c72e876d072e1fd4728851306122e147c78b78872f180c73580ed1cce1db41058e611eae39942088e5f020a025c72e898d00d60c0c3d98e55126e0e5c72883d7063e00743bb8bd724f64eec5ed86271cd90e5e0df8513072e369c3f58e5b10ba0a9ca2387db1cd1082e08286031cd6263407b83b1038e082c72f84091cb60a9c8c880ed11b612447338467088e527a204c2b9076204143018e6b01da1fd41eb8e67063e0074202876d0eee489473287051cda1b745ee43b1820a025c72e86031cd639441d88e690c5a125c73384150612102220ac10500d603dc0e586031cd6263406f82b51cda464472d862d1cce025c72e8835104a20cc3f181cb037e0c240b891a102aa39942868ffe876310541d8441b8f2639b220ac1051d324892204c17120850ec67368105012e0b063c98e5c8417105473386031cd610441ff8e651eae3982082ce570c0639ac07b81051cda082c72d904521963954029893711721b74a4b84051cc9082e1058e610c0639ac36f87b307fe395449b88b8820b395c3018e6b020a396c1058e61058239643d983ff080a395449b82851cca097478486e70c421acc5ac420b8c0639ac0768e671eae39942088e5f071218bc14980f721961ecc01b8e55126e07a41d840ed8c0639ac20d87b31cca102472a80ed1cc104163018e6b020a106c732840904163982082c2ab1cae180c735898d01ee19b41be8321020a22d2336c6031cce39ac7c5837d1cba0c1c3b68b848c0703dc2058e610cda212c7368e5d0c06396c20b82ab1d96107c72f8e670cde395c18388b50fea394428981bf072e1fac42e91dd061a11c484248b580d60c840e383d70032006ca02934b02c119be37b8643216636bc84186bb0d11180e30184751ddd180e20b8e5f0cde395c7d48603061a37c442d8e51215e22d2425c66d1cda0adc4258603012e395c20b8e5f061a216c857837d1cb60a4c6f88e51116b1fd418187b31c9a39521d7c37d1cb5025e04b83d681db0ebc7ab8ef4812f0074159823b012e39ac32486431cc219b473640978566007411c83191ca20c0c11d862300d603dc0e4801901be11c40298e5f00a2395404b8e61075e0e2473283dd0fb6216420d8e69206e399c0e08396812f01ac07b81c9131a0acc06f848b1cca126473686dd092e39a4238837d1cb603b4949876d0b9212b443988b50ce6025c311910907fe24da954c4011cc93f262929106872f144c0b881548583126407b806b011e26fc1588e5d01be3c6414f81b7039607147288e69061e3f241cb87e91092209c8578e4d1caa07d48228e5b045e0dbc31183390daa096436b825b05810e5e1cb92938812399a8a0c98d0c5e18a473091411cd9491615a8e6d01ba03643c9921f8b8639a2007c1bf00ca0c3c37890ff2232447400782308de3002400586f0a4270acc7518e56a2df143431183ef1cc201a48b75201851e0a9c1548e571cba07b41878e6f846242fc73751c99ca20c6472e51af822a4f328d5c3fb1ccd469e0f58299045546368c685c0a347057c7284f618a1a14647b043a9838206f472883a91ca5) (ReplayFast.packedGroup 6 0x624734853722bd15de6c881b70226045408b82251cba0414731862306220ffc73041058d161a3c082873087ff00a401181b701d2037c070831f1cae0a6c23d80971e5a37ca1d7c067010a06f447b87d9060643541bd833903110e9e2fb843308120e347304105863a4402074c105044a397404b8df301d20eba082c471063e395c0898e53053604140de8e690936125c04b8e6d1cc247f46f9410588e20c7c72b80670226394c042829b226643fc3ee90af21fa21941d38e6d020a124473086331cee11c41ee41058226394c042829b08e20c7c72b80670fba21941d38e631cda11c4042829b00ce1f7443290ff223643f41ff85771cd2125c730863302090ffe2388433071a0e2c7308e5f07fe0fec6f985399dfe45aa1d3c4710932126c24a8e611cd214e47314225863e395c03381131ca6021414d81bb074e20d411284710932126c24a87dd1cc239a473188650a7315dc4784225874e20d40898e5303760c7c72b8085022e045414d81b71b2214e431183111cc240d472c8fff0d1e39a473184810aee089281ac29b03da0d0c70d9027900e4086881824a9fff1a347ff87308a7300c41d38539106a044c729831f1cae045408b8029004606dc06f8de300ce06dc6c88fff0e621a348104fff8a6e170a29cc3a7106a044c7298085053606ec18f8e5700ce00c408a81170052008c0db80df1bc61f744328fff21aa040c6c88e69204e398c2bb818906863964346873108660e3473085390811409e72980670d1e40869b38e589bc736448108e69090211f47308e6308121a2c6f15021836e36448108e6108ea3994813847b1cc5409e36a84cd0d161cc429b85c0a04314d42044fff874e20d40898e5303760c7c72b8067010a045c08a829b004600a40db8d910fb211c406f8fff1cd2408423a84731cc2398c29a8311290940861d381131ca606ec042829b063e395c03388350fb200a401181b708e23c227ffc477209520d60118029036e03841b780df091e39921d3c023005206dc73683a701c20dbc06f8e65091a21421d3ce6d0226394c0dd831f1cae019c042829b106a212489990ff215e43f41d3850d1096398431983e30026465a425c53510a10e9e428831f1cae019c0898e53010a0a6c0dd884921fe43f489990af00620e9c7308633060e08c68108230909304540898485090611fc7348e611cc6411ca424835836e20d43b0876302c920d608b81151b2217dc398431f822e04546c890b3063e1cc42fb82a28caf44cc42490348c9b193c32b873087b3209c301429b851e00bc7ff829b04710a760db8db102ae39a428685130b821774733429b853a39b414d8e611ffe02fc08181b71b220c0c17483d90c46193436890272792045c72885c31cd220d46d843d99ffe0a3c151c02f04750a767ff828f005e1afc151829d1cba39641ec8239047617b4358837104b10f667ff828f005e08e414e8e590d220a5c72d82a31cba1afc14d8e611ffe02fc05d80b7051e040c017830306320c6c728823b0c461964336816d07b2053c72f9037238e1f1403a8e5485373ffc6c8829b1cc6400c73682a310963972801c031005e40e432a868b05d24502425c029052e396c14d8e630922400a14dcfff051e00bc216912b05d20a6c72e83191096456c736829d1cb23ff435885ed0475456e01886550812139c8c3811c85370ba47ff80311b220a8c14d8e6d1cb219543469141a7921022425c66d051e008c01481b7109639942458f09a096037a425c0bb22563ffc18c8e510606040c0b6814f206e1f14773842d005e212c9128e6c9097006c01786bf053a38d472c82531e12088c425512b9ffe0a3c859c02f047142163e78e50a04f19349f850038046436a7ffce570526396c7e7c29f1e2d3bfe0bc8e669b67172423b836f10ee07fc25448f39be6172423b836f1b66396c77f8e6b07fa397c8ae87c910ee07fc4794eff86de45ac248847706de1f2443b84ad0dae1b742ef8e6c9b6737cc2e4847706de36cc72f83fd1cd645ac8b88f129b6737cc03185c908ee0dbc01f915d1dfe36cc88d8e5d1dde1b848018e6d1f531a3c72c4eef80e217241b781c1037a070c7288e531cba0234089817922ba1f2443b8eef0922436c72d852107de3bfe248803f0b9211dc6d986d70dc20a0c7364521836e0582218c0630b9211dc1b7889f10de23cc77781ff887e150a0fec4111b22099473481fd03fe148473385c91cda07ec1fe8e5f1f9e11e424f8e63088e3bbc1c58430882300cc1fb94850812125c7318e6d01123bfc72b81fb1cb20a740f98e551cd20dbc04b8df3007a0d5c0e081c31ca2104472e4eff892e39a423881e71dfe39ac36e866d082b18a4150822b101e21dc20a4eff880e102c1fe8e671be6397c83e85c9007e3bfa7bbc689292a39aa737c2a10a3218cc7374f5788f2120c23f8e651cc2398c04888da9e130dbc03b407f80ce07b4043836f060e01fc80e8e53223a43b48018e69037e39440898e8722d50d1672c83451cb9071615281c49deb188c31991351cad3bbe1b7849f1cc6111c23984a88c8f0aac895436b901e433442e87bf07ba001c03d436786ce070c78b436786de120c034829d010e227c3df836b0c8e18cc72b912706cd191e043829d09060dbc3d8436b86de188c3d84249854e0b4c12d86bf1fc60f546c8849301ca398c87b88552206)))) (q (q (ReplayFast.packedGroup 6 0x4140748e51004606dc1878e1b1cba3fcc72c425f81d239440118029036e0ffa0c4c0e91ca2040c018831f07ee143412f8e65080210146f9816f031202f405c815121760c420c4c031063e097c73284051be60fe472f803f080203a40b783f70a1a394408181891cd207040a890371b6d062612f8e65063e04140748e51004600a40db81891cb60ffe3d681011cba46441878e5683130c7c12f8e65080a37cc2018e6b01d239440118029036e369c0c481bf1cba412c3d5842f1cd9097e018831f07ee139c082830301d2394414d80230052364424f836f07fe39a42928533012e37cc0b7840b017a06fc0dc8e5d1ca6436c08c8e5b0e6243842f48e5904be0ff472f915d0f9221dc23184ab087e150c22344638dae1b847ed8e6c83ff00fc1b78dd1095607fc731425f9be6399c1b7849f1b1e39ac215916b0dce0e943e387c9104e22dc43b82c3095a12ac354825f04ba172c43688a50eda182c339440b80620c7c1fb83ff1cd2149407480971be605bc1b7850d1ca2040c45c815087ff0dbc0748e51038211dc336818980620c7c1fb850d01d2394414d810307fe05440c4885687ff03a43fa431f820a0c0c0748e51005e037412081158616395a082c0e91ca2019414d8103020a11c424b8491091612647348e631cca39b40e0808906de1f7488c88770a22399c1fd84071cbe39ac36e8dc8820b03a408a90370f8a025c6f9831f1cae041472d83af02de0fec3288e5e875f369c8b543a787fa39aa188c40107f20c42089cd9108f2400c7364105805e06dc08282a71eae044a18fc0971be6045481b87c50fd242bc14d82c7063e396c05c8104863f0a6c105431182de3892105c20b00f10b1e325820b800a08a208ac0e91ca200c40db8d910416397416380b5017a07040dc8e691ca6025c08c811b1be6045472b83a707ee0c7c1888e65209639b4201842f1cd50e9e0748e5102061434292816f02a50c7e0828e5b053600c40db8d9107ee188c188822f1cda203c3708877231904561598114858f03a47288103109a053a105c0e91ca20a6c0818031037e29ec0a7850d07ee188c04b8df302de0fec20084071cbe39947358e19007e0dbc082819b1cb6395c373865522d21c144bf419b866a23da082c0e91ca2019414d81030062082c15582a705520a947368e571cba39640df8087020a43fc1b78e650802100c735862915d242bc20287e91be605bc0cd4225a17e2ba2105c023005206dc8c44189a06e0004a1c41158052008c0db80df01d239440178d91038206e47348e530fc20464326823a822739b432a823a81db03a40764105a1c644740ab846315d103a607481051cda0ad472b82b71cba0ac472c87f301d2041473682b51cae044c72982b71cba0ac472c834303da0a6c813410581d2041472d82a9054a0a9c72e8e591cae062440381150c460c1c57441158312201c07481051cb60a9c72b82a91cba0a9472c81151cc20c1c477411581d2041472d81130552397408a80dd00620fdc82388508313044c72980e9020a396c1548e5d054a39641a182a71cae07b414d9020820b03a406e8117022a00c40178d91020a395c0c48e610c9a0fdc0ad823c8313044c72980e9020a395c1598e5d0312021404b8df300c6120c85387931cca404473441059b4e062407481131ca6021414d81051cd212141128df3058e398418f862904150c7e6d388b31cb20abc8628e5c858f3a8c3388e64844b062403381131ca6021414d90ff21fa44cc85781b7044a39843198f0511ee004c18183e30a1a0592112c1890226394c042829b22d2371c01f88331cd5041608284790f86120c4248e651cce398431183f9080a100c72f8df31cd61b7c3288f310f8d04160338da7031203a40898e53010a045c08a829b006244cc85781051cba19b40c481131ca6021414d80e901ba00c41128e610c664312112c53507ee188c3e941059b4e037406482af0d8a396473581ed1bda3c146f981051cc1062607480dd0192044c7298117022a0a6c0188023005202d405e81bd037639a472e87ab012e0acc7368df31cae0414a508e60820b06dc6c8842f0a6a39ac32283f681d3044c7298117022a00c40118029036e364418f8e5701d2037c07081051cda062473182251cc203fc0c38e5b058e06f4734853507ee21d43228e6a858f00a401181b701d2037c82581051cda061c72d86e108f2038418f8e570226394c0428895044a39840c48e63020a39b418f8e570226394c04281150536188c31494851cd614ac82383fd0806102c7338e691cbe39942188df2844b04147368029004606dc07480df063e395c14d80e1012e52846f94189820a39b423f8029004606dc07480df01c2089472e831f1cae019c0898e53010a045414d8103058e39841d3815b208e0dec7348339037a431c0c443a7858e39840828e6d08fe00a401181b701d2037c07082251cba0c7c72b81131ca60a6c081803107ee188c1d7921e858f0414736831f1cae18cc1ff41058052008c0db80e901be03841128e5d063e395c03381131ca6021408b8115053600c46c881051cc615dc1638de30e621a346cf8e590606056c0f6901d100e4474881886121fe092c0c183a6858f03a42bb86d50dae36440db8113022a045c1128e5d020a398c014802301be0384729829b02060c741bd833920be396c16388230fde) (q (ReplayFast.packedGroup 6 0x3e6358828c81d30e3423f885307ba18cc72b8623287e14340349125011200340db80e91cb203e472d82a70476079c12583390686065c72940f9801a06dc6d3889f037e03b60b08e5081d30e3423f88531dea0f72032c1010c8d003e048898d1cc639ac23d826c801b00c40828e6101f2394c0068471090211ec23a8e691cc6399421e84bb03a10036081800f1cda10140068e6901da046c08c8e57020a39840748e5100ca0a6c0118029012e50146f98e5b0fae055c42d885d215e1f24163814b22d5055e0828e610232395c0148023001e39b40068e69280a396c04b8df323c618bc735862301d2394414d80650236040c07684050fae06fc72e8fdb0dde06dc24d80df006250fc1ed8e63071210f472f845b03bd003e081800d1cd2055c72d811b01d2394408c8e5701da0a6c0828e610c66003c78b4157820a398408c8e57001a39a408180230052025c3ed8df31ce23992081c11b0232395c0828e6101d2394414d8103048239b4319800f1cba0aa41578e5b1cb2484c70d8e65101e217487c8deb1cc6115c72f410381ba046c08c8e57001a39a40828e6101d2394408180b506de369c7328e5b04be0aac15281571cda39643f486331c99090608d81191cae03a4728829b02060adc1588e5d1cb206fc18791a482a7082c20f8df28233054c08c82ad1cb2021c14d82a71cb6369c0748e51056639740df916f248904660a980e91ca203740068e69020a3984120850d023109060a982a71cb6369c0748e51056639740df82ad1cb2021c14d8103005e4464181823c82a7046c0828e6101d23944081802f012e37cc151862307c2216481b8239060605b40a9422582da45aa08dc1051cc203a472885131cce14340068e690bba16e208cc513220e399a089c493203d03b60118029036e03841b780df091a3992006c02f0226395c07682b3001a0c0c11c400d8226395c07682b301d239440e081051cc2146407c8e530236046414d8103005e36446d887eb10ba089488c80870112003472c8e6307c6188c120869106361cc2112c02f058903b60898e57005e397407682251b4e396c15382c5858a0a76311823a844b39740828e61020603a472880ed0382146414d9119080a106a089c113053a396c0828e61081639b4319822501d239440e085190536040c16286f1223108960828e6101d2394408182a50552396472e830f044a36c2205c29d1cb603a472881c1020a398428c829b02060aac41a840522320c3c78b4405810e022472c868f1cc50a7614e866c87ff18cc118429d9b4e03a4728829b03823d22118c82d28fa0f8a07cc0f90461062623a904a81f30624736829d1cae03a472881b9053600a40db82ab106a0ffc07c8f491be50ffe0c48e6d01d239440dc8085020a3984032829b08e2125424d87dd1cc639a442e838d0a320f6a118c0e91ca20a7472b830b1cb608c40828e61004600a40db83ff080a396a18fce691cce126c88342319b4e0624736829d1cae03a40bd93f71ca2041473081b701ba0adc1588e5d1cb20c3c18f848108ea39a473285c32252139c8904189853a395c0748e5103720414730829b0c66120c288840b1cb6369c118830f03123972205c51101ba0414730829d1cae18cc0748e51036e0a941548e591cba07b4900830f1cde143428982311cd2399c1b7840a8a230414730829d1cae18cc0748e510a220c2c162451181d2394414e8e57061608c2255d0f71cc508c60828e61090603a472881b90536021403287dd10ba44cc857829d1cae18cc11842c5820a39840748e510206008c01481b701c20dbc06f8e65091a122473487cf1cc50a76017829d058a369c7eb8e5a858b05ec14e82c501d2394425582ad0566396472e8309063d12ae14e82a2858b041473080e9004600a401781b708e2120c2408e6d1cd20ad412080df05d204742739390853b05ec0828e6101d2008c014802f036e0a7415982c51cb608e418182e9023a139c20284710902037c9c88e68880b03a472881b9010a0a6c878866c858b0df414ec0e902f64fdc017829d1b4e0b1214ec0e902f64fdc017829d058b396c80082e906490a760748e511cba0a7473586431cda03b40828e61090606e414d80850206446428692450a26399c28c8e69005e0c7c72c84050672096412d86b1296a0414730848301d239440dc808500ca0a6c0db82c50dc2102e2e085db1cc910160748e51010a06e414d80650b650c7e0748e51010a06e414d80650cad0a7672e817b020a39840748023005206dc331831f056a0a741ffc47108ea3c2214ec0e9020a05ec331831f056a20d472881b9010a3984032829b02061f6481b80ed1b6239a424d829c863f4fdc51c86590e560472188c48b1cc9045608c811b0c99044e074830b1ca1041608280e91ca2044c08a418985520abc72d8e591b4e22ca089c1130312041418180e91ca2019401786550c924004a4382391cda39ac72d8e5905661b7c6d38e5d037e447c0a8c8272911044e08280e91ca218b40898df308e2008c01481b701ee037c15b8e6d080a4582089c0e91ca205b408980b922d5044e08280e91ca2054473284731cc6044c08a415188e2040c05e80e91ca21efc3f181510a1a04140db84010806399c73585111cd2097c72d831109921702188c7c7104e1efc86680b908e206241888e570caa2042188c1890c46) (ReplayFast.packedGroup 6 0xd1403f40db9cd601ec736863304d9019631180111cd60a9c893913523de019473286ff05a60a2c35d8f770832420a032c623002239ac89a8e59036e019473682a713ba046c73080971be63f8c1b38e6901ca124c0ba40659d961ac46d74011812e37cc0db898d0022188c08c8e5700de0e5c8938e55023639843138e6d00ca036a08dc2a7012e37cc0fe8310823300444c681b70c5218bc7368e61055644fa081c06f00da0df4190401182060df404b8df300de395c03680111ca2397414f8e9882070ea4736898d0cc6025c6f981b702ae07a472b865b0542040c8cc80df1cb204641548e1b1cba43343df916b023639440b781bf061e1f0c0cd41e982ae0ea4736898d0cc6025c6f9800d036e464423883ed1cc228e40f48e65091212341a08e631cd2102c84d8e5507ba057c008440b812e37cc04482650f6202e400841e9812e37cc4c6800d1b220dbc1ee8e55213607cc3b18fc71cbe054c01f885d0f9238ba0abc98d012e37cc0db81e91cae0e5c15391271caa055c1ee8e6111b607f47324157812e37cc00681b71b2200440ab94d902c205e43b28e670a461016846823a87bb025c6f9803d1006398c24480db81b639920f4c3a91cda263404b8df3036e0a84081919901be396408c82a91c36397486687bf03d239842418f2c83d3025c6f9916b00f200fc08d8e5f07f605ba081c2a1131a025c6f981b701ba11c40818f2d1cc2236c24b84911cca39a473186dd1c4210540de81c303da394c72e8e59069a43040f48e548207025c6f9800d036e0044081885b215e40140af43a9931a025c6f981b700ca0aac73280df06de11c424c8495093639847318e6921ee022487e83dd100600f472a91270752395a1eec1b7131a019473280971be6125473184991cc243dc42e87c921fa022424d8e6908e20dbc1d48e570ca601e404b8df3001a3644001803f007a397c72a909b03e63f1c181831721090ea68768f168723458c728420b806a0e441cc8e5f1b92398a0a9c47522d901a67308e57052601a41b78471001a06dc7518e6d092a126c7318e6901120e34105947f2266227c87f862f215e1efc87e8e6b07b63d84287830302a6399a105c00d036e07047288097016e37cca1f885b10ba42bc3e482c104150e9e73684951cc6126c734808900d20dbc23881f303f6395472c829121520e1e13283a88083396c3738da7047607cc0fd8e5500823962132c1c1038647220fec1551cd211dc1b791271caa00f41328499092239b473181fd1cd61b7403c8dd10f92397c43b84ad0b9246aa0fec1fd126d099607e81b713b905560db849702aa0a9c07e89dc82ab0e9c24b8d911cb60e1c1fb850d0a6a0994728816f075e1efc3f1823d04760c0c1598155037e39721c3c36f00660e1c1c883991cbe398c23993bb1cda1b8443843a7892e0fec2928e5f07ee5214203803f005a398c73583971cb61b9c6e84397836e464a1b5d1091ca908be11787c5106e03240bc823f0606410a117c0e1045d0ce606491091caa0dac3df88530192442472a836b0f8e209c07080cb01860e9c0b383391cba396c14a9177072d0e9e06491091caa0dac3df9125287e398c07e8e5b1caa1a3c6ed436b807a0d0e070807886730ad4037850f1cd2126c8674167801a06dc28685131ca20c640b342c58526369c00681b7223644748b582c702de0b06181815e855f3c4c1d342a3893e369c71140739cbe00fc24f854700e6118c6e88e63085607fe3e488770a8e0a4c6d3948507fa397c6d98e690a6a394414d8e5d08c6459405e81fe853739440df88bc84bf17c430f4241807a0a5c6d394a100f2395c3df806f224a06dc14b8fb729423964a208e5683bf39648758e5280f701ec72d8da71cd6123c0db841d080610642078df31cc2399c72f817922d60e2412087bf224a214c86680ff04be395c14d8e59011e501c78c81df1ca202f4a21429b81fe123c00681b7203a51241818e5102ce3c64286800f07b5097e0db806f0c8651048848e591f6e3952120cda7056e0ac415a8e5d1cb2395c183901d219a1efc20e8df3045f05e48b541df80d601b40e8cdfb1be5041615a864313b901ee73581050c8239843218e57083a37cc3118419081e399c72f803f071206dc0bc91db00f639443df806d10a6019400783dc820b123c73586f50bbd02e618c82c0816f00340db80b58a1a0582008c98d1b4e396c1b78e65036e01cc08c88db1cc202e405b8e510fea004428c8e69235a01bc72b862f06160dac11740118fea39444c68da71cb60dbc73281b700e6046446d8e61017202d405b81051cd246b40378e570c5e004485b83dc820b1fd4728898d1b4e396c1b78e65036e01cc08c88db1cc202e408281030cde01bc3178e56820b216442e90370f9204147c44157931a369c72d836f1cca06dc039811911b6398405c80e106fa39740ab8e5700de191c8d688511cd9055e317836b294504666f98da71cb60dbc73280b9001a06dc15582a7054a39b472b8e590c52386c407885d023239847da90f506d60e242868e5f02c210340b741199be6369c72d82ab1cda0aa472e8119023700340db884b02c104667288da71cb60a9c72b82ab1cda18a41528e591c3643343df880b206e0aa472e816d03de0416001807a820706dc070836f1cca26346d38e5b0c8e39b446d80df1cc212247da838d1cc5))) (q (ReplayFast.packedGroup 6 0x3f6c37986ef03561e42037c0371cae07b40438475012e37cc00882931b4e018c00681b7113e43fc3eb87bf223a14348b58229029a03b2032c0371cae07b40438475012e37cc00882931b4e018c00681b700ca43fc3eb911d0a1a08a418780ec80cb11d404b8df3002200dc72b8293001a06dc0df8e5100ca08a440790cd0f7e192c00381610a1a04a2032c037060e395a020c09701b637ca01bc041056a39b400880651cca1b8423c82ad1cb2021c1598e5d051e033c0378da7012e37cc03f8e5503e602dc73080371cd205541f79244806f025c6f98063001a070c1ab889f006e21bc10540b7812e37cc05b86230172036e4218e2e817347ac0f9806f012e37cc0068037007e00d472f83b7227502de13480b71cd501960208011055a396404382b31cba0ad4736828f1b4e025c6f980650dbe39ac201840f1cc2397c2418389007e01e48b487bf0386214c0748e6907b6398c2f0850d0225019614782ad1cb20acc72e80dd1b4e019405c8821291102e60438da7012e37cc03181b7113e070c73485e10b7d019615a8e6d055a396404b8df31b4e120c73083f900c901fe01e825d1089019672f865102a21f1a020c06f036e010473290e71cc601fc0328e6080ff0104732806f036e122c06f898d01c901960208e6500de004404b8df3036e0194734848d01be263403d8e6d0482395453a910880cb11ec04480411cca01bc0088da7012e37cc032807b1cda0a5c1c387b122d2188c01e836a80cb00446d380971be606dc4c680df091e39b41ec8dee808301bc00882b9036e0194735898d01be0104735807f07da398203fc01104d21b44736406580220194730807f0c46190c7368297016f1b8405b8da7012e37cc7178037000e00fc01e88d91cbe395442d861703e6209c10f825b058502de3708475012e37cc6d387bf0f92214c43b85aa80ff019473080110572025c6f981b72212395401e8e2f0f8e209c7b8823b074e2772032c0111b4e025c6f986491d16055472a8e69007a11dc0328e6d0dc2036c2038e6680cb19240db849913b9004604b8df31cb6004473580b7020a39940328e57054e19240fe4065820a399472d80b700e2019404b8df3036e046472a80b91cb2386c86687bf0236055c731809101be0aac1548e6d1cba11e403f41578232395405c8e591cb6019470d90cd0f7e046c0828e65016e01c40088e6b012e37cc0db842d08e601fc72e82a901be25ec31e86410d35046e0828e651cb6025c6f9847100fe3c5a05cc1051cca396c05b8071002239ac04b8df3036e466405c91c709221b5c72f8e63007e374208cc1051cca396c05b807100ca06dc08c87bf219a469c7928e591cda12648cc4119812e37cc01e8e2e820b396c05b801101cb100c73540b7802239ac73080e500f639b405b8e57081e397c1c4810482131af442340b78022039403d80b7036e0a9c4ee8a75232104162419057286a07b472a81c51cb1039605b8e6100ca06dc73280e51cc6041472c808f2332464472b806d1ca2025c6f98e151f9e1eda082ce6100ca025c6f98e6501ca398c87b885b215e041470d8e56820b090c07280b7002239ac0db8fe3020a1a6a072ce65016e06dc04891911cae398403281091cda3ea423a80971be60dbc14c8f2c81730a9431540b79cc203940328011016e02e472b41098542042205cc0dd01ae03440db837d1cba0a7ca51880f10ba02e473681091cca46b44284109812e37cc1b794a08173025c6f9807b092a12ac73240b7816e1e3c6d780111cd6190c73680b7059e096c03280b91cca042478b40b988e2037406b80d1036e46b42448e690172398a084c0111cd6025c6f9824910a102de008806508e2037473580971be63b2c1698e6d0dfe39941b787b50b763c1472b81091caa00f43f28e2f0f7e214c87b8e63092602dc7344109a24e426c33a948281cb00440328e611cd6025c6f98d9101ca39940848ecb092a398c87b885d0f9238bc01e8e5504fe1f42084c4711cc2025c6f9806501ca39941b787b50b7636447368f051cae042473184931cd20d9c72c82770fa104262388e6100ca025c6f980e51cca0dbc2dd87b51cda3c1472b80111cd63644216849d04921bf437c879081cb0044032847101ba035c0688e6b036e01ec37f91ad091239b41698e691cc6096c05c8e5701ca39540e288cd1cb102e61c680971be602dc1f1885510b2440c81b81090606099405c917e82134004a4387cc816f146405b40e5871a50d205bc0b71ca1036e2e481811c5d01960328e57002239ac0db80db0dee1bfc7368e65054218cc7308071021246641be80e48213125c2488e691cc602240ab40db80ca395c0088e6b01b63b2c1698e6d05520a943198e6101cb396472e80111cd6025c6f984031cca11e408c40db80ca395c31180111cd6025c6f98063036e0b2406d8e6506de0394730807107fa397c01f811b1cb2021c14c81ed02ae39a424b80df011a00b40488e5307ee398c29a847307160424728415787fa397c2038e67012e37cc77784308237004473583fd00e2025c00681b704e6466403083e507d6104481940e58022019472b80db1cca0dbc12d80971be600340db863308ea03947368e690236396434782731cc6395401e80790f7e214ca1f850d0a3203b208dce6906de025c6f98063010e0a640f6837d1cba070c85291328233) (q (ReplayFast.packedGroup 6 0x3c72a81f5289a397c00987bf0fc605b40f74013800a025c6f980692095003e72e80971be6001c728816d012e37cc00480071ca206fc00280e1061200fa000ce5d001e395c00980371cbe00340438e5903f602247318005018a513472a800900020c0c0038e51037e038404b8df3007e05bc02087bf0fc629ec28683fb1cc236c473485dd0225010604b8df30686001201fc14f217601d201bc0130012001c72881bf000a412c18180071ca2025c6f980370fc605b40a74037812e37cc3df80688027001c72881bf012e37cc181800b21e2396a008c1f31f8d003e00382270641001e00280fd00e6001c73085351cd214ac73380971be6396c0078e57000a038416288730022399423b85c9095212b41578f1320fa1b8472f8e6b1cc639b4034864103fd004607f8004800f396c0078e57052601cc28680070f7e214c866801100de08ac00983de802301cc28680070f7e214c72d800f1cae0a4c866800d036e399423a83db00260b041144007801a06dc0af80971be6396c0078e5700e6143400280e10606001c73485270a71001e14980971be60014240904b1c5e0b1c0038129101d003e72d80730a1a001407080c3012e37cc031800d036e057c3b28319062e397414a80111cc2003c3df8feb1d0e39a4240826520961f5c0008e2e801f004473080971be6396c0db800d02be0c6472e829500e6143400280e100c6214c01b8e6b001e08bc73391551cd2120413291e8801f06dc006815f00e61d9428680971be6188c007917922aa39a201bc1b7001a057c18b80730eca14346c880370c4618fc00787310a5e39a201bc0971be606dc006815f0632397414a800501c2032403191091caa00dc73391551cd21204132948b21de3964731879310bd00de04b8df3007a001419c8e6d0082412a008c0971be6396c0db800d02be0c6472e831700e61d94181800501c203240618d910a5614c429a8e670c9a39a40bc82651fd61efc11788411cd60afc45a400f8902214c1f0400b81fa001600681b7000a3984005800f092e39a40e08e5102c2002c0028e61001e125c73481c11ca20fd403b400f8016019473280051cc201c401b8e570022025c6f981b7001e39440df81b9038239747298e691fe602343d58e591cda1b8401f807f11e900fe0028e61006e395c005800f1ca206fc72e81b700e23fcc72c803f0f7e4334a24400f801e01ce0068520807f025c6f983af0021003e0028e6107de00fc72e800b00ca399400780051cc201c404b8df3002200dc72b8da7036e01dc72881b90382394c734808d0a4a1eac733816f1cda10bc8b58e6b07fa01ca03bc0651cca003c0028e61006e395c0088da7012e37cc29585351cce39a40bc85c911e60b14731887309520abc83e403f8016001473081bf03860e42005c0651cca003c0028e6100e2004401b8e570526025c6f98da7036e01ec72c80771cbe00fc03491690f7e022400590cd1cc608a42488ff3060e397203bc07b1cb2023c00780051cc201c400880371cae0a4c04b8df31b4e018c0db807721fe0224731849101be0ac473680b50c460cd205ac0051cc200dc72b83fd12f218a4735407b801e004401b8e570526025c6f98da700c6021c87f8077812e37cc00880371cae0194732911b00d2397c0028e6107f60b12034c03f1c5d019600780051cc201c400880371cae0a4c04b8df31b4e018c0db848b00d201ec4c680df05623964043807721fe446c032407780d200147308071091606dc03d898d01be0adc72e81c3037639a46fc8e5280d339b40028e61002200dc72b80971be6369c2018401058a39ac4128602801f00147308071002200dc72b8293012e37cc6d381b708e201a405a829b02de39747f98e59016e39940078e6d07f2397c01f807708061efc73590cd0c52386a05bc0b71cd2004401b8e570526369c04b8df300d202d414d8e5d000a3984038847908e639b473180910f55003e05b8e69002200dc72b82931b4e025c6f98069016a0a6c72e80051cc201c400787aa816f004401b8e570526369c04b8df300d202d414d8e5d000a398403881b708ee121423e8e651cda398c15b90e6816b001473080b51cd211dc95440b5800a398429292a9012e37cc05e80051cc2004401b8e5708e6398c151948480d300147308071012e37cc00880371cae00340db815f02c20c0c29a8e6908ee121423e8e651cda398c87382b11cb2407486687bf00cb19442214005801a06dc00280bd00ca02d40344005806e395c0028e6500de004414980971be6369c796407f860600340db814b234501be319806e80d30194036807f08f601a4731407f800a399400880371cae0a4c6d3823107fe01be317807b1cd901a60028e65036e439c0028e65002200dc72b8293012e37cc6d394a11cda01ec158862f1cb2386c40790cd10ba1efc1ef80070c95019600880371cae025c0e8400587aa004401b8e570526025c6f98da7036e39c403484751cda3cb4311862f1cd6019472c808f0562037c0368e5100de241c031889f21fe45a43eb87bf223a00148b5814d045101be0df807f1cb9019601b8e57012e37cc008829308ea369c796862f1cd6188c7388e6d07aa01a400681ed00ca397415b806f00fe394419f808d0122394c73181bd071a39a48aa82c5102a218c1258183086501fe00681b71b2206e40e08e531cd2) (ReplayFast.packedGroup 6 0x105617493ce88231aac9e3432b89360caa205c58d08a110163a8905a87ff4dd498543f98b8a4d321fac58322910fb617392d887c703c440943e180b641fa111c05b006a04fc81f8223077a516a1efc72723c10f7625b86b30d9a0fb494743db8b2a15ac3cf85e687b304e409991ba85531e8415442b3883a105c4ab423f856608fa189c5eb0cce152c18943b18b160eac2aa8f0e875f1344395933d09dd0ea62c58d7e874f0ae424f86ec851f17ac147866524a2060a1cbc5a928250e4635b8184871f1c9c475438d86d2492a1c5c7a505a21acc34194d2871316a41b49110870f169ca094313862614f21b7ce4702e63bda131c42b04c610a21b5c4d1244e02e205dc1cb0175070e35081c286cf1a147c743578eba1dda1a6c7391c110d162b58504868713dc3b743418b0e05fc44543398b1e4aca0a8c73902a10cd61f7876109be14ea18fc3630d4621b218dc73f1f210c5e247800a856f0adc7b54313a4a218120dfc741037d0c4633b91b0861f049ca1242c7840e3e72031c08300c6038c4dc42c58ec21502138c363012a164c40f827081331aa404c42c38be20b061e08f0a85631a6434982b10da90afe8e186e8812f1b0404b42618b36140a022c04504c239d215bd31b0bcd0ad62a0810b02550abe16c835905ed0ab6192832705661012155c19f1ec63c82154d3a305f50a962b5877885470b744e7429d8d5e402212fc6ad04bd0a6ea4386948533172491e42978d4e081c451882b25ba181a149c5e90e2246a434a42918e7616242ab812505221cec2c48125071d0a4638c8e08851f15240344277865205d2137c72d05d20b9c4cb851684db37744da815b216109a61b1835d1805099e03893d284cb1ce47a5424b9c7a111471d424992823caa022c09304c23c1c1338f14808700e402180451c4d090600e802f028108e609b8131237508c66d082310246049c523423194fa048463140b181e202c2117c68323c908ae2a184230453122421e422782224962112c2dd1f8a4e0a105cdcd042a01ea0ffc35d1c66067a0fec10d032102b60788055015907c63d18f5283df198432e86bf276d07b62d3889683d31a64145849508b9042638e810883bf00cc12c82b120490746017801b043d071635882530515070e25186e883831ad43d18ffa837f1e8c7b741bb84323c0a0dcc6ab294a3da42a18f78836f1e9435b82cf0e1506ae36581f083374f0417f41898c3a1cb417f4183875627320c0c3cd1fa905be2fb801f003a198411c948701ba419a0b4c78908dd059ea4084a082af0b7417d8ed50426056c01a41558e261644704415387de40f20a8c591024638220a7c031003e04fa0a5c14b02460494576414b96420484632412982362c640908c5c8237048c0928ae481db276407685590ab6345208cd4df29c5044e0488493219104162d2884e81f31e1c1c240ed93b203b46a340f58976405a076c9d90aae346a074c0e91d7605cc70b40e982d605b470540e581ca3f8436f8fb881cb1b743708fba81b734ec2d48d54817f4d3c6ab40bd817a2a7c5408549151902f605e936914f102f62aa920c817740ec2e040b98e4e1cbc19240b79e7e393c0b48efc816b036411d40ab8e7a1d7c3d091b121064a8c19283851fc64efc0e640978d3e19942f586e9128a1812044c2991165021e1b186a908a502161b186a9012a164c137407f877e527203dc6bb0c3d01de3d28e4280eb1c943938e2c80e71ab412b89970fa901be35894c9050e1afc4aa406989a60eac2c784ee80cb075c2e040418d62094c34c403f842604f417f403d8ae616442c68d2c806f4c6498a8d2c80271e243c3846508da03d405540118d7a46e2007c72d0e4a0c8a006ce0d02e205e4701400b856e434a004c2a7213607cc89382d329064b2c02f90870435001e02c8e9a800b1b5424a869880071abc2f640018002001407e8e5b052a39741488e59052e39b41498e57017e02ec0038e51012e37cc0018e6100121efc3f6850d02ce146418f4009800a025c6f980071ca20384112400380020a5472e82911cb20a5c73682931cae02fc05d80071ca2001407080cb0186025c6f9800d1b22195440c8313063604b40b6850d1fd61fb43df4001800e394400280e1012e37cc00080bd209643440018e61012e37cc23b84791cd239b432a8154800706240024001800e394404b8df302da000c00487bf10a644940038e510372394c000800f1cae002c72d801306260c6c01b8e61002239547db8e5903f603e47d94011800a412c06480c5018600346c881f30022397c14e8152806f001482580071ca2070473481b91ca6025c6f98d9102aa1f843264013800a000c0038e510372394c000800f1cae002c72d80e1012e37cc00680131cb23abc84e8e548027077487540038002003c72b8037000e394400280e1012e37cc03190d7000600f42348e550606004a01bc00d036e021c0428e591ca60d340cb400f812e37cc0038e5102da000400487bf219a1f8c0038e51000a00340ee94491d72077a004c00501c2025c6fb4001800a0ec400280e1012e37cc03180071ca239740df800921fe447444f87bf0002395c18782c68003000404b8df3001e00f472a801383e600140648238801f001c7288e5d037e025c6f98063000a038487980099cba001c7288005018a025c6f9800d010e02240048e591cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd32013c2150d764672010c8190042261401381c112de127c06980c500e201b4035890d0ab6035c213800d074a079408f813b12be162423d40d7804e008406980c5081a035c3ed81e481af009c4c2890d01ae15c20e0c49f0cc6103c27d890d12de034c062855b0ede079447387db113a4fac4af4027921a00844c280270832131c036806b101e00340f086890fea2042013c90d004e259406bd42709fd009e4868553098e25f425d895b0d421e9c3a1849f00e201ac06b88df10ce21ec2f28427074a078449c85930f9e11544af80950b2a1e443588946804301c40358985103200843d38027085210943f185470ad2158c1d2897d12be259406b88df10f61f3c0f0893881af493c4078976804f008440c80d7004e07044b986790d06205440f878f087a17c4158481f8f4e1ab472148158d721f820e0c985103200840e0880fa83620520e0c6010cc61d0c4bb86890bd607044ad890d0d4a203c30288a7066223944a9940b284e2592407c07100d60e941d584230ad2257a3f5c6af0fc3165c72247bb8c1a1f8435289c489f71d148ab881e804325bc4c2881909f601c403584230852198c407895f0b120e94486802112ca1fac3dd940a804325bc4af85890aaa198c82c80210b46207c826480f874a25bc1e283bf12e6256c48686a50ab6203c49589770bd649fa407c96f0ab62594a0588df11ba228c441860d040a1284411895289f720644c284fb284e205227fc33112a513ee40c880f12de01b4035890d0ae213ec1e283bf09fe256c18080e90f52128c4be48218b5247e2407c06b00e21094331854710322614407855f121a2594a0588e7113a2082411c965080a25aa410c96f0fb64ba449c480f8a8e20644c28571284e203c4d38331123d203e4c2806b00e2109440c880f09aa509c4d88331124d207e3a68952901f25bc2c48663233e207c46f85a310f6203c998481f8b124c8c8cf4819929a50cc4c2481592a60cc448648138d6a194a408c023002e07840a047d5888215e23d4c7a5002e00943d487d5043d203e038806d1c7d202e1ae83408f53005c01287a9043520263588694900f1ad403b47e98fd20bfa3d4c017004a1ea47e848038bc6211a3fac7a700e201ac0118017199616541e2813f1c863a4c213872f0c2a0bea3f9c56f21051fbe4548095254d0f6e2b683db081e404a3f6c5a10f211fae4e3853c8fd31cbc8ea47e380d601c426384250fc6009c00b91151e9e52ca3f2cfcd1efa18bc7e147e380e201ac9d047b582761ed23f0c69f0d4227023efc0a90d7a0a321d8c6a507611f3e2c887ce8fbb1a942f5902c8fb704ec9ef94a88fb3159c2b7942c8faf15ac79a942c8fab1adc72147d38b2a370a3e7c54b0a791f362f586650c091f2612b83548f8f1cdc91f47c586b60d7456c47c38e5a1ca4397865d1cf628e23dfcbed06c62bc23dbc685078a15b43b887870f123d623dac59d0a151ec639287270ada38b23d6c5f503e6186a3bcd2e116d11dde04692088cab31a432a8c748183096c06047339ac635344de8d308e3b1d942a089df0e5e03b238cc7370e7234c237fc5690dfb165428541939fda1422076d33527f102f607680bc823b064c08e46f985ba0c9237bc55517610e7e1cf8fc4822b0fa408a8034849325041248e7d08963cca37ac6bd01e91bce2a58555176d1bc60f987de8ddf44d414446ed8d0a14e20e5c1cb0bcd1b9e26393a88dbb010424a8dbe8d8b0d741ac8aee8d23162c2c98abc8d1735842d48d4a8cef1ac42ff82510d2919d60b6816b1c0d19ce75b81731c2519c612990148cdf152c9d644a989522c542c68d068cdb19e48e84659861a2024060465781c6528232ac5b118d5194e3a08e288ca32b143338ac08c9b01ac02794c28c970d6456546498b26299a323d2810b22163c58b4645985230b4a298c2a8c83052c5038127149118f67698edb0dc23b5a0cec19d293118b6316863d14b6152c527463d8a9a1564659462d949a32742a98ca88c5731f400046238e620bf40888fc68c172df45c286038aaa2dda2f0c73b250911ae2c783ab24fa060a232c46b1d7a11922eec5dd1a1a1aa461445dd8d4e1a9460745db89c604fa2e5d4b70e563a322e4c7550b7516f62f8942a8b771a7c4d945b38aae1fea1a4c83b111a0d2438c8ff68b5741e47a244ad895a237a2bbc4a30dd915ce363929a8a730f0421745378aaa248229ad029044104a60948ae48a5f4ef401a85ff13ad149e2f488d28a4b17c439845218b6e377a28dc08b0509146636985ec8a274fb493b4511819e4ef43b290ad1bc113de80884f6825304a453b81271481143e26f8f6a89ef137c2de8f6a895b21ec49044ab89565374091812118cd12ae5408a09024e292a254c58b0b262ce224ec58915cd124e39c873b16c5123634f8c5689071cb4174927688ff2e7c34f8ba288fb29b434f8a7088f7175483c922e88f30d841ae8c4688ef2c145738b0506ba312a23ac36920f511ce3a584db0b4a1dbc9b2851a86731a9419c431781fe0c5a238c5831af511a63a892a488c7160c6ca445d8e82274a22dc69f294d0d162ca83448213165c084430d88ea0c3213ac2752621115e24b8fc888a7166c9be44518b361cca222c2cf28f5110e2af8ed088671adc9f344318f3e46fa056c1ad015910be35687d4883b1aaca52441b89be52ba016c02d2171) (ReplayFast.packedGroup 6 0x52540a487650a6e19ac4c682ab0ac60fbc0a88bb103aa137c20d850f0f1a0ed40ad882b10ad054629b866b02a20aac0a487670ac60fbc510898d09d2249a155c1490eca14dc3358735179e0fbc510855b05562ec426f845f0abe0b142548ba30a762b0c35285a321162264a2888f717250aae29b866b179e05243b38a210ab60fbc4c684e90b1205441998fab05ba12848438de904821d1c01881d11dba055c2d188da82a314dc33581490ece28841f783331f56233c84341498ece525429b866b0ec624d429b866b05561d9c0a88bb10b2a2ef451085530f4e1d8c39a83331f560b740f084a115860d745e384db0b6205241a094830d4a1ea423f41518a6e19ac3b18151126b2e4c499c2e506e21eee3dd928882a314dc3358bbd09a60aac3b38a210aa60ccc7d581e115860d742c8815125721a743f0847e925f074c01246d9821a0652155c767292a14dc3358767125e066436c8bcf177a28841998fab210e047c47b8b9305562f1a497c5370cd61d9c5e78ac3177a28844978bb1066651a47d5492f8a9e1d9c2c484d306663eac16e9333113648aa495cb9311522d6248fc59d0e5e20ac1e38dd88db31b646a2855315391b662ad854f15150f8609983e08a6f1d9ca4a85370db21d944c686630ac60fbc48f8595260a106c3c683b502b600d442c8794923f1b6450e891f03321d9c4c6892786663eac3a182dd02ce421c6f482411247056c38e491f8a6e078455f42718d5209c236cc6d917a9241e09a80348db31b64a4948eb89a6054236ccbb911d61cd455f8bc30b0e136c2d888f7171e05fc1ae83410db241aa0a4c5b109b60c8c1938365029244c2475c1e10a6f14dc5e548cf85ba1d0c4c68663026e08e44678795846a4fba29bc53717a90b161f78763131a198c2ce84df0abe4dcc162929d07b205749c0453791d6241c50e855b210e51a408f8747175a16245e185a70f2a14da486c5890b523d0c3cac87b0f29241e3b38fab06662872371c5a90e6a1b8a47cc58b0b1233aa47ac6a11b0123ae47a88ea91ef1d8c479c2e511e523d617294930ec623ce1b8924925111b8e3ca86e3117523ae3b3898d0cc62f2c5ea9493157e2e3c2fb88eb17720fbc9f7823500da1d0c16e816701d901b60368a1c91d716343b4876d0e6a23aa478c415267523be2d4935691d716a43ca94510dc71b8c36c92fe91b70d949ab48d9894e164459a48cf844e4b22466c78f0a0522f62728856917304340a040138872004a32bc59f0cad0d261ae8369245a169c0bf834911fd22de0e4909f03c90ade26f8595056d22d62ae850e856f3a242ae82b691670d8c96148a986b64b0a182c5a70609227e0bf8587113d0a4e1218292913f235c41c912c912f165c3d448958da21b4c06f488b8da23a1424885ec90ef015c11048758e6e45ea439c57f1ea521c63a0859d1ea521be26f88568493062c4244021849205b40108e010882112c6ff4865a5ae06d2431ce4b02da3ce22d2c5a50ba121861d3895690bf1604828485d80be041a42dc19103fa0744781419383c6037a00bc01703251dde00b87768e3b005c38e4115802e0452076c01701d914be00b852e87c3005c1f04623802e188a288c0170a21144e00b85128907005c24143d9802e0f6218bc017062d088e00b822284ef005c13b4073802e01ca137c01704dd066e00b819a8417005c1054113802e044a0abc01702ad089e00b822690b3005c8dd4857802e4e1211cc017047109b600b826c844b005c11241ab802e06aa003c017000d215600b8fc68017005c0054853802e4d82428c01727ad213e00b8dcc909b005ca2d484b802e4c5a424c017281d211600b93589087005c9f44841802e3a6a41bc01724690a8e00b82a2906b005c47c4833802e3572416c0172781130e00b84c29057005c9de4827802e4612176c01705d9209600b930e9047005c4cb481f802e26fa016c0170059206e00b8ff29033005c86d4811802e206a3d5c0170f55203e00b905e8feb005c80547e3802e403206fc01701bd1f6600b8ff4806b005c01a47d7802e3fb2194c32912411eee0e683248f531af472147138e863d4a32bc0170152255c1cd90e5036917963358781075611ec38887132382479a27fc6bd1ea913ee2c783ab07621c4438991c1139911ee19c921488ab167ca3341a3812a068a1edc253259a0102194c11f1dcd0a86398824b802e0ca20e0c8cf0385040e1dc826081ab02b40d6813f0286044484740d3802e04dc9e240c58f464a32036cbd706662daa035c10b02c100968d781608043092c6fe40178042005c012806b0ade0aa2035c1030041009601080d50b465084a144017802e00843d084a512c9008e3329464802f081401087a101a60314036806b002e00941508023038211548378f8b001a1c9c3a28663027607942ca8f6b1c860e9430b927307b6423c2d1821f04fe0e141b2879911fe228c3dd897288ab0a842b6802083830a84010856d0a1a00840e0892312dd07060108f8b0cc61e84837875b0e4e008c15082050b2a3dac72186170d3a1ea40e040238542143401087a10046005ca1687d720de1c9c0f0813f23a90a8601082a102071f6408142a1804250bc01087a10046005c2b7906f0e5207840a082fc838300843d08933125e519449a4103a106456206bc2a10cad00864c2890d09fe040c010407189a6)) (q (ReplayFast.packedGroup 6 0x205a295c98d0292198c0398fae8937249c24d8bcf16de2ec42958bd889371d1c3348bcd1776126c371462596de0ccc510452b972618945de449b96da0d645c840af81d627840f993d9015e05243b389dd01d627840f9823b01ba4f6489380af0ece198c21584250a560b746d6849a8a5703ac0a4873f131a198c52083f70eca25f429582ad01f2120a520c031003e424c35d83e0854f08ec153828693bb26341e483b71056198c11d882301ba4fcc24dc57104c502be16280eb029227141e0849b047617d40f989c5058a03ac206814907920f0489a86630c3652e42508787015e2774748838527b20c640178d59001a282a4eec2a702020b4a493c9270cd22f342c48bae924f2f3c2c48bb08937032406e84ce81d7052433180eb078a10ba08ac33316c103ae0a48663139e052424d8927131a27141e483b7105617bc3b1873f11e21d8c0a485ef0e7e27141e4898d076e08d401a810f210e052424d89270ece15c433184290ec617bc39f89c5079226341db82350de6214401a8117021e045418180ea939f1ecc8f249c58292269e331842e924f17bc3b1898d0cc60fbc81e8235124e0f744114927924e1872075c5b9001a27145428f5d1e6e39247ee803b01d636f24bec5310171126e331814909360b14926833e8937122c24791d0867f03fc26741b7898e06da162c66302921acc19f80c5098e0e2c4be849b09320b1439f914b0bc61f424bec6630d661e8c8a7898d12d5251e3c685088a43137c2ae852087bb1cfc2f891d8867f198c0a486b307ba26349fa89cf067d131689a93bb0d290f864c6866312f90f763b3814907ba0cfc359898d0cc60e2c0b390870942084426283e10ae2251c4bec823109e18624a3c7a5131a198c018810b147e251c19043e1894208440b3838b0cc6263413786b30eca269c4be90cb0fea208c4a383e708490cfe0a486b30e7e2634331833f13c227741e2942b27ea1cac39283e1295127764f0833f07ba1d9c0a489dd0cc6263413786b3147a15c4331842f076e17c4359898d0f4a0e2c6c68a3f03b2241a51fca3910ed28f63b2873f131a198c2f8842f23b2144c39883c91d5245449f084950d2928e62048700940f056c15649e18292277e33191e4936f1fb45d5855b14291fb62aa9338801f17d411d800e8d9f08ec9dd89b6867f0f740a4833f078a05244ee86b30f4a1cfc3f6433f93720e2c3d28663131a09bc359873f0c3233ec39587250bea2734978897d128e0ddc19f8701093210921eec149131a1acc2ba8d1d076e0f7441b814913ba0f7497c85a1190d0f7633181490d660f744c6826f07161b3c1bc89df0d8e507a4efc6b30aea0f2468e876304361eb419149a7a10e042c4d349dd8cc614e24ecd48508cd0f46085813f00b60f424e9d2830511273e2509087026a1fd24e6c72d13990f464c686630c42186c1e8884e92fb0c8c11d93bb059625f24e6c725134d271e3fa85f3054526e64c68663136b507c0db8317241d269e19383250f5a4f62262d3d92776449c4be44b3898a12cc06f4997932e345c2a98a7c932f15642a58a8892ff0eac13249738f66109a49cc5890b1633b2469c361024e0d32312c4d30b5216243a4873505b2173c44c889b11a6221c312912291f30ed44194813a4be2f2a3d5c8f917951946019801f043d06e60e68320829306e40a4865106e226d23cdd24706411bee2c98cea8ca3273432881490cc6131c0db87ab138e24e48434651939a0d9437d86bf02921e940dc8767131a198c4a381b7138e059c250908703a2087c019879b0e8e10244b994691026269c3288bb9143a2f2c2a988ee8ca31d9c39a8667137219444cb8c81172125ce0db87a50ae225cc210887704d60b4488a479b85ba06e44c689cf0a5e1d9c3cd8901179625fc68f8bad26da2f0a4e7c7350cce4dac4dc8b9116ae2f143a3835b060927164af8ef8936b26d44e249cd829226d44e3c1b9138b250433389c196da0ccc50f49b5a41e26d24dfcd1f179526e633386a716ad25e688889b9259e354a37dc6fb0292198c4c6894712f1265e9b5912f132d26e692f91108df7052433186fb0f4a1aac38049b58942421c4bb94830eca26c686e8320934f340c33386911741265e3338bba92ff0464333852914391bee4c681490cc625f416581b9120e1bec4bf8985838e0c824bfc23b226a17fc34a497d8f4a03e4381420384061a5a4bcc37d0e09256e4ad835f06b22d2249cc1e112e51eae4c686630f5624e24bbc2dd0942520c1914973828609042508167043d25be06590ca8d9f1e944c68663101e1b3c06f496b83b6037a4b2c1db101d257e54283330ca9256e5af835b1689255606380cb0b7d254e35586c70e011eae0f1837d0f561c124a6c55b0a9e285a0acc76302b1251e1bc8377120d05661918325046e05644f041b982921e942b981490cc61d8c0dc4945a3fe0c924a0c76700d924e63d187d2926b1d043eb8850924f1ecc2124907896e132c06f48dba83a23fa379c6f3174e153c5d548cf8e121092016c01f00590b1626382c510ef10a493690ca8f77061c1904025804a0c923d4c2dd02c2042c17e478d827a241a29bc59d0e560f64282450f85ca1eea266c28710ee0a2224ed4ad0a090b163d180fd099a37c4a4d42ab8f1e1e2438141d583aa28f42a98c5a83ab152c2ac8a3e82a3164424e41498ece) (q (ReplayFast.packedGroup 6 0xbec1db83c91059328616a9350833708340cd424f85d6093c0fec355258a07f23f4c6ff189608343f44c9f8b1a164453c4b1d8b0e2a3a4feca010a9e27f203dc215078a01ea53fc6831ae921761de885c93272a6c2518a6e8fb70d6c8c543bd8fb6264c1de883693f304e4099884e93474274a438d9a9183255c420801090bb230409d885d0fb5218643087de8c8316546b8414b8c82052c53f485f8e5204aa372c72902560f9c416452b8b2227e2105ce8d1ae614ac372407b9346082c03d872d007d13ee2aa84fa88e7153c239429786be0a5a3e6c54f10bd16de3418b1c8a4314842db41538cf2054a334c35b0cd11ec634f87cc8e331a143d8470d8e6a1c62229c4e108a507a639d92aa81df07a434a406780ce03ba043c593010d0556386815483db16040f642258e860892643c2dd1bd121163c5884480e7023c03941b38d6206ca3d7c73b0f5d32063568ea888171aa4205426f8d0609ba105c9310415212e986884a906f20dc5234c7580ba18d20b1d4792812058a564c35d1591297652e854b0ab2297a52eca5d0aa6333a1f9c7610e5a0fcc4164c6b872a31a602e83d298c7312c74948578e86137c744841b026a215a1f9c3f30cc12cbe2c0858d165d315e247842498a7327c2c4938898a31afc7524a75932629d2626c55b149d312e1e383b50f1a1f5ca464c478a06311c28542b587de1d8426f82b51d7d311e270878c985f2dbc1ac8b9298572dcc1ad8b469823109c21080fb219529ee55b83631699188e3118a7a98031e049204bffa57e4e2a54cca990b1a280a5f6c153263e4c92533ca670aa633920c4c98d078a332c7498189026a13843fa4b0597060cc45104add878a141c71685f30f192b1e0b1947909c647520e3c5a3066905960e381648683136c2d88340866b157c19a47c38e86263433187c307d220b2545c3eb084127e62c789f88cdf19bc68c855915150c5e18b8ac706b62b7255cc53d1571180e3018b0497d32fa4570858f15bd2fa62c8859318a12f865f0832f16dd2f869328c3e97bf2afc2c98b9e97230d7444f4b3980ea2e0a075cd3d01d52c862af8ebe963b0f1467d4b19877e11ba58bc3c700b6142a58ad1df1b36062c12a80de961b1c8c3e1440188020e8a583c66714792b6656c8075170128f650f833117011bee51e86fa92fb1d244be4b0594a6156465040db81b6169c9194af18e5a0b841718aed90463c2a574ca1d06622dfa573cb8f0cce2e4237dc6fb16392b661978b6c95af2b6456b835d18012b661b1835b160d2b2e1b0835f1559271e5588363168d27164e289c6953b168403b4a8d8c462e3a53dcab306c62d2253ac13b0fb60bf41e383b5105929c6538835b06b22f7a538cbed06be30ba525d32918be163c629412b8e5e0b8c0954a4785f60c0409b882c8c3b1874626835b17d1290641680d305f91a463488b9d0b1a2ad251ec5910b1e2c424f4c2fb05fa07446f349e199ae154c53049dd86ea366a18bc36306ba2f82155c2ab23960c5c38549d386ca46a246cc8d9191a164c57a48d98b22163c579412d961a04b20a9c76102a5129e25388d91a4d2736557859316c1271e5568361168927161af8363155d25f63a5874d195d24e62c2858b1aa924be4e98286924f1af432945b78b6e0ada437c74110dd2336466832f26f5234e3c682fc919b48445ae47ad95860d8c5ac46e38b22234a334c36306be2b72311c35d06b62ab230ec35906be2ffa1fcc3f91822160c60f42a7a26a0a9a087c10f0281045e08b832482a30544570858d18bd13be2c5910d08d10b1649c8d050b1e34a20a4c36304c902be0578d2b0b1633ba057c589265901d60a4866300ea02bc16284ef078a15a4749861d09c21ecc4e544ef815e05241d6c6ad13d50b162ca8d71029102be0a486ad075a0b14057814909420854108821907c217c4262908702160434190928906ee3ff4002943c875b05243568149015e1d8c16e866313d2084439f898d0bde188c30c40eb9fa613bc2c78cfe815f0b141d680eb015d0eb60a486ad0759122e1bb8320882b0f445d3855314290f462a58559142d0eb63b689e1029215d402f898d07a2208c3d981490aea26341db882b074a49342f7876300ea1cfc3318851075a043c20a8117046e0c940e487d9100600342148a151426286450b83d50e8e163c2d8906487a326342ba83b700be20ac92685ef0ec61cfc33187ad06460c9c51e892e875b17bc3b1873f131a198c1f780ed046a40f2096cb970b262ada03ac9e10f6601d2075c333075902be5b6866916dd01d616280eb02921cfc4c68663015e151c49383c500ea10ac213848b0c3a0f4416e86e302590f4633183c50c3a0f444e5803314810f4633183c5260a137c221878f0b3a38b41e889cc8c3b1874310872b1199249e37b866902311bde37b8bce921b0f144d346e3888604d44e34189931a198c30e81890a5717cc2fa878c8a271aec28940af815e05241e289c48937036406382d2801f1c94396872b0e7e0ab4085816101b2074c00743ad943e19a451040af829227841d682c501d626342f882a3015e126c10c82110d5a0f84295832089370d9424d811f210d126e3a3849b0cd2287c5e68baf121a2eea24dc49b176114ae085908689372f3c4de8bbc875b052416280eb0cc610bc1e089e10d5a26341db83c9105628f424d852b075a) (ReplayFast.packedGroup 6 0xd0a728c82708dd1186358846099f71a0c67d45ff85ba275c2ff878c9c9f209c2144e4d81b201aa60ec7431d1d28b65168c1c9c971acc341914a9c8f25345118bbf0aa22f4271fcac5174a02545ad4e3d9442128c50941a38d222d4c55e8b9d06c6068a315c62b1e0531a621b80de90b70b7c1aa92c510b508a62a1822908490e4ea4280fb072631a20cdc19b00692ff65c98b89171e2e345fe8b868fb7162c2c48c048e9b1d341988a150fb6282a71dc555142933fe2ad93e487632e245c683b1170d11fe67f847f17a938e62ac8a6098d331a46e582fe9c5f343c3528d6a9c5b0d74693cabf157a2adc27d8ab4895312a45c98b8315862f3c5ea8a2106ba33fc2ad8d269c530cc44f74ac9957a0d745c647bf8f7e0d6c5644e279752462c5e0447f8d4211fa52fcbf90d5232624f0ca5f13c1232e39a88ca9c332f2c55f8e271771349e3a683311b5619ac5104b7389aa4e6a11ec23d23d652ea593cb73066228424fec9fd0ab62c9a3f4c5690fd219d401982e1007d1f761d587dc95e718b46838dab1a4e0d745794d2788f636ac1ae8af49a0f1a9434f8c98807f00fc17d820d11a5297e2ad854f14bd33fe352847e964f154c5934c2d8422108260cce2916b21aa45d14a31827a04d4427942a945b28c42ad854f145928c65188553183125364a68bb70aa6286a607c58115752bb62a58a148913349c2c385911751109e5cb9143176110864278aec81f71084213848901f51f3e5418a770f9e27fa59ace19181e1a846164b2f965e2cd20e0c1c1075133de6838cff1fd233da714c6a30d422d2a713c58d196928a66ca8a289ac304f44374c2398463582712c25303f907fe2c381fe9c474d7c4364263a75e098a6f7cdef155538863a8874f1a9138762d893269a6335346988f9b1ac5386e21e86989c331aa43518d128a7f00d4113810b0a7d18ae0d9805503890d463158ec4837306e41a84e1783561a5270ad45328ae3e62706c74b0e923522705c5eb0c7135866b086a31841004e3c5813d0f1a1abc0094e098d8e381e2fb927098131a943538c089c071ad425e8e01877e51726ffc3ab24a6060a6fec3ab19df33bc0c1412b8e520fbc0954dfb8ec2157c1f7812b08b937261da878c98533724616869f185137e62cd91049bef52142048033073a1042611c6a70d3e308a6f9c563230519d609e8aa28ce719d43394df19e5205b471c4def8d822aa2314c5eb0c6e3e5c30346278c52189c7ba4ded860e3e626f5c7270e4a0e8a2fdc72f0bf5133e39682fc81f703ec2674d0d9a1a379c6b741df8bfa077c6854de98192032c36a43e584aa342a1ccc39907ca0ac26f3c69f0d4a344a079c0f3050d018e0de8062980f16847a94bfd8cd613ea566c6a70d4a2b345fe8bef18120d246034de38afe44145854c178d4e305a6f0ca2b146226f45164ddf8b1227ea686c6a10d3e3432551c7d718c523f639588fd0fad11f623e86a10d4a2a8a022c78502da01126eec2df105a077c6ee46538e6e49aa009c3b90026194a208c6ab08221a4a6eec72d1a1620b22efd0c10bbd376e12c80049bb3403c2114dd38d8245ca248c4910d3537462ac8a669b9b474c2c8858313fd1b962b186e49a1710e426e49738abe0ed41f38426821f1f5c087439587d20e544b94c27955234d42ab8d66981b062c6e64c0b981a1a8c350869f181530366068c270d52342a606c6a50d4e30326e6c37523bd372635186a71add371e1b1835b13ed18d617d830109421b942af86349b87291c10682131481370650986a927c536f621c807c8f8b2eac2d38ba888c7169c231446188c2369a155c7a5055509a63e282691611193e16e8743021e34143274db7894641b242cc7f527ea1e3c7ca42678ec22164330405d80ba099a6d9c0dd01960b4a6d8c3631b5f02549ea438d943e28845088a23071a283a6d3c5f71b4d36b6355870a9b4f3d9445ec8bd0069368673f82b0888f111c6e98eec88bb17dc22e4d9f958a2e145e88bc906922e52431d0dd10c5003e2f7800e9b2b0cc45ba4d2b944634ac5c24d918b2622ca6c7c86302f205c470e4d8da132449c1c24d818f162422130c2611ae61f5a469c82d11a5035e6c0817902da3cbc79d80d71d0136060bc816d1e21001600286949aff03f49ff45df8d2e177c00285fd20651a5e34a86970122092a6bdd463127d35d639489e8936b45f44da497d92fa36aa1a0c35d0681357684d909d07093566018801f0281354e31a83009a8f032406c81e4944f0d745134d4581fa079406c82d29a772ff46038acd180a1fec514403b807600e4000405d80ba017c18040bfa69e02fa2fdc72d074517e639685f90bf6234a695c14d177d34a62f18e4486f72ddc0a68ba6817f35142d880be83af037488b406583ae019406e837a9a0b0bec17e805b2031193e327832699fb16a4360939498eb134c7d1834c98bb31d4180446b8cca17ac2354939909e20ac4eb47a3927233f42c08d048dcf16542858f6b0f46131ca3786e703964242572cc5d15ca160c5704c5d8b22161c62e4d279576160c55b4d1f957a161c5e04d198a6e4b420aac1551b5532d63a5854f1b552bee57d85871969324664892f29a2b1814677c71509e533ae2aa93ea99cb152c23d428b811e022c1454bed8cf22fb266bc08f0116370259acd530b0e2cd2667c58f181124c610a893122ce)))) (q (q (ReplayFast.packedGroup 6 0x2894114c9f308f60452085d40307c615642a3852b098e042c33e83ef03c621da085c7350fb902b62b485950f4e1d9445a852108363a741da813f005e00a4085853f0a2216d40c9404f80b2013c056863b009a2ba2056c04f015a016452a866b17c101a61b09266809f013c0568059119a2ba417d8301100a18ec08f8b270f8611643b38747160a1a7c096806906ba38a4579404f919a0bec397880512120b84631872d0ece18ec18080ad00b21a2462e8d531ab2013c35882290d26126415840ad90be10cc05683011199217e466863b8ece0204402863a84c30f2c13047a985ba217a0e9c1d30f5125f633e8e0887cb17f41f248eb8e8237e23dbc6b314fd13862fe8d0a8207138408147198e321eda0acc2e902b117861b085e090831cdc85a43898ea20e220f4c66703d1008e34f80228abb153447544f78aba13da3d4c7a928ed035602a80d4872f1d441cb448385ce120a32dc54b0d4a1a9c5f14537a802196c39583d90a6e104ca5446c795be5144621448d8d4a1232124c36106b22aca0e2c6b11fce071404e808b0146092441a86dd0e5a092c0c68e368367094c0d9801b003e010439681cf1c6d010602086dd087903c6907903b01e2207a315c36106b227da254c433015a0c0222cc74112f9013602c86670cd6198c25087350c56013434884a9283e1afc3638ae715822e845c086a5299501363318735036e2ce423f8ac317262e445e34007809a1ca439682e30d26150c00384590cc21a2421243db8bee24d401885ed108202b400b43538e82167435887d08493094c1ed8353282e125412449978d62094c6df92c5112a00124bec6b11ed919be2ca87410cdd21c65368b11160e33ca3f6cc2114662b545838c1a8f9f1e9443847c38ac604aa3cdcb550cce2d5a337cc0b0cd31e947a9464b8f8625f22a5cde5182e28da273c76502b6139c99f423383f608ca227c6bf2861111e39589f92951109e8e58ea0862f0c5c33483610c950f8e09693e286ff0b9c11d430f888e34ea02cc25f078a0162117c7350e8e45ca02cc64700b208bc079c7ed280503ae7d79289226a1e6a02cc3e30d5a097c2f891e50d0601641e4918f171e0edc415873f01de03b41bf822f074a191c4ef874719d21dbc46f8a5b089e21ec075842680b30f8c12f83c9231e2e3c1db882b23ca1ab4341822f074a17c432389df0e7e0164079825101da1d1c3b788df10f62c2c52d8bef084e0c3c55c44f598ca316c9978c5e87c7097c8f28683045e0e9432389df0e6a30643a3876f089e2fbc4708be4846708cc002422f84be0f1427a86ad0e7e4bdc2f8825f231e47945c7864713be08bc3e78059108e0f8c2bf82b901de19e439f882323b207543378a5d132e0d6436088cb0d42299c6e8854b14d11f3e3e786ad0e7e211a3e7c73f0d5a17c427a822f25ee097c323921b0afe0e9439a8da11b66472c51283650ed6500c2ac8a21183245cc3e786c109aa2a4a3e7c86d22e621f4360823109e513d612f83c50d5a1cfc97b825f074a17c48c78b8f0c8e277c60388470afe03bc41191d90237500c8cf88df10f63f4c27a811b0f9d301e356873f171e17c41178c070f4e191c4ef87910afe3064617c95b27c5301e603884687c70f8c1464c0786e235fc8e54ae392b650dc5b04a5f95c6297a5c3c3c9076e210a52dcbef185e0d645c3444f91be21ec52d844f17563f4c5e04bef96de2d842278b68970f2e342278b8697cb2d645e38ba306be5032433c40f24ad1c361e2870c889f23943dc88df10ce113a5cdc3a519f52e3e32388cc96971dbc473889d07512b8e35186a117dd11e623c8ae295c32b84a288c44959f4c745b44a2593e61564512836106be2b3a512cbe506c62b824f9c9f306c20d7c4f849f3944a0d8c4f94059836601640e24a5b972e3f4c5cd444f889e070c3b4c42d0d7e38d2323c9310c8d1c3633c927a8c8f097c25080810c8e0edc41b46478942201404087670c761ae41e08f4c8c7718ec72a82fb06021cbc39686350c8d1a5635286a717dd191e08f86230e6a1c343e1812d14b61da43b6866b0c8e1a545bb897f16e91a563c1883f0cc60da41a3917304861afc70386950d56525252dc7c3023e1cd44368b27114a21f452d8b771bfa2dd252dd3e30a8e1cd41988369221e168c94e8a150fbb284c3ee8a1e8c6b0c0409e86348f871a943538b4a8e1b188c39a8b8f12fa2dfc55f889f1785191e3318ae71c122e4a31dc7c31caa296c134870d0bba191c47688810c75296e72a87c305f60b843978c63258e17741348b9514b61cdc5eb4a5ba72623b444e8a5b06d22c0e69f911094b732cc5818a5b19862c1e2a892e8959b1e946034a298d561b1c33e80c492fb2d543548b9e8f8739543e18ae91cae0c0408f897d025a01a639a886d10fa28a41988d9516ee18b40348b78945328546be8a1692fb1a943538a288f8739543a3873505f60b843978c6312fa2ba43488e5706022b3445d813d11be1f0c723876e92fb0bec72a872f05c2318c5748acd0d22395c583897c9caf2c9c3df835d1c5125f6723897c959b1cbc1708c631599395617d82e305c2208c12f463b958a2efc5d9863b144510763638f69083a521c2a1865a89f33d4c27c82a090ab04c416e8743041a034c42a839f0735315e11a933a8933126462b40ef84a203ba729cbd11446155c5d943438e96) (q (ReplayFast.packedGroup 6 0xa6e3a38a0f0ab62d2a149c74726fe1cd446b88d11b563fc43dc855b0a5637ec4a64249a41e0b3c0e4824883ef068c00a86910d4a001c102829303ee2c12149c74726fe1a9439a84a305260cc47148a0b06c636444348dab074a151c14c894d056a287a149c9c70e8e36ac8179411196a151c2ad8299074a293c15a8a5683ef23343a3801526fe1a440038205095207dc1988e29143e282c2f583630ca507de31a8dab0ca6156c2f58a56834723340d181fd0816233400a81a3000e083410981f70d2208142bb84fb0d621d1c35287670e6a235c4688dab0ca63fc441c87b9017a17a42f5829b07620da4149834685371ac43a189ab160a32940e184610d7e0a6c1f9440b919a00540d1800703ee1a44102840b0aee07f616f825303fa3b9a205c6a5205e0eac5d54249916e351c81d88110ce1068e2f288cd002a1a443528735049214fc2f4840b05be3b9c0d4811f06aa05ec0d184fb14f63a0c5a641a38d221a9439a8b5303460d8c71945e5802a349a205c747002a1a443528007040a1cd431188ed0e2e40bc43583ab07622c145a68d271756532c35f840a8a7f001c46680150d22081422086528493233400a81f78e862b320dfc5a9164900560278007040a00543358667160a198c3d38735098e06dc4a98dad0f36192456041078ad21b9a00ac015119a1a9400387350662041c2ca85691c52244458b8593154607dc10682fd1416047c1b19286820f233400381bf002a1b942f28331142a1a9410283ab049218344508ff1042608341028331160a244450b853f020e287a372c12d002a0cc437246ff97222e22372c6a5000e081495d8a148c930ae4138419185be094c71b8041258a00c40c841078e86041a2ffcb1f06ba334a0dfc8cd000e08140df45e58c460b7c4f441bf898e1d0c35581f1145218ec0df857f032a11062ec8622832b1a94329902f0bd60eac5d740158bfe23340038015138e084c22c820d040a1e9c3a18767160a2ddc01185e50ab218b448c8a57020f1b946d340158c921a940038205002a116437f4015800e233432881d101021e9c6ae85ff0d4a081439a946b0a8e1c5c2ca8b05162e041c8e2824b105a121c81783a5045607f434d81950d7e00542208da88e2f1a9437fd02f07562dda363cee703520b7c0fe465b97e20d8c57a45ff919a001c10285fe8c93164c55845ff898e1d0c35581f1145206fc2bf863b0c6a17fa31dd17d242e483c36481e3001518d62ec87be8bff1a94329902f0bd60eac65245d98352216a29fcded243112b610e8006895319f420e4433885a090c34c42498e9633920f4c4ad233d06ce1d584f281e317fc744404d8bee2142003c00700b201342508940809b001c02c8ae8800f001c25080f1138a01340d98248809b12840f44007809a001c027cd951425013625480f10cd62f8402687ac800f10cc31d88050ece12a4078877f009e016456484fb160a001c46488e10a7d15de693835d17f914fe027880515920164484919f0ab6153c29f8635142d14fe7168b88895310cc254863a886703c403480f103d32abc1ae836316be06cc5a240f1886612842bb804f03d210cc250869101e2192403a853f27c601d427d9403129a1d0419a89550d621762324c04f08661284315453f886612842bb804f03d210cc25080f10a7e18ac03a86910e6a4f8c45d88ed0ab6231c435864888171cd4693840b13ca0212324c7351416283451089ef040e02140e1840b04861afc2168e968c572da41998a1a8aef2d841998a128a7f10cc03a804f03d21a4407893e312fa2532078c04f00b211fc078864a8867233431d804d0a7e0164466863b095211fc3b3804f0c7612a434880590e6a4f8c45d855b118e2c14509800785f60b840e185770d7e0ae4358828d050e521c00342c78cfa26d20f4c04f00b20b1c31584a101e211fc348807504b610cc0f4429991fe231c14c92fa88671cd49f188bb0ab6231c47f852b144107a63488b69157a2e745e681e9179d03c622280f1086518ae0278691058e096c02c8767119a14fc254949508fe1d1c39a88bb1b56231c47f855b160a14ae487890b0a56287a29fc04f26fd0b1e02780590e6a217c25080750d22196c9f1886d114a14fc2ad8a0d14160b1c50f453f8ef23e745e6447d866611f2295c6c125f6486491e9243119507a639a88bb118e23b43fe92fb0f8e07a422581a48a4305dc0d24229840e51aa0eac3330c55042e5f487350ede237c57083390d8d013e02c804f0942042c114894100ea1cd40ea833308fe284c4f783610b2623b44368881114a1164a0183ab024e33ba0eac04f0942042c02c8229128201d424685210a56292451d84591282500c1e885e503a914ae24684590a55148602784a100b22504085848d00ea02b429f42299816250403a87350a420ccc5658a0b142627bc51082070b260c7c8189061114a0eac11494028a43302c4a080750a7e02b450687350a422dbc5b08b45155e467c2c988e1063d14fe506852ba80615645b78b610bca0f8a24cc52b0c9227ea114c2070fe2194c1d28717256e1bfa0eac1d517d24f8a085c04f093201d425087a700b2250432d810b04521d042ca8f528a43154c5b242298e8e500c1e8822907c50f461e89402821701d4056810a893345f420dd20f03b6078c1bb80df097206ac90b410ba8061d1c4a0865b0216) (ReplayFast.packedGroup 6 0xacc1a986bd0d3e1ee4037825104921f7c430809d07860ecc207803500220df421b8158849309241a9c94d0673467c46f887b1146500c312874708f61a7c67484790c662d82159c69f129a01d48cf88e50f720acc35e859b077e0a2c2fb806f12be094484a86bf204a24d4053846f074e0a32159c94d12be31cc003859d00ea425435f86b10cee0d4c14680a307b507be30087670d121d8c0f7874305ba084c106908705660ce4098933b0c7e1cc426883a10b3e230442a86bd081e4ff21d0c11f00ea1d9c05e919f11ce227446f887b19d213c42b9433985ba1d0c3b1832f9a0a321c95081110c7e1cc2159c1ef210e083416e87670c021a243b18135267608dc49b863f042608348438c730ec60b743a1878d1b921f5c1d083a283df081430087670d121d8c12d807523da32243a3894d233e237c451887b03de15c4a01903f067211e435e8933065e06642cf80a9056606d40ec81cd001a102c3e8844e88f3500c300847f19d22e748c586070e2a13c41798b6083df18043b386890ec6322419491ed08f207bc471805b123e315c11041ef877e166c35e894d00fe1424203841912be1cac39781ef08de029c37844798e8218043b386890ec6322403a894d233e237c451832923da081423f86070bd211e448f895f11f61cc41b291ff017111e630087670d121d8c03a894d08fe1d1c39b869112be23ec1b2850f0c0509261978b1b0de61cdc12493e305e211e432a874b0c05092637982488c670bc49f1432f8de61af42fb832f04931a7c3a3876f11ce2274124432f96361bcca358477233e237c46e88a3111a3fc4303871507620cba270d4c90d321b449f0446d827e114a1dcc59b09c20ee421c827908d905460a88333193e377c50044f59b9a0ccc572448d8e8e01d43b380bd0ede239c44e88dd1fe2237c43d93e30c6618d427a848d029629247a18c70891b01d4a73848d08ed18ce17886328c6b31ec9158c6e8c6721ec4518f9d0c0e504438a836105e613c458f448da65e0c3223ec60108fa123228dc08f0a35182647c884c8c071dbc470904d08ee21b22f2d08f0bb601fa2bbc6010c1218342f5869f1c5d14fe35784390766375226ec59f014a488a1fac59f014a482a1f9d2b12692317a0c8c01509ba06440f083f483230fcc26e86630cce064226ec3f30f4a233400a874305390fce00a81e107e619ac58243f387e60fd6466801514ea013c9bf84fb26e10fce466801514ea4dfc1f9855b0a7d0fce4668601002a1d1c582869f0cd64dfc2cf876f11be239446e88a3111a1ee47f886af0aee08143068607074a17a438a93fd0762027c1f98b270bca0e6e357859f27fa0e6c21c8dc287e730340d483f307ea13744a58d9a8bcb23349bf801514ea1d345fa8c53115115ee2dc868901b63f922bbc7430b3e441417d8301026e15dc4308c7f0766291a2bbc0811bb915ce5d58bb1174e20845cb44bf88720ecc2fe9336813f12fc04f452b90da4b7c329430da33e23943dc88b111be228c3a385eb1f3a274497d924b0d8218e431b941521f60c321f4c6af086e123c6ea439987d20e62227c6bd0152167c4cc87df04a2093411083c31ca11106209841912ad102e6bb8d8687eb22541f9c6af1f961a4c12a8c68865300cc92e41f799fe38e466841a38816210a034cc150946301200ac0690cd62c14034801503461fac33386010f4a15cc3638ae717024dac5e283491581068e034866b17c201a433380150f4a15cc56c419d9226276a034c19d002a01a42cd87470c021abc466807726fe117c3638b27160a1a7c0d183311c520d2450c41a3a6fe07dc558835d1b5632d4626419d802a01a40b7c7410b361e9c88240698e6e180422781a300d20fcc363816f0dee1a7c0ce8ac9065e155437f8ab6833b1d1c713819d0aaa0c141b48b88833b2af444f8b8c82df113c30180698346113c58d80150d5e1d1c8cf88df11ba239c43d888d1fe22274034819d04921a7c6d58441065225845d58a7b0f8a52c4790923d0d7e2e9c0b78bae86530fd4194444196362aec19788b305be3b9c712852a87eb248426a811f099e0ec2197cabb06ba2e2a194cbc106522b22124cbc71e8a2f3a0cec44f233e239c44e937f21be422c5584069a33e237c446887b16361d1c9ce8acf17c21a7c6d58069065e2abc5b38921033a0fd2034c06916b9068e22780150c021e940d183f3049215cc301852b0d4e110458d87470e6e21b471388a50aee2eac5d78ab706923e749a28b888aef1cdc43688a50e8e155426a8bcd136632847ce453f9c764dfa1f9d39d0aaa2b3a0d1c44f16360054357919f11be239c44e88cd097a09240d1852b11660fca295cb5116a62d34556834921122d220d1cb1b0c0218d496181a289531e9c44b89e8889f00543f588cc883b3f043198f7a8817095c425416f8ec20fbc3a190250cee05bc416846087e723747f888df111a2aec55e94b10b4e1afc8ba82cb07e60ec44d0872d085a15ec10143f389aa2ada1d8d4b1089e268215ac2531b461b747de883483ef2bec2c681f68537347c2c68c0e85270a4c2c0858715a50a4e60f858d15a107de2c08af883472fdc5f88bf50aaa3d1200ac601009e0054333866b0cc62c140c8c41d1479005600a88cd034607dc0038213041a096c9bf86910d4a0924582829305360cc4714891106ba234c59385fd0321))) (q (ReplayFast.packedGroup 6 0x1340ab80bd0ae216e42bd8fe5033a02fa04ec02d0d7a011c250908700b60122016c047002226d4250820d210e016c0168747013a04c4520876709420834843805b05ba1d0c03a86b104964cd41cc80bd0ae21dbc46f88a30146029e3b1839481470b743a193350942081430084c5072615dc47883a51bd502760238767005a00444da8601210e321c08889911ab20b7468284a100b61d0c358804d02ae0ab42b887250726272c4b782b0805b011c00889b509420834102908700b60b743a1946911a604d43eb828b1b921ac403a94e704960a8401683990e8a1b641d1842d01f6151c3b788df114622340518f9d0f460272051c69f0d4a33da04ec5b928d6181c7ce871501b615e47af88fb067a336a024c20d0772234a023c04903c200444da862500921e9c03a809d008e1af4110838513aa076c0f1837106ee028c06f4047808e0b3404e8143002226d431280490f4e01d4a7380a7087e165c7d08d9d021636e47568d8b02b2432a085c25b208a09f46c58d9702e62352053c7a70c02001c0858205065241141e880231b964e644e04047813a500c00889b50c4a1a7c02487a700ea0e144ea81db03c60dc41bb80df0146165c08484c309ea050c21b8fa11116451c6ce8231074a0c4c02340a38c02001c08583290a8e0f446e587d91515027622c8049802226d403a8049013a1af4124409d8c02335c04e80a70022028c3b1888b03b22122024c6b10c02335c0538049002204a405140a7813a08840c08011136a189434f80a300ea029a110c6bd04fe001a0c0c011013a028c30080490302117c003418189be1d043b1832911c609cc1f6822103020cba024c011136a027431282b9014601d44a6919f11ca1ee402486bf299209cc159409d802226d403a8601013a275418682490fbe26648f6832903ea40fc01a824d00be195a186c09d13aa0044051830d025316743b1937307de157c09c83d90cba08d4304409d814600444da8075013a189434f80a7a9ce04a204ec6b101462754186809d000e0a3405385f709be1d048ec846d10a1027630091ed0652238c04e430d8022028c4da86250ec601d44a685f70e8e1dbc46e8ff112be16e47f289950d7e36ec07240a3802226d403a80a3057218944e08749061a03cc3b788e50f721b04024430d814627042f58011136a189415c835300ea1b0402488c71192228c47091e7233e08061d291f11299028e358807506560d4c3ef8011136a146c12487411382189423e8287051a028c1cf850d0eca137c18682010a8e18221a9c011136a01d431289c10d3e0e8407983530a1a0c321d0c011136a18941958007138201d422f839f8d82253419cc95f21290cae00889b50672081403a86010c4a0ca464489c1033a151c4a680f30eca137c2ce849d06550ce600889b506710d4e0a18151002226d403a8767091a02f42b8869f02963bea19cc20500ea180431288e3138206742a3894d0eca03cc3a08ebf09be017c29a432f8bee222c70d432b90563852037c72315b5004603780110ece180412881e108b20c663b1908705ba1d0c19741d58d620e7c2f6406f80de00443d386010ac6075435e859709763a840e581e30b6a335c13ac0df109251820eac06f002218042b181d507de11640f08007065232246e587b3084608ac26484b50d6214644b541d58ece1804128406f8022180418c806f22fa483c0ed81e306ee037c25c86cd242d01be300801106321d8c49987a700ea189434f845907a2467c47287b90d620784085859709760564882872303aa01bc195838506460b3413a81db204610dc6399190865701d48cf88dd1fe21d1c1b283790f2e1afc2f681e3086e206a0eac72323da373c99d410b8d3e1d1c08581d507c50c663b382518d12131c31d4159814e0f0c37a401180221adc0ac874305ba421c17d820d04a245f4907867d0516055c18ac1af0411055e3b282dd05f608348438d591a0a055c84c83268517157c26f82dd05f6016c3a188d31b9209b41f389550e3a432c6ec4251802245f40088075241e0ddc1bc8365120e485c35f894d212d056600880750c0245f4907837706f20d943a382510516500c079847b233e425c47386bf113a485c24f84b302b10a2e1bc83770f4a0b3c35b84df0eca117c2af8907267e1c1c18c8315065614ec1fe91f11642238c0034251a41e0d944a6895f11f505666758b9c80231d9c3008689002205640f7c74305ba1284109820d08c1056630087670d1231cc0f780f302b2189434f8767002218043448075233e23943dc824929ce12fc03782510252110443083c3006a076427341298e8e03cc58d81291b560bc4557835d16bd0926079833883df05643b386010d1200441f7876308be157c26f8335000e15040ae81ef01a216fa0f7d1f1076a0f1c3b1855f07de137c2a0815b0a5d0566312869f0ece0044300868900ea08148f6874702b2500c81f80f3233e11ec46f88a310f6539c23c81290b3e02a4432412981e6467c46f88a30c0e1c542fb86b111ba3fc4446887b28062c6ca3584f108ee0bcc1d8812882b3322419491ed0d120fbc3b1845f0abe137c19a854102ba0274471805b23e208842079491046a16fc8948536813b2c841e3882b10dd00460f784a103de18043b3868900ea189415983530d7a0a2c03a894d0c021d9c344919f11ca18943b1893303de) (q (ReplayFast.packedGroup 6 0x2284451829f1fe2231c91e86e90dd616b4a2741a5a3ae078496d8aee81271ac41c982af040a0a341438093048606943fb8eaa872720a441788390ffa3aac0d28243012640521a9c37705890d2e2dc8336867b0ba49fd43379a7e3be2197c33721b2406a055c2e506e202ac94442038daa080c21e80330bfa376a0d5c6ab01be06ac93c820286574e943cc4313886e3752162d3b126250a5e35780cb086e12c423242938ad6420a13ec6af073210e41d142678b7234fc7f2422183c202b2100c7510b62160c99341ff8e6e1a7c973418b820620cc1e681390a15028e35380a282df1cdc817886d05ea229443e8d1482a31b146278361161102be0578beb06b6313a057c35f06b2300a014c2c5015e00a401140f191b611a2051c2070ca502363608da88117442c3d840478ca60bd41a640299496081c3ed8ccf1825006668493a526ad00463008011008e00ac04780190052022c06180cf043e252407884a11386051404681e1000e24541a580011d8a0b4c63e408d80ea03c402380a3002225243538601003200a404689c3028a03cc94481ff13160544a3540f18022011c30080190056087c250816f0c02004402380190056087c25080470c02004400c802b043e00a40468075061a03c494486a71386262c100813f000e062ca354201808e023494480111316180418689c30d4e01d407893e3040240ba0ffc08b011a167c0da418b8a8e01fa078c0f1066624a42c0892c81e326742c0899a808f0044300804701e21a74353830d05ba421c0f089e9214619bc1df80f481e3011c3d3801100ea18040c582dd210e128410281d1290607fc2a3876b03c227a4078933b21ba1c9c1908f6b06ca0ddc1bc83a50fb218343e988a10b461ef2078c4a10ca203c20ffc0110c02062c16e804703fe18040088047031612840b3821f03f2520c3d3908705ba01d44eb90dd06420d941bb83790fb24f6c3e941ff83c227a20c5c0470f4e004403a87370c0207fc0c585470ed60784512821d061a500c1e880070ab2165c25d810b0bce072c0f185a30b6a037c27a8653264e17a42f586bf138208dca3a41ff808e05be00881e10c0208740b780068317011c008807503c209f402381e103160ccc557858716cd062e023801100ea062c9f181e113e5062e0f0811993de161c50c410b840e2832023c0110ece180402386a70216267c516818b08be156c604410b8022042c023869f0efa18040b384a1238a3ebc0e88075233e237c08c8c870c9624ac0fbc59f0f4a1c4a08cc69f0efa180432592d31255011e08584a10c0200440b391c51f5e520c0e8820500ea1d9c02381ff133e02f40fb876506b625dc1b282210ca608bc2f586bf02320fbc13342218ed608820ffc0110216059c25082050c0247147d7821f03f2011c843811f05ba1cdc42e8293052e156c55e8b8d03fe2f0214bc73706260a5c5008a6103fe2a3a189cdc7144e27c214bc0750e6e194c38a89d713fa4dd44f08a8510150a4e085801110ba011c4a6845f0d21011e08584a10c0200440b3821f03f247147d79483040a421c08f80750e8e467c46f88a310f6181c38a8047052613c45a688a917110a4e03a8220808f01d44518f9d05ba004442e82930f02011a149c07528d62b5c3b194c083171d9c516899f08be152a085c01102161a9c186410b831603cc0858b690316042c1f9801100ea467c9f188e7113a0a5c1ad829305670b945b38c0128050a5e7a28be685273d1462441e9904e14fa085c18b002201d41998293021628ac51793e305e607a2149c3f919d2081c8cf88df11ba228c44682971fe21abc3f8860709da17a438a8a77076229e20c6c20703024ddc114418b8022062c149818d1486180422f84ac831b0a4c0c58011066627cc0c6830d0a8e01d4103818104520e9408f8ebf129906360c68b1d15790a4e0c5801100ea0a4c96a827c85270ccc4f9831305660a4c9f14313957a2a3c2c393e28567042c2c0858d13fd062e00887670b3a062c2a382b3145a137c74e8503093a04cc0088767062628b2159c18b0a8e167403a832b06660d7c1038a19143625342c082b31d390cae2a3859d1486137c74e8503093a04cc189c3b50a5d06363b38581260e117c1ff418b802201d4186802503162d9c5b48581185d062e199835f27c628642c08a1a804b1d0417283711f5e4a240c5818d215644d43b1845d0bee0092186cb450666282a166cae316d10ace08f8228855b081c114427d938a4f8a080c10101be12e416942498d4e1a7c5ac42298e6e14aa110c7811c4e16042c18baa833b1d1c2d4904c83031a9c975410b8d4e0d7c1144047853651aa016c6ab1c2d002e34b8699092a002a008c047005a004401481e108b2321a008c02d008e004435e87e08023042c01680470942421c16e8743002218043d981810eca31ac0f0939902ad060625087b3210e016c16e87430c0206043b18c6b03c2341432792a1064a109411b83790fb10606300815989421ecc84387430d624ecc6438d59132234a44e5410b805a011c04ec4a1041a421c02d8aa2805b011c250908700b61d0c03a802d011e00a404e8141014626641c18ada814725c44b084fb12b90276023802d28d246ca016c047002200b404e89b509420834843805b0146290407dc3b30735028e3b384a1040a421c02d874300ea18046438d590222) (ReplayFast.packedGroup 6 0x5be8eb92da81d70dc447b80ea80a7006c008805316e1024e8ca838480a7014c049816f0d56198c062914b0d9225920b7c09300a6106c04980530022006c0b781e114462ecc0928b5b0d4e06945628591055905be2ca874103e104a6352816e8127006c049801114462f445d98557179216ac99040938036014c008809313721d045118bd116b605dc35381210b1a178404a92d31749024e00d8053002204a490782cf0f4a2f445e4858107220dc45ca835914460d945628121012504a6029801b00221d045118bd116b604a40bbcac50b3a19a2094c1210b1a0d7c35382ac80a7006c008805316e103de2c487510b520a7a029c01b00221cdc5118bdd0d3e014c07b81e1158a04841b08129176616443c1886d0ffe21f40bb82f309e505de2c883a507562e9494f86f4825307840568ac5177e09145ca8341179103de00d801117ba288c5e880f71766155c17440f7803600445e8805317ba096c34f82e70e6e180414680f702ee198ca4a8129066a117c17f4177803600445e88bdd0d3e1cdc22f8ba50b16128c0468bdb038e174207bc01b0022261c4c1836105e20d645628243172a34645ed4053803600445ee869f14460b9c300821d16b6081c1af8177176604941488bd103c2050c5628ecd0b2205e42a68e05177e42f407b90cb00a6000404a8229174a198c9cb949482ef004400d82e702ee07840568bbf03c22b142ca8b5b0c022f7434f8737031a52543b18bc911e60d045ca418d97ba0d7c34f818d0b0e2f220bbc01b00222d6c1af820705ce0a3426f801b00222f745e8869f0e6e18040bb8663292a04a494e908f05ff4b1c2d19303174905de5ee8bd10d3e288c39b908f174a162c8a98229113a05dc1d4428d8036391c14642e785ce151c00d801116e22f7434f82ff1766158c5df84d30dc6078456242ff8ad20b9e2a3801b00220b9c5d98b7114462f745e882e98d3e0ba45ad82ff29ce2e5217fc69f0b1204941ac834d05e713545e442e9840e0d7c14842e78a8e157c146c01b00222dc45ee8bbf17a209145ca80cd0d3e1cdc146424585ca24cc7d783710ec644d40dc40cd8b022f22015c73724dd006e00d802b055e420c2b7801b12a202ac4ac82d906b21e843af8737019a12944b889610b1225a4269814725de26042e4897a819b25c484185470f42030c066877512da25a42c081e524de1a740c2401b8ebe091400d419585ba065484380b5041a1282157c2af210d011e9ad8bab0b062f0200dc0470036420c8d8856d0832104c58d895719d105be1d5816e858b49bc1798c74808f006c023908709420834157c2dd0ebe1e848d884a50cfe02d214fc4d30b9e3e7c44d816b26c5026e1788242808f03a400d804701362da2123cf9b20f22c1a04dc75f028e011c84185470f4212949778b6f16ca2d8c5068b6d09a616a4360809b02d64e52023d0830a8e46c433187a1094a02ac977875f028e091c5db8bcf17562f345c684d30d3e17ac1ac8046848f420c2a387a1094a02ac977875f028e091c14f81250137420c2a387a1094a4bbc8d8875f028e180404d847f18ea2eec5de846b1731026e25281fb0a8e11041018d4706ca026a14fc7371442284450b869f051b0d6493742478e6e2ec45c48baf174e1a7c1ac92e6846744dc38a887484074ee49ab41fb8e9e1d445dd41eba4de4ed4260419585ba04dc0ca82ff03a2079e99d909922120c9406c8160826f0b742509087026e04c48db933a83571cbc17382e9093a1414304813e832b090405ac0b527b248c499d40b5864a0c8c05a806a830f1154605401b8f421d7c300801b05ba12840e89483094a4cea014c1d90051042e3af8d47207646541be818709360c94190867b06fd03a62b69082803746c4343801a817f07641c281dd06ee06aa059c37902ba0c8204dc75f013608ec4c282c4813700bc1738944803702ac4ad92ef003501a62fb889501be124433040299b6600a41be82c480c3284c1d58a14805307748c8401b8f42006c22a90830c0246c42b68029094a302c2a3866300c21cdc0ca806880c3180460587370ef2018404d820724de2d9204dcb4f16ae2d341478b5880d32e74030d26f1731010e0858a0a80374bbc00d401d8a463f6200dd0830c0246c42b681430826107c3d084a5043a010c00e801b00c21d7c143933b0e5a026c35780b080873514841856d0f42129439e87370086092c04d869d01f2378c1b28069029608c43a78dd280d31e8430091b1094a010c125809b01f20de40f280e1210647fc1b286af01661cf42b68de30d3a050c20f8419015608742a3875f000202fc0f382e705424cec26881fb051a03a40348ec50fce3b1a034c601043a1de42d7834d00d102fe1b280b30286180410e8ffd051a03a405f8e0502da3ad205fc1430c0208743bc85af00d225fc69d409b8ebe026c17382332675026e05582871bb603641a94043a362420c30084070826107c20c856d0f421294055821d0a8e1d7c39e802f00620ba414393b106ee0de47fe903b01be204407080430296375c11887851d5a3852021c6d50286180410e80431c0a3b247618e311d9d010e300821d0286000402185c10b5e0a7c3c786d5040610fc04d87cb224a07ac76c863d017d07ae0f58f73048d0a7e882843d061d0a36300821d1bc2042c1a842879a8e08ea121c77f0cca3e7436094531f32))))) (q (q (q (ReplayFast.packedGroup 6 0x49345ee8a2317b6261c2ab8291257a245c3a786c124320814025871509ae13640338d890cc618e2012c227004a006c0088bd704de0b0c0668cf0845300445eb4227804a1e9400d801117ae2efc5e8868304de1acc06680bd2532029e43d80a6819b4be42db942b102e1c940f3402580362f4411280cd004908965ee86a316b5009611380250449089e12280ae844b48744768881014f2efc5118b7123e62eca012c0a7015e0b947d783710372009447b9134814f00445eb83ad17ba2efc5ed80a716e107c670681f10d461a2c6a5854f209907c670687351b5622ec65a8d4b053235220f5c5f1000907262558143066d071e346868f27a1064e1d2842e830f418c49041758e9e4d5a0b0c0111281042e2d480ab8b9a3dfc91e40a78e764b9a04ec60f088d014e0f984c48053186430d805f01d9006e977875f028e46c434280e90156014c8418011030e18742b38029002200643d0838506ca26fc00d4053a3621a1484180110ada159c04e836500a502763d0810b0709014e5b58abf17962ee48e78bac803738844bc40198e721cec63040118032006c0088988803300640f08161014e006402982dd02ea421c2508213041a089c04e8d051be505d60b080a70032014c16e860113d20b7442b41618032078405387630032014c16e86010942059c84387a7090e04dc11b823529062a8c18c8d050df20de43ec8d590ec6225c3278dcb0849043e3a182dd0e62059c0879086814f006402980a702b31d9416e84a10f4e363405983270646078468283770b2a279c0c94157a786177a07dc55d1765029e00c80530036029c0f0805305ba006c30089e9095209440ac40a78f4e12846c690871362074ca1183df06f20ddc3ec848702ce18042b48aa30fa63a4c84781f504c652440ba8688806f04d46b0401980a618042508037017e01243008053094200dc05f908705ba006c0088019136226e41b2837103a2029c07d8137a1ba4a8207dc7370c0203ea053c053210e180425080bf13620de41b8801b00220c0ca3487b303a615c405e80a681f74e944dc826901f62ccc58140bf8f4a520c1638d8c80931d9484382dd0e860c8c02480bf0d6e0c5205fc0b30eca47d42508167043e47140fc87a50d5602fc1688e1680930b743b2832702b61e9484381670e8613e46824019806e014c843816709420b7400d80110c02006433e82c700d246dc07d8048803300dc3d2805309421ecc843801b00220c0c6c6801928d204c40ec938f0ae202f40b08371014f16e469f81971c923cdc7ae816d065d0066250908705ba1804053869d0efa1a9407d82cf241e08346a3903b039220441448365016a241c3a292170d1e34fc00c8b2d017a080c5e840198032342467c855114e503ee4f490a31c061772053c7a5094236343d98205210e0b743a1873700920b3c90786b7041a09146a3903b0392204486e8209051202d4483857f242e1afc34780a7017a2f4414681ea814f1d14701803f1b9237ac1ea862915520084688404989420814843816705ba180410f91c503a227a485181f91f5e380c13492c7038d00f6334817509fa1404115403780a6421c0b382dd00361d0c0088601007a012401b8663292a08e403483ef27de08d46d340698ec651a425082dd0e8615c409b83951b8501263008c291bce03ec6e1403780a600f4008801b28d2059c25082dd0e86012401b80a702ae07c40248053007a006c00894690c0200dc05381570eca12840b391b7238a25dc059837703ba01a20abc76500a6421c09884a102ce0b743a18157041a089c150415780a6128410281670036004430091b712ee47d41b2864506b62e52053d087023e1284102816705ba1d0c39b86010ca6235c2f487110e2a17ac7f880a702ae07c61068da682af1d940b384a1236e25dc4e99474814f309c1a68d348093014c843803d026251a400d84a105ba1d0c00886010ae202f401b804902ae370c0f88763014e4cec0eac64303a907c6a3480bd0ae21a24133415780a651a400d80bd0ae2128410281670022180409b91c50ec63ebc34481f11f4e0d6c19d8644806f51a401b4049a10e04c4a34811f094208140b387370ca621b446b87110e2a17ac4438ff1069a34b469a8d1b225e16a4112836506d500f600d8053210e059c3a18601007a52540248c871ab2044402640498c0252543b18663210e059c16e813500924cec11a87d7044901262fc908705160fbc3ca403d80a6421c0b3801b0022012445c928902ae00f434f8aab1ad2338c5a18d370b66357a0abc053210e059c02488b92512321c0888d5905ba18044f4801b0e860044114804d02ad08a605e81f106ba2cec5048b2301ee2caa0f8c0bd19be299466a80f719b100f616e9087048200f408f84a1040a059c3a194110ca622642f4871501da00f405e834d150234b45918b071a35012600d8053210e059c250801103e208341458245053e0124599822880931a740248de6853f006c008828d958a0d745ca422982ce128410687d7210e04d410282dd0ca617a40e386b1044a13120f8c053210e04d400d84a1040a059c16e80110c02087c8db91c5185207e47d782691666071ea088653113217ac4eb933b0ec62aa46b38b41160e3542029c01b00222624029418d8b120b120bbc2d90ea216340bf84db20d6451435f888f112622fc41f85e91239) (ReplayFast.packedGroup 6 0x2ee45d6847f058a49bc07b8a4480770044074806c804b44d49ec834e8003002405780010d0626d2000c009015e1aec000811b015e00042f7802500121aec39f921b0aea085c1db80ec8003002405786bb000217d410780ef02dd000601280af00121aec05081c901d6208c0738b0b06ce1d948fa825f042e064c01a9337085a0f9c272861907c205840a180b3031e143439f825b02ae10ec2df826d0a8a151c20c841f003a351c0f288110daa0384031815d00760004775403b829612ac0e08114800300047708efd1c1e3b047798083052a12040de803b22d105760a1921d02ba12ac0d28ee91dc6000432c8ee4834b05443c984c106de072c77840638286069411080631dd508860a584ab0382500c8348a6a80c700047708efd1c1e3b0477982950902018a0d2cdef02bb189436089c0814300940578009078249340b781a503261cfc07684e5266e0f9c21a80a104421c740ae826c84431aec1e0924d02de06940c98619083205a411040a181420a1c05981e481db20ac07641938e7e1cac2f9819282bb05742df4221834a1aec0df80eb006a213c1dd843927960fc4158411b841e486a012c0e7015e00941888b1b00121aec2ba83a50235080603a882b006a02e407d8fac8397112436d8d1280972e945ee86a10095072689a823b01920b2449741bf9b1a0a9a0d5c5a7037d069610b83cf04bd046e05e85710b72072403a811a804b02bc0a780e7017a009403a862513821b0419c414f8d0a46c2073c009015e039ca1d84df0e7e110c1e2816f034a053c0c941a5842e097a0c9c7651056281c01a415b82b603ac288823a82df1aec2fa820f0c3d03d61e28ea70a06003c4f685da81cf03d40b08009015e50ec07341618c562f42073c009015e039c6a3903b0daa0f142f88e350cee097c15d948504c21ecc19f842281cf03d414d800901f6045c6a3903b0daa02bc35d8547078a4d5c0b08365085e039c3dd4161878a151c07d81171a8e40ec36a86bb0be219dc15d84c511fa05843c483810a1241041904161870a23ac1b2869126ad045e3a38751177d03ee4af8d3e81eb1c64057c011179602bc008806d0022420c4f18bad0a8e03cc5e140af815e00449ae806c815f004407a807517962ee42a78b2f015d03d611480112106151c2b684a713c62eb45e588131a723e4a079cf4520f22482075c765067902e608b8730815b128c0854025817a050c2b884ab0695006e6b18d4d167a2a946b78d6d160e3dfc9974009803607840088025128202e400d80eb000e2714186807501ea03cc07d8547015a1a0c2638e4b0716050c004887701660fac40740fb8e8e36ac0b086a916c103ce07a8011128201d43db868307a2064c08d40eb802200944a082c3017300940798007102e0c3431286a30e8e00444a080750e6a006c075831701ea36ac2a380fb0202270405c83ef18a219b2080c7471b56151c39a88bb11fe1b04046923d2432232c24f85a306ca0ae421340fb8a8e001c1e8859519962c5c09f40f5939a0ccc08c40f38036165c008802512821cfc35c8846818b12ec2cb85690fa6072c14b85c28163134c2d882010ed2401a012c01b03c20092025cb71158a1b8c5d940258162009400d804b0ac6493433c80b9096a320473f842e8173054c11a867907de1cfc9b7926d1246208a025c0b10ec600940258d1d2596205c13793dd1045012e058801b0096069401280f30b2a332c2b481ab0e1a453409b40b18096006c05c8221028612ac5ad8025018a02c40008ac5012a2e92062c6b9078203d4957805704bd02e6012804b0036069405c80f30d66076c0f18e4b0596033408085e301d61a0c43b8df7018903ce1128a23177e03ec56240cd8d661cfc3e840b98036076c01287a701720ddc1e28ccb0ad21f6474984870fa6424421140b983b60f146658e9300d602e2025c7f30035009600d80110fe62f5a00dc01b01e603342c4804b004a15543b280750022250439f826f233e237c43d83af0a490586199835f1b8103360669403004903ce31580248097006c066802500ea0c3407986250d46467c9f1835f00950336012845f02c235c422180590b3a053c02d8817127102be0ce8bb880970d6c1598b5e8037009403a801b00222504315894d233e237c473887b113a012c31287a50d0609bc359838b0586033402c94030ae2424c2c483af1f7e28fc24f8cea8097253403a919f11ba3fc447287b90e8e18ac186801112821a8c025918b1b56500c1e280af00e62702057d2fb0b8e48f2025c30d0d46253403a919f11ba3fc446f862b0022250439a835f009627043b1924d12660b32039c679085d012e9978b64804b006c5e8816f009600943b2801b00222f5c5ad868304460b0c1138c59046e02bc7d783dd00e508de3548c67240e487463c85a70ba5089e5ad8bb3044e1aa45d2422786be1cec34188ed1122089c54b9237085a3202113c73b11da22041488557122e08145cd42238e7e16dc26f84430abe205c814822282df006c5e8857f004a006c008858917ae35c45d9404b80362f4400d8b7100362d6c1af816f1766012c59a82291446155c148812504ca08141d2825e82df006c0258b350e76009411483c51ae247c43c7816f13d6235c7f8806797ba2f6c9728bc88097006c112801b004a08a45ad835f08be2ecc181873b11ae22ac7f888ed1102)) (q (ReplayFast.packedGroup 6 0xa8a004c009000a000425080bf00910026002876500020b743a184a102ce421c839868902b2002405980eb064e0c8c1bb800f190e0a842988523003231ac608401983ba432c727400f8eca1d0c26f90290515002689a8d8d224e07cca418787050e06b41444005800a000416e9087026e08d40048131001e19e4411842e801f001400082dd210e04dc11a800925de034c250948303c207540344009800a000416e9087026e08d43b18009001e043a004c001210e047c00292ef0022006c00082dd000a421c09b82350ec617e40874005804a002403a8001000a128416e90870262079c3af8745023e016ca348011185a07dc5d6801d03c21eac00c40258002001425082dd210e04c40f38725007600a410880250d5a00f201dc001000a1284843811f00120b7409881e70e8a01d4a34875f003a1dbc46f887b00222eb44908bc280130014000946909420b74843813103ce1d7c00e811f00b6004400487a5185a36340ec90ab06ca0784399401d83c202f2004c001000a51a484384a105ba04c40f387270e4a1d7c0048837042200740f08cf100950076098882304f9002625082dd210e04c40f3875f023e51a400881e10011001600286ad009a0004002801d0076084401485f1004a00f2026c01d000200ec002821100521acc1c587a51b1a26c41bc83711ffa003c70b402585ba0dc401281b8807b00f47268dda80972e945ee8bdb177e02b45e8403d9bb6014c245403b89420002014c21509410076843800080372f5c03a8bb9157e2f5c5d68591245100266b18d6d1a6235346b78fa510f100160009087023e059c25082dd002200143d387f31b1a26c43d981d3064e1d1400489e91ab212a412886fb07a626d44e594950a8e2f5c5d680198ede34e489c40098002128400287a71b1a421c4d881d306ee0de43ec83df06e20d943f981670022165455185690fa63914106908f0b461a745468bdf221e2f5a002c001210e047c2508011000a083415780090032483c1b28bb9179626f45d64019a92a129c00d8bad24522ee2004c001210e0b742508005041a02d43a28011055e091408f8009241e26e41b28813065623fc48087f911c2006459e8ce1033e356a00ccbff0edd002600084a1210e001410682af05ba02d401f80091b921d1434480111a06351c86e8487207608ec19f832108560d942a382031795002635e83b8800b1284843816705ba1d0c008821f13d2074432891c503f203a40f38faf0e4e2a3400480050f6600f2002cd0318160012004ca8d0b36423c4038547292a006c8cf88e7113a1fb4004877d03e2308a004d4951c310016a4a801b17fe4f8a000c001001200443f9800500da1cfc35d801d0012000400887f300da1cfc35d80050ac61e9c33c801902de06fc07585f10c3e085c3d9803509ca0f9c13685d70845006600880010fe601b433c800501060022002c00103c2002400880010fe601b439f86bb00324fb424180050aea49342f783c9076e208c3b1888b009a02e427081e3103d00160048019002200043f9806d0d761cfc00286210c321ecc2f988470bc6272a002c00900021e9c00887f300da00649f686bb037e120c4da802902861cfc122882323ca184c4788727000a0de418e811c800b004403686bb0009006600080110fe601b400486bb0052091400c825f0012000400887f300da1aec1228029003200ec30887b300960ddc1bc87d9084619e4a4286830732102471a404b80221fcc03686bb0cf21a0c3d38611000b0e14164827300090066341921d0c2e0f04003801917ba2e945df8d0102a22ecc2a686a101622a5a01dc7f3002201b435d873f100500a62ca856901e9006630b80071a4a012a000c0630012006435d873f000200769f68483003a17bc014401da7da1aec00e86210c32085c0c9401d87920edc0ad882280030024000801900c600ec04e867904be0284308821702de47c4341866302c21d9467480a7016603ac8fa8035032e13941f3933700d610b400e907104d9007639f8547003a085c0a286bb015e1e240da827901521afca1e40a981aa175444d88e1233e02a206ace3d01aa500c834833316cd03565ee84a3174902be0ab838481532e940e08bdc814f002400c809d0cf205bc36740a18d7602a42cf925b095e07647288849049a266204ec0190cf2002403180838d76183c30b80ef0d760a9c075882280d713949e590710a89018e01d800900321aec39f816100c61d8c2f7921b0aea19e4a1d924d0a26083c10b83b7090602f405c820106ca03ec6748f85177d018e004803b00321aec000808300d6027405089cf022e1aec39f8062814302f40b08075177e33c42d485cf014e226204ec3c5088e1862035c01900d61ecc20b825e80d7198c00480010032020c01d81170d761cfc035806380c608240d7809c80c715c405e86bb0e7e066412d8063070606c47d880fb0b72392477c8eb102e623a2031c57103b2045c8e5806301aa027605e857102c203ec2dc8ce91c923be4826894e80c7018c144406b8002076400480190d76167404e83c5057605bc00b8185035a01ac1c083830dde0c82041c1dd03b21aec39f925b095e09d42cf80a903b20e043e8899900c744d419081cd00d606d201dc14f00330064008907300d900660008009002200ec036801100321d7c0a391b12106151c22087ab1796) (q (ReplayFast.packedGroup 6 0x43b08e0707de1b4c586865d28960bea006c53900da017c000802701020074041800d0fc6052c0a980710c160334578807c819b017c0368083001a000400e802701021f8c038860b23ca084410c814b02a60bf403e86b3084204c454e407d8002297c5c28b811b6e2e0a038d1e50422157c56e400d80da017c000802701020224012801d2726058c03e85a9001a15441de83c526ae0d94038813d026a213ca1586190f0e03e424d809280e30bf418082e310b1003603e80010c1615c4038811f0602003410c83d6810700040278c9a80e30004041937100e22d1a041c00117f632a4038c6a901ee01c203ec00116f101b602f8001004e0204044801d128624fc3d08f8b0e323e3c6bd87290e4a151c102821904220bf408f872100fa1acc03b84211e160aac09883a5081a0ae494886bf00da020c5f98c9d15ee1aa40a44083a53200ec40e8af50cb636bc5f8407d823e000452f80ad18ea2de202fc089004a04ac02f8011128624fc7c587191f1e1c942a3840d1e16056a02fc01102560224012801d000224fc3d08f8b0e323e3c392854702be26d45878f0b25223d3c102805f074a0edc35f881702ba03341be9205104a29c403680830d5201f20afcf8b0a8e3e3c38c894302560224012815b8002056c05680f702be30d2056cc8d194e32940568c9c82b700040ad816702be2dda0b3cc3111ea30fa0afc00101a62de20adc7390e7630ca095c6b907821864392893f0021034e2ab85a9210247ca050c92523e5025607b926e81130074023858d0b02022404a809d8ada3e2a04ac581000232f2044c02500021d9c19981610322039c00083bd186d01762b08356804b0004507401d803a001c4618a22803b001c0f080010e6a1d9c00a87a7003a039c3a38815004e191c0278081040a3574108929704322a8c9b88499004a38a4505809d06c6025435480850572526447680eb070a392c47f87fd023e0d94510879924323b9c0d0822f057a1b7c508817d090a022474a40258002001c507401d8ece056c003c0250aca001c008c001119a0282003c0250002158c00382fd06020b8c3d9800d03b6057a003c0250aca158c3a187a703c2000400387b300b6059c6c7898d03b6078c02e884500220adc32088b508be25cc33a84f7003a1c22008c161000222e40088331164e4dc43b687fb16f500465e48bb300222e5202ec0dd01a500463fd817f02e205e470840078aca158c0f0874300020bec40291e50e521cb417087a90256242433a83e700ba1224008864d0856127c26384bb292a001c686828d17b602345ee41678002430a012c02511860784000816f02c22e140b38bbe804b230c0f080250002058c0b787a70ad205a4243818510c626340f187e925c603146958e3f02e506163d3817102f205a44c487e9214637d40628e3e804b05bc4618025065a2dc20b9cac71d0100960b788c3000200920b7c001119a05cc19881e111860584000816f02462dda0b9c33103c2000400a813716fe2de42a985950ad23a9c0c4848710c505be46181e102c2000439a801526e22dfc2c88815004e2dd45a389c701d505a69ef948c82cf2ecc7a085b1179105860b08331158905860008ab082bb00045a3415b800235e2026c74b0796269c3e6804d093e10b482a41598b4610c2070c0010f4a0b3c070921682af1a0449f87250581018e7a790450d663c2c9a1839d00c5054690c94190dd5052e8f281f3029600045f6414ba3ca00048f541418286050402d8804827f24c41694111828604fc0888502828b00045c241378002233208ec7a11b8a24fa08dc7a10d0a43a208bc7f50c8d045655b8b6302422852087d3c3125d03ee2c0838681eb1d4c1b4830481e7128ca0940ef9b0a48b2076c835034503ae04a86a9250903a63af907325de03a40ca40e780022ba2070c1db115a0e1206ac5a924c611a2069c7d907d6158c21440bf82721f5a05ed43d1c6a150c38f40b98d821d4c7f888ab24320c1c70540b58eb64c02059c5f12442094c6de82ed056902c62d39356815f155c07940a9842a191a053c6ab04a60b3c2228671099a47b4194805703f20bac13b86dd056a10f2050cb8527562dc204eca2313de282c509873504e1022e1848e72810730e4619803b186901f639d84ef05223272036cc8f192603c4646406b8f0e05a2034c0010321014e00080148037006c35a84bd09ba0b0c8e2401b80a608748e2805b003e07d400d825901ba10f426784108037014c00d406394721092029c68303ea023c2178063099612dc029881f170d014e34187a500a5018e341842f03ea023c0318b872182071c38240638d061acc04792950d92197c3c488190e15014e0fa825921821b2c3558702809b153c91d404b8d3e388a024c08b247900f61e0825f0be20b0492686b9056201f471a80cb095e0fa423380571e7900ee2a485a90b123e0c23440378ad201fa014c4bb163100966208001065a2e1200ec5330a5a40a200dc1a9043900663cf889680231cdc39c8bac801f2df40a68bb680131064233400586c206aa000c001231e00444ba800180120014000800f0bde0a8c250400f801e000400481ef0009003e0008009000a0b74843803707de4bbc0b384a10eca004460e948312ee27a4395926906ca078432e86bf0cc628745eb8529212d00260008009000a12840b382110326) (ReplayFast.packedGroup 6 0x222408f808705fa0b5438d40af89a621fc43c88a71106147428f85a30b522f3c2b788c308623c443318685174618c40c18bd4810f021c3888583015e2ef40a684050b622214050887b16de3d0c3d092ef023e0bf45ec87290bd61dcc3428bd4815f41cc043c33117b902160428433010d020e1e5859b0fae251a035c3bf08be12ec06290a300d501d61a1830911f5004e09d801280cf0d8c03340638f62228c46388a11fe21a7c3609219012e48f41b686ea8007000c2b68a228007000c031807380022c12031c06300ea24343e7807280ef01d40c84073802a2872031c0690abe018c2de8a8680c71e943e7806900e615a42af85470e961dbc473889d01061acc34185b725f20f14031849f026e01dc2bf8a850b99020e3a5876f11be1cd454c8a0325a629b42d492f5209e026435f849f242e28ca039c5690ada020a001c5690ada020c00183c50a8e1d1c057876f11ba3fc4039855f085e19e450b932f14de0134549400380d2151c3a380af0ede23747f888df111a01cc2af8a6d150e4bd499786bf1542000c2168a90815f19ac4868a1c80e7151c03980af0cd62872057c747169501ce3508547094641b42c5855f078a269c82785a900e62a22055c68511850226341801c80cf164c354886c80bf2d745a3820716fd010e0218a1c804f20d41a7401f8ea2134c8da400780be00440008b850ea6007c5ee8007241e0d940138a7503c2394c5e48bd1008e02c2013d20f00021b1c45b84c701c1001e013805f0022019c044801100be009c000801f17ba019c0b08bd716b61a9c39b8b850ea60b6c05580070cc619f45e48bdb02fe17ac960883d114a22fc30284d5074a041c5d940ab97a20d245e4406797ae2d6c3538737000202aa00fc02700be2f5c39b800100221a7c00f8b5b00ce02ae0558b9506b607845c28bd101ea2f22055c85d176626243a188051dce4bdc0e8811f00b62f4472991c504961a6421684631791019e00f805f0022058403380898bb22e52033cb5b06c62f5c34f8737000202245c2401f80be2f5c34f873700022e1400f816100ce2e54146808880cf007c0fe8010803f017c5eb869f004e1cdc4c48001170a00443a18dc314ea00cc018801f1766019c5ca82df100a4bdc1028bd1008e394ca2f809517b622f45df4067802229d45d989891b86017c5eb869f0e6e00045c2874306d24ecc5e880471ca602545df84bf174a0eac0778bc8804f00443a187870f1e3e843c780110e86009c3348bdc804f2d6c34e805f17ae004401386630d5e2e940338b9506b602ac42e8bb3075607845d980471ca608ca055cb5b06b6017c5eb873700022e140b08089913e2f22033c0110002017c5ad80270cc61abc5d286d70d1217dc34e898905be20144d181a90ca2366c4ee836506e6019c35f94750d362efc2168c25011223fc8978bd10fb207848fd89e88113004416f805f03520d540bd888d0afa2f22033c001170a1d4c02f8bd7057e1e5c25188ff17a236440f08160804f2d6c02f8bd70e6e00045c28011000e019c5ca835b01122f6c03e80270d5e391c47a8ba480cf01f40038001170a1d4c02f8bd700222014773820500b6517c8e28bdb1b360d9401386af1c8e2efc5d285a90b1603ca02fc6ad002224c43a1805f000e1e9c33186830cf22f745ed874f0d822d6c1128bc9013a2ecc2c192f702c20d8c033409d8b2a3912033c7392932263c8b9405f97a20044033858d00be011a033c011126202745ee8067087e1a8425180af16b602ac0b08e3f06c6454c7c687fd0a4102ae0088931000202745ee80670946020442e88371ca60edc2ba8bdb0156169c5e440af8e7202745ee8067094610fc0088931176629d44f583c51c7e2f6c7a686c1252e36646c9848f1a8e1b52033c001013a2f7403387390e1e2e945d9924d08be2f6c7238d2b19fa2efa033c06700220004498808116b62e941b1835b02c22e5441b8c0d07ca07a2033c09d002224c41128ba51176493447f8066813b0044000893101021a0c578919d05fa0864616811f026a2ecc0578bc881130da435386c128be199490c80b911fe231441d86eb04ba0d1a03ec00d003a01f4041833117a1020e000937f153d01f6006807d065a007450d407d80fa00745b4407d803a286c006801d127e3e2c83987290a8e15b45db82fd008e2eac08f8f4310f2220c2028bc0804b00049bf400d803a00045be8071127e1d740008b79004a02240388f8b0a8e003403e87370ada020c000809516ed020e04180711f1615b400080250112003403e893f0e5202744da86951ea227a204ec69f013700045c14083804a0224006807100fa24fc3ae87a10002020c34f809d136a026c658409d8d4e057204dc69f000226d46838c3f124e034c6534083804a0224038893f0eba250c0008083187a32bc069809d1949020e0128089001a01c403e87371f1624fc3ae8001010630d404d88ed110215b464e8125127a32aa04dc001135a26bc1af809b17e626d46584083804a0224006807100fa1cdc7c585470002020c04a8c3313522694937835f01362fc44da8ca681070274038407d9f1624fc3ae8001195a01f461d80d30ada328a03ec001127e1d746568943198a3e2c2a387290f420bf42b6811f19463e6c01d8c7510f61b0434e9299198d01c60068001028a01b60c880e680bf29d40b040278bee)))) (q (q (ReplayFast.packedGroup 6 0x1e0c4188001141e0b5c17b811f08a236d2034c0671446286435e804d13de012c50680410026287448894c524aa285450d84d50002283c16b83490ea6284405380870b7601a2026c06708aa288a025c0671446013422a804a80d34bbc50f404d809a284a029c67f143d0136037804d010e012c0098a1d00ba41cc9778a751436285c50f828f14290136037804b0f3a01342cc8712809b051c50d804b0082004c50e87370e8a1d743af8f51142e283c50985a90d4a162c888838906ca28440d48d9a8097004c50e8053009a012c0098687127e26d46ba404d8096373450a80410026287439b80870d3e01340348a1b20e6285c2a4926e80d3021c02e804c80a7014c511405d8f4e004c50e92ef0ade287c15482050045012e08c804b009b0134511404b8006004c50e805d00961a1c33f872f010e287c84780971425012e001805d26a2012a02ec0410026287402e82a50d863fbc50b8a1b010e07fc50f404b8082004c50e87370d0e19fc043804b143d01360098053143901060098a1d00d20104509804d142a000c0098a1d20e6285c9778f8b143e1a1c0774041809a285400180411222166c1df807f0f6a311c4f7835d06c628441278a0a809b01040098a1d09d201343318077144602649778a1f127e1994394808703ee26e44f44099809a01dc5118013143a026450f8665010e3fe450b866300821e043bf80ab14160d6c5088f8b11863b9c2a38a1b023e31d2055c013143a026450f804d00ee288c33280871ff2285c331879d09d201843c086b7036e13a450d80f30a924de204cc04d00ee4bbc5114077802601dc50e406980d2288a026c04d00df288c033c01300d22872026c4e900821dfc0098a1d20e61e8407492ef142e283c50f81fb09a617ac0268a1106b60d7416d8a0b13de1dec420820500c201bc17d404d802628742f584d300823b9c08f8fa30162286c3f58a128083013450d8a0d06b228441af8a0b06c227bc0098a1d121e244448580110e7a1e8414e81c5014e08141948087008217dc1218a1e809b28341b094ea8027013400980671446026450680a914160d8ca754099809a004c1b0835f13de282c3d385990635013604c80671446013450b801301121714488800100fa04dc33c8647043208441c68aa315d902660338a23002602242e2873f122201f409b864701523b9c40a82110c2a306433a92f709120262033c0ab002501360098641142a0d9c02680671426163c04cca230026022404385c500fa198c33c8101143d019e00986b906ce288c3f08136809b288c0098089010e1a8c50580a90021004e0098685009a004c3d087730e4a1c82026c0b50dae286c71e80990a8e0134023801300ce285c08580d5143e1afc21783fb247102d600980871436026404d932b142d02660268047142a004c50d8099010e1acc8c0879d0d02285c3b884d30a921c9494c861910f63d6a04cc013013202d436b8a1b1c7a013450a8067142e1524023810b143d0266376801280cf0d9c009404d8e32004e50d8911009a019c72384431ae21e3c50c89eb143e169c0088013146223fc91e808680cf01345118747026e004c48692148027013450d8a230e6a244432380a90422086450587d710ba27bc04c806714260f2c0098fd480cf282c4888099142601460ef8082809b288c0288059142626dc0238a1b0e6a24440008137015208440268a0b142e1aa45f68a1f00ce2bc405c82fd023e04c44f7836301d5019e0438e3d20d9014651189b7142a286c0008137249a0b0c1c69089143101365118a1b0a1a391c026804700a20f044d3819c80a3286c511804d0e6a2444509805900a20e9430b83b701e621f409b8071106e02a471480671415014651180591426143450d804d0ae21d2c72389a70ede237c473887b113a03cc0288821010d014696586831e1617cc4e590bd00a23acc865844b09963f7a026c003078a243450c87cd08e6013424f8e3d07aa4ad2079ca1b142a011c26991f6812f1b5c0778a17012e03cc50d40978dae10fc71e80970dae03bc50b83a525fa1e2425240f38f3e1dd2077c087143203162c284db0b62116c91e88ff114622343ea87b08137021c34086b30a8e1e747b3871902ae011c04d8d7b1b02081405c8215042208643b9811d0062290439280c50a2e0ae41d2840d0e021afc94c80f1103a2e5c5a68db1156d026e9778f6701361c6402385470eaa1c642498f670d021acc3ce929901de03cc50a832d16ed03ce43d84d323e614f450783a505ae149c78540ef8b521a04359879d16ba28345b1803b09a61afc83b880081372e045b6832d143d021e0008b83144201cc1968b6e80e701cc5ee9073177a4bbc5ec8755000208f45c1809b179e28840b180870aa205345d8856d14ea3c4456183070b1a23ba073c14f01d1009e74f802681c316740c540d38b1e06ca027c001009d00b66c1802c819b00049b8407180e201f2062c78f055502e610c8c2c8163163c6ff40af8f162c5204dc1e114422b0c3d38981015e026c08f80b116de4bbc5ec856f0fe6230c154906f1706198c34282050e4e021c5ea8bb10bd61fa44e48b5904921eb45d186070b261fba058c0af01360bbc0a18293065a2e0a057c07317b9026e04d832d16de021c0b48bb0810f0c0c39c907325de2ef40b18bd9047a134c2a6814d0eb202bc5e384051242) (q (ReplayFast.packedGroup 6 0x7e196802a80331e84809866325da007c024806103c201b415486870d0a08140318d331a5e2c7c34f87370032181c38a8d210d8e16c44058cd28033018c976806d00c200640f0801f163e320c3d090130d0a34bc39b86871a661a7c45388d10d8e17fa031c06d055208143d090130d0a1a1c837872905fa420c9768d8100c2078433187450e4e3dac2ca806318c61fa44e483a510ce07d460594bd0b4601cc5e9857711423fc411e879906ca0e146cd82b915ae4d1c8178077192e164c57f407788ea022c2268ccc80db4bb45b640638f423d1c8418ac680c34bb45b6801f0f4241bc39392ed00c2423c5d74061a5da2e849768bcd25da420c5c080490f42404c34392ed210608f47a3816300e6128c2c585a90b7224ec1b280610055007e00f80498f423d1c9768bba803f13a400287a12026198c97684d3003e0aa43438685040a01040248d651ad6006471780631a1d012697680490f42404c3428bd280931e8497690130cc60014154820509a61a7c0248ba100c70eac9a080d280931a7c3d092ed20260014342804109a61ce42748f470032115436380db1aaa2cdc4058b8c80331e84809868520de1ca40f0801913d101067cd887b113216242a4922a803f420c9768c3d003e2bac61e8a0d1e8216c463b401f89a600140f08b690b523e6c43c888320ba2832002c7a120de1ca408f82fd000a4bb45b68041000a1e848378729023e0bf4976823108aa010400292ed003e33b40928a6e803f010400287a120de1ca408f82fd25da08c40f0873b003e02148098687065a29f45538a9b0d4215240c640418f42404c343800525da047c3d0906f0e4e0d147a380db1b4a007c042872905fa010462a8c8500ee2832020c11f0f4241bc3938507074a001497683451e8e036c282857f0f1e36949c6801f010a1c9439d804102422a4c5538a9b14de0d244c98a6310d2368436e8a3480832cdc5898b31167e281425184db00d9007e00287a120de1ca408f82fd0e4e4bb47a38c6f0e76007c68b938d068a14146d28b291a8615fc67a80db06c249d46a784a30d42174200fc7a120de1ca408f82fd1e8e4bb40028c6f024a2a22002c041003e1e847a38ba70f42404c3428687008202148378729023e0bf433187450e4e3d1c9c683450a0a3694283857f074a01245de80631a820014679404998e231b432a80488083007c3d0906f0e52047c17e804103320454020811f0f4241bc3938507074a14142bf8da5068a1ca417e874520261a1c04386c101562da45ce8bc10e760d843508e1c81571b0433185a9265e012448186850f72070c5cf40418156007c3d0906f0e52047c17e90130cc61d143938f47156e0d142828da50afe2af45578ab5000a0102055c01f010a1e848378729023e0bf4393938d16c60cb450a408d847e47bc1c2401f815602340f087a120de1ca408f82fd155e1644091801e81571e847a380ab015a41bc394811f05fa2d92056c12501561e847a38a1680c706044b1896700c502ae3d0901301561a1c04340ab89d2011c3d0906f0e52047c17e808d16d215242d48f83265d0236092802a810b420c04680b5010a049c09289f4810b02148418b76811b023404292750f4241bc394811f05fa4bb48098f4721061cf40f08047015632746538bab149a1a142a88ca3015a008c56d805e8157078493a808d016a1e847a39083024a293c0558a52811b021405a92ed210632940928a56810b02d439d9275023e1e84837872725da3d1c841938d068a36946488085195e2bfc64b8cc9198232e41b086a109461692042c7a120de1c9c08f85050f1e420c6d283450a0e4e3405a92750e8a1c9439492ed20263d1c5be83a519221cec0468cb1160226ec64c8cbb1b4205dc06e80cb1916265c5fc82f5010902363318005191e16a4024868519290016360873b0d42128c046800520a502d684187a120de1ca408f82fd16b902ae092908314b20276360803a80c315441cb40438ece391c20a854700a6010c2ca81e1003a185430b809d00c21bf2053c1a92181028e086812f034e050204cc75b0179025e2f8880903d637a4087407796d2162c251806d09b631da036c551100101a62f580a280c3016c02640598b2a312c6234053800201b2026c1110a15010e2e58058808349d4043402b805601bc39e801f0afe012c0098a1d0002283c3d08fa100860104043945f143e4bb42b58a1b0b1a162c4f7845514250106015927300dd00ae00f8a150b06286200fc04b0022004c50e802b009a007c0208a151426012c0948a0c80574a2c0158013143a013450986a50082007c50a80610465007e034806f00a6007c08f856d071e4e32034c06f00a6007c02592731b6900ae331807d00d2285c0098a1d009a284c3528041005501a603780530f3a2032029c013143a1cdc020804d14261a94043806f11ae21b445788bb11fe014c0258a0d002628743ad875d0ebe287c50b8a0f0bd61ebc332923d0a2a3902029c06f0f4201040098a1d0e6e013450986a510da229400f804b141a0bd40298772803f0134509804b0026287400887a1094a4bbc50b8a1f003e15b493a80ee803f004c50e804b00224bbc50f85eb0f42129450b8a0d0002283c16b804d0e6e2854030801e80a7004c50e86a50cc63e74029404d80ce288c026804b141a01040098a1d0e6e01a450580430d4e) (ReplayFast.packedGroup 6 0x9e331809b0025007e00f858d0052000400b874700221cd43b788e1063e2d1c5a68b4f09a616a403a401f805204dc029864704220864000801101021d9c00f80310172009c0394029802e010a013c001026e005c0138b790662012a013c00100a61d9c09b80110102191c10c8211003e0edc4d3919f11ce22742e287470b524bd436091f9004e0ef4023904c804f2b049268ab4803f29040b08012802f014c00081370c8e08445f680170b8a1d9c03383310ab62e0403886630d0601cc36090df2129005e0298025026e1fac09b8089000207843238211043200440408aa30ece1cd40968c19002e188c436887d019a004c0b08559003d005e09b80890022306400081e10c8e084410c8081154604b43b38ee7023e0334009801d02c20cc42ac8663138e0552008c1370152014a005c06f0f21000e02e800b002e000c008401780a6005a005c01700a6002c6b9807b0416084410c805080231ae400883bf0b36140c03f804d0e5627b200bc0110016022c35780370b3600a402a83bf27fa3a4c3978569020600442f2803f00d5004653a8010801700bc01983bf0d5e027c2cd93fd0a12114c39584e3004e005c9fe81a304ae002a013c59b077e142439786af013e0fd405284af036a1ddc12a80268067166c1df802f0d5e4ff409981390066038405f8035087214fc1258400806704e41df86af013e166c9fe8033015a03b2017c6af000e4b4c2cd83bf27fa00bc029924d04be0164217803d0076086c58b80570832380201dc083037604d408b8006803f11c400ac09720e6007c04b814f0e321a1400a811b000a15bc5da8097000a151c023805f012201b403e803b00c60352036c09701221afc0368d570d8202646aa406d808e025c00285470b5201b4443935480db16a404b80910c0201b403b86c10156348c69e905c80ef32e483a8d2080db1afc04c809680bf025c0488a8f15062a5453584a30216035454986bf0131007e04b8049003e025c07492ef02c6012c5da80970f420234002856d0a8e16e403b809d17522dcc0a6893b06ca44c200fc05f003e283202fc00100be025c002856d014e01b400f8a8480db1d4c0238097000a151c0368bab151e0534050406d80da08b40154097979200040c88096815b12bc18940ab996e024465d405f803e294200ac015000a15b42b7856700bd029e00f8a8280bf2aec02f802a802b00545e4409da7722f0200ac001002a025e5bd8097178501863b3806081370cc4006406b80d600da04bc3310025017e5da8bc100be2ea2017c02f04ae0bac0e7809680df1d0c00f873d00dd017e091824680b3016402f409785d61f22001c01f000502467b386810d6602546bd8d810172047401888370121025600f802a811f023c3f2409181121c640ab85a0811f189c20e408b8002367a042c7b31af500f621c803c80ef00045bd406d803e29da034c27b2389018e5d58ce70946348a003c00700dd01863418071066200aa02fc2530166025a00fc061003e0cb41988007000a151c02f85c50ada41cc5b18493008e2d94031808701361a1c4da80951ea2192a031c01f065a0cc4003907316ca00142b68b6325de2db404e805e80c3007c1968331000e001402f8aaf0ada41cc5b18b650b523d0202fc01f065a0cc4003804916d1007e008801f001a000433f8b8080bb15b4002401f8022007c024c56f0009007e008873d00ba0034331800116fa007c3d0854700be1a045bf804902ba483c1b28b7b21be16040ba404990e6012202fc01100ba007c2a3874f00022df404386c103da2dea02ec00116b901660478091019e0344275404986be01a2011c40313b1006626582d11b5900163d090130d0e012484192ed1b021e84837872905fa00140f0805905521ecc02d90130d0a1c943f5801913d222e46e586b11c6e08ac34c82b1014e075c1c240198f423d1c00c804925da420c11e90130d0a0aa410280870046017c0028bb90f66058c360906f0e520bf46c086630e4e1fa42ca8f6b2146302c1fe88670b4648f448187b90dd60ae41c28fdb00ba053406b8e1e80b300cc02c8d58800b0124154820500321e84043802320261a147a38bb900920aa410280190f42021c01186c120261a1483787450e52420c00284690f2e0d9466e8385014e0d3a002c0490552081400c87a1010e008c809868520de001433187271e8e01845e5804117590186360908f14ea2f2c482889d12061ee40e1887080bf0124154820500321e84043802320261a148418b7e8093007c8418b5d003e283400f87a11e8e2d940438049003217ac00f80050f42404c331906f0e4e0534360805f16c6134c2a680b100762da49ca815916c1017e8478b61018a2d9a024c01f0f42404c3428b6a803f1e848098687010e007c3d0901321061a145bf87a10032404c02486c1074a198c34f87b11142228c7f888c702a1012600f87a11e8e420c5bc805f21061e8483787272026001400c801f0d0a1cec031804906c20bc40118afd03c23c0465f8fa31945012600c86c10f42404c331906f0e8a01242bf806080c71b04393869f0d4232548478109194600ec65f404980321b043d090130cc641bc3a287272106140c27f8f550d3a018402481e111b1017e84187a12026006400f868505de017c0118b7e80c345cc45d898e809315fc28180468033006497690831702))) (q (ReplayFast.packedGroup 5 0xa0c002841f08320df400c811f0d0a22dc0d78031001a00242a3856d008e002c102801680330dbc05b86e11e3605ac76f40178eae4d5ca2f8bca80172eec7c38bcc800f000c03980050ada4bbc839801d100a3b9c16f83750f66016c0058d5911720d541be81e5017640ec07f8de907ee005c0038685298d001e00180050ada4bbc839807d084a3e0407283a51776001c5d74017800641cc00e8015805e0052005c0031dce00142b680a31dce04c416f880506aa412401a8003100a3b9c02d87a100d206bc0054011800600142b68091028e1a1c00c89b50e521c946bd89e9003600441ba802c8023000c0a38729000a15b40488687136a27a47a88d7b05fa4bbc6c08011010a01f43a2854720e600240eb83f7119e127c07d80148027000c002841f010900260018013003a41cc0048015085a00dc0158b7d020a2de2009c003003a41cc3d08365070a03f40048027002a00dc0b292ef011a00ca006c003006e00142b6854720e600745be8b7700262de2004c01500061e841b2801d000a41cc01280bb1a8e00dc0b292ef011a0e1407e856d00121684721800d0d0e107c209841905a60a04015802f004224ec5ba400d8006007483980bb0019002600180050f420d9400e802520e602ec1c2801705f200342098008801b000c3d09073006e0594977808d06ca00740064017800600143d08365003a00946a392ef006e36041c280fd20e60bf4180872905c644f40a3893f002e0b4c20985fb0051009600187a106ca0e1407e801d007603740579073004a0b241658005006e0594977808d0ada011c2a38015001a01cc017868512762dfc5be8c2b123500ee00187a106ca076497780371b0241cc0028165011a0e1407e801d01be00ec24b803d880e0054006c033001900ee001803b0f420d940ec80371b020e1407e803d05a63d440a38687120e1ca46bd8085084a09ac17e403d800600dc6c080051b8600f439485fb082624fa01ec0030f420d941c282fb05fa09fc0d78f548077000c3d08365070a03f4048813e806f039c001403580061e2c4118685085d00ce017893a80631a747214023802a2d3c5a68023168d00be2d885a7176d00a6109819a804f044c012c0d92055008e2a681870809007e06580c70192030c04981d910a50076024800280331e9400c401787fa008a003c549000d004e2c48c74800f162407840038006001a008c03101721942001c767000204dc0088081002e000c00f807300a6191c10c8211004e0094009801d15460cc433c8b790c5a2e0400a86c124c1007e03080528007014c0018061010d000e3a3802900a6009c3b788e7113a007c00183a9009d) (q (ReplayFast.packedGroup 3 0x19cc17c811f0022003400a800f1e3e384c73c862f0072038c03c8f270f82104c20c8ecb22263c740608f22801f000c01580050ada41cc185800f06f601045bc40159e1a05b4715401180060014839801d08ae00f2006c003001241cc0b1802b000e1e840098df1003a4bbc00285470ada011c005808d011e1a1c3608072800f000c839801d002a000c00e80050ada011c2a38009000e24fc03e874526ad001e001801125de1e84046907302c6001c0eb8283003a01948508073005600142b6841f08320df445b881f0032047c0d6800d050a0114011400d800641cc0b1802b002201cc00e87a125de0234003806503ae) (ReplayFast.packedGroup 1 0x2540008003001200743d0800520e64bbc04681630a8e15b40158047000e007c1c280130016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37878 : (runProg 6 (evenMask 217) (s37878,get4 s37878 0) p37878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h94 h96 h100 h109 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4744 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1849 100),Z5230,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2560,Z6726,Z2560,Z2560⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨Z1118,(R Z4866 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5405,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2703,Z6913,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z370 71),Z3883,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z4963,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2180,(R Z5730 u109 109),Z2180,Z2180⟩,⟨Z2925,Z7175,Z2925,Z2925⟩⟩,⟨⟨Z611,(R (R Z4180 u20 20) u84 84),Z611,Z611⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5097 u20 20) u84 84),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u62 Z2351 62),Z6002,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u62 Z3193 62),Z7615,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u84 84),(R (R (R Z4765 u20 20) u76 76) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1865 100),Z5292,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2612,Z6773,Z2612,Z2612⟩⟩,⟨⟨Z289,Z3775,Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z4889 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2033,Z5466,Z2033,Z2033⟩,⟨(R u62 Z2786 62),Z7003,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z452,(R Z4012 u76 76),Z452,Z452⟩,⟨(R Z1388 u92 92),Z5018,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2217,(R Z5763 u109 109),Z2217,Z2217⟩,⟨(R u121 Z2952 121),Z7259,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z676 u16 16),Z4308,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1704 65),(R (R Z5143 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2396 u109 109),Z6198,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7675,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3606,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z4791 u76 76) u109 109),Z969,Z969⟩,⟨Z1925,Z5325,Z1925,Z1925⟩,⟨Z2645,Z6869,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z4916 u20 20) u84 84),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2070,Z5489,Z2070,Z2070⟩,⟨(R u63 Z2830 63),Z7067,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z488 u76 76),Z4084,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1459,Z5049,Z1459,Z1459⟩,⟨Z2239,Z5796,Z2239,Z2239⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7308,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4530,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2452 u127 127),Z6434,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3352,Z7780,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨Z1079,(R Z4819 u76 76),Z1079,Z1079⟩,⟨Z1966,Z5376,Z1966,Z1966⟩,⟨Z2665,Z6894,Z2665,Z2665⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨(R u121 Z1270 121),Z4942,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z5575,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,Z7127,Z2888,Z2888⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4152 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1519 62),(R (R Z5077 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2271,Z5840,Z2271,Z2271⟩,⟨(R u121 Z3058 121),Z7495,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4604,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1790 u36 36),Z5194,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u80 Z2489 80),Z6622,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3415,Z7846,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R Z4749 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1853 100),Z5261,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2584,Z6742,Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3722,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4871 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),Z5415,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2714 u84 84),Z6921,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3976 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),Z4977,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2187,Z5736,Z2187,Z2187⟩,⟨Z2929,Z7204,Z2929,Z2929⟩⟩,⟨⟨Z625,(R (R Z4184 u20 20) u84 84),Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5105 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2360 62),Z6018,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3202 126),Z7621,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z4773 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1869 100),Z5301,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2620,Z6800,Z2620,Z2620⟩⟩,⟨⟨Z293,Z3782,Z293,Z293⟩,⟨(R u71 Z1163 71),(R Z4896 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2052 u36 36),Z5471,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 Z2792 62),Z7023,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z461,(R (R Z4020 u76 76) u109 109),Z461,Z461⟩,⟨(R Z1392 u92 92),Z5024,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2223,Z5769,Z2223,Z2223⟩,⟨(R u121 Z2957 121),Z7264,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 Z680 80),Z4331,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1720,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1720,Z1720⟩,⟨(R u63 Z2407 63),Z6245,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3317,Z7699,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3611,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u53 53),(R Z4796 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1936,(R Z5332 u109 109),Z1936,Z1936⟩,⟨Z2649,Z6878,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),Z3828,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1210 96),Z4922,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u100 Z2074 100),Z5500,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u117 Z2854 117),Z7088,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z493,(R (R Z4124 u20 20) u84 84),Z493,Z493⟩,⟨(R Z1470 u61 61),(R (R Z5059 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2243,Z5802,Z2243,Z2243⟩,⟨(R u57 Z3020 57),Z7329,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4556,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1754 100),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2459,Z6502,Z2459,Z2459⟩,⟨Z3359,Z7784,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1090,(R Z4850 u76 76),Z1090,Z1090⟩,⟨Z1973,(R Z5382 u109 109),Z1973,Z1973⟩,⟨Z2671,Z6898,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z4946,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z5710,Z2136,Z2136⟩,⟨(R Z2899 u64 64),Z7140,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z548,(R (R Z4156 u20 20) u84 84),Z548,Z548⟩,⟨(R u63 Z1566 63),(R (R Z5081 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u100 Z2279 100),Z5850,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u28 Z3080 28),Z7518,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u1 Z814 1),Z4654,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1794 100),Z5202,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2507,Z6674,Z2507,Z2507⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z899,(R (R (R Z4754 u20 20) u76 76) u84 84),Z899,Z899⟩,⟨(R u100 Z1857 100),(R Z5269 u109 109),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2590,Z6748,Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3739,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4877 u76 76) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z5456 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2764 117),Z6955,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z5006,Z1359,Z1359⟩,⟨Z2196,Z5745,Z2196,Z2196⟩,⟨(R u57 Z2939 57),Z7223,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z647 u109 109),Z4256,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5110 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2367 62),Z6030,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7631,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z4777 u76 76),Z943,Z943⟩,⟨(R Z1894 u53 53),Z5316,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2629,Z6818,Z2629,Z2629⟩⟩,⟨⟨Z297,Z3789,Z297,Z297⟩,⟨(R u71 Z1171 71),(R (R Z4906 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z5478,Z2058,Z2058⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7031,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z472,(R Z4028 u76 76),Z472,Z472⟩,⟨(R u28 Z1404 28),(R Z5031 u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2230,Z5777,Z2230,Z2230⟩,⟨(R (R u121 Z2964 121) u125 125),Z7275,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4338 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1736 u36 36),(R (R Z5154 u20 20) u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2413 63),Z6378,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3322,Z7719,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),(R (R Z4805 u76 76) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1948,Z5363,Z1948,Z1948⟩,⟨Z2656,Z6884,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z326 71),Z3833,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1228 96),(R Z4929 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2083,Z5544,Z2083,Z2083⟩,⟨(R u117 Z2863 117),Z7101,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z515,(R (R Z4128 u20 20) u84 84),Z515,Z515⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2249,Z5809,Z2249,Z2249⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7371,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z746 71),Z4570,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5176 u20 20) u84 84),Z1758,Z1758⟩,⟨(R (R Z2478 u16 16) u64 64),Z6514,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3378,Z7824,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1102,(R Z4856 u76 76),Z1102,Z1102⟩,⟨Z1977,Z5387,Z1977,Z1977⟩,⟨(R (R Z2691 u20 20) u36 36),Z6903,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3875,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u28 Z1299 28),Z4952,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2159,Z5715,Z2159,Z2159⟩,⟨Z2907,Z7149,Z2907,Z2907⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4164 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u96 Z1580 96),(R (R Z5086 u20 20) u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2291 u76 76),Z5962,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3118,Z7582,Z3118,Z3118⟩⟩,⟨⟨(R u1 Z827 1),(R Z4734 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1802,Z5212,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6698,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z910,Z910⟩,⟨(R u100 Z1861 100),Z5278,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2607,Z6760,Z2607,Z2607⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨(R u7 Z1141 7),(R Z4883 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5461,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6976,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3992 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5013 u109 109),Z1384,Z1384⟩,⟨Z2207,Z5758,Z2207,Z2207⟩,⟨(R u57 Z2947 57),Z7242,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,Z4280,Z652,Z652⟩,⟨(R u65 Z1698 65),(R (R Z5139 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2390 126),Z6097,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7661,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z4784 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1903 117),Z5320,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,Z6855,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z306 7),Z3800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z4912 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2064,(R Z5483 u109 109),Z2064,Z2064⟩,⟨(R u126 Z2815 126),Z7047,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,(R (R Z4050 u20 20) u84 84),Z484,Z484⟩,⟨Z1447,Z5039,Z1447,Z1447⟩,⟨Z2235,(R Z5790 u109 109),Z2235,Z2235⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7288,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4350,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5159 u20 20) u84 84),Z1743,Z1743⟩,⟨(R (R Z2448 u109 109) u127 127),Z6394,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3335,Z7724,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R Z4810 u76 76),Z1070,Z1070⟩,⟨Z1954,Z5371,Z1954,Z1954⟩,⟨Z2660,Z6889,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z330 71),Z3840,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1242 57),Z4935,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z5557,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2879,Z7115,Z2879,Z2879⟩⟩,⟨⟨Z531,(R (R Z4136 u20 20) u84 84),Z531,Z531⟩,⟨(R u62 Z1507 62),(R (R Z5070 u20 20) u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2258,(R Z5821 u109 109),Z2258,Z2258⟩,⟨(R u57 Z3034 57),Z7385,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4594,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1777,(R (R Z5184 u20 20) u84 84),Z1777,Z1777⟩,⟨(R u80 Z2484 80),Z6577,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3386,Z7835,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3707,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1108,(R Z4861 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5395 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u100 Z2695 100),Z6908,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z366 71),Z3879,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R Z4958 u109 109),Z1322,Z1322⟩,⟨Z2169,Z5723,Z2169,Z2169⟩,⟨Z2917,Z7167,Z2917,Z2917⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4171 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u96 Z1585 96),(R (R Z5093 u20 20) u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2316 u61 61),Z5982,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3123 u92 92),Z7602,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4740 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),Z5219,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4745 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1850 100),Z5233,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2576,Z6731,Z2576,Z2576⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R Z4868 u76 76) u109 109),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z5406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u100 Z2704 100),Z6918,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨Z1341,Z4964,Z1341,Z1341⟩,⟨Z2183,Z5732,Z2183,Z2183⟩,⟨Z2926,Z7182,Z2926,Z2926⟩⟩,⟨⟨Z615,(R (R Z4181 u20 20) u84 84),Z615,Z615⟩,⟨(R u96 (R u80 Z1652 80) 96),(R (R Z5099 u20 20) u84 84),(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u62 Z2354 62),Z6006,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7618,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R (R (R Z4766 u20 20) u76 76) u84 84),Z915,Z915⟩,⟨(R u100 Z1866 100),Z5295,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2613,Z6794,Z2613,Z2613⟩⟩,⟨⟨Z290,Z3776,Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z4891 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z5467,Z2044,Z2044⟩,⟨(R u62 Z2787 62),Z7010,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z453,(R Z4014 u76 76),Z453,Z453⟩,⟨(R Z1389 u92 92),Z5019,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2219,(R Z5765 u109 109),Z2219,Z2219⟩,⟨(R u121 Z2953 121),Z7260,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z677,Z4328,Z677,Z677⟩,⟨Z1706,(R (R Z5145 u20 20) u84 84),Z1706,Z1706⟩,⟨Z2401,Z6209,Z2401,Z2401⟩,⟨(R u126 Z3304 126),Z7676,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3608,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z4792 u76 76),Z1023,Z1023⟩,⟨Z1927,Z5329,Z1927,Z1927⟩,⟨Z2646,Z6870,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),(R (R Z4918 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2071,Z5492,Z2071,Z2071⟩,⟨(R u63 Z2842 63),Z7082,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z489 u76 76),Z4088,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,Z5054,Z1461,Z1461⟩,⟨Z2240,Z5797,Z2240,Z2240⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7309,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4532,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),(R (R (R Z5166 u20 20) u84 84) u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6469,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3353,Z7781,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,(R Z4821 u76 76),Z1080,Z1080⟩,⟨Z1969,Z5377,Z1969,Z1969⟩,⟨Z2666,Z6895,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z4943,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z5584,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2890,Z7137,Z2890,Z2890⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4153 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1520 62),(R (R Z5078 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2273 100),Z5841,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z3059 121),Z7506,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4624 u109 109),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1791,Z5197,Z1791,Z1791⟩,⟨(R u80 Z2493 80),Z6638,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3422,Z7847,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3503,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z888 u20 20),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1854 100),Z5262,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2585,Z6743,Z2585,Z2585⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4873 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),Z5428,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2757 117),Z6924,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1349 28),Z5002,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2188,Z5740,Z2188,Z2188⟩,⟨Z2930,Z7209,Z2930,Z2930⟩⟩,⟨⟨Z628,Z4192,Z628,Z628⟩,⟨(R u1 Z1666 1),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2362 62),Z6022,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3204 126),Z7622,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3564,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z4774 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1870 100),Z5305,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2621,Z6809,Z2621,Z2621⟩⟩,⟨⟨Z294,Z3784,Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z4901 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u36 36),(R Z5473 u109 109),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7024,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z462,(R Z4022 u76 76),Z462,Z462⟩,⟨Z1393,Z5027,Z1393,Z1393⟩,⟨Z2224,Z5771,Z2224,Z2224⟩,⟨(R u121 Z2961 121),Z7266,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z682 80),Z4332,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1729,(R (R Z5150 u20 20) u84 84),Z1729,Z1729⟩,⟨Z2408,Z6270,Z2408,Z2408⟩,⟨Z3318,Z7706,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u53 53),(R Z4797 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,Z5333,Z1937,Z1937⟩,⟨Z2651,Z6879,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1217 96),Z4923,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 Z2075 100),Z5501,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u117 Z2855 117),Z7089,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z499,(R (R Z4125 u20 20) u84 84),Z499,Z499⟩,⟨(R Z1472 u61 61),(R (R Z5062 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2245,Z5804,Z2245,Z2245⟩,⟨(R u57 Z3021 57),Z7337,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4560 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1755,(R (R Z5172 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2465,Z6506,Z2465,Z2465⟩,⟨Z3372,Z7785,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3677,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1092,(R (R Z4851 u76 76) u109 109),Z1092,Z1092⟩,⟨Z1974,Z5383,Z1974,Z1974⟩,⟨Z2677,Z6899,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z341 7),Z3868,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z4947,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z5711,Z2151,Z2151⟩,⟨(R Z2900 u64 64),Z7144,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u28 Z549 28),(R (R (R Z4158 u20 20) u84 84) u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u63 Z1569 63),(R (R Z5082 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2280,Z5854,Z2280,Z2280⟩,⟨(R u28 Z3081 28),Z7533,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z817 1),Z4666,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1796 100),Z5206,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2509 57),Z6682,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,(R (R (R Z4757 u20 20) u76 76) u84 84),Z907,Z907⟩,⟨(R u100 Z1858 100),Z5270,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2596,Z6755,Z2596,Z2596⟩⟩,⟨⟨Z247,Z3741,Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R Z4878 u76 76) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z5457,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6965,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3986 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5007,Z1378,Z1378⟩,⟨Z2198,Z5750,Z2198,Z2198⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z649 u109 109),Z4260,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5112 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2368 62),Z6081,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u63 Z3231 63),Z7637,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R Z4778 u76 76),Z954,Z954⟩,⟨(R Z1897 u53 53),Z5317,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2632,Z6823,Z2632,Z2632⟩⟩,⟨⟨Z298,Z3793,Z298,Z298⟩,⟨(R u71 Z1172 71),(R (R Z4907 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,Z5479,Z2059,Z2059⟩,⟨(R u126 Z2809 126),Z7032,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,(R Z4030 u76 76),Z473,Z473⟩,⟨(R u28 Z1410 28),(R Z5034 u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2232,Z5780,Z2232,Z2232⟩,⟨Z2965,Z7278,Z2965,Z2965⟩⟩,⟨⟨Z696,(R Z4340 u109 109),Z696,Z696⟩,⟨(R u100 Z1739 100),(R (R Z5155 u20 20) u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u63 Z2415 63),Z6382,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3325,Z7720,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R Z4806 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1949,Z5366,Z1949,Z1949⟩,⟨Z2657,Z6885,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z3835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),Z4930,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2086 57),Z5546,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2864 117),Z7107,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z517,(R (R Z4130 u20 20) u84 84),Z517,Z517⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5066 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2252,(R Z5817 u109 109),Z2252,Z2252⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7377,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z748 71),Z4582,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R (R Z5178 u20 20) u84 84),Z1763,Z1763⟩,⟨(R (R Z2479 u16 16) u64 64),Z6518,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3382,Z7827,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3691,Z141,Z141⟩,⟨Z1103,(R Z4857 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5388,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6904,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z363 71),Z3876,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1300 28),Z4955,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2161,Z5719,Z2161,Z2161⟩,⟨Z2909,Z7157,Z2909,Z2909⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4166 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1581 96),(R (R Z5088 u20 20) u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2297,Z5966,Z2297,Z2297⟩,⟨(R Z3119 u92 92),Z7587,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4735 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5213,Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z6713,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1862 100),Z5279,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2608,Z6761,Z2608,Z2608⟩⟩,⟨⟨Z270,Z3760,Z270,Z270⟩,⟨(R u7 Z1143 7),(R Z4884 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z5462,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6978,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3994 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z5014,Z1385,Z1385⟩,⟨Z2210,Z5759,Z2210,Z2210⟩,⟨(R (R u57 Z2948 57) u61 61),Z7245,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z657,(R Z4284 u109 109),Z657,Z657⟩,⟨(R u65 Z1700 65),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2391 126),Z6146,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7667,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4788 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1909 117),Z5321,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2640,Z6857,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1186,(R (R (R Z4913 u20 20) u84 84) u109 109),Z1186,Z1186⟩,⟨(R u100 Z2067 100),(R Z5485 u109 109),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2816 126),Z7048,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z485,(R (R Z4052 u20 20) u84 84),Z485,Z485⟩,⟨Z1449,Z5040,Z1449,Z1449⟩,⟨Z2236,(R Z5791 u109 109),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7289,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4360,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5160 u20 20) u84 84),Z1744,Z1744⟩,⟨(R Z2449 u109 109),Z6414,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3337,Z7730,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z4811 u76 76),Z1076,Z1076⟩,⟨Z1955,Z5373,Z1955,Z1955⟩,⟨Z2662,Z6890,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z4937,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z5561 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2881,Z7117,Z2881,Z2881⟩⟩,⟨⟨Z535,(R (R Z4146 u20 20) u84 84),Z535,Z535⟩,⟨(R u62 Z1509 62),(R (R Z5071 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2261,(R Z5826 u109 109),Z2261,Z2261⟩,⟨(R u121 Z3046 121),Z7386,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4596,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R Z1787 u36 36),(R (R Z5185 u20 20) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2485,Z6578,Z2485,Z2485⟩,⟨Z3388,Z7836,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3708,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1109,(R Z4862 u76 76),Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z5398,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2697,Z6909,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z367 71),Z3880,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z4959,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2173,(R Z5725 u109 109),Z2173,Z2173⟩,⟨Z2920,Z7168,Z2920,Z2920⟩⟩,⟨⟨Z599,(R (R Z4172 u20 20) u84 84),Z599,Z599⟩,⟨(R Z1605 u127 127),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2318 u61 61),Z5986,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3190 62),Z7603,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4741 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),Z5220,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z4746 u76 76),Z864,Z864⟩,⟨(R u100 Z1851 100),Z5258,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2581,Z6734,Z2581,Z2581⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4869 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),Z5409,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u100 Z2706 100),Z6919,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1343 28),Z4972,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2185,Z5733,Z2185,Z2185⟩,⟨Z2927,Z7185,Z2927,Z2927⟩⟩,⟨⟨Z620,(R (R Z4182 u20 20) u84 84),Z620,Z620⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5100 u20 20) u84 84),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u62 Z2356 62),Z6010,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3200 126),Z7619,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z916 u84 84),(R Z4768 u76 76),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1867 100),Z5296,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2616,Z6795,Z2616,Z2616⟩⟩,⟨⟨Z291,Z3778,Z291,Z291⟩,⟨(R u71 Z1158 71),(R Z4892 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2046,Z5468,Z2046,Z2046⟩,⟨(R u62 Z2789 62),Z7016,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z456,(R Z4016 u76 76),Z456,Z456⟩,⟨(R Z1390 u92 92),(R Z5021 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2220,(R Z5766 u109 109),Z2220,Z2220⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z678 u16 16),Z4329,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1712,(R (R Z5146 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2402,Z6210,Z2402,Z2402⟩,⟨(R u126 (R u96 Z3305 96) 126),Z7677,(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3609,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R Z4793 u76 76),Z1025,Z1025⟩,⟨Z1928,Z5330,Z1928,Z1928⟩,⟨Z2647,Z6871,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),Z3826,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u32 32),(R (R Z4919 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2072,Z5494,Z2072,Z2072⟩,⟨(R Z2848 u53 53),Z7083,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z490 u76 76),Z4116,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1464,(R (R Z5057 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2241,Z5799,Z2241,Z2241⟩,⟨Z3018,Z7314,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4542,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1752 100),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2454,Z6470,Z2454,Z2454⟩,⟨Z3355,Z7782,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4824 u76 76),Z1082,Z1082⟩,⟨Z1971,Z5379,Z1971,Z1971⟩,⟨Z2667,Z6896,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),Z3862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),(R Z4944 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z5708,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2891,Z7138,Z2891,Z2891⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4154 u20 20) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1553,(R (R Z5079 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2274,Z5844,Z2274,Z2274⟩,⟨(R u121 Z3060 121),Z7508,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4628 u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1792 100),Z5198,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u80 Z2498 80),Z6646,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3425,Z7849,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z895,(R (R (R Z4752 u20 20) u76 76) u84 84),Z895,Z895⟩,⟨(R u100 Z1855 100),Z5265,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2586,Z6744,Z2586,Z2586⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4874 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),Z5454,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2758 117),Z6926,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1350 28),(R Z5004 u109 109),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨(R u57 Z2933 57),Z7218,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z631,Z4200,Z631,Z631⟩,⟨(R u1 Z1672 1),(R (R Z5108 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2364 62),Z6026,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3205 126),Z7624,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z4775 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,Z5310,Z1871,Z1871⟩,⟨Z2622,Z6812,Z2622,Z2622⟩⟩,⟨⟨Z295,Z3786,Z295,Z295⟩,⟨(R u71 Z1167 71),(R (R Z4904 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u36 36),Z5475,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7025,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z464,(R Z4024 u76 76),Z464,Z464⟩,⟨(R u28 Z1397 28),(R Z5029 u109 109),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2226,Z5772,Z2226,Z2226⟩,⟨(R u121 Z2962 121),Z7267,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 Z689 80),Z4333,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1734 u36 36),(R (R Z5151 u20 20) u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2411 63),Z6370,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3319,Z7712,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R Z4803 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1939,Z5334,Z1939,Z1939⟩,⟨Z2652,Z6881,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1222 96),Z4926,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2076,Z5537,Z2076,Z2076⟩,⟨Z2857,Z7091,Z2857,Z2857⟩⟩,⟨⟨Z503,(R (R Z4126 u20 20) u84 84),Z503,Z503⟩,⟨Z1487,(R (R Z5063 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2246,Z5805,Z2246,Z2246⟩,⟨(R u57 Z3022 57),Z7347,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4562,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R (R Z5173 u20 20) u84 84),Z1756,Z1756⟩,⟨(R Z2475 u64 64),Z6509,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3373,Z7796,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3682,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,(R Z4853 u76 76),Z1098,Z1098⟩,⟨Z1975,Z5384,Z1975,Z1975⟩,⟨(R (R Z2689 u20 20) u36 36),Z6900,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z344 7),Z3873,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),Z4949,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2154,Z5712,Z2154,Z2154⟩,⟨(R Z2904 u64 64),Z7146,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u63 Z1571 63),(R (R Z5083 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u100 Z2282 100),Z5855,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u28 Z3091 28),Z7552,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u1 Z823 1),Z4700,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1797 100),Z5208,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2521 57),Z6686,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R (R Z4758 u20 20) u76 76) u84 84),Z908,Z908⟩,⟨(R u100 Z1859 100),Z5274,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2599,Z6758,Z2599,Z2599⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R Z4880 u76 76) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5458,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6969,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3988 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5009,Z1379,Z1379⟩,⟨Z2200,Z5754,Z2200,Z2200⟩,⟨(R u57 Z2945 57),Z7227,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z650 u109 109),Z4274,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u65 Z1694 65),(R (R Z5113 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2386 126),Z6086,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7639,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3583,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z4779 u76 76),Z958,Z958⟩,⟨Z1898,Z5318,Z1898,Z1898⟩,⟨Z2633,Z6833,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z304 7),Z3795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z4910 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2061 100),(R Z5481 u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2812 126),Z7039,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R Z4038 u76 76),Z476,Z476⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5036,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2233,Z5781,Z2233,Z2233⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7284,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4344,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1740 100),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2432,Z6386,Z2432,Z2432⟩,⟨Z3326,Z7721,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1064 117),(R Z4807 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,Z5368,Z1950,Z1950⟩,⟨Z2658,Z6887,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z4931,Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5549,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2876 u127 127),Z7112,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z518,(R (R Z4132 u20 20) u84 84),Z518,Z518⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5067 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2254,(R Z5818 u109 109),Z2254,Z2254⟩,⟨(R u57 Z3032 57),Z7383,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4584,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5180 u20 20) u84 84),Z1765,Z1765⟩,⟨(R (R Z2480 u16 16) u64 64),Z6526,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3384,Z7830,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3694,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,(R Z4859 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z5390 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2693,Z6905,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z364 71),Z3877,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),Z4956,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2162,Z5720,Z2162,Z2162⟩,⟨Z2910,Z7158,Z2910,Z2910⟩⟩,⟨⟨Z561,(R (R Z4168 u20 20) u84 84),Z561,Z561⟩,⟨(R u96 Z1582 96),(R (R Z5091 u20 20) u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2306,Z5974,Z2306,Z2306⟩,⟨(R Z3120 u92 92),Z7598,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4736 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5214 u109 109),Z1808,Z1808⟩,⟨(R u121 Z2542 121),Z6714,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1863 100),Z5283,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2610,Z6762,Z2610,Z2610⟩⟩,⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z4886 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,Z5464,Z2024,Z2024⟩,⟨Z2772,Z6986,Z2772,Z2772⟩⟩,⟨⟨Z436,(R Z3996 u76 76),Z436,Z436⟩,⟨Z1386,Z5015,Z1386,Z1386⟩,⟨Z2212,(R Z5761 u109 109),Z2212,Z2212⟩,⟨(R u121 Z2949 121),Z7257,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z658,Z4288,Z658,Z658⟩,⟨(R u65 Z1701 65),(R (R Z5141 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2393 126),Z6162,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3301 126),Z7673,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4789 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1919 u109 109),Z5322,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2642,Z6858,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1198,(R (R Z4914 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u100 Z2068 100),(R Z5486 u109 109),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2818 126),Z7049,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,⟨Z1450,Z5045,Z1450,Z1450⟩,⟨Z2237,(R Z5793 u109 109),Z2237,Z2237⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7290,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4516,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R (R Z5162 u20 20) u84 84),Z1746,Z1746⟩,⟨(R (R Z2450 u109 109) u127 127),Z6425,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3341,Z7770,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z4816 u76 76),Z1077,Z1077⟩,⟨Z1957,(R Z5374 u109 109),Z1957,Z1957⟩,⟨Z2663,Z6892,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),Z4938,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z5566,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2884,Z7122,Z2884,Z2884⟩⟩,⟨⟨Z538,(R (R Z4148 u20 20) u84 84),Z538,Z538⟩,⟨(R u62 Z1510 62),(R (R Z5073 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2269,(R Z5830 u109 109),Z2269,Z2269⟩,⟨(R u121 Z3047 121),Z7392,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4600,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R Z1788 u36 36),(R (R Z5190 u20 20) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u80 Z2487 80),Z6586,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3390,Z7843,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3710,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1114,(R Z4863 u76 76),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z5401,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u100 Z2698 100),Z6911,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3881,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1337 u92 92) u94 94),Z4960,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2175,(R Z5727 u109 109),Z2175,Z2175⟩,⟨Z2922,Z7171,Z2922,Z2922⟩⟩,⟨⟨Z602,(R (R Z4178 u20 20) u84 84),Z602,Z602⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5095 u20 20) u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R Z2321 u61 61),Z5994,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u62 Z3191 62),Z7604,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4742 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1847 100),Z5224,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6723,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z4748 u76 76),Z882,Z882⟩,⟨(R u100 Z1852 100),(R Z5260 u109 109),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2582,Z6739,Z2582,Z2582⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4870 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1998,Z5410,Z1998,Z1998⟩,⟨(R u100 Z2709 100),Z6920,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3903 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1346 28),Z4974,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2186,Z5735,Z2186,Z2186⟩,⟨Z2928,Z7203,Z2928,Z2928⟩⟩,⟨⟨Z621,(R (R Z4183 u20 20) u84 84),Z621,Z621⟩,⟨Z1659,(R (R Z5104 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u62 Z2358 62),Z6014,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3201 126),Z7620,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z4770 u76 76),Z917,Z917⟩,⟨(R u100 Z1868 100),Z5300,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2619,Z6798,Z2619,Z2619⟩⟩,⟨⟨Z292,Z3780,Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z4895 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2050,Z5470,Z2050,Z2050⟩,⟨(R u62 Z2790 62),Z7022,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z459,(R (R Z4018 u76 76) u109 109),Z459,Z459⟩,⟨(R Z1391 u92 92),Z5022,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2222,Z5768,Z2222,Z2222⟩,⟨(R u121 Z2956 121),Z7263,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 Z679 80),Z4330,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1717,(R (R Z5148 u20 20) u84 84),Z1717,Z1717⟩,⟨(R u63 Z2404 63),Z6218,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7683,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3610,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),(R Z4794 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z5331,Z1931,Z1931⟩,⟨Z2648,Z6875,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z4921,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u100 Z2073 100),Z5496,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u117 Z2852 117),Z7084,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4122 u20 20) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1469 u61 61),(R (R Z5058 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2242,Z5800,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7326,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4554,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1753 100),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2456,Z6478,Z2456,Z2456⟩,⟨Z3357,Z7783,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3672,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z4849 u76 76),Z1088,Z1088⟩,⟨Z1972,Z5380,Z1972,Z1972⟩,⟨Z2668,Z6897,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),Z3863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z4945,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R Z5709 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,Z7139,Z2897,Z2897⟩⟩,⟨⟨Z545,(R (R Z4155 u20 20) u84 84),Z545,Z545⟩,⟨Z1565,(R (R (R Z5080 u20 20) u84 84) u109 109),Z1565,Z1565⟩,⟨(R u100 Z2276 100),Z5845,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3071,Z7516,Z3071,Z3071⟩⟩,⟨⟨Z811,(R Z4640 u109 109),Z811,Z811⟩,⟨(R u100 Z1793 100),(R Z5200 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2501,Z6658,Z2501,Z2501⟩,⟨Z3427,Z7852,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R (R Z4753 u20 20) u76 76) u84 84),Z897,Z897⟩,⟨(R u100 Z1856 100),Z5266,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2589,Z6747,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z4876 u76 76) u109 109),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z5455,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2761 117),Z6953,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5005,Z1358,Z1358⟩,⟨Z2194,Z5744,Z2194,Z2194⟩,⟨(R u57 Z2936 57),Z7221,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z646,Z4220,Z646,Z646⟩,⟨Z1680,(R (R Z5109 u20 20) u84 84),Z1680,Z1680⟩,⟨(R u62 Z2365 62),Z6029,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3207 126),Z7630,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R (R Z4776 u76 76) u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1893,Z5313,Z1893,Z1893⟩,⟨Z2623,Z6815,Z2623,Z2623⟩⟩,⟨⟨Z296,Z3787,Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R Z4905 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2057 100),Z5476,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7026,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z465,(R Z4026 u76 76),Z465,Z465⟩,⟨(R u28 Z1398 28),(R Z5030 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2228,Z5774,Z2228,Z2228⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 Z691 80),Z4335,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1735 u36 36),(R (R Z5152 u20 20) u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2412,Z6374,Z2412,Z2412⟩,⟨Z3321,Z7718,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3627,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R Z4804 u76 76),Z1054,Z1054⟩,⟨Z1945,Z5338,Z1945,Z1945⟩,⟨Z2655,Z6882,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z325 71),Z3831,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1223 96),Z4927,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2080,Z5542,Z2080,Z2080⟩,⟨Z2858,Z7094,Z2858,Z2858⟩⟩,⟨⟨Z514,(R (R Z4127 u20 20) u84 84),Z514,Z514⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5064 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2248,Z5808,Z2248,Z2248⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7364,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z745 71),Z4568,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R (R Z5175 u20 20) u84 84),Z1757,Z1757⟩,⟨(R (R Z2477 u16 16) u64 64),Z6510,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3375,Z7818,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1101,(R Z4854 u76 76),Z1101,Z1101⟩,⟨Z1976,Z5385,Z1976,Z1976⟩,⟨(R (R Z2690 u20 20) u36 36),Z6901,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z361 71),Z3874,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z4950,Z1288,Z1288⟩,⟨Z2157,Z5714,Z2157,Z2157⟩,⟨Z2905,Z7147,Z2905,Z2905⟩⟩,⟨⟨Z555,(R (R Z4162 u20 20) u84 84),Z555,Z555⟩,⟨(R Z1574 u32 32),(R (R Z5085 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u100 Z2285 100),Z5860,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3092 u64 64),Z7572,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1799 100),Z5211,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2535 121),Z6694,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R (R Z4759 u20 20) u76 76) u84 84),Z909,Z909⟩,⟨(R u100 Z1860 100),Z5275,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2602,Z6759,Z2602,Z2602⟩⟩,⟨⟨Z268,Z3758,Z268,Z268⟩,⟨(R u7 Z1139 7),(R (R Z4881 u76 76) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5459,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6974,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3990 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5010,Z1381,Z1381⟩,⟨Z2204,Z5756,Z2204,Z2204⟩,⟨(R u57 Z2946 57),Z7232,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4276,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z5138 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2388 126),Z6094,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7654,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z961,(R Z4782 u76 76),Z961,Z961⟩,⟨(R u117 Z1900 117),(R Z5319 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2634,Z6850,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z4911 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2062 100),(R Z5482 u109 109),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2813 126),Z7044,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z483,(R Z4042 u76 76),Z483,Z483⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5037,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2234,Z5786,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7287,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z705,Z4348,Z705,Z705⟩,⟨(R u100 Z1741 100),(R (R Z5158 u20 20) u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2434,Z6390,Z2434,Z2434⟩,⟨Z3328,Z7722,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1067 117),(R Z4808 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z5370,Z1951,Z1951⟩,⟨Z2659,Z6888,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),Z3839,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),Z4932,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z5552,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z7113,Z2878,Z2878⟩⟩,⟨⟨Z519,(R (R Z4134 u20 20) u84 84),Z519,Z519⟩,⟨(R Z1499 u125 125),(R (R Z5068 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2255,(R Z5820 u109 109),Z2255,Z2255⟩,⟨(R u57 Z3033 57),Z7384,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4592 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1776,(R (R Z5181 u20 20) u84 84),Z1776,Z1776⟩,⟨Z2482,Z6530,Z2482,Z2482⟩,⟨Z3385,Z7831,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3696,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1106,(R (R Z4860 u76 76) u109 109),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z5392 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2694,Z6906,Z2694,Z2694⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3878,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1313,Z4957,Z1313,Z1313⟩,⟨Z2167,Z5722,Z2167,Z2167⟩,⟨Z2911,Z7164,Z2911,Z2911⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4170 u20 20) u84 84),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1584 96),(R (R Z5092 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2310,Z5978,Z2310,Z2310⟩,⟨(R Z3121 u92 92),Z7599,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4737 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5215,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6717,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4763 u20 20) u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1864 100),(R Z5285 u109 109),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2611,Z6763,Z2611,Z2611⟩⟩,⟨⟨Z288,Z3763,Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z4887 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5465 u109 109),Z2030,Z2030⟩,⟨(R u62 Z2783 62),Z6988,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z440,(R Z4010 u76 76),Z440,Z440⟩,⟨Z1387,Z5016,Z1387,Z1387⟩,⟨Z2213,(R Z5762 u109 109),Z2213,Z2213⟩,⟨(R u121 Z2951 121),Z7258,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z675 u16 16),Z4306,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u65 Z1703 65),(R (R Z5142 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z6182,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3302 126),Z7674,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z4790 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z5324,Z1924,Z1924⟩,⟨Z2643,Z6866,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z4915 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2069 100),Z5488,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2825,Z7062,Z2825,Z2825⟩⟩,⟨⟨(R Z487 u76 76),Z4064,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1455,Z5048,Z1455,Z1455⟩,⟨Z2238,(R Z5794 u109 109),Z2238,Z2238⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7291,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4524 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R (R Z5163 u20 20) u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6426,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3351,Z7776,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R Z4817 u76 76),Z1078,Z1078⟩,⟨Z1965,Z5375,Z1965,Z1965⟩,⟨Z2664,Z6893,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z333 71),Z3859,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),Z4941,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),Z5570,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,Z7125,Z2885,Z2885⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4150 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1518 62),(R (R Z5074 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2270 100),(R Z5835 u109 109),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3048 121),Z7395,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z799 80),Z4602,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1789 u36 36),Z5193,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2488,Z6610,Z2488,Z2488⟩,⟨Z3413,Z7844,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3712,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R Z4865 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1993 7),Z5403,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u100 Z2700 100),Z6912,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3882,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1339 u94 94),Z4961,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2177,(R Z5729 u109 109),Z2177,Z2177⟩,⟨Z2923,Z7174,Z2923,Z2923⟩⟩,⟨⟨Z609,(R (R Z4179 u20 20) u84 84),Z609,Z609⟩,⟨(R u96 Z1641 96),(R (R Z5096 u20 20) u84 84),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2348,Z5998,Z2348,Z2348⟩,⟨(R u62 Z3192 62),Z7612,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4743 u76 76) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1848 100),Z5229,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6725,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37878 ok37878)
