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
private def s29061 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981319) (lf 90117) (lf 90117)) (node (lf 7449468967) (lf 8855256909476329340980) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632900) (lf 1103503968992739416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958565)) (node (node (lf 106507) (lf 954857684640038940) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 8412634134196832010298) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 8560226081394077073430) (lf 6510321749) (lf 6510321749)) (lf 3227913)) (node (node (lf 954862087049461892) (lf 98967589650476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289283) (lf 9150666042126304673878) (lf 117111747289283) (lf 117111747289283)) (lf 57731273482311) (lf 3227975)) (node (node (lf 125906229502117) (lf 15301640282) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 1103492969715548186) (lf 42336231399437) (lf 42336231399437)) (lf 1974509) (lf 3375481))) (node (node (node (lf 1204359) (lf 954863185621057590) (lf 1204359) (lf 1204359)) (node (lf 11216124826914795126800) (lf 8855392017465150701620) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775720983) (lf 6124985642184786214924) (lf 52232775720983) (lf 52232775720983)) (lf 7986667575)) (node (node (lf 112161729912970) (lf 1080962874132037660) (lf 112161729912970) (lf 112161729912970)) (node (lf 102816283967642) (lf 9150666026733141884986) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376087639) (lf 8560262117887677497380) (lf 6376087639) (lf 6376087639)) (lf 3227927)) (node (node (lf 1777815) (lf 117659824472116) (lf 1777815) (lf 1777815)) (node (lf 12027736546106338197510) (lf 1103458883646619656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 128108608413863) (lf 3391829)) (node (node (lf 127005875298467) (lf 7822230229749414133804) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707800064226900869260) (lf 1103490771497566246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175194319) (lf 3383707))) (node (node (node (lf 2483134469) (lf 116557561462868) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 9150666023434607001652) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 8560027917512914272268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1121531563521933528)) (node (node (lf 5435957261) (lf 102261024309276) (lf 5435957261) (lf 5435957261)) (node (lf 12819292335) (lf 9150611993433217990732) (lf 12819292335) (lf 12819292335)) (node (lf 6778806307) (lf 8560226103384309628990) (lf 6778806307) (lf 6778806307)) (lf 3195179)) (node (node (lf 10478164998020038606860) (lf 136351656640566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14564335815) (lf 1103512759717183496) (lf 14564335815) (lf 14564335815)) (lf 66527500755045) (lf 3342687)) (node (node (lf 12550758563) (lf 7896044227642150830124) (lf 12550758563) (lf 12550758563)) (node (lf 14966989007) (lf 1103492971191943216) (lf 14966989007) (lf 14966989007)) (lf 13577312605488510992464) (lf 11543830572))) (node (node (node (lf 73735) (lf 11543085084) (lf 73735) (lf 73735)) (node (lf 4228309031) (lf 8486466144289054965814) (lf 4228309031) (lf 4228309031)) (node (lf 16711885015) (lf 8560181044298291658772) (lf 16711885015) (lf 16711885015)) (lf 210014640652350)) (node (node (lf 7748434236364146507923) (lf 117653784674332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 8855464092651374805076) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971973) (lf 8560289168072744091736) (lf 59930430971973) (lf 59930430971973)) (lf 3211577)) (node (node (lf 15235063971) (lf 131955086458956) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766020804) (lf 1103496267847827476) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 16040878283) (lf 3309929)) (node (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948557) (lf 1103496271203270726) (lf 16174948557) (lf 16174948557)) (lf 811091) (lf 14362402902)))) (node (node (node (node (lf 155659) (lf 810742500255236140) (lf 155659) (lf 155659)) (node (lf 12819243183) (lf 837768493180338228) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400518164) (lf 1103512766159634536) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007269)) (node (node (lf 1155211) (lf 1026915279751708700) (lf 1155211) (lf 1155211)) (node (lf 20938948660) (lf 954865382027067450) (lf 20938948660) (lf 20938948660)) (node (lf 6241820701) (lf 8560027925209495666714) (lf 6241820701) (lf 6241820701)) (lf 3178765)) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15369609413) (lf 136347495694426) (lf 15369609413) (lf 15369609413)) (lf 56631493189671) (lf 3162443)) (node (node (lf 1026919682631049378) (lf 15301640288) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947140) (lf 1103489671851704356) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175177957) (lf 3473785))) (node (node (node (lf 1335435) (lf 100064886997046) (lf 1335435) (lf 1335435)) (node (lf 16174686381) (lf 8412679166894570913844) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975)) (node (node (lf 385055) (lf 954863182198259740) (lf 385055) (lf 385055)) (node (lf 4094074925) (lf 9150539935839179931724) (lf 4094074925) (lf 4094074925)) (node (lf 1827022) (lf 8191210143922015158310) (lf 1827022) (lf 1827022)) (lf 3391773)) (node (node (lf 118757323341960) (lf 126455917625396) (lf 118757323341960) (lf 118757323341960)) (node (lf 13893165251) (lf 1103472077786349576) (lf 13893165251) (lf 13893165251)) (lf 135805726941383) (lf 3359063)) (node (node (lf 1035927981061849222) (lf 8412526040109193527340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 1103503965637296166) (lf 5436465227) (lf 5436465227)) (lf 16040911055) (lf 3506559))) (node (node (node (lf 4630814725) (lf 117656804606038) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 8855274924974350483510) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 8191327223218675843084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 892989)) (node (node (lf 1204243) (lf 954875276826345500) (lf 1204243) (lf 1204243)) (node (lf 2105535) (lf 8412679184486756958292) (lf 2105535) (lf 2105535)) (node (lf 1876195) (lf 8560199086184591867974) (lf 1876195) (lf 1876195)) (lf 3178801)) (node (node (lf 4228112411) (lf 12482986042) (lf 4228112411) (lf 4228112411)) (node (lf 14564253833) (lf 1103475376589717516) (lf 14564253833) (lf 14564253833)) (lf 1621361843598311524) (lf 3490145)) (node (node (lf 33538393350187) (lf 8486340038001930223660) (lf 33538393350187) (lf 33538393350187)) (node (lf 16040714443) (lf 1103509463866605616) (lf 16040714443) (lf 16040714443)) (lf 132507192074417) (lf 12080734260))) (node (node (node (lf 1122439) (lf 13690830876) (lf 1122439) (lf 1122439)) (node (lf 34638307581975) (lf 1026920777310224438) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 8560262109091584475156) (lf 16711885013) (lf 16711885013)) (lf 2105593)) (node (node (lf 46732801122323) (lf 1117010363385823260) (lf 46732801122323) (lf 46732801122323)) (node (lf 15235342531) (lf 1026938369496268886) (lf 15235342531) (lf 15235342531)) (lf 107598678076773038304280612) (lf 3391803)) (node (node (lf 12013887651) (lf 14227865684) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766020744) (lf 1103512760522489876) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 130857723248842) (lf 3309935)) (node (node (lf 1062946280693907596) (lf 1026915279752085548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1103509465343000646) (lf 6107603027) (lf 6107603027)) (lf 2023669) (lf 1138778)))) (node (node (node (node (lf 548883) (lf 837768496066019380) (lf 548883) (lf 548883)) (node (lf 16040452267) (lf 9150422829054728552500) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406084) (lf 8191029983444245594120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 991351)) (node (node (lf 42334217805837) (lf 837768490630152220) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576050203) (lf 8412679170193105797178) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 7969885237237047148570) (lf 1826911) (lf 1826911)) (lf 3162383)) (node (node (lf 12282159251) (lf 125355869110316) (lf 12282159251) (lf 12282159251)) (node (lf 15369543813) (lf 1117024657037197402) (lf 15369543813) (lf 15369543813)) (lf 108203214755541699262988326) (lf 3391821)) (node (node (lf 1026919682631049348) (lf 126459138850916) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912724082885) (lf 1103500666968145956) (lf 114912724082885) (lf 114912724082885)) (lf 15906676909) (lf 3375485))) (node (node (node (lf 1597603) (lf 963872583899070522) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 98962489688116) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 7969660049559096819724) (lf 135804250415303) (lf 135804250415303)) (lf 2039929)) (node (node (lf 1433739) (lf 1026920777309929500) (lf 1433739) (lf 1433739)) (node (lf 34638576148527) (lf 1026932871938129996) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332555800657) (lf 8781695105466144456742) (lf 53332555800657) (lf 53332555800657)) (lf 3309861)) (node (node (lf 50031738740763) (lf 112162400469046) (lf 50031738740763) (lf 50031738740763)) (node (lf 15503843527) (lf 1103486371437723656) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266394310) (lf 3342681)) (node (node (lf 90067113590792198824411146) (lf 6863008545114027376684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 1103489672254357546) (lf 5302214727) (lf 5302214727)) (lf 62129856946281) (lf 100064618266652))) (node (node (node (lf 10000375941) (lf 1117010364392734806) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025196665124454420) (lf 8486421108292781178934) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526963769431) (lf 7969687075554907602964) (lf 66526963769431) (lf 66526963769431)) (lf 2105581)) (node (node (lf 10403094675) (lf 1080976068271767580) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 116554675732564) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8560289158177139441734) (lf 15504007363) (lf 15504007363)) (lf 3326257)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (node (lf 14027366537) (lf 1103492968776024076) (lf 14027366537) (lf 14027366537)) (lf 15638257893) (lf 3424613)) (node (node (lf 26941055082509) (lf 918828888023990316) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1103500668712976446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445818464107210014928) (lf 12214951990))) (node (node (node (lf 1122313) (lf 786460) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 1026920777310273590) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 7969741119849947774998) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195139)) (node (node (lf 10182836931262867980292) (lf 125351037239324) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042021443) (lf 1026938369496318038) (lf 55531042021443) (lf 55531042021443)) (lf 128108474179749) (lf 3309887)) (node (node (lf 55528894275619) (lf 136353669906516) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500754599946) (lf 1103489670912180246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 130857051963562) (lf 3441009)) (node (node (lf 3288719403) (lf 1080958476085887020) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 999910175803162698) (lf 14295916739) (lf 14295916739)) (lf 2023651) (lf 15301927012)))) (node (node (node (node (lf 1138821) (lf 1026919680415924276) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 8855355988668131672116) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 8191327221019652587528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 974951)) (node (node (lf 112711552835717) (lf 98962086723612) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 1116994970223116346) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 8560262112390119358490) (lf 53332690034719) (lf 53332690034719)) (lf 3293455)) (node (node (lf 963870385950048390) (lf 100067638165556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377182341) (lf 1080990361923141728) (lf 125908377182341) (lf 125908377182341)) (lf 131407277777095) (lf 3211601)) (node (node (lf 10847144907794593103878) (lf 136354877866086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 1103475378334548006) (lf 121510062301325) (lf 121510062301325)) (lf 62129856897071) (lf 3473789))) (node (node (node (lf 1409359877) (lf 963886877550231636) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 1080962874132398132) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068487) (lf 8559964867118130970636) (lf 135804653068487) (lf 135804653068487)) (lf 13872496543863466164312)) (node (node (lf 1695919) (lf 918836583665713180) (lf 1695919) (lf 1695919)) (node (lf 4228309039) (lf 1080976068271931468) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 8560145030894435418160) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260711)) (node (node (lf 15944730714125) (lf 12214599734) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027382981) (lf 1103496267042521096) (lf 14027382981) (lf 14027382981)) (lf 9076870068535266164902) (lf 3490139)) (node (node (lf 11745468587) (lf 819749696624312364) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 1103509463463952426) (lf 7449731143) (lf 7449731143)) (lf 62129856716849) (lf 9328918556))) (node (node (node (lf 13221666949) (lf 136348502524000) (lf 13221666949) (lf 13221666949)) (node (lf 1098977826827436180) (lf 8412670160794827784246) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549304248956297302) (lf 8560081965106489327636) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 1941725)) (node (node (lf 12013723795) (lf 116554675683356) (lf 12013723795) (lf 12013723795)) (node (lf 5570617411) (lf 1026937269984690260) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 8560262138778398425162) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 2886000675) (lf 13690945612) (lf 2886000675) (lf 2886000675)) (node (lf 15638143185) (lf 1103512759985618956) (lf 15638143185) (lf 15638143185)) (lf 16175145189) (lf 3408231)) (node (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716465226540220432) (lf 1103500669115629636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 9445818464106941382832) (lf 14228185172))) (node (node (node (lf 145136138895364) (lf 16643981340) (lf 145136138895364) (lf 145136138895364)) (node (lf 1107989974220161190) (lf 8486529194683838267446) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321755) (lf 7969849206241004863510) (lf 6510321755) (lf 6510321755)) (lf 3482023)) (node (node (lf 12147925125) (lf 1117018059967332380) (lf 12147925125) (lf 12147925125)) (node (lf 11953940561512599404548) (lf 8486529212276024311894) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003056068993060733092) (lf 3195205)) (node (node (lf 99517413499043) (lf 126458199326806) (lf 99517413499043) (lf 99517413499043)) (node (lf 927853687049044106) (lf 1103503964563554326) (lf 927853687049044106) (lf 927853687049044106)) (lf 7584194605) (lf 3391859)) (node (node (lf 3154468903) (lf 8855473077860397006892) (lf 3154468903) (lf 3154468903)) (node (lf 963886882651390098) (lf 999913474338046032) (lf 963886882651390098) (lf 963886882651390098)) (lf 1859763) (lf 15435874315))))) (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 7527109350565335220276) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632852) (lf 1103509466550960216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958549)) (node (node (lf 221195) (lf 963864884028997660) (lf 221195) (lf 221195)) (node (lf 8120623157) (lf 8486421110491804434490) (lf 8120623157) (lf 8120623157)) (node (lf 6510321741) (lf 8191327228716233981974) (lf 6510321741) (lf 6510321741)) (lf 3260681)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 125907840311491) (lf 125351037239386) (lf 125907840311491) (lf 125907840311491)) (lf 61029942616135) (lf 3260743)) (node (node (lf 125905692565637) (lf 15435874394) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551710733) (lf 1103473179177041956) (lf 59928551710733) (lf 59928551710733)) (lf 1941733) (lf 3408249))) (node (node (node (lf 1335431) (lf 954863185889493046) (lf 1335431) (lf 1335431)) (node (lf 1369155862660497424) (lf 9150539922645040398388) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 48934106488855) (lf 6272559594774731063308) (lf 48934106488855) (lf 48934106488855)) (lf 16712130791)) (node (node (lf 253969) (lf 1116991671687872540) (lf 253969) (lf 253969)) (node (lf 4094124085) (lf 954875277631717452) (lf 4094124085) (lf 4094124085)) (node (lf 105784551419033653416149022) (lf 8560289139485441769508) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277079)) (node (node (lf 1220745) (lf 12080332852) (lf 1220745) (lf 1220745)) (node (lf 12027736550504384708614) (lf 1103463281693196296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 131407143526599) (lf 3424597)) (node (node (lf 127005875364007) (lf 7896017206044386557996) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 1103492970520854566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175194287) (lf 3408255))) (node (node (node (lf 4630618117) (lf 1026937272601968724) (lf 4630618117) (lf 4630618117)) (node (lf 12550824099) (lf 837769592289312822) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 8560054939110678544396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410180968664)) (node (node (lf 3288473609) (lf 1035930175722176540) (lf 3288473609) (lf 3288473609)) (node (lf 105015844192430) (lf 8855473095452583051340) (lf 105015844192430) (lf 105015844192430)) (node (lf 6913024067) (lf 8560262132181328658494) (lf 6913024067) (lf 6913024067)) (lf 3244331)) (node (node (lf 85837127663780156267462668) (lf 112162668904506) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638077639) (lf 666609718516678668) (lf 15638077639) (lf 15638077639)) (lf 66528037642343) (lf 3375457)) (node (node (lf 6862972516324592599178) (lf 837764094731173932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1103496269726875696) (lf 16040730831) (lf 16040730831)) (lf 13577312605488510992432) (lf 11543863340))) (node (node (node (lf 188423) (lf 12080021532) (lf 188423) (lf 188423)) (node (lf 4228309015) (lf 8855401025763917086774) (lf 4228309015) (lf 4228309015)) (node (lf 1777879) (lf 7674755343157132083220) (lf 1777879) (lf 1777879)) (lf 210014640521278)) (node (node (lf 1220629) (lf 117654187327516) (lf 1220629) (lf 1220629)) (node (lf 15235326147) (lf 9150611997831264501844) (lf 15235326147) (lf 15235326147)) (lf 59930430971941) (lf 3277113)) (node (node (lf 11476983971) (lf 136353133035596) (lf 11476983971) (lf 11476983971)) (node (lf 972891882010476680) (lf 1103500665894404116) (lf 972891882010476680) (lf 972891882010476680)) (lf 16040878251) (lf 3162479)) (node (node (lf 130304007577765) (lf 963864884700430380) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422773452) (lf 1103500669249847366) (lf 131955422773452) (lf 131955422773452)) (lf 811059) (lf 14362001419)))) (node (node (node (node (lf 286731) (lf 837764098019508268) (lf 286731) (lf 286731)) (node (lf 16040468655) (lf 8412553066105004310580) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785989) (lf 5460866824533992112136) (lf 121510330785989) (lf 121510330785989)) (lf 2007253)) (node (node (lf 1269899) (lf 1035922479140667420) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 9150539925943575281722) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 7969741122048971030554) (lf 6241755165) (lf 6241755165)) (lf 3195149)) (node (node (lf 10256777044238822162438) (lf 117659287601196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 13758931077) (lf 1035953265466703962) (lf 13758931077) (lf 13758931077)) (lf 61029808136231) (lf 3195211)) (node (node (lf 1026915284114751620) (lf 15435874400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947084) (lf 1103490771363348516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16175177933) (lf 3506553))) (node (node (node (lf 1597579) (lf 100064887046198) (lf 1597579) (lf 1597579)) (node (lf 131953275027628) (lf 8486466143189543338036) (lf 131953275027628) (lf 131953275027628)) (node (lf 103367511432038939215151126) (lf 7305577262904345001996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 647199) (lf 963870381587218460) (lf 647199) (lf 647199)) (node (lf 4094074909) (lf 8412679180088710447180) (lf 4094074909) (lf 4094074909)) (node (lf 14967029966) (lf 8560145025396877279270) (lf 14967029966) (lf 14967029966)) (lf 3490077)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (node (lf 14430036163) (lf 1103473177297993736) (lf 14430036163) (lf 14430036163)) (lf 135805726941351) (lf 3424599)) (node (node (lf 1035927981531652230) (lf 8486313016404165951532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 1103509463195516966) (lf 5436465223) (lf 5436465223)) (lf 16040911023) (lf 1105931))) (node (node (node (lf 9463472261) (lf 117657073041494) (lf 9463472261) (lf 9463472261)) (node (lf 4094074917) (lf 7896125297933001785398) (lf 4094074917) (lf 4094074917)) (node (lf 1777753) (lf 8560262104693537964044) (lf 1777753) (lf 1777753)) (lf 761917)) (node (node (lf 1543675923) (lf 112156226453532) (lf 1543675923) (lf 1543675923)) (node (lf 2105521) (lf 8486466160781729382484) (lf 2105521) (lf 2105521)) (node (lf 15369789635) (lf 8560226107782356140102) (lf 15369789635) (lf 15369789635)) (lf 3211569)) (node (node (lf 6375596059) (lf 12483035194) (lf 6375596059) (lf 6375596059)) (node (lf 15637995657) (lf 1103478675124649996) (lf 15637995657) (lf 15637995657)) (lf 1621361844068098150) (lf 3514795)) (node (node (lf 26941055131661) (lf 8855274919476792344620) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1103512762401538096) (lf 14966972615) (lf 14966972615)) (lf 132507057856689) (lf 12214255623))) (node (node (node (lf 1237127) (lf 14227767324) (lf 1237127) (lf 1237127)) (node (lf 93696104730988573316399126) (lf 1035927976699183158) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2040025) (lf 8191048005539336503318) (lf 2040025) (lf 2040025)) (lf 2105585)) (node (node (lf 46731190509573) (lf 6443188252) (lf 46731190509573) (lf 46731190509573)) (node (lf 14161633475) (lf 1035945568885227606) (lf 14161633475) (lf 14161633475)) (lf 107598678076771388835266596) (lf 3440955)) (node (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874766004360) (lf 1103473178237517846) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 130857723248810) (lf 3342703)) (node (node (lf 1062944631225090188) (lf 1080958476085837868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5704933443) (lf 1103512763877933126) (lf 5704933443) (lf 5704933443)) (lf 2007267) (lf 1106016)))) (node (node (node (node (lf 548899) (lf 954862086377865268) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 7822338320538517733428) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406036) (lf 7969687068957837836296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147495)) (node (node (lf 80999653353768227677749252) (lf 918833285130780700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11584834534455804051498) (lf 8855401027962940342330) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690034775) (lf 8560181047596826542106) (lf 53332690034775) (lf 53332690034775)) (lf 3211535)) (node (node (lf 14429642899) (lf 126455380754476) (lf 14429642899) (lf 14429642899)) (node (lf 125908377247941) (lf 1035953265466703968) (lf 125908377247941) (lf 125908377247941)) (lf 108203214782563847118569510) (lf 3457357)) (node (node (lf 56628540137507) (lf 131956697071716) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912724082829) (lf 1103503965503078436) (lf 114912724082829) (lf 114912724082829)) (lf 15906480301) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 102263910301754) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959873587) (lf 1026919677798596660) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 8191020978444014092300) (lf 119311441649815) (lf 119311441649815)) (lf 8121147497)) (node (node (lf 1695883) (lf 1035927976698888220) (lf 1695883) (lf 1695883)) (node (lf 34638576148511) (lf 1035940071327088716) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 8560081977201117233194) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407)) (node (node (lf 10403070090) (lf 116560447045686) (lf 10403070090) (lf 10403070090)) (node (lf 15503909063) (lf 1103489669972656136) (lf 15503909063) (lf 15503909063)) (lf 9076870068535266394278) (lf 3359067)) (node (node (lf 10994466657705893576714) (lf 7527091331768779194412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 1103490771766001706) (lf 6375989323) (lf 6375989323)) (lf 62129856946257) (lf 116557292929052))) (node (node (node (lf 11074117765) (lf 1117010364661170262) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 8855355989767643299894) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 8559982885914686996500) (lf 66526963769429) (lf 66526963769429)) (lf 2105565)) (node (node (lf 12013707411) (lf 1117004865827602460) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 1026937269984641108) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 8781695123058330501190) (lf 15504007331) (lf 15504007331)) (lf 3375413)) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 15638143173) (lf 1103496267310956556) (lf 15638143173) (lf 15638143173)) (lf 16175145191) (lf 3457381)) (node (node (lf 90673421238059478307651620) (lf 8412634126500250615852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1712209) (lf 1103490773510832196) (lf 1712209) (lf 1712209)) (lf 9445818464107210014896) (lf 12483354682))) (node (node (node (lf 1188959098322862084) (lf 15301640220) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135802505322663) (lf 1035927976699232310) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955624935450) (lf 8191102048734865047574) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3252619)) (node (node (lf 12147925139) (lf 126450683084828) (lf 12147925139) (lf 12147925139)) (node (lf 55531042086981) (lf 1035945568885276758) (lf 55531042086981) (lf 55531042086981)) (lf 130307497435301) (lf 3350935)) (node (node (lf 55528894341157) (lf 14362034262) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 1103490770423824406) (lf 13893214411) (lf 13893214411)) (lf 1941613) (lf 3457393)) (node (node (lf 3288719399) (lf 1116987273641721900) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1103509465611436106) (lf 14295916691) (lf 14295916691)) (lf 2023635) (lf 15301640203)))) (node (node (node (node (lf 1204357) (lf 1116991672695062580) (lf 1204357) (lf 1204357)) (node (lf 62125695672337) (lf 9150503893848021368884) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 5534689831825006821388) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 94567463469188) (lf 98962489376796) (lf 94567463469188) (lf 94567463469188)) (node (lf 104466155454634) (lf 8855464078357723643962) (lf 104466155454634) (lf 104466155454634)) (node (lf 6510338135) (lf 8781623041275036631066) (lf 6510338135) (lf 6510338135)) (lf 3326223)) (node (node (lf 1237141) (lf 102266661453876) (lf 1237141) (lf 1237141)) (node (lf 8412670172895966150788) (lf 1117019159478976608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407277777063) (lf 3244369)) (node (node (lf 10847144912192639614982) (lf 136355548954736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 1103478676869480486) (lf 121509793800333) (lf 121509793800333)) (lf 7584211023) (lf 3506557))) (node (node (node (lf 2483101701) (lf 963886877818667092) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 9150611980239078457396) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 7969687071156861091852) (lf 122609976533143) (lf 122609976533143)) (lf 9445854497302812360920)) (node (node (lf 113261375733894) (lf 954865381221548060) (lf 113261375733894) (lf 113261375733894)) (node (lf 11732412989545260630046) (lf 1117004865827766348) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 8560181059691454447664) (lf 1859683) (lf 1859683)) (lf 3309863)) (node (node (lf 33537051025429) (lf 125356540198966) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564253893) (lf 1103500665089097736) (lf 14564253893) (lf 14564253893)) (lf 9076870067985174806694) (lf 3539291)) (node (node (lf 11611234467) (lf 8855256905078282829868) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 1103512761998884906) (lf 7449862223) (lf 7449862223)) (lf 62129722695761) (lf 125351036682251))) (node (node (node (lf 13221798021) (lf 136348770959456) (lf 13221798021) (lf 13221798021)) (node (lf 134152566636692) (lf 8486457137089800208438) (lf 134152566636692) (lf 134152566636692)) (node (lf 14564384981) (lf 8191210134026410508308) (lf 14564384981) (lf 14564384981)) (lf 140753864851676)) (node (node (lf 14161207443) (lf 1026937269984591900) (lf 14161207443) (lf 14161207443)) (node (lf 6644359235) (lf 1080980466318442580) (lf 6644359235) (lf 6644359235)) (node (lf 59930430972003) (lf 8560262142076933308496) (lf 59930430972003) (lf 59930430972003)) (lf 3522869)) (node (node (lf 11208532131) (lf 13690994764) (lf 11208532131) (lf 11208532131)) (node (lf 14564335753) (lf 1103472078591655956) (lf 14564335753) (lf 14564335753)) (lf 16712016101) (lf 3457383)) (node (node (lf 97318390292621) (lf 7896161321232462676012) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078771728) (lf 1103509465208782916) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 9445818463007429755056) (lf 14227767307))) (node (node (node (lf 145136608681990) (lf 810742494416699420) (lf 145136608681990) (lf 145136608681990)) (node (lf 1107989974220161174) (lf 9150611981338590085174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869909) (lf 8191210135125922136086) (lf 6241869909) (lf 6241869909)) (lf 3514795)) (node (node (lf 14295408773) (lf 1080990361923141660) (lf 14295408773) (lf 14295408773)) (node (lf 13758931139) (lf 9150611998930776129622) (lf 13758931139) (lf 13758931139)) (lf 9003074083391570215076) (lf 3227973)) (node (node (lf 125905692565667) (lf 131955757547606) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1103509462121775126) (lf 1679437) (lf 1679437)) (lf 7315693645) (lf 3424627)) (node (node (lf 4228243499) (lf 9150620983040286703660) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1103503968455868496) (lf 1744981) (lf 1744981)) (lf 1728691) (lf 15436177510))))) (node (node (node (node (node (lf 286725) (lf 16643981323) (lf 286725) (lf 286725)) (node (lf 11879702699) (lf 7822257255745224917044) (lf 11879702699) (lf 11879702699)) (node (lf 102762974708232082422267924) (lf 1103512765085892696) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 958517)) (node (node (lf 352267) (lf 94564040146972) (lf 352267) (lf 352267)) (node (lf 20938407988) (lf 9150503897146556252218) (lf 20938407988) (lf 20938407988)) (node (lf 6510321693) (lf 8560262110191096102934) (lf 6510321693) (lf 6510321693)) (lf 3293449)) (node (node (lf 47832447049751) (lf 102266124582956) (lf 47832447049751) (lf 47832447049751)) (node (lf 125908377182403) (lf 126450683084890) (lf 125908377182403) (lf 125908377182403)) (lf 61029942616103) (lf 3293511)) (node (node (lf 125906229436549) (lf 16107044954) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162629) (lf 1103475378200330276) (lf 59928820162629) (lf 59928820162629)) (lf 1941709) (lf 3424633))) (node (node (node (lf 1597575) (lf 963870384875814966) (lf 1597575) (lf 1597575)) (node (lf 11879702701) (lf 963869282344288308) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 6493920523659648335884) (lf 47834326425623) (lf 47834326425623)) (lf 16712130775)) (node (node (lf 385041) (lf 837769590141796380) (lf 385041) (lf 385041)) (node (lf 4094124077) (lf 8412670172889455689804) (lf 4094124077) (lf 4094124077)) (node (lf 14967029966) (lf 8560081975002093977638) (lf 14967029966) (lf 14967029966)) (lf 3293463)) (node (node (lf 1777813) (lf 12080382004) (lf 1777813) (lf 1777813)) (node (lf 12027736550504854511622) (lf 1103464381204840456) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407143526567) (lf 3490133)) (node (node (lf 819750800901554310) (lf 810742496966901804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898083468) (lf 1103496269055787046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507192058063) (lf 3441023))) (node (node (node (lf 2483200005) (lf 1117009264881107028) (lf 2483200005) (lf 2483200005)) (node (lf 12550824083) (lf 837769592691966006) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 7674638245168773726220) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 958525)) (node (node (lf 5435957257) (lf 1080966172666970140) (lf 5435957257) (lf 5435957257)) (node (lf 1564849) (lf 9150666036628746534988) (lf 1564849) (lf 1564849)) (node (lf 6913024035) (lf 8781695118660283990078) (lf 6913024035) (lf 6913024035)) (lf 3309867)) (node (node (lf 10478164998020038557708) (lf 116560715481146) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 14027382921) (lf 1103463281961631756) (lf 14027382921) (lf 14027382921)) (lf 66528037642341) (lf 3408225)) (node (node (lf 1417261) (lf 837764095133827116) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1103500667773452336) (lf 13893198023) (lf 13893198023)) (lf 13577312604388730732592) (lf 12080701492))) (node (node (node (lf 319495) (lf 12214255644) (lf 319495) (lf 319495)) (node (lf 3691307031) (lf 9150548930943806783542) (lf 3691307031) (lf 3691307031)) (node (lf 16711885013) (lf 8191291198819703324692) (lf 16711885013) (lf 16711885013)) (lf 210014103650366)) (node (node (lf 29139004465171) (lf 1026938369496236060) (lf 29139004465171) (lf 29139004465171)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (lf 57731139018789) (lf 3309881)) (node (node (lf 12013854883) (lf 117661971955796) (lf 12013854883) (lf 12013854883)) (node (lf 1044949476048404616) (lf 1103503964429336596) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16040681643) (lf 3244399)) (node (node (lf 792728653582860428) (lf 8855401020266358947884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 999907976779907142) (lf 1728595) (lf 1728595)) (lf 679987) (lf 14362435670)))) (node (node (node (node (lf 548875) (lf 1026915282369413164) (lf 548875) (lf 548875)) (node (lf 11745452199) (lf 8486340042399976734772) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 7674476113383164837896) (lf 121510599237781) (lf 121510599237781)) (lf 2007221)) (node (node (lf 1400971) (lf 1116987273641295900) (lf 1400971) (lf 1400971)) (node (lf 34638710399027) (lf 963872580879171642) (lf 34638710399027) (lf 34638710399027)) (node (lf 14832804045) (lf 8191102050933888303130) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 10256777044239291965446) (lf 11543461932) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15369674949) (lf 1117018059967332442) (lf 15369674949) (lf 15369674949)) (lf 108203214782563847118798918) (lf 3244363)) (node (node (lf 1026919682161262724) (lf 16107044960) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100344827939107644646129676) (lf 1103492970386636836) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16175177901) (lf 3187075))) (node (node (node (lf 1335443) (lf 1026920779927552054) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 8855401024664405458996) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 7453151215494289850380) (lf 119311441748167) (lf 119311441748167)) (lf 16577650871)) (node (node (lf 647215) (lf 100061598367772) (lf 647215) (lf 647215)) (node (lf 4094009373) (lf 8486466156383682871372) (lf 4094009373) (lf 4094009373)) (node (lf 14967029966) (lf 8191327237512327004198) (lf 14967029966) (lf 14967029966)) (lf 3522845)) (node (node (lf 32437539397651) (lf 136351522422836) (lf 32437539397651) (lf 32437539397651)) (node (lf 15503777987) (lf 1103475376321282056) (lf 15503777987) (lf 15503777987)) (lf 131407143297191) (lf 3490135)) (node (node (lf 8486322024707295297670) (lf 8855247897879028072492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1103512761730449446) (lf 6376005711) (lf 6376005711)) (lf 1080995317645164718) (lf 1105948))) (node (node (node (lf 11074084997) (lf 117656804655190) (lf 11074084997) (lf 11074084997)) (node (lf 4094074901) (lf 918834385582129206) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348821) (lf 8781650055176219508748) (lf 53332287348821) (lf 53332287348821)) (lf 1711431637323710524)) (node (node (lf 1812111379) (lf 1026932871938015260) (lf 1812111379) (lf 1812111379)) (node (lf 17181425840) (lf 8855401042256591503444) (lf 17181425840) (lf 17181425840)) (node (lf 15369789603) (lf 8191327255104513048646) (lf 15369789603) (lf 15369789603)) (lf 3244337)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (node (lf 14564335813) (lf 1103489670241091596) (lf 14564335813) (lf 14564335813)) (lf 1621361844068098148) (lf 3375461)) (node (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1103490773108179006) (lf 16040714439) (lf 16040714439)) (lf 141303419314353) (lf 12214919222))) (node (node (node (lf 1368199) (lf 14362001436) (lf 1368199) (lf 1368199)) (node (lf 105015642841255) (lf 1080963973643976758) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 8559982887014198624278) (lf 52232909840411) (lf 52232909840411)) (lf 3162371)) (node (node (lf 46732801187861) (lf 125351037190172) (lf 46732801187861) (lf 46732801187861)) (node (lf 8338874188302428700867) (lf 1080981565830021206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 107598678076773038304034852) (lf 3506491)) (node (node (lf 8338730055520019054755) (lf 126458065109076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1103478675795738646) (lf 1663051) (lf 1663051)) (lf 130857723052202) (lf 3375473)) (node (node (lf 1062946280693858444) (lf 1116987273641672748) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1103496271471706186) (lf 6107619411) (lf 6107619411)) (lf 2007251) (lf 786443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869285364187188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 918833286473154612) (lf 16040452263) (lf 16040452263)) (node (lf 9002984002601856041108) (lf 8560036922513145774088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147479)) (node (node (lf 81000833945388945089052676) (lf 954862082686615580) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11584834534455804051482) (lf 9150548933142830039098) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690034767) (lf 7969903251635556663322) (lf 53332690034767) (lf 53332690034767)) (lf 3244303)) (node (node (lf 14429905047) (lf 131952938975276) (lf 14429905047) (lf 14429905047)) (node (lf 117111747289221) (lf 1080989262411497568) (lf 117111747289221) (lf 117111747289221)) (lf 128108608643271) (lf 3490125)) (node (node (lf 56628540203047) (lf 136354743648356) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 1103509463061299236) (lf 112713566560397) (lf 112713566560397)) (lf 1957999) (lf 3416479))) (node (node (node (lf 1089541) (lf 1026932874555457612) (lf 1089541) (lf 1089541)) (node (lf 12282405043) (lf 1116991671688183860) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631495) (lf 8559955859918876213260) (lf 122609976631495) (lf 122609976631495)) (lf 8121147481)) (node (node (lf 1433735) (lf 1080963973643681820) (lf 1433735) (lf 1433735)) (node (lf 4228341815) (lf 1117004865827717196) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348696) (lf 8560181056392919564330) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559)) (node (node (lf 12483518602) (lf 117659958689846) (lf 12483518602) (lf 12483518602)) (node (lf 127008023044291) (lf 1103490769484300296) (lf 127008023044291) (lf 127008023044291)) (lf 8781695141208057757862) (lf 3391835)) (node (node (lf 10994520702001000833034) (lf 7822239236948668891180) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 7449731147) (lf 1103500667370799146) (lf 7449731147) (lf 7449731147)) (lf 62129856913489) (lf 117656804573212))) (node (node (node (lf 13221601413) (lf 9328918618) (lf 13221601413) (lf 13221601413)) (node (lf 134152566751396) (lf 9150503894947532996662) (lf 134152566751396) (lf 134152566751396)) (node (lf 1549291054346977364) (lf 8191102047635353419796) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2007277)) (node (node (lf 14161191059) (lf 963886874261880860) (lf 14161191059) (lf 14161191059)) (node (lf 6644342851) (lf 1035944469373599828) (lf 6644342851) (lf 6644342851)) (node (lf 1859779) (lf 8560226109981379395658) (lf 1859779) (lf 1859779)) (lf 3391797)) (node (node (lf 2617548835) (lf 116561923440716) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 1103500665357533196) (lf 14564237449) (lf 14564237449)) (lf 16712016103) (lf 3506533)) (node (node (lf 90673421238057828838834188) (lf 8486421102795223040044) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 1103492972534120516) (lf 62128917192781) (lf 62128917192781)) (lf 8892402629997261095088) (lf 12483387450))) (node (node (node (lf 1188959098322862084) (lf 15435874332) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135801968320663) (lf 1080963973644025910) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765561280206010400794) (lf 8560054944608236683286) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3318163)) (node (node (lf 14295408787) (lf 131948912312348) (lf 14295408787) (lf 14295408787)) (node (lf 55531042021381) (lf 1080981565830070358) (lf 55531042021381) (lf 55531042021381)) (lf 9003074085041039229124) (lf 3547567)) (node (node (lf 10773132750418740527108) (lf 14362083414) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980291) (lf 1103496267982045206) (lf 13758980291) (lf 13758980291)) (lf 7584194661) (lf 3482023)) (node (node (lf 4228259887) (lf 8855464070661142249516) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1103512764146368586) (lf 14430134467) (lf 14430134467)) (lf 2023603) (lf 15301959780)))) (node (node (node (node (lf 1335429) (lf 1116991672963498036) (lf 1335429) (lf 1335429)) (node (lf 1369121227842879504) (lf 954862083492184116) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106587207) (lf 5682263784414951669772) (lf 48934106587207) (lf 48934106587207)) (lf 974903)) (node (node (lf 112159649513604) (lf 1026919677798285340) (lf 112159649513604) (lf 112159649513604)) (node (lf 104466155454618) (lf 9150611983537613340730) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690001951) (lf 8560054952304818077732) (lf 53332690001951) (lf 53332690001951)) (lf 3195157)) (node (node (lf 10134659209) (lf 112162266251316) (lf 10134659209) (lf 10134659209)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (lf 135805324288199) (lf 3342673)) (node (node (lf 10847144912193109417990) (lf 6862999537914772619308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898132676) (lf 1103486373450989606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13503521126143398363182) (lf 3539325))) (node (node (node (lf 4630585349) (lf 116557561413716) (lf 4630585349) (lf 4630585349)) (node (lf 12550856883) (lf 8855473082258443518004) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 7674584201973245181964) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410315284712)) (node (node (lf 1140957193) (lf 963872580610506780) (lf 1140957193) (lf 1140957193)) (node (lf 12819325111) (lf 8486529206778466173004) (lf 12819325111) (lf 12819325111)) (node (lf 6913040483) (lf 8560262124484747264048) (lf 6913040483) (lf 6913040483)) (lf 3326247)) (node (node (lf 33537050976269) (lf 126456051843126) (lf 33537050976269) (lf 33537050976269)) (node (lf 15637995717) (lf 1103503963624030216) (lf 15637995717) (lf 15637995717)) (lf 1908841) (lf 3277151)) (node (node (lf 12550774955) (lf 7527109346167288709164) (lf 12550774955) (lf 12550774955)) (node (lf 14027448523) (lf 1103489672657010736) (lf 14027448523) (lf 14027448523)) (lf 62129722499121) (lf 136348502523932))) (node (node (node (lf 7231862348606289805445) (lf 1117018061242564708) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1499191) (lf 8855392018564662329398) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 8560145015501272629268) (lf 136903762043093) (lf 136903762043093)) (lf 7449862207)) (node (node (lf 12013756563) (lf 1035944469373550620) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 1117009263874277460) (lf 13356277955) (lf 13356277955)) (node (lf 57731139264581) (lf 8781650092559614853200) (lf 57731139264581) (lf 57731139264581)) (lf 3424567)) (node (node (lf 11476967587) (lf 125358016593996) (lf 11476967587) (lf 11476967587)) (node (lf 15638077577) (lf 1103478675661520916) (lf 15638077577) (lf 15638077577)) (lf 16712081641) (lf 3178857)) (node (node (lf 130304007577771) (lf 954857685445673004) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448525) (lf 1103512763743715396) (lf 14027448525) (lf 14027448525)) (lf 974947) (lf 14228217940))) (node (node (node (lf 1122437) (lf 819749693805658140) (lf 1122437) (lf 1122437)) (node (lf 1107986125593821334) (lf 8855473083357955145782) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869901) (lf 8560181045397803286550) (lf 6241869901) (lf 6241869901)) (lf 3178761)) (node (node (lf 14295670933) (lf 1117019159478976540) (lf 14295670933) (lf 14295670933)) (node (lf 14295802051) (lf 8855473100950141190230) (lf 14295802051) (lf 14295802051)) (lf 9003074085041038983332) (lf 3162439)) (node (node (lf 125906229436579) (lf 136353804124246) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535388921925) (lf 1103489671180615706) (lf 44535388921925) (lf 44535388921925)) (lf 7315693613) (lf 3506547)) (node (node (lf 7449468971) (lf 9150666019036560490540) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1103509466014089296) (lf 46734814781461) (lf 46734814781461)) (lf 1108019663920054450) (lf 16107233392))))) (node (node (node (node (node (lf 548869) (lf 16644137080) (lf 548869) (lf 548869)) (node (lf 11879702695) (lf 7896044232040197341236) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726246480931749908) (lf 1103509466953613406) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2040053)) (node (node (lf 614411) (lf 94564442800156) (lf 614411) (lf 614411)) (node (lf 20938948662) (lf 7896161328929044070458) (lf 20938948662) (lf 20938948662)) (node (lf 6241820749) (lf 8560289131788860375062) (lf 6241820749) (lf 6241820749)) (lf 3326217)) (node (node (lf 10256632915856606773254) (lf 112161729380396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14295867589) (lf 131948912312410) (lf 14295867589) (lf 14295867589)) (lf 57731273252903) (lf 3342663)) (node (node (lf 810742502000967812) (lf 16643981402) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 1103478676735262756) (lf 44535388872717) (lf 44535388872717)) (lf 1941677) (lf 3449251))) (node (node (node (lf 1204363) (lf 963870385144250422) (lf 1204363) (lf 1204363)) (node (lf 16174686383) (lf 963869282746941492) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 7010429357724455305228) (lf 52232641372183) (lf 52232641372183)) (lf 16712130743)) (node (node (lf 647185) (lf 918834384642424860) (lf 647185) (lf 647185)) (node (lf 4094124061) (lf 8855392030659290234956) (lf 4094124061) (lf 4094124061)) (node (lf 1827030) (lf 7969849215037097885734) (lf 1827030) (lf 1827030)) (lf 3326231)) (node (node (lf 1777801) (lf 125356405981236) (lf 1777801) (lf 1777801)) (node (lf 98531217821735768159698950) (lf 1103466580228128776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 127008828350631) (lf 3539285)) (node (node (lf 1035923583015338118) (lf 810742497369554988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1103500667102363686) (lf 1695823) (lf 1695823)) (lf 132507192058031) (lf 3473791))) (node (node (node (lf 4630683653) (lf 1117009265149542484) (lf 4630683653) (lf 4630683653)) (node (lf 6863008549520194945170) (lf 8486340043499488362550) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 8560081960708442816524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 893021)) (node (node (lf 5436219409) (lf 1116994970222805020) (lf 5436219409) (lf 5436219409)) (node (lf 17248542897) (lf 963886874932985940) (lf 17248542897) (lf 17248542897)) (node (lf 15504023779) (lf 8781650085962545086532) (lf 15504023779) (lf 15504023779)) (lf 3457325)) (node (node (lf 2080595991) (lf 117660227125306) (lf 2080595991) (lf 2080595991)) (node (lf 15638143175) (lf 1103472078054785036) (lf 15638143175) (lf 15638143175)) (lf 1621357445551800420) (lf 3440993)) (node (node (lf 26941055131685) (lf 8412553061706957799468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1103503966308384816) (lf 14966972619) (lf 14966972619)) (lf 132507192074449) (lf 12080021515))) (node (node (node (lf 581639) (lf 12482723868) (lf 581639) (lf 581639)) (node (lf 34638307680295) (lf 100062001315894) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777877) (lf 8560226080294565445652) (lf 1777877) (lf 1777877)) (lf 17249018097)) (node (node (lf 46731190509587) (lf 1035945568885194780) (lf 46731190509587) (lf 46731190509587)) (node (lf 14161600707) (lf 9150666041026793046100) (lf 14161600707) (lf 14161600707)) (lf 107598678076773038304280644) (lf 3359035)) (node (node (lf 15235080355) (lf 14227816532) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874094915720) (lf 1103509461987557396) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 15235375275) (lf 3285391)) (node (node (lf 1062946280693907620) (lf 9150548925446248644652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 1103503967784779846) (lf 5839167571) (lf 5839167571)) (lf 13651122103079349665842) (lf 737291)))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 12819226795) (lf 8855274923874838855732) (lf 12819226795) (lf 12819226795)) (node (lf 121510330671253) (lf 8191020976244990836744) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 1663115) (lf 819754091852234780) (lf 1663115) (lf 1663115)) (node (lf 34638710399003) (lf 963872581281824826) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832795852) (lf 7969759136447480545306) (lf 14832795852) (lf 14832795852)) (lf 3326221)) (node (node (lf 84023517546408279781031942) (lf 11543511084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14295801989) (lf 1080990361923141722) (lf 14295801989) (lf 14295801989)) (lf 108203214782563847118798886) (lf 3342667)) (node (node (lf 8412526040113556504708) (lf 16643981408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114897932) (lf 1103496268921569316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906676941) (lf 3219847))) (node (node (node (lf 1597587) (lf 1080963975456096310) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 9150548929844295155764) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 7674512144379207122956) (lf 122610110881991) (lf 122610110881991)) (lf 1117028512710705334)) (node (node (lf 81605370723245044590002182) (lf 100062001020956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564735) (lf 9150548943038434689100) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 8560262118987189125158) (lf 53332690018385) (lf 53332690018385)) (lf 3195173)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (node (lf 14430101703) (lf 1103478674856214536) (lf 14430101703) (lf 14430101703)) (lf 135805189808295) (lf 3277145)) (node (node (lf 1400875) (lf 9150395803058917769260) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1103478677137915946) (lf 7449747535) (lf 7449747535)) (lf 1974385) (lf 1138716))) (node (node (node (lf 13221568645) (lf 117657073090646) (lf 13221568645) (lf 13221568645)) (node (lf 3557072917) (lf 8412634131997808754742) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 8559964871516177481748) (lf 66526426882133) (lf 66526426882133)) (lf 2105589)) (node (node (lf 1812127763) (lf 1035940071326973980) (lf 1812127763) (lf 1812127763)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 8560262136579375169606) (lf 1892579) (lf 1892579)) (lf 3309873)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (node (lf 15638077637) (lf 1103490769752735756) (lf 15638077637) (lf 15638077637)) (lf 132506789404901) (lf 3391845)) (node (node (lf 33538393350181) (lf 7822338316140471222316) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 1103492972131467326) (lf 16040845519) (lf 16040845519)) (lf 132506789224625) (lf 12214255627))) (node (node (node (lf 1630343) (lf 737308) (lf 1630343) (lf 1630343)) (node (lf 100617327796375) (lf 1116992771199811638) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955625001034) (lf 8560027923010472411158) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3187075)) (node (node (lf 46732801122309) (lf 136347495645212) (lf 46732801122309) (lf 46732801122309)) (node (lf 1613893) (lf 1117010363385856086) (lf 1613893) (lf 1613893)) (lf 125909316706469) (lf 3522875)) (node (node (lf 1351717) (lf 131955623329876) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 1103486372377247766) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 129757540335786) (lf 3408241)) (node (node (lf 1433647) (lf 1026915279752134700) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1103500669518282826) (lf 14430150867) (lf 14430150867)) (lf 2007219) (lf 1138784)))) (node (node (node (node (lf 1106053) (lf 98965375418420) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 8486421107193269551156) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 8191246156226359771144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147447)) (node (node (lf 81000834017446539126980612) (lf 963869282075574300) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11584825526706189451290) (lf 1116994970223067194) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338139) (lf 8191327230915257237530) (lf 6510338139) (lf 6510338139)) (lf 3260687)) (node (node (lf 118209782145171) (lf 136350985551916) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311429) (lf 1117018059967332448) (lf 125907840311429) (lf 125907840311429)) (lf 128108608643239) (lf 3178833)) (node (node (lf 10846928735012479320070) (lf 131956831289446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 1103512761596231716) (lf 114912724033677) (lf 114912724033677)) (lf 7584211047) (lf 3441021))) (node (node (node (lf 872488965) (lf 1117004867103031372) (lf 872488965) (lf 872488965)) (node (lf 12550840499) (lf 1035926877187604532) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 8781316788803793485836) (lf 118211661586583) (lf 118211661586583)) (lf 8121032793)) (node (node (lf 1695879) (lf 1116992771199516700) (lf 1695879) (lf 1695879)) (node (lf 4228341791) (lf 1035940071327137868) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348688) (lf 8560262121186212380714) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227943)) (node (node (lf 102264984453258) (lf 12214550582) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466157489704943750) (lf 1103492968507588616) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9076843046387410583718) (lf 3440987)) (node (node (lf 10994520702000933650442) (lf 819749696221659180) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 1103503965905731626) (lf 6375989319) (lf 6375989319)) (lf 62129856913457) (lf 117657073008668))) (node (node (node (lf 11074183301) (lf 125353654517850) (lf 11074183301) (lf 11074183301)) (node (lf 134152566751380) (lf 7896161326730020814902) (lf 134152566751380) (lf 134152566751380)) (node (lf 1549304248486510676) (lf 8560054943508725055508) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 2007261)) (node (node (lf 10403111059) (lf 116554273030172) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1117009263874228308) (lf 5033746499) (lf 5033746499)) (node (lf 1859747) (lf 8191327257303536304202) (lf 1859747) (lf 1859747)) (lf 3424565)) (node (node (lf 2885984291) (lf 117661435084876) (lf 2885984291) (lf 2885984291)) (node (lf 15637979273) (lf 1103509461450686476) (lf 15637979273) (lf 15637979273)) (lf 136905372803301) (lf 3359079)) (node (node (lf 90673421238059478307602444) (lf 8855355984270085161004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12396644407632502292496) (lf 1103496271069052996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 9445818464107209818288) (lf 13691314252))) (node (node (node (lf 1188959098322862084) (lf 16107044892) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 855784546461073558) (lf 1116992771199860790) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 8560081966206000955414) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 117110136283283) (lf 136347495694364) (lf 117110136283283) (lf 117110136283283)) (node (lf 11953868503918561476612) (lf 1117010363385905238) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9003074085041039229092) (lf 3178821)) (node (node (lf 10773348923200854310916) (lf 125358687682646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893198019) (lf 1103500666028621846) (lf 13893198019) (lf 13893198019)) (lf 7584194637) (lf 3359091)) (node (node (lf 7449485359) (lf 9150611975841031946284) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1103500669920936016) (lf 14430134419) (lf 14430134419)) (lf 1859795) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 918834388870463542) (lf 1597573) (lf 1597573)) (node (lf 11216124826914795126800) (lf 8486457135990288580660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 6051198665889813790732) (lf 52232775721031) (lf 52232775721031)) (lf 7986798647)) (node (node (lf 918828891447050372) (lf 1035926877187244060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104466155389082) (lf 8855473085556978401338) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338079) (lf 8560081973902582349860) (lf 6510338079) (lf 6510338079)) (lf 3162391)) (node (node (lf 1237129) (lf 116560312827956) (lf 1237129) (lf 1237129)) (node (lf 12027664488512300269574) (lf 9150666049822886068324) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 135805324288167) (lf 3375445)) (node (node (lf 88859811120685952352403462) (lf 7527082324569524437036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8117504253868195217548) (lf 1103489671985922086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194343) (lf 3359103))) (node (node (node (lf 1409392645) (lf 116557293027412) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 9150620987438333214772) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 8191093036038052151308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058410315284696)) (node (node (lf 3288473613) (lf 102260621656092) (lf 3288473613) (lf 3288473613)) (node (lf 12819325103) (lf 8855464088253328293964) (lf 12819325103) (lf 12819325103)) (node (lf 6778806339) (lf 8560181067388035842110) (lf 6778806339) (lf 6778806339)) (lf 3162411)) (node (node (lf 10478164998020038606868) (lf 131953610063926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 13356277897) (lf 1103509461182251016) (lf 13356277897) (lf 13356277897)) (lf 62129454243941) (lf 3318163)) (node (node (lf 11745452195) (lf 7822257251347178405932) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 1103490772168654896) (lf 14027448519) (lf 14027448519)) (lf 62129454063665) (lf 136348770959388))) (node (node (node (lf 1105927) (lf 1080990363735162982) (lf 1105927) (lf 1105927)) (node (lf 3691405351) (lf 9150539923744552026166) (lf 3691405351) (lf 3691405351)) (node (lf 14564384981) (lf 8191246162823429537812) (lf 14564384981) (lf 14564384981)) (lf 210014640652382)) (node (node (lf 14161240211) (lf 1117009263874179100) (lf 14161240211) (lf 14161240211)) (node (lf 13624713411) (lf 8486529211176512684116) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520133) (lf 8781695128555888640080) (lf 59930162520133) (lf 59930162520133)) (lf 3178809)) (node (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 15638143113) (lf 1103490770289606676) (lf 15638143113) (lf 15638143113)) (lf 1117024664621465828) (lf 3228009)) (node (node (lf 95119232770189) (lf 8412670155297269645356) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948559) (lf 1103492972668338246) (lf 16174948559) (lf 16174948559)) (lf 974931) (lf 14362001415))) (node (node (node (lf 1138699) (lf 918828887084204060) (lf 1138699) (lf 1138699)) (node (lf 1107989974220062870) (lf 918836584605384762) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869853) (lf 8560199059796312801302) (lf 6241869853) (lf 6241869853)) (lf 3211529)) (node (node (lf 117110136283269) (lf 1117024657037197340) (lf 117110136283269) (lf 117110136283269)) (node (lf 15369543875) (lf 9150621006130030886998) (lf 15369543875) (lf 15369543875)) (lf 1892455) (lf 3211591)) (node (node (lf 99517413499013) (lf 786522) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 1103490770692259866) (lf 44535388921869) (lf 44535388921869)) (lf 7315497005) (lf 3252619)) (node (node (lf 4228243495) (lf 6863008549512073887796) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1103512764549021776) (lf 48933972254741) (lf 48933972254741)) (lf 991349) (lf 16107266160))))))
set_option maxRecDepth 524288 in
private def p29061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6920d6c06d035906a603681a8834f01b40d341ab80da06aa0e1c08d038533e60468cf88c77181c31d44138c16104a08cc06b02310276044809c8137022404d40a18112028227ac60909e913f630484fc89f3182427c44fb8c1213ea20cc60b0831105630584148823182c20844178c16105a12bc60d04ad096e306825a8c7b181c31e46418c0e1902676c08b19d904ce04581329a4f18346934ce780da339a711c2171b85388626a80328d8f1dd436346cb899215ba360c6cb0d81387e2c9839c80f7030c03d433780de0cda378c73f0de11aee06186ba9c3b194c1664e1b84ca1aea387c6f30e1d3866017831a9c2f04440704e1582b6062a709c333088936fe6df81b69bff0f2c29d469780ca37fa057c697015d38461df80ba9c1f16e41ec4e0d810a36e2705c6fd0cf919d603080870cea3692704c3430ba5381e2dc82229c0b0b5c1b847018e0202ba6c0c1f91b01380e37f870b8f1e1c2a700c08d040a02ea6ffc261033d1a4624d83da80ef018405786910f1a19f403b8005032137f60308dfc9b3302bc6cc81089bfb001c03b4dfb80da081c05d4df98b5e0f6a6fbc2690d7537d601b80969be736ec3614da5875201846d24df180c20c826f7c0af0d221e3438b83d88d371a6c0574ded9b761c6a339c0610ce537ae33a83249bd31a4405746818d021dfc36682229bcf018403d419183220662695cd2b04451de63ca87790bcd01ce03080729b4336ec3664073807601ca03ac06100e9362e030803d00e91aee0308da10e7e1aec0cb800f000a362a6d0c0610d0a1a946d047018e0206726f2c5cf04551a4e00a80af0d2619c2362c73f0d891bee3bf86fa9bc705740f447078de61c1a6f0c05303be377e0ae81869bbb082c2e84ddb80ae37660ad81869baf018405e809300ea37566dd868c83630a440d84dd388f20fb424984709aef01b46bb4dd1810a06c2374c7950dd1369e04481e11b4d373e10381a49b9b19343c187950f25372e2248121087d19ee33d87249aef081c6bb4dc98f461cd63ca87348f0b1e1c3c246998d3202ba396c72d0e961ea2390c7950e41371e30d849b0cc5371611982b505291e7e3d0879f1ac9370e1e180ba9b830f3c2544dbf815e1a4c36046bf8f1a1afa6dec1590a16067a35bc77f0d6d36ee3bf86809b73018c0578d99021d1b9e3d086e69b6f1b04365821e8d171e3c3454cfb8bce193467d87769b6b36c43314db38bfe35946d8c64d19f61e7a6d7ccef0e9936b62748d858bce36143a64da780a6026a6cbc08500ca05646d381b30d6a364e3c786c08e03365c35b46b380ca369a33bc0890096026a33ac707015e19dc34d466f8d661aec33786750cfa1c146c946958d2a02ba339c0af0d221a5433786730cfa1c046c9cd9300ed36ae3bf87009b531aec39f87049b4f05640cc4da585ae0c826d1c2d7084e0c9a350c063018602bc34886950cde19cc33e86a11b4301cc0018106844308840574d9f8126087434586cb8f1e1b2a6cec08f077a02ea6cacd95015d366e3bf86a09b331a846cbc77f0d29365634b851d020d088634c82210d9f19d43674d93800e0c8234fc78d0d3d35ee03980af1af619f26c8c76d0b85361e6c386b29b1f051c0834d8d8f1a1aca37ec78d0df91a4e3c78692826b022c09a46a38d461d9c35c4d8b820e01cc6c4c69f1b0f1e3433e469d8f1e1a726c2c7a10eed360e33a86ba83231aec05786750d3106260c4801d032136060ac81969aff08746bec0af0d9235ee3c686909af301b41098d7782b606926bac06d0426056c0d347738b8619e633c87729ae718443308cf199e218e26b8c01f0062061a09bc08b026d35be3168115047e09ea31fc60b060e1234208445d8c16117431f4d6d82ca059c2fe467b8cf61e2a6b5c485096935a608a827c9acf04bc09f4d658c22198a36ac7950da9358e306823504ad347632684b71a3a1e4a6b0c1291abf0d2c2224d5d8c4e35326adcd530969356668d80329aaf12d430183e70e8e1c8c2014d558c3a198a6a9c7211a3b1e543a246d78c9a347436b4d518c1608dc07e82569a9f18942308d4d8cd2352e303863e8ef71dec2f347238f0e1c8a6a4c3c10175351e02b818a9a8b1c7c399c7a10e65350e39987a10f013506214871f0e531e843944d3f8f0e1b5a69ec227017534ee10781c29a7312342c78313073934de32f85c10f3e1e843b64d358c7234ce2598d318f0a1e1c3a34d2f8c1213d432c84109a5b10ec21a80e0888f0b9422342558c1a0952695c6b30f1a1b22694c7030a3b1d9c35145158a2a14742fe4d27846e0952692c0b3016e00ca691c5751a4318042768d1f8c9a1d4468ec7870f2d346e0af81610bf934662e885db1a2f082c68ac3cf0175344e2f885f7088534461e084a48c8719a43214d0f8c461902686c6070c85342e07981790065342610585ac888f023c1e283788883111c2f984409a0b023c16f8d049a0f0f042544d0587220ef41bc4d0387ea0fdc2fd85ed04aa34060c2817d006533fe2378cfd8c9a1ccc67dc7a10f2133e60b181c299ef1e0c3a7c7950e9d33d632686c70eea1e62679c47908e133c63c08cef8f421e7a676c0df026533ae2fb85f30a6e14c410a81a499d333a456d844f15e933a6228845315990fce1f883f30065339e0b1820d0359339623c849307da11ba671c57709060e2231cc5ff0c71) (q (ReplayFast.packedGroup 6 0xa9c07186270c4a192c44b888f112a0ad446d889a9383192c2268d56851b03f407186250c960a3415682a71b5a251454688a913812a363128eeb01fa17d412a8669051a0a9c6d6894502de038c325818115260b3409282af0c8614f446d86250c92183c5488ef50e9a33bc331849715192a4e10c822901c6192409286430a7a2a4c77a894c98e3098c6384ef5897a13a2549c64b0c921d543a787250ede3bbc54985970b853bbe1f3844d080536b61468d5b854e252a472c50f0eae1d3246dc3e71ddd0a3607e8eeb01c6189432581250c8614f414688bd11762304454c3e7089a126c6ad8402851b17d412a816f01fa189c3128649054a0a3446a88a91102236415a81811b8e236c3d184bd0e9e13a2146c2a50bea09540b786270c4a183c14688ab110608cc0c088e51b5a0fa4470428d87ce0a940b78ef710fa22bc0c08ef511620a346d64ef787ce0a940b782b504663bd46d68887030223c26d6c6490c8a12f46d64ef58c963bd2775c6231dd60a9c43a4ef5889a126c6e38ef3896a3bc63a487a89ddf11346e384031ddb1c8c3d24eeb8c46253a774c0fd04ad3b9e20885f709e93b96334865a9dc7160432d4ee18b12176a76fc77d0cf2171276ec5f909f53b6e39287969db318946a54ed7892e3b5623c84b49da708dc1504ed18e421d3c27385e108013b3e2ac84f49d9b08dc12c4ecb846e095a764c62d04f53b1e1868ec587de1052761c30d08313b061f784129d7f0c4c27d4ebd8c5a045413d4ebb8302349a75cc60d0cb53ade0de82a09d6b13242b44eb38d561e5a758c46308853abe1868d2e9d5b13340194eab8e6e3aa639184029d4f1334265803288eb11ec23a4ea5837a15aa751c79104621b9c14b4dcd9b9a18e2750c1bd05353a7e0de8e9d846e0a6a74dc231052d3a6639a8e978e8a12d223ac3e908e93a5603287051b56360c34a800b03313a4e04383b50e953a4604480ba9d1f006c0c34e8d80aa0272622c0c5017a030c6224d2985ae3a023c6c063084e1e34694810e9d171834304818c9d1300f4743c0c300e93a16267856885771a6437882ba9d0700f4740c3211cff382c03a4e7d8096027273dc593074539e62da85030b3939de13181069ceb053413481069ce706240c5823904ad010e0608043070e025a710c6370a951b2e2c186ca9b6f071c0ab8db68a53135c71045238a4614a42fe42e99b1a3602173c2e905ce17f26dfc08503f60a446df4e719b0e0662737c3e908dd39b611a82549cd70f2c19b4e698cfa363472f4e678d0e1c741ed42cb8596196a732c5850add398e26484f49cc3082c2e4822a9cbf09846c04e5d80d602ea72dc48d0cb5396612b818c9caf08246a442c7858e196a72ac5ad1ca7133c2b74e5188b60fbc31f4e4f85a20c7a726c5a1017503c60358e22808b011412780f09c97121c3264e4980260c82723c3cf1c6939160f985050b6e1672721c2171a2939061328d8f0d46067271fc5810add38f611882929c7712342094e398a320cda1ccc399013938de213810e9c6b085c2d64e338ade132426b818e9c630b7419b4e2f85160b0a716c41b09fe0cda715cd830d0a379a714c2d10641389e1df83369c0b085c6fac3cd017537ce1f085da9b6f07c46db81b29be315d43b14de99a3e13aa6ebc21701751b1636281b29b7b161c0f44da3843a1e6c36642e39be601d2170c2e305c217f26cfc0751b12363a6cbc2c90cb5342e3cb87490965338e38a879684ff360c342807484ef09dc2fa827e8f4336a4190479d8c6e0a1a3cdcdbb00e901ee030807a810302046cf419180ca0642380c0650e0119d61d886748cdf019c337479981f2342a0d8c08503611e5606283d68f27021c702478f80ce36f23c6c3b31b451e1e0408dd68eff01bc708477b875637c23bac0811be91dae0fc8d9680f3018403c44eb8c0213aa0cbc065032d025e0408096836702140d9432380ce0c8a190c0670641024e040809286df021c1b7431f80ce0c7a193c067064d0c960338324833701940cd419f80ca067a0ccc06503310676032819c821f018c087410980c60422085c06302150436031810c820f018c0834095810202523b4c3d519c509463028250880b180c20244098c061022203c603080d100e3018402836f02140db4371810e0dc2200c603080106d604281b489db180427644e78c02139a274c60109d11d9e3c3877a8e571e1c39546dd8f0e1b723a8c7870ea11d8e3ca87928e231e5438846a98f2a1aa23afc77f0ebd1d2e3c68de88cdb1e3433647098f1a1d8a37ac78d0e111bbe37a86ee8db71bd436d46ad8dea1ab23a4c74b0e911ce63a587388e4b1d2c39247158e961c52355c74b0d551d6e3ba875a8e271dd438947538eea1d4a338c7a10ce11d5e3d087568de71bcc3b547418de61d02398c6f30e611c76379871c8e7f1cfc3b447618e7e1d82372c73f0dc91ac639f86b08e7b1d9c39e472f8ece1cba371c7670dc500563c780148df31e3c37c46af8f1e1aba326c79d0c991e5e3cd864c8f271e4c32647918f2219323bec7990c991dde3cb864c8bcf1df42f346718eee179a00ac671002919b633680149c4b0a440a481fb057536060328d809b1f033c0318d8e9b9f01b46e7445d8c4a117269dc08d1a75343e3038d0e8c87181c3214379811e0de204fc089013d13de30484f684b3183412c41a580da) (ReplayFast.packedGroup 6 0x69c01480ba9dfb184c31c4e718c5a17f2713c3671c4e0daa1fec5e107fa13aa46dc48111b534a61568d288f6f131c3db4e538e2a1d5270cc4c9037215aa694c57f01221df4389838e9a2708ec07b82589a1711e424b846e99c7120c671876899530bfc18880329937006c70c4c95811e02347294c8d859a31ae10c85c2987709ac40347bf82821b743ff87bf0282023c044808d0d96161c2b787f503d207ac2b684bb0aea08640b785950b8613a43b8c7510ee11efe0a086dd0a7a30ec3df863d0ffe31ac40347bf82821b743ff8c3b0f7e31ae2a187fa8f7f1efc4034c3b82821b7461d86230ffe31ac4034c3b82821b743ff8141187631ae2a287f510ae09aa61dc53d0c7a201a42fc6230c7b19a431e4857811202342c8818103d5212e33484691a951f567388074828305043ea48438e3e20a6394842a8f7f02cc058808f011a17c431188428f6f154427a4461903a03b43df41418282201c61d8669105211843db4829905230ec33488570fa203ac23080b30116212c252885e905330ec635882898f712f43008cfa98d718944258497109d30ee61d87d10836215c07580b301620b0c25582b518f609946544c3b8942126c42a485f825e31ac1328c8c90af02c441ec029034920b61ea8d0a905319a42358d4a904f3bf425a446188c23b620a0c1410fdd207e67786609033096c07184068bcf179c3d7c725080105060a087ae856715fc15941418f860a942ff848510ae206441688230c9a1e443568733105204bc6e9882707de05041f780890116117c61d80910c7e207a0a0c485089618fc40f80910281206642b84850f860a942ff88190afa19343c887630dde33bc3c18c9510be20f40978dc4992b03ac3e188570bfe121415288190afa1e44677864d0dde08cc30b82b5052a04bc64a485f8c2e217a64acc951b8e212a64ac0b3011e023422f84a91a2619842ca8570908715bc2b885810b592066141808f011a1b2c42188191dd203f42fd85f90ade196423384129923165433048578f86121422988570e4a314400c826b1922177c20180e31ce6096a648c7d10fea121422982a50bfe15f43c8876319de1e0c42fc6390a8a1504047808d10be16042b784cf0ff5217e047808d10be133c2b88595056a1982647c6110c71322e2fc825498a3023c04686ca90af0a942ff808f011a1e5c2b9882d0afa185c1198c130976179c1f486cb10ad304e047808d0add2036047808d0af61b2c40646d98ea61b6236ec089011a08a436e48358c52384a415c7f50a821fea3b9c0910c9a1ab40a142b3811e02342be82b28e4f0fa420146ed8db61c9a075c0eb004e04646a788068dd71df433c85c08dcb3a2c0f546dd8b1a07a224cc7730ef912563be875309cd0e0e1d88d28856336c433040eb856203aa159c6cb10690ac632c826b011e023408d82570bf215ba142c5450ffd09ae3e882830f9103ae01380eb08c60462075c7e9004e046408d8ec10faa0224045811f0f5e04bc13588231056314461d8c1301da03ac05e828500ea1b94342426b8f5e1fbc30b8233025e11fc1538027023e046476085ff020601fc046808b05620a5437586ed0dde1e1436e86ab0e721d24326826b028201943ee83e908a611d42388c8f182618e425c8383093212540fc80bd0b7637ba158c027023e046476082b10566322c22987dc991702c4047808900fe00a40458c51192a30ec6098261007e018405e8075191619f40d68e930e96326c1d8852d192120b6047808d0afa20b2798c49708e13cbe01b80751baa1dd2416c6cb105920f641e845310a920ae4118453105519ee33d84029e5b02c41154ea99d521dda795cedb080137362ff8dcc9e5308340b181a69e4f3c940ad8dcf0c56061c162823504ae046c13d4f25840e3c7a791c5dd0bc210a20b4c16902d617f2790c08503e21a6278fc15b034d380e70183709e3b01940aa866c9e370ed416b850b064d3c6604383b30e953c5e0ff81510d293c560aa81749e2705fc07c825a9e2318643304f0f840a07640ae81c29e1b15d477a479f8f3e1e02782c06b1e093c2e1bf837d18513c2633c87889b9337242384f078ae216141bc4f0580de1102781c3ab1cfe0c9204ac37f01293c0629681ac9dff37540494efd8e921e5a77dc08d041e02ea77cc4471def16142b54eeb8196033c60e4d9980c636626d6c05b0065355e268862b0bf91b060f8821d0d823742549c1f102ae071c0d94a918772140c1904a0581ae046245ec2bd047a0a6a44ac92b125a1514493428d851a17d412b8895054e0a8c4314895912a0aac4334895851a17d412b891a9123192c777849b0e3e1916677865e8aaf11ac321428d8aae3bac07186250c920a3415588bd1182280c45d84690c8614f431288bd0936183c2f9863f0aba22e432288c4851b155c14680e30c4a281c44882ad133a22545028a091407126c4e04895851a155c3128a070cd23bac324860f0bd211a4321853d1412126c44a865b0b1a164c5078645140522563128a071412126c29e860f091a280c322855d141d19162cb8a928aaf0a3477586270c4a1924322860f0be20a9c15182a50cd22254234887b112e223c32182b5046614f444d849b1b8e1e8c39a8a910cb2123444c889307da33943bc836d097a22742b485570b2a2284549c3d51a6d2a462f48a8d8b0e196a44ac28d0546))) (q (q (ReplayFast.packedGroup 6 0x222615582a91111417e141893ca0bb182c2c5848d0a71416e2fc829aa0b31624263854f09e9415e31485fc9f233e44469848311ed3e462458485157528563158f909127224c50a848b1135224e241848511253fd67fa8d649f9f05cc4b54ad18b1a3f3a46bc8d708f211fc46c48d795a2121446b4d339a66323a3d7c57d0ec51d563d78754a0830f9c57748eb891223aa7f7cfef0c7133ee32f90410965137626e8cfaa0ab15ec1798f2a91d711ec24088eaa0a70bcc76850518bd217ac298504f8ea23bd2826c49b0cbd19c6243877c8c3f08bc30f8670a097114c51b4ead89fa13dc18b8eac9bbb37742ed50498c5609f2795c6031e55411e3148333087d41161f090438aa61742820c3d30b2a174281fc053013d40f62fa863ca05f153c81785350baa3e746bb503b889e114c5785039847a0af414e50378c9a1ab40a24fa181221e5c38a838c9547156427b48c99f422a8c464848311b12a8e242848b154540d6029809ca067237c2458aa8a0631b641284f779eee1022817c4c70a9e13da816c3bd0792175a815cca909e9199e333855d1a1940a676d8408a04f18a429848278936209a812c361009e0da2811c44f11c5408609982a0a03f347c274501d823611027f7cfef0f05406e314853aa0330a0c4325017850624fa80acef1096534c625a8d310c712ba624d8ae8a02717fc3008a3aa023007c0c6500f87ea00ca806c1151f71402e314843ea0131c943aa500799fa11d2802c3f70065400e2a18efca0030c243db4fff84f63ff606b81329ff70bbc3db4ff9818e07d46bf4ff785de101a7fac2af02560a727f9c4bd0a7e15d424a4ff18c32165c32f4fef8e6a33927f6c49b08553fae15588709fd30fa46854d4387d2342c2298d43191d3f9e1fb85fc9fcb12845794fe39a7e1cda7e4c66b1f913a6e1518e9a9dcb181c7724fe19a6212e27efc66b05993f7624d84b49fb71c943c58c8e9fb30c5c7ebc18309f53f561f0855906120d927e9c8ff01da2b9a511c5ff0c06288a7e8c4c70aa213da788c5971e213f3e1148f889f9b0c2427d48c185460aac4604a0f8a0e33c2320c44b0c81228645082a7141d3f2e3c186389f9308a41664fc786863f1629d855e8c5f09dc3174821908a0a0c4104ea385463a8a7a0c0c51e8134a62458d289b7f05246df4081817e0202472c53f11c91b9632a86e48a1b18642864e07818e381a78bc0651e2d224630d88909e070314781478d829e1e3273cc3b91cf11aee0f986ba8ceb031433a4d67854e359a04bc03900e9010602080969e2b00ec78a4fc3841202ea6f9c58b1be506c60fd81b09f2b0ec43c9478f83fa1e3a7c2c05b1f293dfe1038f849c33161c70c4f0d8a7e3c32780c2151e013bbe2408eee8eeb02f43ba4eb58b063ad228bc5171efd20362bf880c873301441cc4cf9841a33e27e0c50b1e913efe1ea84b283ab33d40ea4fbd847a09e27ddc45b08213ee623184409f6f081c0d54fb5805a006c0c64fb382b606a27d8c5f90a6d3ebe264858309ed3c1e783856a9f5b030c7a44fab85a200f413280790cfa1bf46c68321015a06727d4c5fb04f937660268dd89f4f08dc14e4fa585a20c8a7a4ce811e9117660ac85d89f47015c0804fa188f6122424388ca9f3f0aac15689ae9f3b18ac26385308f0f00dc3c34f9b81be04da7ccc0ad0156065c351810c9f2f19640dd81ea9f2b07642788f9382ba062a6b3c47f1acd3e462fe82e11f1f134c0194cf18c2233c432f4f8d89023e2e2298dcc9f1319ac2eb4f8785420b0a380c1ff04c21c027c2c51b03553e0e1e384a89f03161426a83750ad1239625e8f0d0b2e23927bfc5f10bd617dc6b68f7d840e069a0edc1db00aa026a349c083019e051c349484d8af6139a41fc84d107e114441c484d88a6113c4264f458a163d127bdc5ed0bd211227bcc47b07d210027bbc7210e8a12e27bacd8303313dce3ec87ad01da1f127b8c14f084e04226fbc14d1bed024e34580929edf077c04d42818c5a0a027b6c4f50bee105a7b5c06f00da18a429b409783a2025a3a0c4a30e821a9a7b4c155032d14362cb850c9ecf05640c846b383f21aca7b2c011064d1c9e23d87269ec717dc2f884449bef07fc6fb45398cd6196a29ac5390be214d27b0c6110cbd210e0b9857d09d9101631083e710861012740c013000a3a027afc58909e935362358d4c9ebb11e46da4f5b8aea209a312c6250c7935366a68f591e0935367ac8d4c9d070f9c2004d4d9d063534037806b190633341e9806f00d21fac3f0842506d20d8c2ae855b0aaa14f417787fd0fe21fdc1ea8575097a1f5c27383070eaa1f64392848108013a0e6a683d300de01ac03487eb1eb211043f0844d0fb20da41b1855d060e1ff41ea87d6982f0b447414c1180de01ac0348c191822108c60b4d4d88d6353423586430c46183c29e855d0ab61ff43fb87f10b2e15d469b4f59816e12a27abc19f0d46043a313c6270c793d562c881811ea73b7412a4f5180da01ac11a827c9e9f131c29b4f4d8aca159c2984f4b83e606427a4c66f03313d1e0aa8f45840206627a1c321015a06627a0c3d70f371e6c38d4f3f899e15c279ec5211e3d077610681dd0b0208aa79dc2df06f13ce66b681a49e6f051c067810e9cef05340658e768bb307e40cf45d58baa19442ec443781b610dc08c4f35835e0db42b84f3380da) (ReplayFast.packedGroup 6 0x109440a88511092038c036806b0506209413b8fbd055e20c43da8d651ace1aa43d14425a2ba353405b84ab1006304430d87eb00de01b4035802108a233346568c8310b210942158133192e363c3528d831c82066c05280051b3d30662418762904315ac0d78e9a8f630ee40aa87a08cc70db42b4462f8f62456c8b287c50fd6458c410862f0c6220843f59167055e1e7c29e87d90cc630641f4884898330f9c3314821816e12ac2f9806f00da01ac034805f004a008400b84670c7e32b46418c19199a0de404e813319ae312464b808705ae0ec401b80bd028e01d433e86fd0d3e1d2c19081951b1d1ec63f5916322b611443f0462f8c62208463986310c1e428c31c82830a7a1ec4776862ea1471204851516780da01ac13b47b3890212143d94fbf89063efa6e9c12f1ba545968ad915c98e70a0c41247b19dde03b43d84a0f85061f3242cc50b141d10ae6398d6504ca10aa331c48100de01a431787a30f521c843a4840110b212ca317c60f00de01b403586630cbe0abc2ca85350c5d45768ae87eaa2c7456c8b0c7eb22ba3534401515f861a3b3a8aec49b0fc131ce036806b04c60984639515ba2b63c1605b845f09523c128acc021002e45628adc463210e008400b8100a1bb125c86e5159820204a2204c4890811455e2fc85f104f919ee33d8638a2ab163433582290ba5454e3908e82a2a311ac6ae514f9d4a06f482d4ea58b0e3a9242cc2ef07a60d92422c30d0f6d20fe20d883f108a113442c51318a5a442a892cd630319239630c88e49c0f07dc70346bb84ca1aea840c581224923ae334908091af23ac46b4fd98b263f6275fc58f1d7d010605f8040a02716448984f5b8c0a404a6cac6011eb50e860318d94873f0e8432c839e8f43142c3d08f449ab301346ac47af8c021eba8a6c4b31de2198a8a5c6010ec5452611280baa28f11f43bb479f8f3e323a8a2c4971aa9450e044808f074545068869112a27f17cc2fa80e0a27b132c18284f4a27718b422251398bf217c413d50fb8c2243ea89bc52b0bf944d61f48406a26718ac29b5131899a05ec27b4aefa0c62bbc584512f87ea0bb2859c62d216544b60c3912b82b635a26abc2351aad44a62d1911f0bad449e18283f1082d44962cf856a9fcf18a47f35123811602341504aa38b122a8a88ec08f2239448624084b8a23f0814105856aa223132427b911100b613d2747c02d1d1d447616f8032938b0aa415189c4a237032c0845119845207b271ec2a31c79445e3088dcca16f0bac1bc4e718c1239c43049113216d43d62fd85f921e9288e3028a22a1f7186c87d50e9822a35a476490418426069a738c2351ce12b5e874904115ad4456315910d0bf9444e3168fe69917322c27b5111899215bc6ef84f6a21f08e411d8032a21b08fc1208032a21708540d34aef89362bba689cd1304b208e401951098c5a0fdc12085fca20f24dc24b8938a20b045413b51038bf609e2751c6051d45034e06980d50bf943ae30890eaa20315dc6e650ff8a7a33c215fc2bf017541c61549070a1fb048c1b150fb8c322bfa87cc173122d43de2fa8d4aa1eb0bb484150f38506267a878c9330506247a877c62b0a6542be8578790a1db186c215865ea1d7186c30e8a649b93186c25083ed1b92197a874c3e907da2b3a873c93b0506249a872c4511591438e229891ea1c318a42fe8f8f89a23e3a86fc4a11fe910ae396842aa1bb0fa47fac7830f021cd46778ff508e1428e851878aa1b70a0c48149db88a2114c4ed482990521e0286cc45b1d8141162c590449ad318b46b450d787ea134482b481f8a82262a3b6c81f0ed9435630d83ed0942372433150d388fa25fa868c7511e19433e334845ca19b11e42408966a1973bcc33150c982de0952576c49709362bb2863c7710b89431619482eca1870f7405d4df580de37d2860c03107f142fe0b78d2685cf0b9c19b50bd8886111485dc3cb095142e610a8f389f9b163c7e64ff788f60fa412c84fb01c63fda85bc3f51a0142d61fa832b05d933ee3a287a319f542ce1fa85fca163125c1f48481046e114c85687370f4a3cc46b2812b055e3e9a856c723215a100a857c73308e142b6071825699f7186c24d8cfaa157126c7f850a9862213e2853c7a90e9212da801c7630f46197a332c7630f461992784d07d1e12400a852c4c72131428e3a484b49d9f162476750958c524252813d027214308540d2509f850624da37bc66d0dee0be284ec4c709f1426e74c8f30a1330ccc81350978b1213f284ac3330a6d0a0608a8280a127177c7954f3187d23cc2848c6170c26296a330c61d0cc1423e1418932a11b0a0c49c508b890211ec584508988f22b5a843c06b00d204a2512c49b092e289214fc29d053e023484150858116023414f508384860914019482d890620b2840c4691a193eee1f78fbaa02b126c22890151ec141fe30885970a8634da7dec2bd1f7941f62cb85430b8140062c79000a0f7126c2288cf09a37346c0c3485f8aaa217a83cc5551a1d41de2258d0ea0eb126c259507387aa02441c5507182e634827f0cfe10c7141be3c886458c32165c24d8644a0db125c7f84ae9892e2ba2835c173121d41a669f85e304a1419e154888ca0cb014404d50638942125c57b5061a0c22c2423f88f6a0c311e424288ee9133226444d847f1461226623c84851131)) (q (ReplayFast.packedGroup 6 0x2daa0d8c4630bd217b459d811f1abd01162f485ed089647bc40a9123023e04548ec8455008a033421f83630d3a02e41d383c7079e3ff45a682c5158e2cc459c8b35166e2d0459382030292019c04388510dfe36ac6c9869501822c8402a8da703b6026c5948b2d038a055c0d84b4d8c1217ac2f7864f0c0e195416685d71f0e157c8c5917c958f112c40a91ef224617b42f4811523b2115402280cd087e1a747fe83cf078e0e9c1628b7e8d3b18242f5860701761a7469e8dfb1a2e45f42af469d8c1217ac2f4864f0c0e19541668e430426175c7e240cd8c1217ac32786070caa0ccc197855f225202ea022c455102a448c08a91d507fe047c1a78b33007201e422591ef102a448c08a91d919ae02e408f91d507fe11541a78b3306862f4c32786550cfa19fc37e869d10a22f547fe8b7d008a2d341c98e0f013a028469e8053059a3bec0f34045819a18243068139008a1e1c5c481c50311115640a8ac723de448c08a91d507fe112c8ec811f0c9e195459f91dd007211545c08bcd16ae02f403a867d0dfa479c69e85d301e20b328eac6070c1625c4305908f0c16183448f4455958e2054891811f167e00e4225860d06d22ff421d80c5180e01d425786830e5e475422a5123889647c2372c5ef0052023400c808922461b940a051f18bd217b485e4815902a238a8f7c44b0f6937761978444902b20542298ddca3db03140618bc2a0d7032c085419b82aa066a729d06b13110e3e2bd838f1ca613b27e7cfcf0c1624227e7c6090c163f3a8f5c60b12d1413e126824f209e1dda8f4c1bd117936166c284e696ff00e403c8b7f0cf93dd6382815503e63dd2749c20103e62f2a5fac15517bf07cc0cc4bcf9c1601e21cac39506352f361b38369072e3a325c0c33906862f6a5bfc6fd16fe214418f8bed17ea2f3c5c0800d018a080c0a48cac96ff01845f08bdf17d62f345bf80c50406052474951e797b647741b48be907c621441c88bf2a3cb053488d51e3897a12528f0c0c51b1537763038acf8c1a2b3a3dad1db0f692b3e51786070c162b3c07688e899af476c2f485ed19ae02ea68cc64f0caa17446ee91db0bd217b468c80bb079a10fa8efc64f0caa0f0468c51dd8bd217b4197843f07820da2230c6070c1618342308846a3b317bc8ec51db8bd217b4035806f0889476689180eaa3af193c32a83df0ba20f341b44ac78c1a2b1c8e9c8e3124203b44364ac78896474c41ecac70a7a1824303860d23ae03b444a8927107a150449451d78a7a182443985450a8221dc41e8874a3ab24940768870a3a7112c56386070c1a24b40768878907b17a42f583330a6217b421f83cf088a14dc2d3883ca3a3169c2e9483d80d6045441e4ac78a7a18242f585e90c0e182c2f687d912d61f744b885450a8225bc4b683330a6210fc1e785a70175238e3058964907302cc25248158c1618344718a2701da2b1a3dac60b0c1a20e43da80ed102935f60638d7ca39f187415a82a7056147362c391cb899e15aa8e4c1bd0382062a8b5c48d22d5471e1b68e849da33b447e551c58bfa14ec6b6821304da06928e1c48d062610428a0d1410065431e86384eca3830f3c1e38e84942b443450a4c87828e052c64351bf87de46f63168115088946ee24b8f609a6b18542498d34a37319640f4404b8096027a6a0ce8307ce3502149c2b504660a4a840c4cf210146de2c784fca36b0e4c028809ea36714fc2cb86191a6d46c62cf8e84a35b09848d651af811a08446e151ad83fe06726d4c19d1b523e92881c5f3220546ae1dc8fc0a35302f403a51a7891a10628d2c60309121d8a8d1c3b902aa0b443d051a185a205641dc87a0a33f466c4ca899b0a7e26628cec99521f224b28cdd19b1326150c4c8519b8a8215144cb4d1b809a346a41ec83d0175033e0678108a33305a40e15197878e3cea8cac1ff0e95464e16b83b10641464606d81189afb07dc6be8e069aff071c6bf5031a062210a8c7c1f104454636026818d030e164427a518b82c608340d25189878a0b9419b5187831238548c2c23500ae095a8c1ce9506420646006801303211f162c187c4a30316340f3517f842a06aa8bec629066614ea8bdc5a11bad45e61988e5c9dab124c76a517787520f628bad10f006603cc12b4fdb87ce113c7ed8402a25708d489590e8a2e715142ba91718c0237342ee901ea2df03f42338414a2db0f1c1bc4d578c1a355a8b5c5851dc945a62cb8ef51f7a1d3c646c2af0ede32328b3c5f504a9459616082cca2c723941308fbca2c312341d2515b899e14ca816d02d0b4215a27fcc3ad02a23fe23adc75b0f4d428e0a882b91c6d417e10782c29f7b3c446d78f0c9f5b14b41b34e9b854e1d8a720d05f125138de06383ad1afd383e1c983e29b3f1d143d184b30b6a197a6b2c06b053e035c0194ce383e63eb266bcd49077e10fa666c0c71c1d32b60308d7a8da3031c10f83d90e3a1b4264bc15b0349320e1328d8098e70edc7274c49875630462118e4e941f01a46a44859811a083405d485187620b5c18f416b838605ac2b44849829e38da418c3bd0726209604e801f06f11f16264856a8f530c342c887b68d531a0c03a44258fc2458421287c500da01ac5078277055e1fac225849b1b8e1ea43a484b5090a1eb2317c4cf1d4910960358069084a04a2215c57719c51096317915d1a9a) (ReplayFast.packedGroup 6 0x35226e8ce4f06a230a26d3c1f304ca05547b48f990d721af428e87071b4e042a624cccd18420d7c1ab8c31185207cc132835d185e312438187050a3a360c085800f032d333610c837d186e01a418e82150a363ca40d381ab1e3e0d7c6118029047e307c0f28c31023e071c60d8423121611047218ebc86fb47cc08f8c1b23f230947b28c2103ee0ee41ab8c291c9e1bfc3818dab1b26147438d837d04ba098c8c58c271846084c6bc81a5183e054c0e38e2f1ba10df6034810b021a3bac0a6814f0116309c6198213141e02ec61783c706fa33327b2c1f70772142c132819d0d721af428e87071eca042a8fcd1f307720d5c6148e4f0e0614748fc826323b947e608691f7829a47728fac65d186547ce384842306be30c28f7c0690175479e06280748e5f11640938c3088b30a1403491e705ae30b48f7845907921cbc2838c2123e3085405d472f87561cba8f7c3ab186e140c8f7872f8e5e0c928f7c5b50a0647ba8f3d1e7186e140c54885b523df1c148f5c7611c41479e1d58459063e1cbe2118709823e306a22cc28500d21c146c187090e061cbc1e78c33083e12bc31b8458a3bb0b146134def818e16fc1ed4709817607bc1088215184630840ac8507033112761dc877b1b4a0c946f78c2d093a1c246194f67810a3d9a3aec35d186a16dc28583b906b630c431b854b0eba1bf46c691dc9c0f479c3668e06a3cf142c1dc8dab0d6e47761908e4580263d12695c0c70e7f08048d546f38146141435986bd0de616dc14281f31c8a0ebc1dd8c2f18661cfc00281591846083c507868118151cfe2db850503e634ac0cc459d8b6e14140f9873f0016066435e86f30b391cfe0f980650d321cfc2ce4fd78a0a1f547eb4ce999d2266a8edc49f07b51f56000800b0fa9474e1e5806f0a3230d414285ab0175472604383a900ed46de35d8c1aa32f028c0a68c1b023e1d966f38c0a8e130eac8db87650e1236ac38b8321199a0b441bd9197185146de0fb85b9075616726f7c2d7185a0b446148007001a07dc2dc80c70756019c34d8def0e3a0dec8db9197186546de06385b907b607dc2578c3106aa32b46054e799c0e07dc36487091cf137f638286851bfa2a42340c68100e945f60ac834b1e8a30aa733c50b05a20ee41934431875e03142dc8e671bcd10b6218842d0bf910d621a84391ad910f621e85fc9d9344347644c6386fa318c1c08c2e86fb0e1c1be8c2c8f3703143cd903ca2f72ccc1ca8b36a2ef1824306815b03190e8604283a0a2b730245f4850b17553cbe05e8f2e872b0154304860b072944a61be903d0e331c64385836ea2470164080439585be0e5281ec37d22ed3f5e10080769f8b20ac0f54fb18d0601e27b5c0c51e7f1e6c1ed4ee1808a3b4e3038ed323d6113c4c74ed38c0e182c226845112e13ab6211841f16f13aae75585050a0e2faa755cbad0a062e82707cf291e4a07aa6e5c59f22b5369e008831e88df0fa4755846e9023160488f85a30ba520360978dc8850b3144142480b87de415a142c285011a4204406428598a20a12404c80b10220a944044da1861246da427c0ed080d2106047808d1c7d20ee41d844f08a6213a41dc83b08a221026b0c3d50971357e154809101da051267bc3e7089e100a5eac58f091a0c4c8a14b55861a3eea405c2a30552202a415c01900520632406c82b16a90ace159880d120d0a163fa828516a92f46044808d1b790e860fd83a0973b161c64a4b7f811e023479f4b7d8bea17e4298485d8aea314442e4b6f9caa15b25aacb55100d2dae044808d03d2022400c808d005216440c681e496ab14f431387bf016214f4313808d0116421481e8f86969b19ac7704b31958e0502593c5f51f612b3e60f84e518510ba684282e8958f02340458ed294af163c75648e38b1e13d241ec0f50226117c094481b899200bc0de8ea50d9620561e483788f7b164418c8fd68f6b06f43c3c09d03d511866938ecb00ae4722224c2ad019b12143b140978f6a1e1c06680970c0e182c2248fd30f0e118c0228097019a1e1c230864f17ee2f148ed85b9102a3012224c4610c0e183440d85eb0c9e195416687bd08923bec2b544498bd619541978449078e15a23dac787019a118404b864f0c0e195430685d70f6a206c40ac2cd0f7b085c72180bb079a11223dac0cd0c0e182c4b880ed0c9e025c32a85d7019a118430387bd0c9e45ec16647878c0e0334567469d9b42381a224c5e90bda372a174c6dd0281033606684630d39033604b804501c61ed434e883d019a300c14182e9022a4754076886485d317a42f68d60819b2f145fb864f059a1954306883d0f92300c0668e43180a175c2dc892a819b17a42f680cd087d06c667b8f0c812f01140d8869d08c62fdc60186090c0e0ba42308d19012e047c224919e812f476c8ee8fc31bf62f445d38261012d0ba641e8c02812f476c59d91dd018a025c700867d05d22ed2224c5eb0bd217b47b583330a62345c224469d8c1a474a0d8c2c503620114304860d0d3a048408f8b3b102a093c5c888e3031203b40e281e10f0e2d5240ac60d12411a7630689210bde17a413d86070c1625f41418a5701da22aa22ac3470891076e0ed8b9d04ca2dba0d8c2c50bde3af402285e90bda1b940d8803908c62fdc8ed80c500ea19f437e80cd087e2f8c34e83c710a22fba0edc26304c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4c46138c1d1f364712917c3c7185a3694383868724420764916c073183d48ae79481a70367308c0a981fd036536fe91084ff0692302c6df8c21040e3c947948f33034e08ac60f8c23079e054c0e2803b186e07f417181b29b7f0d2460584ff07564884033850b186e0f3c1058e47184e48ac70080bb1846022c0ac8dbf183948ae0ff806b2453306c0a68e1aa44f360c2ec52259b1630a2911c33d185148860628dd0a43f0d0c6154de583b237927ebc2011fad48760618dd0a40f30dc111c1f7044547ee29081a6a3e714743418de6a3b70eb46564f7f8076307a7a5c6a70e0e0c9278cc6a70e0e3812710c3b9075e488c6154e05884e0c926e8c349181536a61318c269b4f076411542238b6e088a687c33918511bce037828501763bec109820918463084612808502b2381406186f31e9510f610083a707960efc1e28c33185e30b406291db239110de0168285168a084c0b3816502b609c472e8c1f02320e9c01d841b1a1e30ac21b843c9a1f140c5e78324941f14b43cec3cd066d1d7e14280ad014a07bc6fd877f07860ef46158c37185a140c16b8349240a302a397c14d23fd1c261d5803b23ce1a1c38e867d0dfa03143848c370b6a140c1ed8f031b4a30b41e3849b18651c2601d91e70cfa1bf48fd46df80da09bc2fe82e101b60fcc1fc4549869630d222cc2d706410df61318c1a86930df461a86df1856049c61883490ebe309c31b8459023e306c21182631282189449a445986fa30d40938c310dbe30ac22c8c2f06a230a41a4875f184e0a14034825d0a92307c384814d0846488450786a7184a1c1c1038c731a9230ca2a4c25d0dbe30ac1be8c35024e30c422c8c2f06a230a416883490ebe309c026815b023e449460d84d9029a488435286a70ec21c1c2a48a9109fe442c61b46df823e0d243af8c2706fa30d460d872f18663c641e58c310dbe098c3ce46df86921d7c61386df0d3e0534131810d1893106c255472f98921cba666c65d186d31261a483cd1b4e44c2397cc3706921d7c35cc65d184d152631b8548869330841a48c3706fa30d42828201024e047c6188c1b04ca1ae40ce434998420d24612812718621cbc615921f184605640f9837d186a047c60d8265032e1ae635c86e30f391cbe1be8c35024e30c40f984590a0e30bc1a88c29023e306c21182651b510d261be8c3518920d6c61783490e5e30aa624cc2118920b146e84c4986fa30c461a8643058a309c130863712810df61a58c2b06fa333461b8c27189230941ab820b1cc20d7c6148c311a1e3084130811f1836108c0a692210d4e1c1c7d28e4f074e481a6e8c11f04ed343e2e4851b1efe383c6ae85910abd31268f98c48999b47cc1628c2518933124384475f8ebe30d41a58c2b199a2b3e1628c248ebf049c618811f1836084c034853d050a1d7c31b80bb18560e9c2118459185e35241a88dd118663ee4381814f0a3a488412e8c9703562b3c84e8d0f15f51d7e0348285042602ec1df8c2f079a30dc2da83cb18660e9c1628c25018e487431b84af07b61c6c3af854d1c4213fc78f833f159d488e1a08c2ea443108c086521f879a01a40468211017548761a48c309c0b0a1428385051856381461b4f57842a30dc05c865d095a30ca007c14d00c609a400486951b721adc007819e801300240058f56a437084c7038c209bd7106c27f83331856019c6f5521983de081c1048c21184e05641348f37833e1a8c79b5217983609c46135215867630c2909c15703f20662717c41b084e38ba775c14f1836047c7758c0aa423084c5a2802d01ba48442fe91130c5206b2908c02d042614940d3520f821a306a906c43b1865482e1d78c2ea0bf0a6482f40118022004c08486a30331482638187050a3a360c084800f0331481e27f85070b5a172461a52058642480e7058de6a3ff02140fd8694a3a701ac12e83a7023e302c8e98c2b07620ee48ff8c2d186e308404791f0a3a701ac08a811f1816029c1d3825d23a646247188337185a30a401583b51b1602ec61b867d042a08446c68c211b02308a8e9c06b022a047c8e98c2f1816029c12e9205186e0ed49018c2ca40b13fc8d7852d1846308471585d8a407097408a920318660e9c2555203814e02b41dd83b7186e30ac8c4834509fe14b419c8c0b184230a46c58d87033948061e184a4a3a70eac1d483ad075e30ac6168c33186e474c8c451ff814e02b41d383b1077230b461b808f01760844611815923fb38ac0cb4dad85c236b278cc34906b630ac617835f0e5e30d2775c067184a031c01d80750cfa1bf46c68eeb184207cc0aa8d2b032e30dc12e83cf079230cc6168f1910a2053c0a5841b1836281460e4eeb984a031c01d80750d0e1c7434286cf0cfa1bf477584ff1eca30dc8fdc3cf079230cc616885123f3109c20f8c1b1f3304846184f65984a031c0fb85b91e52087c0e38c229dd70e9c0638da5185a0f2461b85b9093b12741ed4e2f8232306a6d3c02902b6058c1a58c3502ce0cfc27c8acf1bf6308c60f8c2503ca071c4884a0f9b4e308471787030e0e14743438f370216043460e8003014605340a7808b00ea309c6198c0b042633345078c350e5e30ba717cda7184238bc60580c300e619f434f810b021a0044055831e9c5f38bc6668459186938be0368c2f1ba20ee41d883b7186e30b46198215011e) (ReplayFast.packedGroup 6 0x8141038c271846308413a86b50a2a13fc13085d88a2b09d435a801300ee30941038c210412309c1028c230a2a30ac130878e8a2b004c03b8c2501ae082461380d9017200bc19b8d2d23e909d606b8c1d002601dc6128209184e08146118291040e30840ac80a91a7501de00980b901b60364017802d168a01dc61082751856149c19b8117035109d606b8c1d002601dc6108213184e14540418349181601841dc8d7d0cba30bc6838c3280ef487428a801301ae307404180a900ee30cc1dd82751816158c615859d0a0a15222ced21d1ece308c1078701184d158e703875d185d09d628a806501ae307404180a90d32360c13a8c2b1e8a00146bd42758a2a035c60e8083015232b47eb803d244630d203bc077075e38841dc8563185e30c461584ff06720d141a18c29181630d42db8e8923d61a1203bc065243a145400980d7183a020c06d80d9015200bc34c8d8304ea309c6e8851501ae307404180a9002602e401780771856142c380407788760cdc27f807684eb487405c820f0b3a308c61a815922fa3d1460582751855145600980b901ae307406d80d9015200bc0108027014602ac0a581491866309c7218349042630dc6058c2104ea46ac6154275968a1bcc21d8c350a2a0cda009c021004e02ec13a8013184e0d2460580c3159d09d61d382751842035c60e80a90e1e052c61983cf07960d2461b8c2b1f82302a387c3a704ea308403280d7183a020c05486990d2a1a6c6c18dab0e1e1e4c61b8e25078a30ac2858e45074e0c82712c0d7183a020c05483a704ea3084032869b0e1e1e4c6168c37074e020c05480650d361c3c34a8dbb1b5638942368c33079630ac28584589c4b0e9c1b882d705a630ac614833f0ec91e4e1d383cd079e0f246158c330f2630b2009c2751842019406b8c1d010602a40a480130d2e1bc41d383cd079e0f2434d8c2b186630b4387879388da1e4a708c6b51a77364c0db46978042009c91080bb078630ba009c021004e30dc0099221053f02ec61783c123e9004e61b80d7183a052413a8c2100ca020c054829f0ac61a6434a8d831b5634ec20d8e111856142c19380130d2d384621d91f49a7747d413a8c2100ca035c60e8083015205242b186951b561a646c1802f1cd630ac2858261033f39240cf456381b2035c1dd83b9076a30cc6158c2d1a5a462214fc0d70ac617c461b82af005e006c010802d0cba30cc37883c7238215c42c3829f03851bc601080270175158e06d80d9168a133c2fe427581b603645a2923704ea17f426781fa8a5f1a643788e248a4f149c29785fc84071b3c11140a983de00b48ff80a9034907f6424810f031f312461940a9815230dc0c78c2b23fe02b40648b4504ba09040fe84ff0a4a16a489b911301b6306c2568c331e3221220fed1ff03de07ee01681a6815347fc0f7802d0b2a080c0fe8c27184602a40d281a71d0a161c15e81c2815347fc0f7802d034a07f4611856703ee30941018c270b2a063c61591ff015a02a405281ef019200b412e827104e6306c0d384ff0a62374460b8107185214747c286832459063e8ff8b45031e30b42b08c37040607ec6134561805e00b4780852d0ac2090470841fb804e07dc612818f185a0f14919418fa3fe07bc016836d247209040fd8c2704e2063c2b18c3703fa308c69d85871d0a069a2b1c02f0a5a1e741fb921101c107ee12091ff005e2d1410181fb186e308c29685631c23444c3ce418f9ba207bc0108027031e3844617418f815248e48ff82711836097406481070a3a1a0c765836d005a063c8988c36831f006c016859503fa3ad461181bd2456063c7bf5239a3fe07bc91bc02d034948d63c68c1aa26f149489b523380423f0a8ffcc2103e630947b5c1ff23b937b625783ad24421c7421683d68f2b302c25783ad244237b46128f6b186a0cf46148d8b0d0e1c7421687949ed748846f383c5075a4884343871d07b616bc2da8d09186d37b660584af075a48847b58c29067a30d46f38ded1bdd3dae6058061095e112c1d6922107a60bbc01e8d8b24660dac7b58dbb184e370c2dc91ff186e3be62b28c229b8701bc25792210296054460e8c270116362c343871d1b860b941e28fc3184a3be41999233878a00f425783ad1ed616bc2dc8e35186d3be619b8519086230da38cc061095e0eb4910874b0e2e1e546e1842d86f6111a0b3c437168a10d4619816502ce10b461884af186e058c19e8c291df20ebc1e98c2d18c6370c1698718886f00c419b91890f3a0e9c1e58c2d186e30cc0439235184248cc0b18c2303fa056c60f8c33244230d41a48c0b0076476c0a78151183610dc6135235879630cc1d38153246630d42da8dd1087b141410081990d7a1c7421e5233868e0d2c19e8c31181630a478584af007a3d02918c55f233e30d279bc201084e142c79b522f875e0ee41da8c2f185630b4047877ea457488403a51c5a442379a734cc231cd2309a6f2c2051bc93e6e27f850b1e5230826e1d22107a630b463183a907ad1c2e1058dc28a3f1af46c687070cfa0c840038078856f0adc0a891dc856f48841dc806703fa02143a5867d056e147c2858c211e4a48b228fc08503fa0ee49108672856f488427f8672836b081c11581c50b2a145c18e8b45078e36fc6168da50dfe364c385922b0a3e48bc61181fd1f2a19d40da828b056e)) (q (ReplayFast.packedGroup 6 0x37ac7ab40e181ba02e40048c33189203741038c25243a004c60d8213184e05341068c23010a02a4064802d1b7209740d440dd81ae000461580131836032401681fb09fe0c94381851d034a097408540d7883600242538c3280ef0f1c252400d8042009c91080bb078230ba004c02d0012308403b8213001a09740d2400d8012308403b82130026306c0a780011856109c0708c1d01be037405480c9005a2d1442486a70e0e035c6dc8085010e00346118c2d064e13fc0d6856704e617f206bc02d031d01de0048c21005a309c06b8077243a3094103818f857613fc0d34077984e000461580c90026306c06b814f084e02a46dc819f1999002603b818f184a000461581fd186e142c1be80131836053c21380a901920aec0048db886fb000461580131836032410282091846309c134837d109107f60c78c250026306c0a780011856109c05480c904161a5c0cf8db904d247720cfc085010e308c2b28c2c831f063c6e841918a1604220c7d21d0026306c054814f1c35042674a8191064d03860c78109186e038461080131836051c054802704161a5c0cf91ef1c36302a0cfc109186e004c60d814701060004615806301520e9c1e483cf0d3630b4619870705ae109c18f418f8026306c0708c2104ca30940c78021004e10e42558c24831f48740848c3701c230840098c1b000230ac10b8211184e308c13481fd076e3704619410981c230840098c1b028e000461580a90a160ee4293818f184a48740cf82690212309a0c7c5270172000461580e11842142c0098c1b040a08246118c2702b248641348f37031d149e0008c2b01c2308428580131836149c13282ba8a4f004c60d80e1184209940cf44eb9b4a30b20cfc00118560ee40098c1b028e02a404180630d361c1c34c8d8301c23084285819e857700046158013183603240108027244202ec61783c1077a30cc3c68c2c81c300b407082bb243a3df461242bb8576004c60d84eb041a084c6118c2704c607f2275c0e103f50aee0008c2b0042009c1d383b923e230da070c021004e00b40708213057630940d2825d087212ae0098c1b028e020c05486a11ba10aee16280e1802604ac89f802d01c248746128dcf048209ea070c0131836309c0708c350a3630dc06b800118560ee40a380a9010603246dc841b1eae109c619802d03fa308c15d828b0386161c8e084aa8577004c60d8083028e02a403182ba83fb004c60d8083028e02a4031852e81c3309c095800100260084013853d01c208540fe8439874e02ea0fec013000204ac29e80e1042a1a5c60d8147010630ac03180a9019202bc28e80d7109230cc1e781fc81c344fc5be85310bee0382083c3bf185d01de00982651835000603b80131836000408341098412083c6128c23243a3d9a000c109000201dc12e80131836018c016852d0a42373c8c581a5186e30d46128c23042616dc90e8c27029a3c8413ac6cf231d042603b8013183636a40848c0b074e008401380bb042e30dc1a2920a821304240538de6821301dc0098c1b021230bc1d48c2d04ea041a084c3a7019202ac0098c1b0cfa1a7c084807706820d0c6188c35084230cc0e48c250d0a1b3c33e8d8d014e0e9c0008439184214b49034439800213fc03b80131836008413486b3184e3bec61141c98026306c0108027087100060098c1b019200bc29383370836072461783451816000405580a7021236242a44001805e149c0e48c2f068a302c19c8c29007a004c19b841b183603240008c33029e042428e8fb080030724617852700ee004c60d8021004e000461284399cae309c6fd82691841000629381c9185e0d146058343186a004c60d8021004e4874000814d184e390c3798c36839300bc293833707ee01dc12e8013183602a40108027168a0f4c910859d186610bc21c834918161764055814d028e309c60e8fc301ba30942fe905f0976308c0e4833d1852362c343871d09620f641bd844718c512c62d785b91c8e30da216c03d24421e6c1ec842d185907266058c3124420f4c5a18c3506d6379c2df82ef0d0a1a1c36787610e3a087c1ed83d90afe07240e384b10eee1d4431b84eb0a9917660178527066e004c1a48c0b2442106c60d80c923e604222ced2210026306c0a783ad1ba200060178527066e106c0098c1b0152032408480011b31149e03b825d0026306c01680b9035a041e1328c2080ef004c60d80630152032403b83a707960f141df83cd186630b46178c37029e021c910869b1b721c742108c3106760d1c6148c350b6a40f203bc1070a3a1a0c1a48c0b0a4e308403b8c250ac748746f34561867a30d22a4c339244909d65a283af0ac230da03bc02d00ee081c91782748a4f0d2460581070a3a1a0c3528d830152149c2a48c25014e01da2a4c0a90a2b145403a45279d0e14560028196820f004c60d8107029e30cc25580131836032420d810a820f004c60d80c9020d01de0098c1b00c602a4064802f0de2082c1038209040a30dc6108c271846053404280770d2a48846178343186a14142ec8d830d4a39d21bec6a30bb1000628e80010d5109d661b852d034d035e009837c80ef366c35b810f1c5a1762009c01300ee30dc10a8c21042e309c1088c231cbe004c03b8c37042a308406b8c1d042e309c1088c23052205640548e1080ef004c03b8c250412) (ReplayFast.packedGroup 6 0x76416281779cd247120a5c1550076479c0bb86b10d09041e61a80a3186e142c90f40d789fe000c61a82071e4a3ca47db80d7185e173c11581eb0b2248c41ac8d5c81af13fc0018c351e52308c06b8c37040e3ccc0838c2b0692302c28b82b7186636fc1e38e3e81af39842c38e0e80070d246058285000613fc06b8c2100da37ec7928c1f020e30ac2818c370e1609ba083c2070692302c0b3810681af000c14285050a0e30dc615820b1be902a60cd8011807609fa001c003058a0d24605806d184201ac0088c1b1bee309a001c003186e0a141a48c0b01ae30840a58e010176308c05482739c561aca134c67d1bcd035e06b8003186e0a1429e8349181637ec1d3833118562df41348c2f077a0f043af8c2d18660b5c54887070d0e09cc6bb8c1f007601e2139c3491816021c0cf867300420042134c34918160a140008b45244209cc60f8d7702b618ac6d68c2901c200f4383868723cd035e1428349181609a46108dfb040e3c9460f80d704e630ac3bf8167185d0a466b681a684e70d24605803b070630b41de826f8e1230ba134c003186e0a141a4814b1c0202ec61180a90d66363433e83490ec9052e10082850692302c05c83a701ae3d24615877f07960f146178c33185a16d48e4843d029605440ac8c1d184e308c14c8f0f02aa307a06bc34901ae302a001c2850692302c385820b185e02ec91083a7079a0f241e78c2b185a30cc6d280871b56000c1c1803b183e3c941348c2080070a143858c2f0692302c1e48c2d079a30ac6d287070d0e36ac04383cf18660e9c9108269184214ac03a8349181600045a28003007a00ec6148c1f1aee056c6d6825d04de48d2134cf1723b907f69068c1a839300cc16e82e5039230a20fdc1c7043d072681e8c2c81c30eac7144013985630840f9806724420e9c0008e07186e0f241e78c2d1866021c16b801323061a643a586950a0e360c33e8dab186a0c7c717841f04ba03846184013829e306c1a480131816480c42841ad843230dc1e48c2d079e30cc043806724420e9c0ad8163183e308c0f88eeb1afd06a661285bf243a069c0ad8163183e36dc611419f829e054490b4167821a30cc1d692211e4a307c01d8f33079a0f1461b8c2d02ce30d42da80750f361a1c614871d07b612bc90a416782ce47ea086c3cb021a081c799410d87962d14612819f066e106c21d84351836158c33e869f0352069c12e8213021a0534613419fa44200c416782dd05ca30a461683a9221630dc2dc9128831f3c7c60f4149a43a04de6dd8de6821f37bc2b04071985200f41e9844b00e212c43cd8c2d06d61a1c38e81f3243a462419e8c291bda30cc21d8c1b2452309c25886bb015610b2085c4c909f5037601d81f7243a46ac03a8c210cfa01b435f81f7152646ac61188591841028e0518c25243a30d41e1835d06860d641a78c0b185630c46148de705a2042c33e86bf0dfa36340878c21026e308c04691af1cba037460d80ab182104de1e180011b02320c12e8c1b0232397420d8009063d043e036851b10b23c7c6118a93183d042e90e8217042208546138c23184209846c08d8d0cfa0d743b240dd80d201ac053d1b71815029610a851b1e65028e61a80a30a3230ac28d8c2106ba302c27f834f185200f41688fab00f2306c33e806b0dfa1c2c004832081470f0c61a85c71a11008613886b88027107c7cc4011850a4884617807101521dfc61580a7014a306c0088427186635240368c210a0e099428f819c8023306c1429221185e01c4054877f1856029c05180a5002630cc6a4806d1842141c00892090641004e60d8285244230bc03880a90efe30ac05380210026381403685071841008638187070a3a1a1c0108f7081af0a1490e8c25244230bc03880a90efe30ac05382c5184e035c610806d0e1635248fa8c3681af141c28f91ac8153302c90e8c25014e082c1038205186e308461185050d6602a428f8c2a8153302c90e8c25040e30841058c370a0a081461186b31b1a19f49108c2f00f200f46874021800601e2009d221185e0a1490e8c250e1630dc3bf80bb18560ef454882d71859003e2ca82130026308c0078c2b0a42069c01481670efe30ba009c3b51e521bf427f852108b230aa007c213055e0b5c03386f50dfa1afc1da80871f2a0dbc23e8acf243a2a4c3a58c1f1e3e35e427f8271064e306c0a390d4801b0b5c1da86fd0642142c61084ff00ce1afc0438001001a308c0078c25040e069c0a981b705160a4409b8c1c801f48743a5814d0292306c7fe8c1c801b0b5c1da86fd1f360c82004c08f050a30b461a83b1243d00060008c2b00120edc1d88c331f0630b2004c0270042003461b80091866042c68a400d82160024619810f184a035c0098c1b01ba308400680a9000230ac285800f23b9043e0008c2b01ba30840048c330216008401383491a92302c6958c2e8217035c06e8c21000230ac0098c1b0152043c0858c370a16003c6138209041e3094611921b0d6630bc35e87071e36399c6168d051851043e05c80d701ba30840048c33000230ac0098c1b0192028c910921d185e30940e4820b040a043c61b8c230d4a142c913410b81ae03746108013183602a406482170422309c611814d04d23832070c51506be302a06ec0dd01c2083461180850152081c612921d0026306c1098c27029a))) (q (q (ReplayFast.packedGroup 6 0x29c1d880771859029e0098c2f0006003461081f3243a04240c880a58a0e028c61b4077802630bc6ce8013185e000c0068c2103e60d24605921d235630dc05182110a0e308c35986bd1b1a1c1c33e8323000e3a1a010c003001a30841a480a680270c74001800d184207cc1a48c0b243a34ac00983ab186e0084611808d042202ec0358c1b016e1eac03b4021801a30841a48c0b000607cc1d58d2b186e0c7400981590042309c10b80a5016e306c72e808b011e307461682d702921b0c38681b702620dc205bc001028e04cc60e40a5801a308404283ab0692302c00181f3243a01de0308076804300346108159004101de3a5826880430d246058003001a30840f9921d23fa003e0068261184100360078215186e000c0068c2f0b720ebc1068c23010a084c61381ef016201b490e83491816029460f815b004230ac03b8c33021a0ccc7ab40778692302c030800102a2476c3a580350e2e0722010c3491816008427f80770d3a479a03bcfb302b601b41a48c0b000200d401e803318520bfc89240219cf202dc61a400d801e000c1068c23010a084c6138215186e07bc90e8349181600842db8c3506860d3c6158c2907720b4401e8075195a19f40a886fd001a30cc18f8c2d083601da010c1ef041a308c1098c270172487401080dd0d92463a06ec085243a0d2460580610e9605442548c328043085461b820d18460d24605921d077230ac19c8020814b00ec02ec1c71b4500866148e8904ea1a12007c06d004230bc6ce8c2d00ba003c615405d804230bc03683bf01760a14052400f804230bc03680030692302c0078c33078202ec14280a3186e037460f8b7f1e3d003e1d88087004230bc0368003243a0d24605805d186a028c61b81f7001e19cc65684ff0076063a007c34918160544613800f04d10176001921d0692302c14280bb078630dc1018dfc804301b40018219004230d414280bb035230d402e8331185501760018e790b5230da010c003004230ac02e84ff0a3630dc0fb80b78b7202dc90e83491816479c01a8007007a00ec3bd8c29183e1c14278815b0d9e062c0e2821e816f16e41d583491816487433e86870dfa1c7424e405d804230ac00182190692302c78f8c1f0076479c34286cf1eca069c0d68f32805707c40fd4021800648741a48c0b0a423cf40868c1f186600ec1d68021186e16e402e83471861008629083cd1e65000e1a48c0b184a000c61a802102ee30bc0158c21040e14840b3402b833e307c05b8c23184a00ac3598d8d0cfa05dc6178349238a302a05bc177185e3094010806f000630d41a48c0b1c0202dc7c283c50b5e30a4616803d0f35067e0bb8c2f184a0084037802b033e19f46c692131e8e308c61b83cd1c01067e1a48c0b033700ec8f34177984a008400180a5868630d2010c003186a30ac05280a3186e0084610834f18520b440bb4021800602940518021040e3ccc5bf8dfa82ef0ee43d087b102b2307c6f28c22814b0084615802b185e05dc61680a5184602347008dfb184201ac60d8349181647dc7b58674814b30ac0158349181630bc0bb8c2d1b4a1c146c180a50d663082052c1af02ee00840018c350a2e02942b84177985e00840478dfb184230ac015819b186e3be41d58349181648840fc8f48816f08146d34021985605dc0158003004202dc610419b8402067a05bc0b9016e02cc1628c2703fe46b435e8707033630dc14f819f8692302c91091aa83370d2460580a3079213ac6174021833619647078003186a146c61b819b045207140158021185e067c8ee4021874e02e405b80b31a920ef461980211859067e0018c350692302c0da91f48337000c01583a7017230d41a48c0b1cc208ac61b85cf185e48843378e811e8a30840cd8c1f00763c0c8f3867d0dfa369461683c723f230ca0cdcf251aee153c8c34177800600ac6158c350692302c5a28177185e066c73083c9185a3694383868723ce00ec60f81e30595066e1d38c2b0692302c0158177185e48843378e81168a30dc7a28c21033630b41e38c33056e308c0ee82ca83370e9c615802b0692302c0bb8c2f24423a043378c371e8a30840018c35168a0db41e881b50b9a172c32d4177800600ac1d380b9016e02cc61a80a30b9e35241de8c37045630cc61681c5004230840bb8c1f1bca1dac611402185ae47e419386ff0e06364c28e819b04ba067c010920e8337373c8c581b282ef0b5c3d8410787a6318c16991e70cfa035e37a836e80bb12bc79f402b81ae30840018c35005617242e78c37185e08042858c2b00de041c70082c500b9041e1e583c5186630b4043820a8057035c6108003186a00ac730822b186e0824102850b185601760018c350692302c1a18177185d00ae06b8c2109fe000c61a8349181601841128107185e48840cd8c2b00de0cf4614803d00ba308c04281f902b2082c61983cb0176022c015808f183a0cdc616843b07520b4c3498c1a84170cf4614834718620d246058dc30e3101760018c35067a01bc1a4800103b2380402e8329065e10dc692419b8006035c6108107185e48840e284ff0692302c28583ab1b7e30dc619819b2462082c611856503b230b460f803b00ea19f437e8851083e11ac618420b986648841a48c0b00c202140fc8159058a309c0a886c50d31066e61781c50692302c26c814b183e) (ReplayFast.packedGroup 6 0x1b262e9835d0bad1b1645082a305562312361c2ab054e281a35fc8c1113623041538a088d730fb425084288d6f0ad46e346b5856a3552358c0f501f600ca354c111142912962bd84a4827f0aac09f44318a7e10c210fc629043d1a961db8e048d47186c826446f88f611ba350c60b10151a7e2ba91b28d3b1604816450588ce141234cc3ab1c9d06de31481b68d2f013470a46938452460233ac037235119ce22f91be8cbb107c63945e788b63b1a2ecc58d223117362c18e628b9716048d845c780d235622d1c6030bcd167624290728acf030c1c1456388f63cc20a3c7412235033e0a380ce8ac317cc7d4454f87be16242d28331205d0f4633483d08a9b084c0d5454989060bcc2298ed08a5f12048498f8a8a4f119c761451f8906358228bc49b2299131625e84c50ded145624d82b51b69141e2c6822906464462282c0fb061e1052281cf29053507f62bb81fc82db06840b644f18c063aa2275c2fd082112c64148638895711fc09790ae894b121c829449d866618a41f7843e88e30ab42bc8776881303b4204413f81da122409f443d82e63bd221dc4e90db20f6221cc629088910de0e4917483af0ab4048848b19ea075a21ac4c908670c247674431897a3fc43ad850c842315bc2b482110b5910be3b685c08293165c0a4442d891a1042200ce8f1f450f6e263905687b308c41518250852309ec13e821305210f4687b8254879708d473843c5857a08f475e43bb88a62422085c58302150ed608a8d71036a443489643b3a31615aa1d1c90908a60e8c48b423384661de21d1c44d1a9e242a1bec4af1fe10dc68958e6c86df0eac1ec434989761774648856a864f11340424323831206342c68de2860b17e4120823f19523d7a16ec2ad054e273215dc60320510ade2ac8fae853f111c1b18299877a0de213fce7f10a1035606a900e84eb06f440d902084df161c7724269854e3acc6b3422380a20272098c65902623b7412c421f88c6384a106c53b0a6e165487f420b8afe15ec4f4420988f2125c74c8470840b00c40e182111f01080e016801b031508062c381bd03d507f61ea85c083f719ac2c682290bb507e62d18e4c83c70bcc42641dd898e154485441d5899e007c00e853b034a462c05c8f068393461473641b789a20cd429841b580ae013409441b3806603cc89241ad891615dc3bb41a9846a35a20cfc3331e9d067604783c70175002e0058c471882071c62141978ca20b320c8caeb09362c120c7caed160d05de1ea907e82cf17cc2fd827a829315d429f84bd0b821dc42734131860a0c642078d12821f0ab42bf8fa0821b0ab42bf809109160752084c307234d041e18684150bee3b3a06ec66b1d7103462f885f31d5d02de1f690de815732a43db40a78b0607046548e62814b161c8e681e70b2a31aa051c2a5141102161f382f3090e100203bc587037a15ba038d08b21122b72010c6530ca2026c1d1401395de197a007c5f90be209e2006c0d10265002e0058cb3039a327a005c1d103963272004c2071aee056c792822b230e416402d8d63030d001602a911c800716b41e4856e80030d246058003002630ac0078c2f001600041e583cd186630dc0a78c1b024230c425784308003004c615800d1842002c0008c1b029a309c0378efb184601c433e8d8d19050006010800f185e00240098c2b0006003461081f30692302c000811904ba01c433e8d8d032e067400284ff231238c46168107185101c61a48c0b0ac6000a010c01318560ccc0108c270016003c6178009002630ac03783491816000c0068c21243a01dc60d8147029e3074619808b085e390c6188c370de6379c61a833d00e101de0078c2f0012004c6158003243a0d246058433087630c461984af0f2a0524616871b07ae043c78540218016004c615814d02a207f2005c00f185e00240098c2b00de000c0068c2103e60d24605921d00ee308c0108c29007a4784656867d010e002c6c68c2d032e0f1477d8261184d008603b8c23011a00240098c2b00de000c0068c2103e60d24605921d00c2008434a8087185a0f1405d8211186e021427f87d4810b004c615800d18420cf43fc8505186901de0048003001a30840f983491816487403080850d2a00861a48c0b0292000a007c009002630ac0378003001a30840f983491816487403083bf0042028c14280bb0422308c042800f0d2a36ec03b400f8042004c615806f077e028c14280bb042e309c1088c23001a30840078d811b0e465a010cc37002630ac0018349181648741a18149186a1b341114009802630ac0378003001a30840f98349181648741d380212452309c77d8c23014a30bc0048c37067230a401e8075068619f461a8d8d0a0a1aca052c0a51866000c0068c2103e648741a48c0b004248a46138013185601bc1d783a9186e30b40478e42801302946198003001a30840f9921d0692302c0109229184e004c615806f0012390a052c003001a30840f9921d0692302c0109229184e004c615806f075a0eec1d98c2f186e30b410b8d9c80ef3a246874021802630ac03783491816000c0068c21243a00048e98119087630cc1d683bb076630bc61b8c2d001236746f380f1042239a2009c001002602ac01080770836474c08c4013801a30840098c2f014a000c0f98349181648747a440a58a16029203bc02100d6)) (q (ReplayFast.packedGroup 6 0x11b63008ff288b322244d482ad11390ebe15282a711190e862fc85f50bf614dc85c8b7c85d7119c06dc0fd1ac6354484387bf1dd217ec17580da86ff119c094435593620ab445240db8a0a45d417e80da85d708e4774426d8b1e0c4c2468f6c83c3156c18684650c7619443298ee6836f17c42f984651d5d041e2338106834b13340ad84f6833b276c4f1844f13b90536721819d0ad1051e1bf877481d7394c49240df944a1e3c51840d9962e2bec46d8ae2812b18043018ae280cf42cc8a040098012056c0268069012a037c08e814700ce095c76580d9046a06940759175042a06dc08c4147823a056c02680691f66069c088912501623a9c0a340df8246025406f8fb302b641040049139028f358c8c640df812a00240ad804d00d2019c0a6814701be0694058812304ae2df4196910e828f056c004809500ce35e41368146829b056c004809500ce085464b8235028f048c12b40df8c56037a09cc6b10829037e11a827a812b056c04a910b1e523ecc02681230de10256026815b0aa2025402685511c2a146c8c591cc81b70fcc8b740ab843e0fd4802409388a625ba033c04d031a131c8c6404b85d6355a004c35700120a141a8804d02b601a408f80671efa3ecc820910b0baa189c8cf82ff19524434091804b04f5019e1ab8067015601a40048285023e18ac026833f01260bfc886827b0b52375a065c44f08a625d2055c04d00ce056c04ac1232249024e315815b1f3a14c40c684d1086d019e19f835702b6069410a8b7d01260134091806681270cfc0ad835700d2069410a8009050a13bc1848ca90a62047c0ad804d009603cc0c382230125012e1ab804b227d019e0ad8e588097056c034804d0096063418484f309de019c8bb809d0126037c7be8f2903d1024e0ad804d031a13cc8c58d7703d1012e033833f02b601340c091250095019e6ec8d631af202aa004c3510196002408f8c808097095c0d28fb3042a2df2004c12303c2085464b882903c2085464b815b2216149427f852b0012053419f81230196051c1d5804d22ee01a41848067011a32a488480df0dbe313c63f8c7718da116406386ff0d16024c61c81df0095024e01f81390129019e0ad81e1221613fc004814d067e048c06581470756019c0458089023e313c63f8c7718ea31b461c8459018e00fc0e5813901261bfa033c2ff03c2085464b815b22161494004814d067e032c0a3804d22ee01a4654806701b64452033cca92216149427f83ab00ce31fc63b8c752212037c0438459018e07c46368dab0d2a321c192c3cf09590786091804d02b60784004812302b6462c7d9833f16fa013412b8187031a13cc1848e7d03d10536091804d029a0c948c58fb30f8a473470a43258246056c02681e18d2e3ca4378414d842a325c3a5830910510026091815b009a3c946bb91250d2e0bfc1848815009a0d54065814d1aee048c0ad9125061a0c2417f80091e4a1a5c292862703c20cfc8bb8069058a047c0b38c3918fe445421c837f107620da0a6c11f1909051e08f8c7c8197048c1aa833f06a2056c0348103028e462c6bb81a51af23ecc675821508720c946658c6119a632ec65a8cbf01960ebc063814d04c60e82192c5d509fe018c39783ab0d4a1e5421183251b56212462b8c5908da3172424d1e5198a32e42dc897a8f2b31a473b8cc28d4b0eac3538d9b0e0e1a9421183248e5f319c66d8cc119be108c8f283b91e95051e0918355067e0d44026815b04ba051c6338cdb1996108c83591250d4e0c24383885119aa1e543a587c4828f048c0ad804d028e3ca488586f18f8a4492352c063197a32dc661846d818e1cba0a3c35500d213fc0d18147075611b4353870710921a941928423033a3382236c6970a4a09740918355009a45dc0ad80691b1e4494236906b0846037c64c446d81be314a0a3c6970a4a048c1aa833f009a45dc0ad8069199e318489282ff09e60c240a383a9902a15ba06fc2ff011632a406f9114828f0bfc3158103011a15943788ca9222a332413d80df0752390c6498c8719a2108423684af028d21261d588488d2f18ac0918355067e01347ce86970a62385432c85930bee1344209831a90930c9422c842319b11a5e34b882982b6013489246979f3a131c19f84f48157376434b815b00d220a40cb81231d96358c12b81411f6608ec0554829809a3c9a405c55b0e1d1c2e264870b04211fe61cd8e8c8fab01dc1e48ea48f630a9c15188a28f43120c869479b8b0e135c0dd856a807301d433a803900011bd637a88d1090a2ae23cad18b1e5218ac7a647939bae38723c7c4a1144d05a63c68fbb0cb20fbc305856f02d242d4358478d89aa135c358477f8c16396a3b8c8790a8221d23b6d0330912121c469476b827646923b2c2ad137d1d7e49c894108a624ca3aece4f007a2f3a3adc75b158215fc4fb475b8afa15ec4ec474b87923cea3a0d1c30bee3afa374c4c922bd09061208e168213119c08445e58c0215d474d42958dd21cd414a85e519e51c0638087828b8b0f542e247198b3e4112387c3090b991c361998672820300bc00f81008e0b18b4382470b8b563a12384d013205511be076846e8e0b11140b382130ac11c0639087268def39447c846f58906122c47a46f38c06181448f46f18bf2090481546ed92ba15d44b046d98bea1112366c6ed04a1) (ReplayFast.packedGroup 6 0x1d143a387790e56140479149e38af63062140c23d0501140e64d91228503140c14049dd95d226224edc45312d92706018801f031526fe45e8f29057a40e44d4cffd04ed175657c8b131dde2b7a106c5d5041a0a140fc45d59352083429e8285111217524d4c20d0a7a26a433585810ba126c608d827693530a14106853d11ea089c39648f58cd6065c2e9416b82d615b22eac2c50ba9230646082a905462412468c4db1fbd231633582850a7a136c8e880ba9183246c1528900914316042cf85d091130b0439647e18c1617f2396c3df0175176e8a987a28197032c2ed4729a1ca2b622edc96508a225a22ddc6550c9e176a291c0ff11110c0624683150826104418086b0862b12341f883f30d620c5420c44d189a617dc26886b1082510a60f384e103d10f962d28e5c841b18c48cf820d0a7a0dfe199862d022a118c8068f631b8214c2106c631233e22842dd854512f616ec2a2898d06fe25bc228862b0bfe126c106872910b22542106c60b0c560a1429e80fb01ea1f4c396823f03420094214820d07ca148a396c28501f603d43e984670a7a0fcc019863f065a0bf4298836105da0f241f14729821225844c2857b0fc10dfe2288615090a16ec2a2862b0c6217fc1f3872d07ce121407684030e3e1ca41bf8951047a0af413d81031fd922862dd854510ed1cb644a8235215a1d1c7ee437f854608c41bf44298c2218ac8998533063a1654214872d1ec1075e2bf81d6911303dc01945b1893617fc2d845bb911216ea44dc62b10b308f442c4889847a466c3158859857a3ffc81c45b19b3e16c43b145bb8a7a26244c9919b10e6253426785bb12ee0ccc89981a303420ccc142853d08c6045480680ab09be40922ddc4850c6618dc2ff849b1b3e3a6c2d8c5bb0b624052366c3e701da1b342014851846a358c426c4c504a9212632c8410907f0fd43e6402186ea008241bc3d51a510a5615382b5228a125c09782950f4520a615687ae9007125c7ae47fd825e11fc3fe4349835e0d223fec7910dce37123fbc4cf1ded1fc62d485ab01751386029818c892b180424a41e589c207923f5c3ef0f991f861f6872e8927124c68e47d988f234d2101c05b1ce505a6099800d04063b3200bc01702d1053600b814c80cf005c0334139802e04e2055c01701551e4e00b87928f1b005c3c646b1802e1ac2354c0170d511c2600b8708876b005c1da47d7802e388a21bc017086d029e00b80a6860b005c18241b3802e06ca06ac01701a91f4e00b8f8e8f9b005c8704131802e04c20fcc01703f11f0600b8d9c800b005c00247b3802e375a3d6c0171d911eae00b91148f33005c7534795802e477a3c7c01722911dd600b91748eab005c68b46f1802e43d21e5c01707950afe00b82be8d2f005c887467b802e344a328c017221918ee00b90c28bcb005c841452b802e295a294c0171951149600b8efa89c3005c74844df802e352226ec0171c85136e00b8d3c898b005c3cc44b9802e3402212c0171a0502ee00b80ba8067005c01943f3802e0fca1c4c06d0e4d0e1631085a286ff137426d84e10b450b562c98ee48287121c17985490bba177c3aa884c827712947e540e78926270409d909a81b716d41c440b5805a4302042c091028501be0de905b00ed01b60718eca80d7005c294406983c64024042405f860210b2012c1a121dd008e29f9168802f005c6a7915d1a99005e40180170a7a1fac01187e108a2185431c87830e420094071852501fa1092012c803002e14f43f580230fc2114430a86390f061c84012852500be3dca012c06b00d20dfa011cf050fb21fac40180170a7a01bc03584530902039a00bc803002e01b400b80db0fd61f6422980db0fd61ecc037806906d20f4c16a4017804a02d422586510c76118c3f587b30fb21f843d683e70c2a005c011822b046706042c88c8a804717fc012821900de01a41148fd50b121f043eb8c8b0afe05bc0eb40178f5a17fc012801700461fc411987fd04521f040c582ad0afa096c0718ea88467151431c867b0f06038c2f28ecb0fa50096012865080db01ac03491591e0a1092012c025100608cc3f583d30c761eb486687d908a60b541a684630fc218541f390750bfe01bc03687450e8e1e1485686390bf208dc59387d30fee3a6c2a0857309ea1fc216ac06f00d601a41b3812905de038c7bb42338fd60f4c29e83590466036c86687d908a63f82119c60f1ea21e3a012c06900de00941b4853d0fd61944401806b01b61f64229848100be039e7dc852b09221e3c698402588c61f84401861501ce0d4c177844b0fd6119c86687d90de21c94390878b0e8a18e401283090fae2d343fe849b1f7d009601280170fe21dd418d40e788961944401806f00d20d94233846300bf14f43f585ff00be1eac3ec87e10f5a433430a83e70c721e0c3c587210e923bbc37880e3008e039c6b18ecb0f9a1f4c25c8e9b04660e1426f82d5098a1a5c3f8478f8c2e1f323bac5450ffa19ac6f946d98bf61b623a5c3d31f111a9635282588a5701b403585610a551cbe15384aa81bb162c06e46ff891e196a378c83f1d051b7e6c6867d1d0d1a962fd84168d2f15443fb465180de01ac2128f591f7115262bd854889bb1374795463b88ce03f4843452b80de01ac231913a8a4b1f843d687d9091233da27bc4c3098912b625e853f09cd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ae1ba86ca98d325a424b8966875f325463442dd875e0b74463422b817208aa634c4cf107f3f9c41f80328d433cec1084319899e1a82098c1310631319e43c8941131e261c14a895298c7104432c84fa98c30ddc1764c5d8fae0b3262ccd751e4a0b3262bc0030ad5314e2b5856d011e01aa31ed1670c79313e4858fdb121109ee36e827a84cb313c132826118f1313e6388ca68d03030c34044ab854e12aa57acd771af20b32134c60304d12bb61de82ec831f2bb457a84a1031d2ace05c82c294070f9c50184f093ab27545598479156d11fe438847f12fd312630a84511b99311e457847f14cd177e2ef8dcc98873b1420a9191025130e62738c258bc2101a09dc44f02752c0e046808903d51a962a88c248cf7163404680891f890c6689386a5063219ea478cb0308fe23c261bc3ed0c3d215e0c088571eaa095417f83110d2d08b611690c8986b46241b14c33801a0a82618c69704a92f3e2a88bce985f3edc8bf85d6985b184c7c6414388a6050a35cc61b0d711f6622887d88a57168c295419f8aa2067a012c4d3004912b62ba84ac836f156c0db45a38996168a04ac5ff01292366302904e8a5f114c29741b383660632087c48b021d23562458d5e8f6b161c3da461f8c0a187a45dd0851ac916762bf859c8f2b02cc3ca488191b2114c22888d48ecb22041538764910322ec152888090fb0a9c43e4c298c5217e461486969857016418d4c29866a14ea476c479090a23b2453c86b055a24222d5c5ab114d309e32590dc984b067c85090a489570fb425084aa893b116c24e4c2390da255c4ba859d12150e8630682850a7a0e820eec18503b90e861d08c21865a1a5a60fd0e312493076741886c9837227c15689aa983303b467b49db93b621f2500ca01050624aa500d0171401304615387fc9817029c49f4bcf8666404c2639027033d2dfe22d8ec496fb0c3c02b841889d7119c209846709d61ac2426c237109a3b2a5a6c5ef074127264e480a71279177e2ef86170c2642445a68a508e5340ec3944b4da0aa29e20c8c191092e3f925a2c5291d9d2c9e4a68541129d224e24182831125272614189289187230c44582a71391230e15682a511852ba615582a910c1287e8258a1e951329cc2298a5a944b28945444adf8b562532453c867055a24123a3c30f05fa1a5a241c74709051e863d0895b090a21a2241c8a7090622ba567d0db1201067e314819e951321841558900944b0aa4156886293b70aa4156888e93ab11f42418b0491c72ba40f348c584322b7a424c5930efd1fae30587ea8e8f122c23f8a4c8d9b21dc15689148bfb12243a345b185561b322d5c2a7054a21822d1c30311c514067948b4489fb27a47a744f98bf20a4225ac31311c510de24285b08797120c6d886a2841b15e42bb89d4834b160c4224117858209da053c4b5014d034608e8560814f029c6b1820d034a16ac0538a8901a2002408b80e3023a09dc15785fd0a86262c4b688db12f1029e0688a89009a06942d5820d050a14f446282ef05fe0c242798651144a029c30882e713b62c9c5be8951131a25bc4cb897b04620f9c24d85a30a023502173c9290a8624aa068c1a50b56083430482850a7a10dc22589db061a03441b58367077e13e427e823507960b9a27ec53d061a13e427e8e2700622d3227ec30d1f76196456744f989f213f42fb884893b7024c2a189db1315024e049898c90370c3429143cb8bce03dc1e547098b221c2221bc437096b083418688c4886f083454484b5050a14f421b85cc8bfb17f44b74117846a0a14316827d022e0f2a21bc2ff086d17f64c688db12f512d610681a50b5614f42e683091512160c14282ff062219442fe84b5014f029c40d8e8e814f0a14106853d014e22f225acb2716fa2634495896f096a265a5bec6110a86262c4bc8b7d0b6112d64a884b512f52df649482a3129d2d36017801f1ae216441824b45834e081c0f34b27964e150c5a1c98b090225b2593c98d090225ba589c0b907c516ae106853d0b562c1e18685cc8b570834263853d0c562c1c29985ab118a0c4414282ff0ca23d3c1988e5d04f92c1e10681a1160e164410684c70c12231418882ff050a00cc3d590010222059c2478d96960f0834462831105fe0a140d08a89086e061a462c20d0a4714f42e644178a46105a27acf29221615aa182c2850a7a13d20d2c20d118a069418244f58a521e6427a41a59cda07242c482850a7a10dc0d282ff1ebd2bae2d08f3a8bfb18b430482850a7a13242e691090e1217f418891111bbe42dc1e4856a95130834543c53d1f5d23d61868467159d22262318ddc8dff069c8858e18860b23141068305061a083457585890cd6182437f41a5850a14f40d281110f310c16548866b0a7a0a1418285890c1213d484b85f70be213340d28d1b11ea22241608e5d0ba20f341b248c5841a16242a788c48b4f2a1c2288a88834718ac2d381a30a65236681188d895d714f43874ae9a06a07a256fc3d316992b3e29e913d050a13d42fb84cd027106962fc81a4809f013c09448f584f2069c885822711e906962f881a4879712e426583ca886f05f421b4a91850a14f413dd15503f61f5c7e441a584fa09ec0d2904094af13343584a25a1d206946b44a1585e60aea4f4c00906cd1d1e15580ed09e112d61f3849b0902184c2ff8231096a) (ReplayFast.packedGroup 6 0x145630d851491b3150446c40238aea008a27ec55109f9080e12982028b6312242d84a198756338a385c0b90e15145e30d851690cf25ec762896e9063288450c47b585560a8c43343798f6a006c00f80770bf204cc75b407780ee1f541bc45d98bb2088c12d44478c62019c11dc53d1cda307413d919e800b39f42fa85f9047615a42238005106214ec2af83648733175c2e9839906b2105265ed1550b3e24a250ec57b097a41f40f183d51439324e2c381bd1d4a1fc462b4a398b2a453a510ca390286288260ec25b04aa03e41d042918c160fbc31681150ce61414148832b0ca12bae4888545122913b617984ec950f19ac7714a55922a244c2cb8cbc93ab295466449ad8ce614846b446638b2a198a4d4c3ef08be04e24a1c4c90b0615bc57587c489f317dc27c48198236059a388d1051ade3df2007c4fb0a02003a0b6c23f02d91bd61f7845f0c5a045485e406782160c34033452f8bfe184415843118c2217fc1588311103236ca188c6f50b2e2752033c5830c12019c24782ca80cf042c2c180671d1a07b2033c52f00ce0adc08585831fa20c4417f80cb0c1231442648651137e160c316848f0d4202e462b8cf91b2e09e2204c8bd20723ca44d440678e22042c1888c510a5e0bfc3288faf0b06156417784c90c662a1c3048cc50f0e06ec03386110c721e0c39088c9128626b464984091839225e79491028e23042c7d7855905de18cc54385ff190e184431c8711135a1e1444b4aa7924a247c4608f8c936718c43af4943935a1b1415189428e231e0c3908aa70e2225a47bc897e935b24ac48e87111249250e4a587111285225e48a898512c20aa48a34769861a26ca051c0a3134d1c463c486790f061c443b44617999a26b42bf8a188a5f0adc3198a0102160bbc64b8633150e185c44b8933126221942bb82ab0a5e333a44bca870c66325c48c86178c2e0a0c48f891d199e114c31c878b0e92147a361c6c3112d335615582a31149334e233813899a30a0c49a4ccfa11a2492666c5770af2267a665ce1d02464362662c7b500aa0802553c9551ef22562532c11902511da63b481fd142b0db42ca8eb48c67215c31949b38aa24272319ce6d1a4e18ca40cc1910b2e063a319cb310c6204ec2c783091ea504ee09d8cc504aa096c2fd85f50bf208e417586328edb15ec2be89b28c67038c2d585ff103229544648a650c6618dc2a2876d154e24cc50a8930954f1934377853d056a0a4c15881af0b2a31e42b58581233d299652a80e30bfe18443bb8a650ea21c8c64e8933154e24c264ed11708960ad46d98491087e0cac65d4a6585d6152252ac57b0afa241a40cc5ab0bfe2534664893b10e61ff44c0476d8a7a2c9c63e8950827704ec66282eb012a1db43ad90eb05ba1e5c392881904b6038c5718c9d14ca295452f832714ed20663b68a9d15162a5454282f307ce2062656c6011329327615a8aef1b6931d615a82b0827709543068611198a32b412d80e301f2232464885ab02760e848cd89cf8cd631d209dcdcd139e3f6c64e813a999324442bf895c995b09542fd8cac998b095411d82390a52042a29ac59f2102172c8c584470a6912c630a84b0874b18ec1d243af8b0e0eba661c51b1f59330631d8368997f21e44b18091122d02163d0890f10e2256c1568084997b241c48a81fd121d32ee07980f9006532a64858cf7121105a611b8169054131ce4a88945129a252c63989428277244448389090276242a2a4c945129615244a14ca7995224da376cca70dda264a65cc2a7196f21cc438886b028621a2616cd5b10e121f64cb898d185a25ba1aac355054a21f24b3c9671f1a25fa376c5770dd930860d7836d0d9507760ee855118422d3224cc5ff093132d62bc8575122132164c48873190a25da63fc933127224c463f893c996718ec1cf4cad8e8e45ba654c935127e24c41ea87d8994f15ec3764c9f8e5a2b4264ec57d0afe2aaa64cc17d1689321e64389150afe258264bc30d0215325623c886e99272554880896e9923032c4c7897d089a25c25a2c79916892b161b089d9877a0f8a478cac513b215dc4fe48ed91da23c2643c5790aee241a642c485189127be4f889ee990706f46194c818a7a1dfa61ad0d10eed2c6e3008de8962b12848014ae395f62b8c7778b1695ff2bfc572844d16352b162bf8579158901463da805104012ae658a857b157106fe0df80ba95f307e42b5420580d608140194a9b8c2a184c57c4a8f897a143a4e5c3cf04210e7661a839c938f271c2ba857d1395271e4e385791535169e2d3844f08a62a3a4f7cb150af227ba63fc541028531f62cf8c79899e4262636c20b1561309630091e28b17162c1f0830722c12a9e1798c2503c527de63689fd0aea27da4f8c57d0aea27c24efc5f904ad0ff65538c77163d0aee3be82bb1e561d4c1fe4205840a27d24e7c9df0af615f44e742e585ca0ca41084c778aea15ec56249df93be15fc5524c75891e3b8a639c54502852a9e2bb85751581216e25e877e90a721040fc8c528eff180480f402180421dfa423cab908a62a9a41dc83b108e216c22688528387070c62b4abfa1d636d24fac3751cc927a6195836685c30cb417089e90a6d275e179810e93a7275c2bc85770aea274a4ebc9d713ea15fc55f49d78af615f44eb4c718d5a359a636c5790afa2c7a22ac4550885)) (q (ReplayFast.packedGroup 6 0x1dbc373814d0bbe1c3443691e9014a251c0d78231052e04bc4b945df8e1a25ea0a6c44b0fba032c08a8333106a3d8c382900d0b0e05340b343c7814e31241e34499887a04e400b8e6d0f42029c04e85ff124a21c488b87770ea21c8c42789690e1a25d48f4894b095625fa21ec38d0272005c73687a1013a019c21e85df123a241c4b08173093245ca2efc067013a005c7368139071a10f405381430f42445c624844b078e177c485870d1211177e2ff87970e2a1d8c3b787770ea234fc624814302e6210c3bf82ef0976178c12880e310ce07f42ca85cb16fe10646118659238d172e2ff8cb70b3a3cd4086443d8f42029c2ff80eb121e256c49288710eee1dfc690810d1a7e178c17782f3035e09444b488bd01c62dfc4a5897f095625d21c6c017013a19ac1c682290dba3f2416080bb099e1a721c6c017013a04e473687a1014e019c1c6843d0b3f445c24cc45308a225543868956887b005c0538067013a39b43d0838d028604e462483c7087a154c38680a112162714436443d813a005c73680a700ce1e841c68143027231241e38909196e154c66c43c7923e1c34490438d8bfe03ac487895b10e204340d790808273027403386ed0ae6275411486930b96167c7c481b90f81005e00b813b088e04e21c5c2eb14b904e609c8067002e04ec2ec86ed000b18c409d85d90f42019c2ff86110ec63e343b78165000a0bac4aa400584aa08e40fe85c50b2a08642c381ed03ce462c002416585d625ba09cc067002e04ec2ec86ed04aa08e42fa85fb1a4e096c3d082eb0c6224e43f7894b222e32746484017813a333c111857b027228042a28143002e088c66783d50f4217fc88b8c490dd6112c2ca838b050624cc0b289348717247c490816587de20d418c83790f36044c123401784461e845008ccf07aa15142bd85ff222e1ddc3cb8c490dd6112c3a887150b2a2b3c2a2814302ca0a0c42187d11266219449a82ef0b3a18a400b416587aa17fc43187c9123e2484694859d07de0ccc41a8319099e0bbc1b685052036044c0b286f1048d04e604e813905d3154c13d41398cd6088c2bd8ccf0f4202742ff87630f2e1c5409c853d0c6e22842e5859f0b0233ec1e9836d18f20e2c485809110d904e6111857b199e1e8404e8143222e3124225855301422b3c09c828318f904e63e4891f12420fbc19988350a0a2d3408987ea813b019c09c809d1cda083c140c6ed0f420a040538c490bfe1d8c30891171f1a0ba41be89790dea25b21bec7a30ede0df483e42e9814e25ec37a887c85031e84492887112b6262c46c898c841f1b743498fc9041e1cb429285a115a1088e48e8283126102763d0813900ce18c404e825b044617648cf855f0dda349c3df8255047217d42fd86110c6217fc3b18dcd1f1a1dbc22582eb197632441958445023a0da41e9887d20fa25b2111c0670272027469387bf04b6095411c85f50bf6207c17585d919762a2403386310abe1e842ff87630bbe1dbc2258c910656111408e836907a6262c83e898c813b1e840e285ff1572333c04e828312621f3c49e87cb18fe15ec8f1876318920bbc3b787a3126a2dfc24c80fb1402088c283409d999e2ae43d085ff123a15ec0a187631892247c3b7892107de06fc2828a01013a141a09cc0670c6217fc09c919f13a60e3473687a1050239b403389d30c62467c174911708a2114c2ff87770ec61d443b789210dea20c450f8a1d14250e36033813913a618c42af919f0bfe1e8409d8ccf14021d8c3b780a1037e0a0c52a8c7d126106fe48e83d520fa24a209cc0670bfe04e473680a70f4206fc4ea8281a22e0a0422984511a3e0e3437a890b087a25e21c6c96d087a2422140c5ff1a3e27fa0dfc7a1014e267c0df863505d21144490838d057a0a021c6c0a7037e1144053838d0dea24821c6c99f154d0ba6075885b146d06fe4cf9116827304ec66787a10eda2ae488b845108a6112c2ff87770ea204e40df8283127a10f448141bf8eda17fc55c8611123a247c49083ef0a0a248c40182af05d20e3446885f109aa135c45d8888827304ec66787a10eda2ae488b845102720a0c523890282731efc3d0813b0eda333c2ff87770ea2184455c911708a64754228844b123a247c49083ef037e089c1e39199027226ae2c08af889cf124480143c78f7e17c41c68923055e200a1c6c5810f2e1c54468832f0b4215a41b683c7203a3b1417791e3071a26ac048889e837f0fbc0df81398976135426b84e705de04e20dfc1bf0cd61a7405d883d8b02083c57c41bf8cd61a742c085051996387441e84eb037e214a55cc541139127fe0758ef51315223e4ff82a7111d2a262ba8ab8948f17fc0b98283148e08c4326877f1a421b6c25e82ef04a22a2453080e316fd291e42d8a4699b302844e2401786da005a24cc59720fa3c447f88ff9093123662ff87630ede1e5c355907d08da23641c38144999b33b4275484f88a60bcc0f188710bc2213a423c57b0aea211a4cfc57d0af6267a664c2ab2031079629281e498fb21944e2c1730122310209dc6311662349c09d484d846216c23b6c57d0af643cc3b6420384060622051c9c501450e8611a83a08e172b1c42644d38b061c2a0b6c4d302d927d62a98c7c83c313544fa405f87e2017a0dbc1b703c110de30d8436905b15dc4164017802e2dfa510c6011b09) (ReplayFast.packedGroup 6 0x5a604985451402024c2a080850cd61c644e440a583623bf2049c09305d6024c04280a501bb119c0df40a581ba05a414188990126021430080a51ca2037c0b586c308a21afa0b5c631157e0ad45048c49140d029644c8585091a445c46083071ca2119c31f914301be0c540528cf082d3021404980dd02d2112c0b581bf8b0a123408483070c7e450c2fd81c1062905ae042809301ba06fc1a48ccf1ca2312449a4169837e05a488b40dd8aea0214049848d0c162a1c50040938c02136406e816b06460d540ea80930aea08b4616829708a610f4435422d8c22259c116845310060ad44a2422d90e21ff44a541d5936605ae06e88d7010a16143088c8f0f061e043c587210e6a33bc3a4822d02d605fc2ba8dcd057e0a3c3ee8969114e31a48dd8ed51fe216544b281d512d90a3e1c4828e857f235c4378297105208dc7658c83057d0e2639383e901c6277c1d9429790de0a9c4a4428f92fe0e24616417f930a3b5c4c6416b81ba08b4647878b0e921e0c39a808502fe0e2c2ba89330c22235c6e68c8f0f061c8414b816b037a0784385416b991e1e0c39a8721051e0a9c0b58a42851f323c3c18735114a22b424b8563051e1e7a14bca6707120a5a1c5ca7508fe0e2c53688b5080a2922116cc8f0f061cd439088d70c2243c46678a010aea37340b4828310c6248c0b5c7270ed6158a0b4ccc91231037604284d90cd605ac19180dd0e3226cc15f857d02d2235c30886010eee259c3a8822d12d225b443582951dea42fc4a2422d8c021ddc3a8861108a60fa44c58c7b045a3bd2191d0f108a6333a0b5c8d7010a161464787830f161d2424883e101ba05fc15f882902d50afe486890f1212218414a90b1120903761f080dd04520afc36e8fc915a22acc3c9417f91ae136419187af02fd12463c587490f06235c042858521e2333c24c8491050628943d78900893308a436e81f90e964482248c78b0e921e0c46b817f0f5e20a44ed4405825e158a1d7c4bd0c3d0a8620282a1130907060e08c328473095412d82391975075631483330c1a3e043cd81d50d2e0eba15fc3e115a2168436e82bf1d3d11fe53a8a5d216229b2202c23706f105ae3c08cef0f061cd443788712376125c2ca8f89044e10141d98d0b0bf20db47fa816a880b0fa443543b3a376198c68543799d421f5415f434999aa223a0dfcc47090a06fa15dc47f090a3252150c29512a106fe23c88ac82ff26e44da89b708a63b5a042c4d9010a05fc0df85450a82257c1748960837f13640df800502de02143d0895b05d618444aa84530c721e0c3a7872109221bb42748f8d0bc20e34036840282ff1364042817f0a8a15044af837912c105fe26c81bf010a275443482eb0c22256c4aa8f8d055a241a0a1c143137a0ab445c4143854a0a9c43f4085810a15141428631037e18340028637028605e40bf8a911816467c4c68165099e0e84179883f04ae25ec071849b080a098c46d4143837e0bac0428637037e1e842a2857b000a05bc2ff849112de0bcc36682ba810b06fc17581bf010a101c15081bf010a00140bc817f09221e840b7838d0286161c308857b0c6217fc3c8877d1b9a1dfc67786e70cf2324425d84bd0766152415a834905250ece2c3860d10460e2c52d81fd075e16541d98c28854306fc042800509221e840b782a1071a101e11b81bd18663b2a150c57b1a420bcc4b44085996e06fc3d0857b0bfe12642cf84bb080e08dc765846101c60a8409580850286229c3b98908810b1e842bd85ff121e02141568eb2880f18440df87a10af600140b785ff0b561e5c2038d210e2a0bcc2a48165121232dc4b491cf0b2a172a2cfc005037e1e840b781690efd12660df84918c1a273a223c49b11c110f6608894482d305a42d544078af63484179893286ab3b2c230823718650c8e1aa816988c205a20dfc1bf04450c661778b7e837f06fc2a28319000a405c29e827b03110c660df8541000a18c429e8895197a06220dfc3c7091615ec002816f0bfe06fc155828322e234843bf877708960bbc17985e3097a34fc12880e312663b1418c8379194e333a18cca73189229820dfc611078e122c2bd8005080e06fc0c48fb5199e24a41748a0107aa0c8c6998d3708a21654490862f0f36091c18c43238922126c24e8920837f101c2bd800502de13fc77a87530e9e1e243b78c8f0312333c0df84511402248411483ef0a0a40d41914407923e050c66743c7a032218a1bcc5530a6908ee1b681af0add083e0768701191d04ee1798406814b16543cd4017899e1eaa002c067002e001473680a50273249c1558872814b005c033800502721bb4052413980ce005c002820f13aa02960538c851312029c3088f8d0dea25aa002c01700ce18c48738d27027604e411d82eb071a019c00b863121ce04ec11d81390dda00144c4409d923a0aac4344017814a39b400b8a25013a0de43da409d9cda02720a6cfeb1249029600b8067029a0f1c05282231a4e0bac1c643c7829a005c2a28a01088e1b3214bc8af054e2912052c0a51a4e005c6168143052d0e3665b82a718e50a5e693806705d632e44a2414d814a04e62ec813a814b005c6648017013b218c15382ad12360de448040178272005c3d080a7013a02942cf895a814b027400b8e6d0f4204e41c68499014e050c1e3843d0bfe445c3b187911892))) (q (q (ReplayFast.packedGroup 6 0x67464781b50f061cd442981d88267035402f84d91cda461c0d489c11ac603cc17583f903923e4c45e88d7036605840b7860d014e180409981430c6a067444082ad1dee005c3bf8595097a0644801414391ae05bc0538c8f222e1e0c00b874f1dea230a099c2eb1192032c64791170f061d94252814281ab017c26c8189000a0354099857303420594065862d022a0f840f0832f111240340b38dc1058a3e220f0c4db01763e241608215220905962be805f014e323c3c1873502ca0f140f089a5134221ec4d3840513390786484890d041e21820b2cc8f0f061c84308857d11ae07844d18165134d07860f08ca88267035446b805f09b2062400280a70266032c1e288c1183e03ae30087910e66452c3d1863501d6259c1278d210efe0ffc25d85e112d216141d941e1921203b4430413381aa235c02f80a703c1035602f84d90312001406a905d0341035626c805f0dea062400280a703ca18d415d813301aa243c228890a8267112c180802d01be042431f8133118236cc157881881ab2ba40b980d501c605aa11fc17302d5079602f80a705760786512911683b315f42ba84d913e2271c4f28dd313d506d64438175110506862be8575122902ae08a821f015606842b040eb89b223040b580eb02e60eea0b5c60102d505fe325896708f211ec4b441758c22059624d8d3082c715f483840d59b9a348422582ef234d01ae024817480bf161c0b2805f1cda09ec6b180f300ae01ac046808f016202cc72a8c5280d7017c736885100d6029617d81e106ea077c0dc8cb280d7017c6b180fd119205947368179014a214413d80f300ae08d4306806b01aa18ac09282e081ab47a46b180fd1cda05e40b780a709ea035415789b081ab03543cf81911f7a063a06ac8470b4e22041538310814b03cc02b82350c1a44ac06a87cc80bf017c0b2837f00be059413d80a502c605fc0024163814a017c0b2827b071a0e22052c05f08ce029400285930629029602f846702ca1364049882b029a029413c84670c160b143c7833102c6047c1b3830f08161aa20b1c1b502ce44e43d5414d9056119c2468278814b20ac2338279206a196414f91b880bf136402f8463014a045431680050b2608fc16082c503ca079c4448f290ac102964158290813b21dc495897b183225ba02fc0a70c22017c06586390f161d243c1872102ca09ec46b809d05ca21dc4958c1912f5027646b80a70c22032c31c87830e42053405289bf0aea029c31c878119de027403e414d90ea25e44948c1912d9029605380a504f90276125814d21561b0a03ec0a7222d017e37a816500fa027400284670c16164c084848d0c7e0c1c02f8e27058e04740b3409d88ce2dac0028593091a0c1c180805f03ce389c0b180d080fb059413d84d902de024c4158611013a1bb403e81d9117a1e8414086bf0f6a0afc22886c280fb059426c80931056027413d828100fa1b1415e88bd207238740ae8ccc80fb059426c80931056027413d82810f421bb4308816f014e01f405282bf055621d204ec467091a0c1c1808e2702b6034203ec4d90126119c0b2827b0502027426c807d1cfa06340ae8dbc813b389c177809d029a11441ea814912f109f62ba8611014e18e43c18b4305420afa13cc4d10c56024c5be81b30ca200940d0827d04f244cc10b917881a310b40688418847f3af4882823f0a01012e2c3804b1d090cd605d878f22c90a4608a8093036a1eb43288d751ad1013e08a845f0ce60a444d68335047e19444d486b1009d05960b286dd06173f24160828f83f2327a0b2c4d90c62157c0b2833308c6045480691bd0e0a0fdc1fa856103420a3c0028593160602ac31d807d06160d8a147c1b51a4a12a20b2c1651cda13643188165069210f42af817f8c562164053838b11ae032c300817f222e092c36180df0c2a0a3a0bfc0cb02fd10f62c9855f08ce0c5624683070c7e450c18a816d837605b21a4c00502cb1364318855f069205945ce8d63098a0bec1ba81e11f02077c0ec85a90f2639ea0b2c34909b218c42af8165071b13647da816f014e04cc1c5c0cb0b26133c1c5817f8aea184431c878b0e9205fa1c5c8d7019645c435f8c8f0f061e043a7873519de13a42f083b3052d059641580930abe18ac2338109060e18fc35885fb0342412413c811d058202ec31d816486930d241c4c16f014e47a426c86ed1192032c1c6917086931364175882b0b0e0d22099c13320710a7e175809308ce05740c6807d00b60a7c3f88e8486931364318855f05d6024c23383490342146c004818d00b60a7c742434989b218c4233855f0c560d2403e805b0a0a17dc88182c101760cc40b287d70a750d2626c86310abe0bac0498fb50c56063432887d302ba1f848e6856f0b5242da191c81708a6204a172cacd1fba2b6a15fc0a70c721e0c3a78ef52296227c15391e914190a86390874f1dea13a48a585e10556093420188dc851f18e43c28d310d7e1dda116c3f309d507564e5856883830dd401941bf9baa19d20d8c37505f6135485a416b8eee41a43bf4169865a0b920b2c55f06620d8a049c0312021021604986370a8a0a1431884d902d202140b2893f233e06c41fd816a8363133c43b82a1131905ae46b854509b21b3457587af0e8a05fa042c093010a05a42a084d90cd61c641aa8b27127a207c4c1829510e9) (ReplayFast.packedGroup 6 0x126c154882c80e340042a884c70c560c342338769108a34bc27e86590bf60cc429383e31bb60dac08e90488033004c8a8899503ca24b4038801883cb0b1c0b281e5148228bc51f8a35114628442cb880c83cb43ec1868aef058e18148018db50992160c0858595055e005c3e2910302ba3c3c70e84ea8367266c2bc89168033266c4be8999003224b20d0c5ff222e1d8c1be419d814e323c3c1873500260674505889d080a28ca0cec94d10e605344c041718992315a0b6c8ed13ba34c2072c0e5099a12d20a6c0ed029905ae57388ff1fa605362028d450e4d04fe4f089e7111a21344e6412d85de1732072c5a30d6209b205acc27124502ae1e2816480e30aa40d089e0804b126c2598ef11fe10066302906e802f056c27a40138026454400c88068027004c02584d9002639b400b80711ac600944d882c10e5a14f4335804e80e319ac8c382e918b1009600b80131ac60724736823509b203cc038855305d21f4c0c58e15034600941f2904880e3004c00b866b1ac639b462c89b105821cb403881f915a101c600b80131cda072426c818b1f260584038857315f101c6009801922a239b40e48d6305d6038c09f40178026454400c860109b20bac0258071002e21e48cf862b10b2261c5778ad70e5e254a038ce6d09b227dc63b80a510a1012e0e480ab06e1005e00c801322a204b4315801710a2216407282eb15de01c4736816f0c021dfc2ee90030b2a012a00bc2eb1cda072430684d90316270405a8016825b4544009801905d601c46b180e31cda05bc09680e5117a0af479489b0825b1804096413f80e205bc30084d91f2622f416e812d8efe1ddc2f084bd0e462b9457f840281cb454400c80cf90f20a9c4a94013a2a20064403915100260c8a02fc3df009f160402f4013858e004c8a884d9009e033c54891510026013c26c80cf0cd614f42c082a103f2174c1628710819f14f41bf919e809f454400c898f22a2004c00c853d009e09ec4a9823110f2067424280cf12e203b40728269130d03962ba84e3160233a42d840cf89b214f413d919f099e161c300898715de04bc0678c770f2e3a8c39c81af08e60db42b740cf88ce05340b68300809f067426c8189131e43e430084d9019e21e4242804f0b0219ac29e83e100bf07e42e8404f8eb602843cb873903ca129c577804f00bd033e87c860109b2254c4fb8879090a19343cb86db0e720f6407180ed12e204240f284a715de017c050804f812230fa023c60113c50056118861b090a04bc1f68dc91ba6165439b873b0ece1bbc25d88208027454400c892d002a19ac8a8801900260afc19a40138c0243e418a801313e623dc0278047117a41740d7810d1575013e2be88f700e22b74076823e808f27cc2be831521f2013c37b8046809f27cc47b8a990afa180457b84ab1611004e00982c700e20c5487c80cf009e15f444689cd13c20b841ec86d30e6610144f6404f82d61dfc25e89f5009d033e87c80cf0afa22344e689e713c208c418840cf80e20c5487c816b0efe12f402785530541013e57280ed11f9004e33582c707f643e426c81890026106c08a804f08be31bc65081351912033c353873108ad011e0b58d2101c60c62009d06108ce0c5426c818921f213642c080130eb60f842c58719091a0c1c33b839c80271604300816b0efe452c69080e3097617743d182ef082a2bbc25380131b6a328c2ca82af0aa6225c2b5401580324544496915100320a4416391510032011c43c9151003201c4300819d0c9a1ab412e8287100220144b889530dc206cc07682f505e205ac0b88015025a04fa023c01922a2011c148906101c90a462ba899a81cb454400c829101ca47a40ce40e58c02452c0b5877f1a421e5c3b787a301c612ec2ee85e105de1ce45bf8377058e2dfc577834901c90dde47b88e911de004c2c3866319c90d265bf8aef0f2e1ce41bb83490b8a042402f437795321cbc5844349802616e468e4291a2a200641258879052218043cb8739131e261c37a8dd312f90c8e00c892c862b3e7c8334311889a16c2172c0ed12e10b864f080ed1119011e00c9151125a011c163c2bd11361022023c01922a2059412e804681cb2a8447f872f1621011e87c84d913ee0a1c4008805131e245c43c86e1090a058c0b5877f008e039425f84c100290afe0fc83df15a10a86315908119f2372a14fc2a90afa08fa148d1e912a50a062ba8601104d07fe12581fe84fb45ac3764279921624548558912841f24540b9892a83ff192429f8ef50b2e3ef4472874d0e9e07fc677876f1fe217042e1849f1c6d07964f6888d139a12ac4f341e186ee0bf486241d98b0a05a41ba82ec836b18042ba906e836718046908777049e1d443918c3883430aa412689fb13e6279c4fe8597112106763d88a110556231a0b2c165135e0a94508416585520a8c4e641438bb61a8a075c5970dd503566d784ac811711a46ae405f955e2aec54288d31ba62ad200cc4d900be035400c80290316022c05390391cda050c00c84d90052062c00288d70f8615f4404911701d60c8a0a1c6f509b2017c06a80190052062c73682bb0f8615f40459039014e1f944048601222e1144419885509561ee205bc23d016d04ce638873a81ab017c26c80d51cda461c0d481c91f2622f44e081b302c2358c07982eb014e235c09985730afa)) (q (ReplayFast.packedGroup 6 0xcfc0898fb9005e45b40ea40278b9a0d440178027005a01340fd87751d1d0a860178027005a1dd2148cdd500850a1e30085750f2109f65b3865a84f305bc7d74277801e0214873426d801e2502134d11f11c509062c881bd02e108fe30e82b5100508f6048857f206d033615580cc846b26244bb849b132621cc11e82351ad508f64c9898912ee112c2288995047a42ac83c8990847b26244bb844d12d611444ca8873090a1e8c175827d124e04e43028762846b1d0c67786a3215616544c8862f129a1adc007893a8463146c10a8f1e844b22dc0768a5e842325f4141892083d73c040188a0e83cb1d842a541e185c226ba0efc189233a2e5209fc66b027d072618a8f9f1145070e0d3874d0959069e2cb861d19de1d5c7888261151d068e2648fd9037a31ac2f28378833b0604319418b8b0206f411486930852058412183788307060c0bd803282ff07cc7b44175870e05b6347871d0d1a1bec6d582d101c20dbc17c84ff0b5e13642af416b801e02120b4caef010a27720b3c50b19c504fe2c085d2826711447f741178aea30d206ac0d51fe104462c6822901e707a43498ad10ada0e4c81a40f181da04bc1ec8fe308e9014e184810b099210cc800858f04221b2c1ee839f00a63dba06cc44d0936120477986a281a7180c33840d188c6281205ac1b903d50296242906e813b0fcc20a4071878616b200bc2ab01e1004e1e78dfe801f003c62880130fea003e00b804b001d005e00780171ac603cc736809d02fa01c204ec013001e005c42f8d6301c60bac04e40718aa214a42e6401780e2160c05a800f00e2029400b80d0816b029400780d100e206140798c98802f0614079879902fa02d4163811b0386005c08b40d19cda003a05ac1811cd902966b1800e813b2654053897710e626544b584891fb501c600782eb22a2358c071801311da01c4185919f013a2a6c39486390f061e043908cef0baa1c840528cf712ed029656c8ac921562b8204ecb17163a2b8c57d8b1f0c8a1c7a038c01322a223b46b180f305d6038c73681c90316461c7c98161117a2b7c03889b1055e03640538a9b0e5237342b9885280e32b7c04a919f00e22a6c3948dcd02da27ba038cb17163a2bec58f89f720dd00662a891890ab205a43ce8eb4801f006404e800f003b156413d400f803a02d404e800f098e18ac00c85910c12154438482c7091e04d4069811100e2090200ec09d2002003e00c809d003a02d430481670032003c04e82ff0b2200c400e81330996029488181b902d2318405d40a5827e238c13b91030f1e048408f832915da0d8a00ec019013a164400782ff0996029427d400f8032027406880b5003a003c30481678592123c546414d8aee0f2a09fc2c511c500762c8801d02f606ec3c3400f8b2204cc13b8111006614a40c1800e82673ca40d3822511c5034604e80190b220c2405b81330582410406880330222455c27d863b18ae077c1d2839f0ca60dcc19a41338032027418480b7001e060c01981110dfe09da007c0b70b22003a078c497088d03460c18317021502d600c80b5013902de2c884cd02f613ea05ac30d0992042c3de817b045a0fcc669865303c20cd204ec013013a262405a82c70026353c4b580b708a62c3454e8a3b11f208c40998404816f004c4b5819d14762c3454e814d11f102d637a809d802604fc053898912ee1144476809c8157312483d84510b6634ca051ced71aa61c9a04dc3c3042101f62448c1880e3365c0b340678136006c029852a80330064038807d0146114c1e280670339028e37a80190026019c4b5407d8032004c4c4806788c607941da806680e30064053807100fa028c323861102fd028e0388013014605ac4c440a3803201c403e80cb014e004c0b5809d82ea25da03ec1070312001408490650b1501c615d801900e2263403e80cb014e02744d38a27191e15e488b80a3016e28c204ec0f1121e15e488b407d803201c405585ff01a2321c1638975129625fc255887080e30aec00c8071019602ac053807d190e184431c87830f021c84677900104f215e404e407d803201c406580a700fa03c464781a3054a246c48f823d0169068e0ba89a281e30aa41268c4e80fb032c03e4071803202ac05380d100e20b1c64388c1189225ec0d089788157004c4c98013003224442bc8013014e1164642401981e202ac00c862d022a118c1da813f0c12068c27c8aa2846303b447c40f1a2a2263c23b801922a2004c240899516aa25c2055d151131e454449691510032181411888f101e202ac3cb86ab122e258c4b888d510f103c68a8823111e2181400c80f116aa196418a88450f2233bc4cd899920da261a118d151003203c40f2c3092002163c304862d022a118c27c83b509f50346233830d0b1e1d0408490011d1e376c0684019803205ac09f41a38ab2153c26381a3017505ae2ac866b09922044396804e820f16242ac915f020e44f452b413fa2a203c60098994803300648a89060803345444c79151003215cc4fb88f120020c24264810b1d1e005c06880f1135e15e452040f193ee042c0b780f119d22c44163816b154103c62bc89e713f60e8c4f685971b9204ac81c813e81a3119c084848d08220c0407d80d1220615840ae8c5301e20e7200cd1510026265400c9151200201c4511899b12fa24b448b8c9112c6) (ReplayFast.packedGroup 6 0x50c01290ed0f460f540318779097a13dc2ad87ba802b19a476c8d5d0cce06d40ea801501da22ac45a819f115d005600a8d5d1265075600a81b520f2357452d80ed116500560da86050cce038c3348d4b0be641e476c8d5d1c76120c00a8a611166294453e8a7314d60aac2bb83d5092500563348d4b0be6038c20986591aba38ec20a81b50cce183c2f890791a1a3b6449c82ef090618140ea8a63116a20bc5298a6d0d42005405c8a49192626ec140c24f021d075629e80171496126c06a855b149d005e2cb86050aee0f5407580171a6d06d66ae86691a9617d407182571231067e2cb80d88197032c007819f08a2333a0cfc00f0196334449040cb85d6032a009c0b30fa6004a055c16b1331022e15384850936022c2bb83d51a3a106c253808b06f60f54055859b0b2e126c24285af17f212dc1f18745077e0ef439a8be517e2374c16b8e03232502ae242849b214e1a8a045c1b505ea126c055828103aa1e8c35a808b033e454453c42818156155431184cf05ea1214140812f1ba6372439b85950e5614c418e86410d710a062aa90770aaa121424d861b0c4e0a0453482b521950a0615384850501067e15384850c0215d4255819f15a9022e18886010aea12ac0458a6a8623022c53c41d5836a0bd415384850e6a0d446e98b0a81570a9c05582f509360c443d186b506e218042ba84ab03a90dc60078a7a86230a9c05584850e6a0d446e98b0c836b0bd40db82a7015612142cb90ab036a1e8c39a8dd301b22c348b58ad285eb0bd440581b685eb06dc80082a70156266485587a30e6a374c4c341b785ea0c441538485093606dc1b983710d690dce42f915114a10dc63d1835110be2af217ac2f506230a9c0558311036e26641b9837115510dce15384850936186c22683730e8a1e8c259865f0b66067a1b9c721234a3a0c2b98ffa86230a9c05585af15820ff430084ab156902ae242849b062202aa1b8c1b7054e121414583711ba61cdc3c28373034a26621b8c49b06e22ad405380aa836f0a9c85587a30f4a1cd43c28dd306e62ad42cb8485054e06d406c8377036e25721bbc2f515490dc624d87a1149a29fc46586b5054e1e8c3d283510f0a0dc41b982f515690dce30d8451062218e2134c4c904d205c21b8c8cd1562293c14a8a8086df311406380bf18190d463008df0869311e424b866486630ad433042ed8cce09d615d846b041f0aec025c021008e24ac4c68d4f12f6012c4b7844d001e24fc11788770b62083c4c9818f8ab6190a025c2bb008e2454010892b10ee2634242818f01c623ac29e829f036e264a023c021125621dc155898d090a18140078331127e266c3348d4f12f61884025884b0bea126c4248047104e432c15a827512a1011e4b0802112560cc44cd800f127e11a483c8997131a353c4bd849b11d614f4310822f10ee0aac2428605036e264c376804718f612f46da8759083a098428842bb85da266a0c7c021057621dc1a490cf004224ac155898d090a0d441a4860512f611a442585f30bea17c40c789851c76104c1f6896104ea19641e5866319fd0d464c2895110ee26340078295127d0d26010804b057509d63768275190d0bb601081648097235c4b78021125618144c6800f127e08bc30e85571a9e217c2ad897b132e264c1f3844d093612f43bc8e968043003c49f8021133626343348d4f12f6012c175846b12de352c2fa825701c6236c15a835512a1012e01082f513350086007804b12f60bb40428993103626342288611004218e2176c04b12f625bc1f3893f131a114424d87ff010a264c319817d030a1dd417f852304c5012e4c687ff05d6012c4b78085132618cc0be8425030a1dd4265832b05fe0bb4291836d1a86261205ac587016904ee243813a867f02c441e4335908226aa198c00f202d0ca623d8e6e864711ec89a40e597aa039218bc16514810c5600791d4862719641cc40e788f6039a188c451086d0c2e2bb85c485d3061464c42bb82ca266a010c19d122a18cc0be81850bfe21dc3ff8785057625842c7831300420ba2180c00f211d05fe01d86df02fd0bd62ad85568477003c667410f821a08ec08742f185fe1eda174c313091a0fcc20b42e38c0a0aa42bc879684c712c4131879e85770ab415d42c9895a1d3c3b7874d19de15d42cb8f1102923fc485185c2807302f477f8038858f0dec00242c1801e462a15fc6dd001e050215ec4cb09f50aee245857f0eed085e30483da80073ebc0be80030a5227a425c41fb801e24d20eac00f14dd067e2268603104d061e250898683070bbc2914165801e2802099c6150626148c3ec813307a60db469c415f81862a4c01d82e2804f156c31e400b84ee4672004c28501120234796800b101d000e7d78009009a000c0af8003004e01343cc8b451ebe10cc0ae894282bf1b740c340038012013423185cd067e000c0c3818116d6057c8de81150ac1057e3df82c52109000e2e684f309de009c294800302ba15aa001c5cd004e14a40ae84f309de00240cf815f042e000a0afc0270b9a14a40af815d05360024186862505fe12e45118309030613cc277833f05de118c0cf81d511e205944cc85950c32047c46b84e7088107560af815d053635bc5118a010446000c269836d199e230421541878052061c56381a90f7d009e2e6802709de13cc1848009033e)))) (q (q (q (ReplayFast.packedGroup 6 0x2da2019c465002900c6046808f016202cc5b7402980662dfc728803100521ba41f7916f0cf61e344d490b51f76194c32c8505045210a42838565062500c601880b4805300cc1f785051f7645bc01486530cb2394400789a900a22f3c0858269037203ba028c03307de45bc0498050805300a462880e880a300cc7dd865308ba2dfc07a865907de45bc282845b1ca2003c305810b00a22c0c3c3878d037626a412390d7065642d42af8ac4816b161c26b80d48067161c17e83ef0a0a39443058e8d016a436416580f517a236f40f6815d006502d67288e8d05d6161c17e830d07de141422d840f022e2c0c05a41178b0e06340b080d58376035205ac0b5198a3e5c05d813500660cbc089913f088903a632c818d1605036604781c081ab0ea42b5404b80b601341b1402d82ea010a012c15b09c1008e0f185e10275005e0329194802b19a4686855d005a0f440b780170cd2012c0118d0d0ab63b644bb802d07a205bc00b86690096008c686855b002a0bac4c4802512d5029617d81d8805b19a4686855b005a012c76c8921124e005c0528ff10f4e19e42cb802d002a19a4686853d1a9617cc2ba869f086203542e183d3063a0bbc10c8363059a249409182af11b6105448f40a5805a126c492402d8cd234342ae820f0cd234342ad802d014a0bbc00b86691db2357449a80d901d20aac43240e991ae005c6ae846d127503662cb82ef0c0a0c1c49c849b01aa22c452782ab029902963348d0d0ab600b417780170cd2343429e8ed90b5e181412481c312ee262411a8873027232d4052402d805a19a476c8d5d126a35743348d4b1a1a005c016855b0c0a036407482ab0496008c45840e9802e165c3348d0d0a7a352c307811708ee03a206cc5970be615d42bb8a4f0c7e296406c8a70822f005c2cb86691a1a14f46a5860f0be63b942b980c101d103be2c8824102e23c3c16182cc81d30ac43b18c8c805b19a4686855b1a9617cc07480c10b5e181412480171db200b409c8977046a32d4837402d8cd234346a585f30182005c29e802d0496008a074c6691a1a156c00b853d1a9617cc060898900ef458c125802d834e0a1a00bc6691a1a156c3348d4b0be600b40608017002a41e468680770a7a0a7c4c840c188ee104446b4077802e181433490791a1a35744c5893d1322157410780770aea0a8c11f898280ef19a46a5907912261fec00b82490be217d44a7818b0faa3a9471a8ea0805b00b400b80150cd2343429e90791aba156c48982ef055224f44c8822f02e640c2016c017049219a483c8ed91aba03bc016818f00ee040461582d50b260e6c08d91231f6a07b4162898b12da25e449e844d04c901de0c7802d0cd234341ab8ed91aba01dc64d8a6480ef071400a866920f23b641bd82d50736129c0c880011e5e303a016c6691a9621242f89079005a161c33386a0805b19a46a588491a1a357483c80150be23b6419e82fd069e19a41ab80ef094e06441d3826f00ee103c3fc8ab30002303c62a8c5f18ca316c060866f2359005e83c8929002e41e44b686691a9617d47744017802e19a476c907912f1005e00a86691a1a41e400b855d004a2c6483c802d0cd234342ad8990805b15d433490791a1a00542ad802507ce180c76c835503222c14479872f1295009677787210e8a12042268fdc802f005483c889f091222a449240158cd2352c2fa80e304ae005c83c8929002a005c83c896d01da21d200ac6691a1a157400b907901c619a46a585f31db2064425384130cb2105471d80250bea095c686853d0c1e17c400a8925142e227c51e808b07aa15dc5068d370d421f542ca8c1b0ad203a46828bf8802b18143348d4b0be6038c2098659082a38ec00b85f120f2005446788fb0aee00b4154828d0d421f5444540158556181407186691a9617cc20a82ef002e41e420986591c7600542f880e915862c645878295153e1a843ea828113f103a63348d4b0be6038c2098659082a38ec01280170be241e4016820d0aee1a843ea8ab7036e2a0a016c01720f2038c3348d4b0be63b640c8841308ee105471d80151a1a14f43078d5d1b6a0abc15a82cd04320d5c76f8a65025200b400d802f11762a0c1ea894a804b005c3348d4b0bea038c12b85f320f23b645158605004a2b2c2098e3b11ce2bcc23b8aad03220aac3338afd01bf0f542bb8d1c804b19a46a585f501c6095c76c9079002e28ac07688e6802f045c01286691db225943348d0d0ab6157408b80151a9617d407182570a7a183c2f98ed9082638ec20a847705de037c4bd80e915e2005c55540df945a28a406f80d4822f00943348d4b0bea038c12b8d0d02861bcc48f824d049e235c2ae855b12de045c4b541438286038c3348d4b0be61054177841308ee38ec2fa82570c1e34342ae820f0b2e067c492895b12fe181415585771629067e2cb853d093642ac06a87a70ab619e40fe895c828700943348d4b0bea038c12b8d0d0a7a183c2f98ed910d6104c71d847710e2218c434801705d903be2a68fb7059900963348ed9004a03bc6a585f501c6095c49040ef81da00943348ed910d903a60b187df0fc60b22012c6691a1a00942ae8274804b0fec46b86691a9617d40718257004a2494226849b1de642aa012c0150cd234346a5860f01da03a4077822f07f6235c438859707ce180c226849b2156) (ReplayFast.packedGroup 6 0x468c0c8825d180a03247238c01087e0edc08c818b1c9e04145bb401f822a0754035801f013601641a7804900ba149403c804f0caa079c37e8d8d013e023c303860b17ea077c5cf8b991f4a071c20d83a3019627ca04fcb830d662e12047cbbf17362ef416881d880bb01ac0ea8115003e026c02c834f0092149402e80798cfa01e202ec213069e1bf4047805d17622ecc7d2865d05a2106c5db832107720c945dd408f97162e248c9865d171a2e4c04784de80bb1bf4030804f02ae01745df8bbd05a23e940c7841b084603245b682710231017606181f100b901660278058813704540ea806b009e0d0c02ccbc9172a14940df401f822a0754035804f0cae193c32a84ff00b20d0c19c8b811792012406180750cfe1be404d9189066e2fcc00f82cf015609f41ff82f706f60e045ab809f0a4a079a055c60b0c1a040204dc06b00b20ce4024811506862e540278bc9018601d434286cf09fe075432b864f0caa106c05f804504fa026c0278bc9018602ac5d581f3043a01f40e291b516ad02ae1098cd680b30454035804f0cae193c32a81fb17922e541b38be9018600ec0e1841b008a09fc13e8bf300b202aa0fdc4ff0c12181c2af41e3842602ea0cfc21303c504560ea81f5022a13fc71a8b3f068607d408a84ff0bd619540cf800f19ce15aa0fac5eb0caa0ef41e18568822b2cfc1a18b35069e2ccc0358b291676013c597811516563dd47698fa4822b075410986070c122cfc2af8b3b0bda070c41a811523b2078e31d83e283bf013c5df8bf51741076e27f804f18062cec5e28be3069e00ec0618bd900ea0b4433e86fd1b1a0c841dc8c050a362e9c0ecc1551e8506fe0af8bb8832706fc02040bd809e030c05e8b4a8093064c599804916510756027864f05990736755915a813717ac32a809b0ad1072e214818883770a140d540ab8c12182c16f8391063501ae304860d031220ac02785eb0bd2193c303800f04ee2bd40d589951f8e01ac29980aa8357013c3278c5c832700f401d8b8882d31824306805f84ee064a027c0bf00be0b140b4800f0c16235c02786090c0e1834074813104ee263c64881db10f224b44ca849b040e06ac1558d950aa609d20b4c00f009e181c3058121094e05a40dd41c38c0e182c64841c18a6e467a0ddcc911801017e32781bb00be136a0ddc1b70c12181c4ca8275036e013c303860b0c1a15d46488971125a25f41f385fd10f105a6304860702d1013e007804f0c1217ac2f485ef0c0e18342f68333043e118c8ec9047058a1d5429d827723160a6c0ba41b58e0e06320d3c5eb0a7a42520c9c6090c0e18340ef404f823a064c30381b71332013c10c800f0c12181c3068275026215d40d385971b21064e303804f0c12467a08ec607036e18244ca40bf8bd61954609404f8bd6210405f811d0c9e064c1ad804e8327047405f85e90bda34641a2843f0f2a136a08ec0bf0452106c2f485ed0b9e0d7c1a58445023a182430681890c0e09dc04b919d16b502fe304860d045206240c986e5044e02fc30381b50b9206dc4cc919d17062e5c2858b8b065e02ea0dbc6090c1a09da0dac46303261b948eb84da833f2cac59a850b1681064e05f85ef1ad102fe103800f035501f605f81d10439005e03e8300802b005400b4191802a3c720c7c0150cd9063600a869a815f0054057418b802a1a520bcc015044105d60078c6682e3472c4cc414d9e2630c40bc877481e708a43d9852501e5050e1b2812706c103ce2c680f2827734a446281d68273156413d8589001e006c59882e9191504d61ba805281cb003c11d8a768037006c15040cd801e427a059c937056a2522058c0b1039a07445d740b1970a072c5c3406b816613fc13d800f00d60a142ab8941233e164405882b50106254a058c27b04ea155c27f919f10ae03342c888f50de6263c78880b10f4503362bb870f12c502c649680cd10f101ae00780b309fe09ec13a81c500d6329460a80610186155c6f386830d0a1b8c3678289043a09240f7859903ea02c46588cab132a16b41208ab280d702cc032800f04f609d42ab8941131e01ac130825f125a02c44ca85971e221e8c3d386d50cf207f44b180e51b4221e408b816f05560942058c1c5002a15d44968605131e165c0ff8349130d01ae00789410326098440081c5049208cc14489950dc23ef405886af00d502ce13d82750a8602cc1758233001e05ac11a896b131204d449d40b384f609dc11d80b30272112c229836b061a0c0460f4139847609dc007861304ea150c31c878b0e92147c3878222816702cc13d82750a860f8c387800f02d609dc49d82eb046a25ac09ac59708c6114c65782611ae502ce05980b907860ef40b581351d6a09da09ac3d304f609d417582330c761bb44b584531e1104c613b8940822f0b9449640ff801e390207bc301123d03be15d89410a8624f2074c21103f5035662880e901fe03dc06a83f1097230c2074c30d026206140be809d88ce027206ac30d22dd02d61ea857702163ebc177853d0856285437540b1802a0b22043c6031c9501fe1508b44802b005400780850fe601fc04380b10fce18cc0be818505d61dd43ed82ff0a46350c3f640b1802a1f3c14187c6810706f40d18268802b1fb440280150896353c3f187e701060fb4104408d88d60052018c6dd006101465b08b5d0b72)) (q (ReplayFast.packedGroup 6 0x46027802b170e001c5cd8155165e00ec00f91ed1786181c15d802509fe182c29e8011038a01cc054814b0cfa19fc2ba86fd1b1a1abc0cc8f151d260a0c117851912e22efc78180e10ef618841f382db144100ae30380070576009427f801f009e1954015802d16722cac2df85b917ea2cfc5a086bd0022146438381ed00832cd48c980e122f500b60128607000e0aec01584ff003e013c32a91ed005a2e942df85b917562eb4008851903da2e84039867d0dfa36940708ba3072a2e7a016c0250c0e0aec015803b09fe1b7c5fa402b89fe001c00f8b2917062e3c50c85bf0b722e2c5ca8519172d004601284ff0c12181c0088007009e183415d802d09fe16e40158b2917062e5c50c851917150046003801f009e2ce45d28011178500de01284ff000e007c0278607057605a401b85bf16722e94008cb8f23da00445fa40378c0e1824306804f005b002c5c34025800e007c02786090c0e18342af919f167e2f245fe8bab23da07cc15d85b9181200942b28bf3005a2e5403986850d9e08740e2805e805b182430681891bc207145ab86751baa051a012c6070c12467c2af8bfd009e2f2415d85bd23da2ee40128159005a05bc0db8999132a3c343a6800f0c12181c4ca84bd0c1a24b43058971009e2f244a0861f0d820f9c04b843a805b00940278bc90c12181c32a860d172a079c0a5919d02fe09740424007809e182430386550c1a001c2af919f1e5200b45ca81e7001500b602786090caa18340ad81ca804b182430681c50312013c5e48b95038e2ee2003c025000e007c01b800700b200b4012801f0082182430680490a36017a024c6070c1218340c484ff0bd617a42988353009209d42dc8b97180a00ec8ce805d17d6113c781405d8c1618347e7891e80932ffc5f08b8f03ee00ec743867d0d0a1bf4367919300fa2fb41ca8b52808318243068059005a062401284ff003e0d9428d804900822f82024c04909fe01745f5806b17b901660128007003e14842968bfd00ba3022016c025000e007c0168037967e2ce428d805d168100b60128007003e00b45f08be90a3601745f5402d804a001c27f801f009e195401b851b17fa0d9402c81ed172a0e5401d8e87005a2fca01bc02509fe007c01b804100c22f7401e806b81c21c1c3438e8680c3009402ec5b904e9010602791ed17fe2f5c1dc8c16806f013c32a8059006d00b67058da4804b001c00f804f0caa2f245e18b2f0a4203145df8025005a00de16081e6805b013c00f8007165e2f242908bbf178603140128b8700571824303860d0015009602786090c0e183402c9177004a06245de8035169607140164007800e181c15d4007809e00ac00f8bc30b6a2f2c296801f0a7a013c0158b2f17860da4225836505de2efc1d580c509fe1824303860b0c1a003c902800705b60b6446b8f03112a04c418a822f070900ae29e84ff003e00ac01b85b70b7e2ffc2968be106ca010402cc05b22ed010602791ed0c12181c32a860d171e00ec1c18bed072a2d4c0f681d115d6467201bc02b09fe18244c9807b02d60794342402b803e2ce42df8274803f01ac00f853d00c200dc1b3802b1676023c020402b80c2007c29e803706ce01ac027802b178a2e1c5de84e500831824303860b233e26544b58333207500ae030801f0a7a00dc1b386090c0e182c015919f06663242015c06b006e0124061801f00ea1a143b086cf0cfa36340308b9117b213940208bef00b2017401585b7180a15940af8bb4805718243038b1f0056029c6738bb480bb13fc66185470b6e301202cc06b00c22e4400f86090c0e2e9c8cf84ff17e9010603580611722007c01b8bd909ca012406180750cfe1be429e8367077e0b4c17c837b07c500de01b801f0a7a0ce40308bcc806f016404d804100d6007c19c80bd00ba02ac5c58b47006e027a055c655009e07b4304860b1936181c306803b013e2d3c0e89123000a07845af409f8c12181c04f856680bb01ac00f804f0c12181c5df8b870076027c1c14059803e0ce402c805d00c20a1429e8cc081370104035804f01360dec1c88397171a2f040c98b508137007c19c80610a7a2f3403580050caa013c0f686090c0e183404d919d168d026e03580050c0e32fa020c06b00822cdc1ca83910135017629e85eb0bd20854298805c8083007c03083390a7a2f34020806b0135027e27f919e81372ca40278b2f1642074432a81ed0c12182c64d86070c1a448c00281e11645010619c8b3505ae0ec40358b29009e2cbc1bd83971642010406b868880c3007c142834100b201841e182150175023e59484e5166501e602780b116962d1c0e38b4880c30d0400f853d0c1217ac2f486070a62467a02ec6090c0e467a02cc01f0a7a18242f585e90c0e070200fc06b009e075400f8341069a0d640248bdb167e2f245f48e870cfa1bf402c841b1f4a393c27f83b70772301c7238c0880b3007c1ac8b3f00d60d34024804f17923a1c33e86fd01860d045f481d500b20f04900883918121cfc0cf8baa80b30d041ac8be9069a2f6c1688c07076e0c8418f84ff084e2dec02c83c31c69016627f85ef039a084c13880d119ce3e1a00fc1f5022a075403586570caa007c6018b91069e0d0c5ec81db00b22e9c1f1914303c5016601d804f178a3a1c33e86fd17c60b446dd80c300c217a42f681f302fe) (ReplayFast.packedGroup 6 0x24ea021c22b1566065a003c007150d010600390d6807b001c7f3403b800e1f3201cc0070b8d00de0038538806b001c79c40338066042407e8035047600d408480fd04ee00d4008810901fa394409980e8806b03740ba402d9b8e3bb41934027864e3bb435b40258b2a165c0b84011811a00444c3401f8b2e473a008c011019a248a008c011011a261a008c011004e009400780850fd22604319818502fa0a841024011802200140b78027004a17fc00f800f010a2604437890d01661e844ac852f021a16540d787c480570bbc0874011804e321c0028027002205f40c282b300fd009e0ce800f010a2602012c3550c6605f40b7819d158e08dc2ff886f121a3b2c6198cbb035e04d40868958803f0a5c0128355003d009600f8025005606740c0802d054e009c477402d804e2a5a015c02b110a0a9c4e1402b854a0ab445f402590de009475d801e804b0ab4486401f90de0aac491401198da082c2be89d0800f00ac012844b003e001c02786090bd2193c30386550c1a17b4008835d068a174c8288445233e2fa45bd842301d10046012801f000e013c304864f0c0e195430685d704ee0c5413a898f02460044028402b823e001a012c01f000e013c32786550d92007c0128c05009e2f14003802b06ba2fdc2dc820e8057009400f8c05009e2f1460185b7041d00960938006803f001c02786090bd2193c303860b0c1a17b413b8315100e24b416684dd024e048c08f88791d6203b46488b62800f00f42f48025005a17b401b8007009e193c32a85d706b211141a7801f007200ac5de401f803e0754003804f0c9e19542eb83c10a4a00dc1a78035005a2cd45958b2d166646845a040398bd2009401685ed006e001c027864f0caa175c1ac8445069e00d401c8041007600ac5cf4041809e193c32a85d700562f7201ecdc1003d00de00f80070f2a12a2012c037003e001c027864f0caa009201dc3b902cd00e6016800700562f4a01ac0351a0e007a01bcd11003d00d6003804f0c9e19542dd8553001e30ba016d0bb003d009619285d6803f009400f8007001e4764027864f059a1824303860d07c20f7c079852504ee245c050818900f100ae01e800f23b216bc08d812100561a040f783df1cb900ae0278bc516ba0ffc18a4025803e17a42f68025005a110a012c01f000e013c3278655004a00ac60083590ba606ec603402b804a013c00f80070c9e181c3058655005600e45f3402b9d5a00aa012c025003e001c304860b0c1a00d401b844b025200ec5b98ead076e1d745b883e10a0500ee027864f0c0e182c32a8039868620ec0d585d2806f00d400f800716ee0d64027864f0caa174c0dd8b7a806b009400f8007009e193c32a814f00561084213800f006a2f145f186bb174e07ac7044035809e193c32a83590682174c0dd8be8804b17a42f68b3d004a2c9401a8b3b088610840154035967a0094592814f003e0d041a68b351666109c1db8e4f0e06147488d8125164500b61a08f7a804b048459d8025083601140164025803e2cf4016800702422cec1ef800f23b2013c327865501c60114532841f005e2cd405d83370686474200fc025003e001c02785bb0b5e00d48f6803716ea2de45bb83ad068e0d4c5b98b7123c219f434386fd0e3a1a4434c40378242007c30486070c1a09dc18a811b125a21e40768b62806b009400f8b2502422cea012c103000e013c2dd85e90bda1154303860d01d2013c00385bb0c9e19542eb860d0c1200d4049803703120714118801f0a7a16bc303860b004a2fec59e8bc717ce2ea40f983ab14321b440db8509023a01a44b8402580c6053c2138024806f0f3471c4025800e16bc0278be1177e2e8401283ad03e605e201ac01f000e00ac02785bb0a7a181c3058035023a06dc4b88999097a01a44b18607009e16ec304864f0caa175c32b860d006e30045c98353233a387c2b281e6806f181c0c34035809e154c2dd402b8c0e1834074401f8bd2181c30585ed0896007c081844319210096027802a803f013c012801f005747b40638b2e804b2dd408d8ee116c1007e225804f000e16ec0128b3d003e2c94015802d82362c8a015c04507fe107c599833d166900960158025026e1c6a015cb790c12181c3068277062a046c4c7801116c9009625783ad1bf2001a00fcb3b1672182c59e84af12d100462268044800f001c00f804f004a13fc008802b165e2ebc5cd91ed04e500ae0088025000e007c015802d009e47b430686550c1206242148153038a13fc6f3867d0d0a36343678bdf043a07c45cc402d8c1a004432a804f0c1200ac0c4842902a607a430382bb004a13fc003801f16722cac2df85b917be2cfc5a086bd0a321c1c02040118c1a00446f0801f02ba3a2c02d8057006a18240c481c5004a001c0278607057600b41b7803716722c8459985bf0b72010c1c38b3f168205b428c8b34806f1824303860b0c1a00dc5a98b61007209dc08b403789fe16fc2dc803717b62e7c5ee8a190a322f4a01bc4ff23c219f433f86fd0d1603840218b5716b214645a7402d809e2f0c5978b4b177a0a448f04011804a13fc003801f009e18242f585e90c0e182c32a82bb00562f0c5978b87173600ec0aa80110a6e00dc5e481c503da069c0cd814b065a19f42a284e51b1a25c44be8bbd0332015419d80ad06362f141bd844d1e81))) (q (q (ReplayFast.packedGroup 6 0x116c04780c7017612f430080330052025c76280e30c9a1dfc3568771006b02c40a24013a19e031c05d84bd0c0200cc01480970152002c047805d00aa01f458d831901c60392004c3ef001e00d4314800901f603d424e8013006a12a424e4035a19e00a401980a7017600d404780b9016702cc02a40b98c32031c300801101e6400c24b8078806b433c00480e308b600a400783ef01aa0c345aa80c1015219640238605006a00ec0b78c63057a133461d86b0807709441178044806b433c0148033014e1b5a004c45b1d8a00a401990cf011e0bbc2f380a7006a0bac0548189001200ec06380bb233e309201dc45b1d8a0c3c00783ef066620d45a68113007500d622d90cf07de3b1418785e7001e0cf42af900b087218a408984a9002702e401a8012816b1df405a871302de1674610810c803b0ca4239812f003904064a58fe900c1022e563808a81ff165c05d40fd88f6401a000c4010162000207bc857008d03ce2cb8274818b031403e40ef88f211f403f40e7889a039a067c00f02610066264801881130f7c06740678112019a076ce6d183900c62c3803081cb122c11e40e18902280a00cc5830031037e2ba90c680cf019c05040dd98a2068a028c08f00aa0144059c2ad00f901462d780b3001e014401780dd018e180429e837b0c9a34843bf86db05de178c17580470312094423380e3188601e473e835d01620f5461e40dd85d6002a028c5af0166003c02280c70c0214f402a848700a205bc00581cf038e1ddc14387510e461b9c011829301c63b3402f4051818e121c300853d00aa01443a8847100f9035e74280ba811f235c019808e819f169482140cd819a06e406740d1808a017c28a8058819f1b7414740cd8dba07e408840cb805e0326019805c800b001465640c7800a2652012c0050049031600281168013001400440c3800a09b205fc00503c102f60028224817700144cc40b3800a06ca058c005197d02b600280ce8157001417040a9800a0722053c00511e102960028aee814700141fe409f800a27da04dc00505b9025e002875a8127001442e4091800a418a047c0051f21022e002881c810b001454a4083800a286a03fc005157501f6002887880f7001447b4079800a263a03ac005100d01ce002880080d700144f04069800a27ca031c00514ed01860028a8a80bf00144a9405d800a258a02dc00513cd0166002897c80af00144d74055800a245a027c0051145011e002892c808b00144a0402f800a25c200ec00511bd005e2c783030579003601782e91381001600e804f000a18cc0be8185001e011c0108045001a005c598863105d601544b48c9112ea243c7ed857901c6445c76582a51295011e022816b131204e40024045800a0114023813904e9011e022804f000a0bac023404f800a18cc0be8185001e005c598852305fe1dd2023c047090a013c007800d0c22005c2ff86390f0a11c4481890912160f9c24d8262808f013c00280450c6605f40c2800f002e2cc43ba802f05d2011c010404f801a032a023c00d10da003c0228005002e2cc4319818502fa1dd417f8523191e1e2c3a4849b20f6165c7df8875200221a2022c16b000a003c023893a801b003c0068044808f21cc0088355052a2532006c4c90b06003c002863302fa1a9400b8b31084a061400682eb003604e43ba8529060a0084052832b225e321c1b68011092e350c4aa817712d90036002800f002e2cc400e8633030a05f435280551272243c4c58139004215e42cb800d0a5e0ab4438400d855e0ad44a58ecb001a3e9a00ec00f0089005e002800f033a0112002c0170506249402381c5003a005c1418631000a0c5c0078277044615dc1ea805701d22f3c014804f183e3c2202bc017050618c40028317003a003c023822307aa015c24284510a2e022c80a82af1472246a023c277002e0a0c4928047000a005c1418929001e154402b801d0c620c5c2ff8223120204b441b404780ae121400b8283000a007430b8631062e150c51281a0803b005c1418925006618c4002831704ee307c80080ff05ce165c0248cf0800b001421a8276800b005c141800f008e118c13b8057000a007481f855902de17fc13589010446041c048813b183e060c6254047802e0a0c13b892500ae003c44986310ab2162400e866b0bfe240411180e90afe11242288cfa802f09dc02b800f04d6246400b8903008e041c21a80f70446001405080ed0122016a023c00f002e240c02b89190556184402c8631008e03dc07691a50f060174498900101de1d7c31c405d86f60b1c04880a100b71004000404784ea003c02b8919055618c42ff80330446120c88380df01c9005e02b800f12320aac02c8631003a011c02d82230916005c40d87a901ca068407f40178bfe015c00789190556016c1118631003a011c0d687231a7e00140bd816f0b2209ac07b801701da03a41ec86a5010624ba02dc631003a011c02b800f12320aac02c9001006603fc07780e511ae068202cc057001e18c448c8059003a011c2bb893100a600cc1b6875f01ee0044883846e80b3003c48185790afe059421a893080af003c1e3405588ee08b446b40518af613b2027c929033a244a022c04505d609da022c277010a01144b5898908a6013c07180a30021013e04288731d96253414a80108093125c0084045810a) (ReplayFast.packedGroup 6 0x26c46b8007018e0a1c37383510f46025400a80bb00260ad41988017052616540d784cf0ae20db404a80c7001a0154017807d13ae0172003c015017600041458007001a000c2d78b3103ba1544800801b04aa05f425c852905e20cb402183e30285005600185970c32000446b800d002601540178045054a180c63a4001805e017c0068001192201640038ecb01c6235c00983e709e200340594007800e011a006c007008e003442b80c6801b01e4011802f001a0174179800307aa052405d801f00ea005400380470026053401280271a4e03b4056801c804f094c0204025800e011c789802f001a01741798003006a3b2c12d8257015a05bc1d08d22804700bc006805d05e6000c1ea81490176003c022861d006a001c02381c50026038c036805f056a096c789825702de0e841c780df1a4210bc09e803f03ee020200fc00f008a003402e802f000e011c02c8023018e01e4013802d003e017a011c00701ed0076243877d0eee1d4c3918022801b003400ac603005d0036006800f002900360018593001a0db4012801d0052003c02f82b5008900a60478013015a0ac2012c5950b2e035a006c00d0021007e1578e9e801b0074006807c803b001c2038046801b023c009800d12d2018424b82a719fa0072006c007008e0034153894b01ce021401881b102990036009879101fa1ccc0978100800f007c02f802100f2023c3028013001a003c00181bd0b0e001c05e80250c3a00a2003c00d011e1814009864d0db61d8c3d180c3045e09440b780110402001c157914480530124801400d8052023c3028249002602a403480011db60032014c02f003e017c0e2802904920004074402987ce004c03c844d0bfa01f200fc2a3011e18140098029001e1e4437387630f46000c4b4807b00c6187415a801f06620a4c02980bb0b2a06bc03f91cd007a01a2014c07d0c0a004c151808f0f221ccc017840500210036124806b017e3bbc02d400384ea000c06680a911ae00a4006816f1446004c36b803a805309d400180cd00ae00340b78a230b0206242ac843509921734027802b0105003613a82b704ea0334001804700aa0aa4009800b11ae0314014400384ea004c001800d04b6038c01780791922038402c400d84ea03340078b31001a00e40be81850ee900e613a80390006235c0668013012a00bc02a807900b2038441380e3054a3b2c02f40399922000e06680010036118c01c8559057e000a01cc463019a000403381410072096c12a82390656046c36c4039819a000403381410136031c231801b11ae004c0b789c100de17ec2fa85f900ca080c01c80bb097a01cc640836a80e70f7c396833f11a101be06682571a8e058407c8f930669019e7369187035101962a983331699014e30e801701fe0ac201ec605090e021c06982b10dde1c4c2ca85971c7a02ec0d784cf0f8a15c4063836d05e6036c0b140178c3a1e4415886e70b2a005c1494035805e121c02e4017835e1fda009c035007a005c009403d80aa15fc02e4035802e09d40668035006f031c2be8054806b10d413a8017812615d40638035006e004400b8047099203747e6805302de0db402f807d01e200ba01dc00f018a00ea01bc57700b900d62bc8054802f06042648fd9002e30c2014c6050c9a1b6c007803a80430aac03e4013819a09d2003c1bd0536090c122914f00de0f24412809901b100060108029001200042b9848f006d00060048007049203140038249011e02a40078605002600840048007005209242ac8faf00ce0002010c0070012003c0148035004209240548605011e10d4009c00b002500d60148007001200d401e80aa806b00a4004803500d600f62be8435018d00d60148011000e003c0228249015200d401d8435001500d61f486d3086a031c1d78034805300a413a403593ea02ea014c00f0052001c12480a90c0a023c00480550af20b8c3bb87251a7e004401d816f02e6031c08582ef064600ba014c0070012008612480c4802b18740224007816601540048047005202ec0078007004200d401e802f00fa00543018088802b01942bc8619046e023c004841b005e01f40228603234a11c40ca900305621e5c07587590ede1c8c157815104ce1ce41d685c3053a3a7410d812b035e0054057818d0e2e1cf438380730ece14341f5831e80e715e42e1821b075a180c25d84bd018e160c039810d03fa05bc7fb84a280e70f5c2b18010807b00240238007005200842bc80bb001e00d430c808f083600bc039807d008a180c8d2900305621df43ac876f055e054415c86c71d3a06bc01e821b011203ac2878513075a130c0da831e811314f48cf85cd1f5e13242c182ef061205bc087805c807b15e42e181d30a7a09e48cf403581e602ea014c047046e00a410b808b084900a60238237099e00f423082372041001e01a8029000d00d61aa80468053002421a848e80271b5c01d400980121ba4004845b002612740148ec10cb2194c04484a88053004c1f7845b023620d2009d0cf005202cc8678013011e031c05d84bd0c0200cc0148097014e05bc32686ad0182125414280290066433c05c8747006a096205cc45b005200cc86780b88183433c22d802900660bbc05ccec5006b038c047803500f9029e86780c7017612f40198029012e02e417780a68173023c58d40a7a19e)) (q (ReplayFast.packedGroup 4 0x211404f4005800200cc0018001000e002c0d280048017017400580a900aa023c03c80b500f9002e054808f018e002c00a914b0ede01740c4800b00f20c2c05880510142310200ac0010012017403e805900f201541e585b703ad004e0008033000e154c0078534801b000400480d100f1001e0008007001a0334019801500262c4c03889d91d6900560008007061a002400c85cc8027001c0068001061a02dc2648c510f7a02740038001061a004c20690fc80270034000800709920c3405b8c510f7a08b2006c007001a1564009400d8002001c01980030012004c0068595192e1f1400c8eb51ae2377c14c84670095003600180070002003464b8d710012004c00c8583006600546ef88151c6500560008033000e325c0018d71061a013440a84d300e2119c1b1400d8002001c001800d192e37843e2400d8002001c64b8007000635c4000830d0066002475a80110122129c14c8cdd198e31341c3800c802700045838006801b03240004007800e000c05d919f008e031c13a80cf011e01da003c00d00020fec065800900b2033402a853d000e000c00580a91eb601f403c81d7079608642ca813e801b02ec00380030002033400580c7097a0024274874d01d2033c0238c370021001e066803680070bac000c00f008a000c000828b001a) (ReplayFast.packedGroup 2 0x11a003c00980010066001c0d280a3002203bc00280031eb602b40064005800200cc001804700420014003862f0b2a000400180470c0a002400790eb0026005404780010012002a00ac0010f52028a005c0a52005001600982750026001c00280010ae6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29061 : (runProg 6 (evenMask 217) (s29061,get4 s29061 0) p29061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h84 h94 h96 h100 h109 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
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
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z801 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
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
  have good : Claims4 f s29061 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4181 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1148 7),Z5324,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2157,Z6690,Z2157,Z2157⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4927 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,Z5536,Z1393,Z1393⟩,⟨(R u62 Z2360 62),Z7285,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3353⟩,⟨⟨(R Z491 u78 78),(R (R Z5057 u20 20) u84 84),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1743,Z5814,Z1743,Z1743⟩,Z2616,Z3645⟩,⟨⟨Z908,(R (R (R Z5166 u20 20) u84 84) u109 109),Z908,Z908⟩,⟨Z1931,Z6270,Z1931,Z1931⟩,(R u126 (R u117 Z2800 117) 126),Z3858⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4330,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1206 u32 32),Z5379,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2196,Z6888,Z2196,Z2196⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4949 u78 78),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5584,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2413 63),Z7562,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3425⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5079 u20 20) u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R Z1788 u36 36),Z5954,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2649,Z3708⟩,⟨⟨Z958,Z5198,Z958,Z958⟩,⟨Z1973,Z6422,Z1973,Z1973⟩,(R u117 Z2854 117),Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4564 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),Z5415,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z6957,Z2237,Z2237⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z338 7),(R (R Z4972 u78 78) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1584 96),Z5741,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2516 57),Z7789,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3519⟩,⟨⟨(R Z676 u16 16),(R (R Z5100 u20 20) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u100 Z1849 100),Z6026,(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z2668,Z3757⟩,⟨⟨(R u117 Z1067 117),Z5226,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2012 71),Z6510,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2899 u64 64),(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4904 u20 20) u78 78) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z1346 28),Z5476,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u100 Z2276 100),Z7156,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z436,(R (R Z5021 u78 78) u109 109),Z436,Z436⟩,⟨(R u65 Z1694 65),Z5776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2572,Z7849,Z2572,Z2572⟩,Z3582⟩,⟨⟨(R u65 Z847 65),(R (R Z5145 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1865 100),Z6150,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u117 Z2757 117),Z3799⟩,⟨⟨Z1114,Z5275,Z1114,Z1114⟩,⟨(R u100 Z2068 100),Z6634,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2945 57),(R (R Z4154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4192,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1163 71),(R Z5333 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2162,Z6710,Z2162,Z2162⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4931 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R Z5544 u112 112),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32)⟩,⟨(R u62 Z2367 62),Z7318,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3372⟩,⟨⟨(R Z515 u12 12),(R (R Z5063 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u100 Z1750 100),(R (R Z5821 u109 109) u112 112),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2629,Z3661⟩,⟨⟨(R Z912 u84 84),(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1945,Z6370,Z1945,Z1945⟩,(R u126 Z2809 126),Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4340 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1223 96),Z5384,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2210,Z6893,Z2210,Z2210⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z314 7),(R Z4956 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u62 Z1518 62),Z5715,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),Z7602,(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127)⟩,Z3452⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5083 u20 20) u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u100 Z1792 100),Z5974,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2656,Z3716⟩,⟨⟨(R Z967 u84 84),Z5202,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z6438,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2863 117),Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4590 u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,Z5428,Z1288,Z1288⟩,⟨Z2241,Z7031,Z2241,Z2241⟩,(R u62 Z3192 62)⟩,⟨⟨Z387,(R Z5002 u78 78),Z387,Z387⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5755,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7821,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3545⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1853 100),Z6054,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2690 u20 20) u36 36),Z3762⟩,⟨⟨Z1078,Z5230,Z1078,Z1078⟩,⟨(R u71 Z2019 71),Z6526,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2911,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1358,(R Z5482 u109 109),Z1358,Z1358⟩,⟨(R u76 Z2284 76),Z7168,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z450,(R Z5027 u78 78),Z450,Z450⟩,⟨(R u65 Z1701 65),(R Z5790 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2582,Z3591⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1869 100),Z6166,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R u117 Z2766 117) u125 125),Z3824⟩,⟨⟨(R Z1126 u94 94),(R Z5286 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6646,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2949 121),(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4260,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1171 71),Z5338,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2183,Z6761,Z2183,Z2183⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z267,(R Z4938 u78 78),Z267,Z267⟩,⟨Z1461,Z5553,Z1461,Z1461⟩,⟨Z2401,Z7379,Z2401,Z2401⟩,Z3382⟩,⟨⟨(R u76 Z522 76),(R (R Z5067 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u100 Z1754 100),(R Z5835 u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2637,Z3672⟩,⟨⟨(R Z916 u84 84),(R (R Z5178 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1951,Z6386,Z1951,Z1951⟩,(R u126 Z2816 126),Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R (R Z5390 u109 109) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,Z6897,Z2223,Z2223⟩,Z3071⟩,⟨⟨(R u71 Z325 71),(R Z4960 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1564,(R Z5726 u109 109),Z1564,Z1564⟩,⟨Z2465,Z7632,Z2465,Z2465⟩,Z3495⟩,⟨⟨Z615,(R (R Z5091 u20 20) u84 84),Z615,Z615⟩,⟨(R u100 Z1797 100),Z5994,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2660,Z3732⟩,⟨⟨Z1044,Z5208,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z6462,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2879,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1313,Z5459,Z1313,Z1313⟩,⟨Z2248,Z7064,Z2248,Z2248⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z418 65),(R Z5009 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R (R Z5761 u109 109) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7830,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3551⟩,⟨⟨(R u7 Z725 7),(R (R Z5112 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1857 100),Z6078,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u100 Z2695 100),Z3778⟩,⟨⟨Z1088,(R Z5260 u109 109),Z1088,Z1088⟩,⟨Z2024,Z6586,Z2024,Z2024⟩,Z2925,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112),Z141,Z141⟩,⟨Z1384,(R Z5488 u112 112),Z1384,Z1384⟩,⟨(R Z2318 u61 61),Z7223,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3319⟩,⟨⟨(R Z461 u12 12),(R (R Z5036 u78 78) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1720,(R Z5796 u112 112),Z1720,Z1720⟩,Z2602,Z3611⟩,⟨⟨Z873,(R (R Z5155 u20 20) u84 84),Z873,Z873⟩,⟨(R Z1897 u53 53),Z6202,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u117 Z2771 117) u125 125),Z3828⟩,⟨⟨(R u7 Z1132 7),(R Z5295 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6661,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4292,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,Z5370,Z1182,Z1182⟩,⟨Z2188,Z6878,Z2188,Z2188⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z292,(R (R Z4944 u78 78) u109 109),Z292,Z292⟩,⟨Z1487,(R Z5570 u112 112),Z1487,Z1487⟩,⟨Z2405,Z7393,Z2405,Z2405⟩,Z3388⟩,⟨⟨(R Z545 u79 79),(R (R Z5073 u20 20) u84 84),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1758,(R Z5844 u112 112),Z1758,Z1758⟩,Z2645,Z3690⟩,⟨⟨(R Z940 u20 20),(R (R Z5185 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1965,Z6402,Z1965,Z1965⟩,Z2832,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4554,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),(R Z5400 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2232,Z6915,Z2232,Z2232⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z4968 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1571 63),(R Z5735 u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2480 u16 16) u64 64),Z7703,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3503⟩,⟨⟨Z657,(R (R (R Z5095 u20 20) u84 84) u112 112),Z657,Z657⟩,⟨(R u100 Z1845 100),Z6010,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2664,Z3739⟩,⟨⟨(R u117 Z1053 117),(R Z5215 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),Z6486,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2888,(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4666 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1339 u94 94),Z5467,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7126,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z5014 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1674 1),(R Z5768 u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z7838,Z2560,Z2560⟩,Z3568⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1861 100),Z6098,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u100 Z2704 100),Z3786⟩,⟨⟨Z1103,Z5266,Z1103,Z1103⟩,⟨(R Z2053 u36 36),Z6614,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2929,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z4919 u20 20) u78 78) u84 84),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1389 u92 92),Z5494,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2351 62),Z7261,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3335⟩,⟨⟨(R u76 Z480 76),(R Z5045 u78 78),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1735 u36 36),Z5802,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2610,Z3633⟩,⟨⟨Z895,(R (R Z5160 u20 20) u84 84),Z895,Z895⟩,⟨(R Z1919 u109 109),Z6222,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 Z2787 62),Z3835⟩,⟨⟨(R u7 Z1141 7),Z5304,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u109 109),Z6677,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2962 121),(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4182 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z5329,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2159,Z6694,Z2159,Z2159⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4928 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1398 28),Z5537,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2362 62),Z7287,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3355⟩,⟨⟨Z493,(R (R Z5058 u20 20) u84 84),Z493,Z493⟩,⟨Z1744,(R (R Z5817 u109 109) u112 112),Z1744,Z1744⟩,Z2619,Z3647⟩,⟨⟨Z909,(R (R (R Z5167 u20 20) u84 84) u109 109),Z909,Z909⟩,⟨Z1934,Z6350,Z1934,Z1934⟩,(R u126 (R u117 Z2803 117) 126),Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4332,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5380,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2198,Z6889,Z2198,Z2198⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z304 7),(R Z4950 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 Z1507 62),(R Z5710 u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2423,Z7564,Z2423,Z2423⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1789 u36 36),Z5958,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2651,Z3710⟩,⟨⟨Z961,Z5199,Z961,Z961⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,(R u117 Z2855 117),Z3882⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1279 121),(R Z5423 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z6980,Z2238,Z2238⟩,(R Z3123 u92 92)⟩,⟨⟨(R u7 Z340 7),(R Z4974 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5744,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u57 Z2521 57),Z7792,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3521⟩,⟨⟨Z677,(R (R Z5104 u20 20) u84 84),Z677,Z677⟩,⟨(R u100 Z1850 100),Z6029,(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2671,Z3758⟩,⟨⟨Z1070,(R Z5227 u109 109),Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6514,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2900 u64 64),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1347 28),Z5478,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7158,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z440,(R (R Z5022 u78 78) u112 112),Z440,Z440⟩,⟨(R u65 Z1695 65),Z5777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2573,Z3585⟩,⟨⟨(R u65 Z849 65),(R (R Z5146 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1866 100),Z6154,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u117 Z2758 117),Z3818⟩,⟨⟨Z1115,(R Z5278 u112 112),Z1115,Z1115⟩,⟨(R (R Z2080 u72 72) u112 112),Z6638,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,(R u57 Z2946 57),(R (R Z4155 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4200,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1165 71),Z5334,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2167,Z6713,Z2167,Z2167⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4932 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1447,Z5549,Z1447,Z1447⟩,⟨(R u62 Z2368 62),Z7328,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3373⟩,⟨⟨(R Z517 u12 12),(R (R Z5064 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u100 Z1751 100),(R Z5823 u109 109),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2632,Z3663⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5173 u20 20) u84 84) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1948,Z6374,Z1948,Z1948⟩,(R u126 Z2812 126),Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4344 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5385,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2212,Z6894,Z2212,Z2212⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z315 7),(R Z4957 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 Z1519 62),Z5719,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7603,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3456⟩,⟨⟨Z599,(R (R Z5085 u20 20) u84 84),Z599,Z599⟩,⟨(R u100 Z1793 100),Z5978,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2657,Z3719⟩,⟨⟨(R Z968 u84 84),Z5203,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z6442,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2864 117),(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4592 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z1299 28),Z5455,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2242,Z7032,Z2242,Z2242⟩,(R u62 Z3193 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z5004 u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5756,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u121 Z2541 121),Z7825,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1854 100),Z6058,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2691 u20 20) u36 36),Z3763⟩,⟨⟨Z1079,Z5232,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z6530,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2917,(R (R Z4129 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1367,(R Z5483 u109 109),Z1367,Z1367⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7185,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z458,(R (R (R Z5029 u78 78) u109 109) u112 112),Z458,Z458⟩,⟨(R u65 Z1703 65),(R Z5791 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2585,Z3593⟩,⟨⟨(R u65 Z856 65),(R (R Z5151 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1870 100),Z6182,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R u117 Z2767 117) u125 125),Z3825⟩,⟨⟨(R Z1127 u94 94),(R Z5289 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2091 57),Z6650,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2951 121),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4276,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),Z5363,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2185,Z6775,Z2185,Z2185⟩,(R u57 Z3020 57)⟩,⟨⟨Z268,(R Z4941 u78 78),Z268,Z268⟩,⟨(R Z1469 u61 61),Z5556,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2402,Z7381,Z2402,Z2402⟩,Z3384⟩,⟨⟨(R u76 Z523 76),(R (R Z5068 u20 20) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1755,(R Z5838 u112 112),Z1755,Z1755⟩,Z2638,Z3675⟩,⟨⟨Z932,(R (R Z5180 u20 20) u84 84),Z932,Z932⟩,⟨Z1954,Z6390,Z1954,Z1954⟩,(R u126 Z2818 126),Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4396 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1248 57),(R Z5391 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z6898,Z2224,Z2224⟩,(R u28 Z3080 28)⟩,⟨⟨(R u71 Z326 71),(R Z4961 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1565,(R Z5727 u109 109),Z1565,Z1565⟩,⟨(R Z2475 u64 64),Z7641,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3498⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5092 u20 20) u84 84),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u100 Z1799 100),Z5998,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2661,Z3733⟩,⟨⟨(R Z1046 u53 53),Z5211,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),Z6466,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2881,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,Z5461,Z1322,Z1322⟩,⟨Z2254,Z7066,Z2254,Z2254⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z421 65),(R Z5010 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R Z5762 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z7832,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3563⟩,⟨⟨Z811,(R (R Z5113 u20 20) u84 84),Z811,Z811⟩,⟨(R u100 Z1858 100),Z6082,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u100 Z2698 100),Z3780⟩,⟨⟨Z1098,Z5262,Z1098,Z1098⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,Z2926,(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4915 u20 20) u78 78) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1385,(R Z5489 u112 112),Z1385,Z1385⟩,⟨(R Z2319 u61 61),Z7224,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3322⟩,⟨⟨(R u76 Z469 76),(R (R Z5037 u78 78) u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1729,(R Z5797 u112 112),Z1729,Z1729⟩,Z2605,Z3613⟩,⟨⟨Z882,(R (R (R Z5157 u20 20) u84 84) u109 109),Z882,Z882⟩,⟨(R u117 Z1900 117),Z6206,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2772,Z3829⟩,⟨⟨(R u7 Z1135 7),(R Z5296 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6666,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121),(R (R Z4167 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1198,Z5371,Z1198,Z1198⟩,⟨Z2189,Z6884,Z2189,Z2189⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4945 u78 78) u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5574,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z7394,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3390⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5074 u20 20) u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1763,(R Z5845 u112 112),Z1763,Z1763⟩,Z2646,Z3691⟩,⟨⟨(R Z941 u20 20),(R (R Z5190 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1968,Z6406,Z1968,Z1968⟩,(R u63 Z2833 63),Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4556,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6928,Z2233,Z2233⟩,Z3118⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4969 u78 78),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R Z1574 u32 32),(R Z5736 u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2507,Z7716,Z2507,Z2507⟩,Z3505⟩,⟨⟨Z658,(R (R Z5096 u20 20) u84 84),Z658,Z658⟩,⟨(R u100 Z1846 100),Z6014,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2665,Z3741⟩,⟨⟨(R u117 Z1056 117),Z5219,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),Z6490,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2890,(R Z4099 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4668 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5468,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),Z7142,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u65 Z428 65),(R Z5015 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1675 1),(R Z5771 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2561,Z7844,Z2561,Z2561⟩,Z3570⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1862 100),Z6114,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u100 Z2706 100),Z3789⟩,⟨⟨Z1105,Z5268,Z1105,Z1105⟩,⟨(R Z2055 u36 36),Z6622,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2930,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4921 u78 78),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1390 u92 92),Z5497,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2354 62),Z7262,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3337⟩,⟨⟨(R u76 Z481 76),(R Z5048 u78 78),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u100 Z1739 100),Z5805,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2611,Z3635⟩,⟨⟨Z897,(R (R Z5162 u20 20) u84 84),Z897,Z897⟩,⟨Z1924,Z6226,Z1924,Z1924⟩,(R u62 Z2789 62),Z3837⟩,⟨⟨(R u7 Z1143 7),Z5305,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6678,Z2136,Z2136⟩,(R u121 Z2963 121),(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4183 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1158 71),Z5330,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2160,Z6698,Z2160,Z2160⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4929 u78 78) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5540,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨(R u62 Z2364 62),Z7288,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3357⟩,⟨⟨Z512,(R (R Z5059 u20 20) u84 84),Z512,Z512⟩,⟨Z1746,(R (R Z5818 u109 109) u112 112),Z1746,Z1746⟩,Z2620,Z3649⟩,⟨⟨Z910,(R (R (R Z5169 u20 20) u84 84) u109 109),Z910,Z910⟩,⟨Z1936,Z6354,Z1936,Z1936⟩,(R u126 (R u117 Z2806 117) 126),Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4334,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1210 96),(R Z5382 u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2204,Z6890,Z2204,Z2204⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z305 7),(R Z4952 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 Z1509 62),Z5711,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z7586,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3428⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R (R Z5081 u20 20) u84 84) u112 112),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1790 u36 36),Z5962,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2652,Z3713⟩,⟨⟨(R Z964 u84 84),(R Z5200 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1976,Z6430,Z1976,Z1976⟩,Z2857,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1280 121),(R Z5424 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z6987,Z2239,Z2239⟩,(R u62 Z3190 62)⟩,⟨⟨(R u7 Z341 7),(R Z4976 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5750,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u57 Z2522 57),Z7796,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3524⟩,⟨⟨(R Z678 u16 16),(R (R Z5105 u20 20) u84 84),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u100 Z1851 100),Z6030,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2677,Z3759⟩,⟨⟨Z1076,(R Z5228 u112 112),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6518,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2904 u64 64),(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4906 u20 20) u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1349 28),Z5479,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2282 100),Z7164,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z446,(R Z5023 u78 78),Z446,Z446⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2576,Z3586⟩,⟨⟨(R u65 Z851 65),(R (R Z5148 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1867 100),Z6158,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u117 Z2761 117),Z3821⟩,⟨⟨(R Z1123 u94 94),Z5282,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,Z6641,Z2083,Z2083⟩,(R u57 Z2947 57),(R (R Z4156 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4232,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1167 71),Z5335,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,Z6726,Z2175,Z2175⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4935 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1448,(R Z5551 u109 109),Z1448,Z1448⟩,⟨(R u126 Z2391 126),Z7329,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3375⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u100 Z1752 100),(R Z5826 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2634,Z3665⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5175 u20 20) u84 84) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1949,Z6378,Z1949,Z1949⟩,(R u126 Z2813 126),Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4348,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,Z5387,Z1235,Z1235⟩,⟨Z2217,Z6895,Z2217,Z2217⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z4958 u78 78) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 Z1520 62),Z5720,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7627,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3458⟩,⟨⟨Z605,(R (R Z5086 u20 20) u84 84),Z605,Z605⟩,⟨(R u100 Z1794 100),Z5982,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2658,Z3722⟩,⟨⟨Z969,Z5205,Z969,Z969⟩,⟨(R u7 Z1986 7),Z6446,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2876 u127 127),(R (R (R Z4050 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4594 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z1300 28),(R Z5456 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2243,Z7035,Z2243,Z2243⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z5006 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z5758,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R u121 Z2542 121),Z7827,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3547⟩,⟨⟨(R u7 Z722 7),(R (R Z5109 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1855 100),Z6070,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R Z2692 u20 20) u36 36),Z3775⟩,⟨⟨Z1082,Z5233,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z6574,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2922,(R (R Z4130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1378,(R Z5485 u109 109),Z1378,Z1378⟩,⟨Z2310,Z7186,Z2310,Z2310⟩,Z3317⟩,⟨⟨Z459,(R (R Z5030 u78 78) u109 109),Z459,Z459⟩,⟨Z1706,(R Z5793 u109 109),Z1706,Z1706⟩,Z2586,Z3595⟩,⟨⟨Z859,(R (R Z5152 u20 20) u84 84),Z859,Z859⟩,⟨Z1871,Z6190,Z1871,Z1871⟩,(R (R u117 Z2769 117) u125 125),Z3826⟩,⟨⟨(R Z1128 u94 94),(R Z5290 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z6654,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2952 121),(R (R (R Z4163 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4278,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1174 71),(R Z5366 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2186,Z6816,Z2186,Z2186⟩,(R u57 Z3021 57)⟩,⟨⟨Z269,(R Z4942 u78 78),Z269,Z269⟩,⟨(R Z1470 u61 61),Z5557,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2403,Z7384,Z2403,Z2403⟩,Z3385⟩,⟨⟨(R u76 Z529 76),(R (R Z5070 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1756,(R Z5840 u112 112),Z1756,Z1756⟩,Z2642,Z3677⟩,⟨⟨Z935,(R (R Z5181 u20 20) u84 84),Z935,Z935⟩,⟨Z1957,Z6394,Z1957,Z1957⟩,Z2825,Z3875⟩⟩,⟨⟨⟨Z35,Z4532,Z35,Z35⟩,⟨(R u121 Z1265 121),(R Z5395 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2226,Z6899,Z2226,Z2226⟩,(R u28 Z3081 28)⟩,⟨⟨(R u71 Z328 71),(R Z4963 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 Z1566 63),(R Z5730 u109 109),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2477 u16 16) u64 64),Z7671,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3500⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z5093 u20 20) u84 84),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1805,Z6002,Z1805,Z1805⟩,Z2662,Z3735⟩,⟨⟨(R Z1047 u53 53),Z5212,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1993 7),Z6478,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2884,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4624 u109 109) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5462,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2264 u12 12) u36 36),Z7104,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z422 65),(R Z5012 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1669 1),(R Z5763 u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7835,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R (R Z5138 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),Z6086,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u100 Z2700 100),Z3782⟩,⟨⟨Z1101,Z5263,Z1101,Z1101⟩,⟨Z2044,Z6606,Z2044,Z2044⟩,Z2927,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4916 u20 20) u78 78) u84 84),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1387,(R Z5491 u112 112),Z1387,Z1387⟩,⟨(R Z2320 u61 61),Z7236,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3326⟩,⟨⟨(R u76 Z470 76),(R (R Z5039 u78 78) u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1732,(R Z5799 u112 112),Z1732,Z1732⟩,Z2607,Z3620⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5158 u20 20) u84 84) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1903 117),Z6214,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 Z2783 62),Z3830⟩,⟨⟨(R u7 Z1137 7),Z5300,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6670,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2957 121),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4308,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5375 u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2191,Z6885,Z2191,Z2191⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4946 u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5575,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2408,Z7510,Z2408,Z2408⟩,Z3413⟩,⟨⟨(R u76 Z574 76),(R (R Z5077 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,Z2647,Z3696⟩,⟨⟨(R Z942 u20 20),Z5194,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1971,Z6414,Z1971,Z1971⟩,(R Z2848 u53 53),Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4560 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1274 121),Z5409,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,Z6954,Z2235,Z2235⟩,(R Z3119 u92 92)⟩,⟨⟨(R u7 Z335 7),(R Z4970 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1580 96),Z5738,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2509 57),Z7728,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3506⟩,⟨⟨Z669,(R (R Z5097 u20 20) u84 84),Z669,Z669⟩,⟨(R u100 Z1847 100),Z6018,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2666,Z3754⟩,⟨⟨(R u117 Z1058 117),Z5224,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2007 71),Z6502,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2894,(R Z4114 u78 78)⟩⟩,⟨⟨⟨Z87,Z4688,Z87,Z87⟩,⟨Z1341,Z5470,Z1341,Z1341⟩,⟨Z2271,Z7143,Z2271,Z2271⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z430 65),(R Z5016 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),(R Z5772 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2563,Z7847,Z2563,Z2563⟩,Z3575⟩,⟨⟨(R u65 Z843 65),(R (R Z5142 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1863 100),Z6126,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u100 Z2709 100),Z3793⟩,⟨⟨Z1106,(R Z5270 u112 112),Z1106,Z1106⟩,⟨(R u100 Z2057 100),Z6626,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z2939 57),(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4922 u78 78),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1391 u92 92),Z5500,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2356 62),Z7276,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3351⟩,⟨⟨(R u76 Z482 76),(R Z5049 u78 78),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u100 Z1740 100),Z5808,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2612,Z3642⟩,⟨⟨Z899,(R (R Z5163 u20 20) u84 84),Z899,Z899⟩,⟨Z1925,Z6262,Z1925,Z1925⟩,(R u62 Z2790 62),Z3840⟩,⟨⟨(R u7 Z1145 7),Z5310,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z6682,Z2145,Z2145⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4178 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4184 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1161 71),Z5331,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2161,Z6702,Z2161,Z2161⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4930 u78 78) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),Z5542,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨(R u62 Z2365 62),Z7290,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3359⟩,⟨⟨(R Z514 u12 12),(R (R Z5062 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u100 Z1749 100),(R (R Z5820 u109 109) u112 112),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2623,Z3651⟩,⟨⟨(R Z911 u84 84),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,(R u126 (R u117 Z2807 117) 126),Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4336,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1217 96),(R Z5383 u112 112),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z306 7),(R Z4955 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 Z1510 62),Z5714,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),Z7601,(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127)⟩,Z3430⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z5082 u20 20) u84 84),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1791,Z5966,Z1791,Z1791⟩,Z2655,Z3715⟩,⟨⟨(R Z966 u84 84),(R Z5201 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6434,Z1977,Z1977⟩,Z2858,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4584,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1282,Z5426,Z1282,Z1282⟩,⟨Z2240,Z6990,Z2240,Z2240⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z344 7),(R Z4977 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1641 96),(R Z5754 u112 112),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u121 Z2535 121),Z7816,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3531⟩,⟨⟨(R u7 Z716 7),(R (R Z5106 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1852 100),Z6046,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R (R Z2689 u20 20) u36 36),Z3760⟩,⟨⟨Z1077,Z5229,Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6522,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2910,(R (R Z4127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4907 u20 20) u78 78) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1352,(R (R Z5481 u109 109) u112 112),Z1352,Z1352⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7165,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3301 126)⟩,⟨⟨Z447,(R Z5024 u78 78),Z447,Z447⟩,⟨(R u65 Z1700 65),Z5786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2581,Z3589⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1868 100),Z6162,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u117 Z2764 117),Z3823⟩,⟨⟨(R Z1124 u94 94),Z5283,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),Z6642,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u57 Z2948 57) u61 61),(R (R (R Z4159 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1169 71),Z5337,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2180,Z6745,Z2180,Z2180⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4937 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1450,(R Z5552 u112 112),Z1450,Z1450⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z7339,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3380⟩,⟨⟨Z519,(R (R (R Z5066 u20 20) u84 84) u112 112),Z519,Z519⟩,⟨(R u100 Z1753 100),(R Z5829 u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2635,Z3670⟩,⟨⟨Z915,(R (R (R Z5176 u20 20) u84 84) u112 112),Z915,Z915⟩,⟨Z1950,Z6382,Z1950,Z1950⟩,(R u126 Z2815 126),Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4360,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),Z5388,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,Z6896,Z2220,Z2220⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z317 7),(R (R Z4959 u78 78) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1553,Z5723,Z1553,Z1553⟩,⟨Z2459,Z7628,Z2459,Z2459⟩,Z3489⟩,⟨⟨Z609,(R (R Z5088 u20 20) u84 84),Z609,Z609⟩,⟨(R u100 Z1796 100),Z5986,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2659,Z3729⟩,⟨⟨Z1023,Z5206,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6450,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2878,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4596 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z1302 28),Z5458,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,Z7051,Z2245,Z2245⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z398 1),(R Z5007 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7828,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R (R Z5110 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1856 100),Z6074,(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2693,Z3776⟩,⟨⟨Z1087,Z5258,Z1087,Z1087⟩,⟨(R u71 Z2023 71),Z6578,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2923,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4913 u20 20) u78 78) u84 84) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1381,(R Z5486 u109 109),Z1381,Z1381⟩,⟨(R Z2316 u61 61),Z7213,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3318⟩,⟨⟨Z460,(R (R Z5034 u78 78) u109 109),Z460,Z460⟩,⟨Z1712,(R Z5794 u109 109),Z1712,Z1712⟩,Z2596,Z3596⟩,⟨⟨Z864,(R (R Z5154 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1894 u53 53),Z6198,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R u117 Z2770 117) u125 125),Z3827⟩,⟨⟨Z1129,(R Z5292 u112 112),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6658,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2953 121),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4288 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1175 71),Z5368,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z6866,Z2187,Z2187⟩,(R u57 Z3022 57)⟩,⟨⟨Z270,(R Z4943 u78 78),Z270,Z270⟩,⟨(R Z1472 u61 61),(R Z5564 u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2404 63),Z7392,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3386⟩,⟨⟨Z535,(R (R Z5071 u20 20) u84 84),Z535,Z535⟩,⟨Z1757,(R Z5841 u112 112),Z1757,Z1757⟩,Z2643,Z3689⟩,⟨⟨(R Z938 u20 20),(R (R Z5184 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,Z6398,Z1963,Z1963⟩,(R u63 Z2830 63),Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1268 121),(R Z5398 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z6900,Z2230,Z2230⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z329 71),(R Z4964 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u63 Z1569 63),(R Z5733 u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2478 u16 16) u64 64),Z7683,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3501⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z5094 u20 20) u84 84) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,Z2663,Z3737⟩,⟨⟨(R Z1049 u53 53),(R Z5214 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),Z6482,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2885,(R Z4088 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4628 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5464,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2266 u12 12) u36 36),Z7116,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z5013 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z5766 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7837,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩,⟨⟨(R u1 Z817 1),(R (R Z5139 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1860 100),Z6094,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2703,Z3784⟩,⟨⟨Z1102,Z5265,Z1102,Z1102⟩,⟨(R Z2052 u36 36),Z6610,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2928,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4918 u20 20) u78 78) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1388 u92 92),(R Z5492 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2348,Z7246,Z2348,Z2348⟩,Z3328⟩,⟨⟨Z476,(R (R Z5040 u78 78) u112 112),Z476,Z476⟩,⟨(R Z1734 u36 36),(R Z5800 u112 112),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2608,Z3632⟩,⟨⟨(R Z887 u20 20),(R (R Z5159 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1909 117),Z6218,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u62 Z2786 62),Z3833⟩,⟨⟨(R u7 Z1139 7),Z5301,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),Z6674,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2961 121),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1205 u20 20),Z5377,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,Z6887,Z2194,Z2194⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z296 u72 72),(R Z4947 u78 78),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5578,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2411 63),Z7520,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5078 u20 20) u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R Z1787 u36 36),Z5860,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2648,Z3707⟩,⟨⟨Z943,Z5197,Z943,Z943⟩,⟨Z1972,Z6418,Z1972,Z1972⟩,(R u117 Z2852 117),Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4562 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),Z5410,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z6956,Z2236,Z2236⟩,(R Z3120 u92 92)⟩,⟨⟨(R u7 Z337 7),(R (R Z4971 u78 78) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1581 96),Z5740,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 Z2515 57),Z7780,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3517⟩,⟨⟨(R Z675 u16 16),(R (R Z5099 u20 20) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u100 Z1848 100),Z6022,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2667,Z3756⟩,⟨⟨(R u117 Z1062 117),Z5225,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2010 71),Z6506,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2897,(R Z4116 u78 78)⟩⟩,⟨⟨⟨Z88,Z4700,Z88,Z88⟩,⟨(R u28 Z1343 28),Z5471,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2272 76),Z7155,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z5019 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),Z5774,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2566,Z7848,Z2566,Z2566⟩,Z3581⟩,⟨⟨(R u65 Z845 65),(R (R Z5143 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1864 100),Z6142,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R Z2714 u84 84),Z3795⟩,⟨⟨Z1108,Z5271,Z1108,Z1108⟩,⟨(R u100 Z2062 100),Z6630,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z2940 57),(R (R Z4153 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4926 u78 78),Z194,Z194⟩,⟨(R Z1392 u92 92),(R Z5534 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2358 62),Z7281,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3352⟩,⟨⟨Z486,(R Z5054 u78 78),Z486,Z486⟩,⟨(R u100 Z1741 100),Z5809,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2613,Z3644⟩,⟨⟨Z907,(R (R (R (R Z5165 u20 20) u84 84) u109 109) u112 112),Z907,Z907⟩,⟨Z1928,Z6266,Z1928,Z1928⟩,(R u62 Z2792 62),Z3854⟩,⟨⟨(R u7 Z1146 7),Z5313,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6686,Z2151,Z2151⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4180 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29061 ok29061)
