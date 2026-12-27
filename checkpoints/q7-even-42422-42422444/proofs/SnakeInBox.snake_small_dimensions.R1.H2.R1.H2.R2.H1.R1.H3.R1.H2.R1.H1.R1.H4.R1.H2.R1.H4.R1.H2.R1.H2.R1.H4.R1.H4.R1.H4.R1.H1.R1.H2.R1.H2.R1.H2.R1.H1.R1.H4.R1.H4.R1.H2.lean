import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s35144 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954846689523597323) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 8855355973274968883224) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 58829979623499) (lf 9150566945342316298294) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007735) (lf 6493929530858903093260) (lf 1007735) (lf 1007735))) (node (node (lf 92919001391241) (lf 9328607276) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653543) (lf 6845693980) (lf 11879653543) (lf 11879653543)) (node (lf 132505178595533) (lf 1117015860944044104) (lf 132505178595533) (lf 132505178595533)) (node (lf 3178761) (lf 6125039689778361270292) (lf 3178761) (lf 3178761))) (node (node (lf 11879456905) (lf 136348502523976) (lf 11879456905) (lf 11879456905)) (node (lf 11879702697) (lf 92365822427176) (lf 11879702697) (lf 11879702697)) (node (lf 136904298930329) (lf 1080992560946430054) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309881) (lf 7305793441184017317910) (lf 3309881) (lf 3309881))) (node (node (lf 2214797321) (lf 83566776254488) (lf 2214797321) (lf 2214797321)) (node (lf 17114325151) (lf 981896874993221676) (lf 17114325151) (lf 17114325151)) (node (lf 16712081577) (lf 6051225685288554807304) (lf 16712081577) (lf 16712081577)) (node (lf 3408231) (lf 7674728331454972461094) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597573) (lf 92368305192988) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1053925882802782232) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 9372062982216054931510) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 6272613637970259607564) (lf 1728691) (lf 1728691))) (node (node (lf 42334217707533) (lf 100064886734902) (lf 42334217707533) (lf 42334217707533)) (node (lf 129204361715875) (lf 1117012562409111580) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 8634058123372137234508) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 7305658332095684329492) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 1008922873824018516) (lf 12013723795) (lf 12013723795)) (node (lf 169328146415636) (lf 9150539916047970631720) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101288655) (lf 747685507328426016) (lf 15101288655) (lf 15101288655)) (node (lf 3162439) (lf 7969714100451206758426) (lf 3162439) (lf 3162439))) (node (node (lf 972861642219094152) (lf 756688307127386136) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15235326147) (lf 1053965465221333036) (lf 15235326147) (lf 15235326147)) (node (lf 1071985919098699946) (lf 7674584199774221926408) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359091) (lf 7674728336952530599984) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483134469) (lf 123151744991243) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 981877083783626780) (lf 1368103) (lf 1368103)) (node (lf 114362968211596) (lf 1117009263874179130) (lf 114362968211596) (lf 114362968211596)) (node (lf 139654621749430) (lf 7674611223571009454092) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 647215) (lf 1080963973643681803) (lf 647215) (lf 647215)) (node (lf 11068532857727317475340) (lf 92363808931880) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551708356) (lf 9150593983432754987092) (lf 118761551708356) (lf 118761551708356)) (node (lf 3178785) (lf 7969885233938512265236) (lf 3178785) (lf 3178785))) (node (node (lf 117108257235077) (lf 123154362843232) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 1144006672785391656) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 193520556769312) (lf 6051162634893771505672) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178833) (lf 7305703374689027883040) (lf 3178833) (lf 3178833))) (node (node (lf 981871590588432522) (lf 1143997876691894296) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13758931077) (lf 100062403706934) (lf 13758931077) (lf 13758931077)) (node (lf 69826438291535) (lf 7305766411889671651336) (lf 69826438291535) (lf 69826438291535)) (node (lf 3416479) (lf 8781623064364780814404) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 1008898684568207400) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 918834384642424860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 981896874993221704) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544902529086) (lf 7305586274501646270484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7600842271574581133446) (lf 136348770959418) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 819747498003709992) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 1144034160576086106) (lf 8120967257) (lf 8120967257)) (node (lf 3309867) (lf 6125057705276382412822) (lf 3309867) (lf 3309867))) (node (node (lf 819742003801809030) (lf 136348770959462) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11585104751532957843482) (lf 1116992771199516716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15772442787) (lf 7674512142180183867400) (lf 15772442787) (lf 15772442787)) (node (lf 3277145) (lf 7674737337554715590692) (lf 3277145) (lf 3277145))) (node (node (lf 10805829783) (lf 83569729290264) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 918834386387435574) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144046262788145326) (lf 5903624713299868942348) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 756688302966505479)))) (node (node (node (node (lf 155655) (lf 1008889888475185176) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 954846690732048408) (lf 15100813471) (lf 15100813471)) (node (lf 113813212455107) (lf 8855446061760190873654) (lf 113813212455107) (lf 113813212455107)) (node (lf 1007715) (lf 6051225687487578062860) (lf 1007715) (lf 1007715))) (node (node (lf 756688309476966532) (lf 116557561364524) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11342749833) (lf 1008918473160097820) (lf 11342749833) (lf 11342749833)) (node (lf 132505178579089) (lf 136347495743560) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293449) (lf 7231844334202947633172) (lf 3293449) (lf 3293449))) (node (node (lf 14027202705) (lf 954875276826345483) (lf 14027202705) (lf 14027202705)) (node (lf 132503030800529) (lf 1144006672785145896) (lf 132503030800529) (lf 132503030800529)) (node (lf 136354476007576) (lf 1144050653250650214) (lf 136354476007576) (lf 136354476007576)) (node (lf 3473723) (lf 7969885235038023893014) (lf 3473723) (lf 3473723))) (node (node (lf 88520954929301) (lf 1053925882802176024) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564849) (lf 1080976068271767596) (lf 1564849) (lf 1564849)) (node (lf 61030076604459) (lf 7305604282303086018568) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 8781541983078813581350) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1335435) (lf 100059182235659) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 8855491081263790243864) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 123151745351738) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7305631306099873546252) (lf 8121147495) (lf 8121147495))) (node (node (lf 81000833945388945089052676) (lf 954863182198259723) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128654337392778) (lf 1144037459110920220) (lf 128654337392778) (lf 128654337392778)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 7305676346494193844244) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 1080980467862077524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 8634058103580927934504) (lf 3691307031) (lf 3691307031)) (node (lf 17114603679) (lf 1071944680499691552) (lf 17114603679) (lf 17114603679)) (node (lf 3408201) (lf 7969732114849716273178) (lf 3408201) (lf 3408201))) (node (node (lf 32437673631771) (lf 9371702677753190219800) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161633475) (lf 131948912361516) (lf 14161633475) (lf 14161633475)) (node (lf 7584194637) (lf 7231871349203642138632) (lf 7584194637) (lf 7584194637)) (node (lf 3506547) (lf 8781541988576371720240) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000343173) (lf 136347495137291) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 1080956277062172700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 1117012562409111610) (lf 7449747535) (lf 7449747535)) (node (lf 16712122584) (lf 7969876222341210996748) (lf 16712122584) (lf 16712122584))) (node (node (lf 1302673) (lf 9328721978) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1008898681950535720) (lf 4228259887) (lf 4228259887)) (node (lf 5973270551) (lf 1117009263874326612) (lf 5973270551) (lf 5973270551)) (node (lf 3293473) (lf 7969930269934786052116) (lf 3293473) (lf 3293473))) (node (node (lf 954846693886673028) (lf 1080987064931844192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 9150666016837537234984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272225) (lf 7305541231908302716936) (lf 15101272225) (lf 15101272225)) (node (lf 3375445) (lf 8781541979780278698016) (lf 3375445) (lf 3375445))) (node (node (lf 18143888187405) (lf 7822239225953552613400) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528771) (lf 918834384642572342) (lf 4899528771) (lf 4899528771)) (node (lf 110621361578709332299202606) (lf 7453367386077380771848) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3539325) (lf 8781623065464292442182) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1368199) (lf 92365822165003) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 100062403674140) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434569) (lf 1117004865827602504) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718399) (lf 8781325800401094754324) (lf 17114718399) (lf 17114718399))) (node (node (lf 3288473613) (lf 116557292929096) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 9371765736944066543656) (lf 16040452263) (lf 16040452263)) (node (lf 8120901657) (lf 9150666044325327929434) (lf 8120901657) (lf 8120901657)) (node (lf 3440941) (lf 7674584207470803320854) (lf 3440941) (lf 3440941))) (node (node (lf 13745439023113) (lf 1117021359777448042) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148527) (lf 128649974464556) (lf 34638576148527) (lf 34638576148527)) (node (lf 1613989) (lf 6051207670890045292552) (lf 1613989) (lf 1613989)) (node (lf 3440987) (lf 6494019617145101828134) (lf 3440987) (lf 3440987))) (node (node (lf 12819095707) (lf 1143997876692008984) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 9371864823832450269238) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856716849) (lf 6493920523659648335884) (lf 62129856716849) (lf 62129856716849)) (lf 83571943768088)))) (node (node (node (node (lf 286739) (lf 1080947482513244184) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 9371900836136794882072) (lf 15100813457) (lf 15100813457)) (node (lf 129206375243971) (lf 1080963973644075062) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 7010456379322219577356) (lf 811059) (lf 811059))) (node (node (lf 221195) (lf 9328967724) (lf 221195) (lf 221195)) (node (lf 25841543503907) (lf 1144026463994478620) (lf 25841543503907) (lf 25841543503907)) (node (lf 1080978823360118928) (lf 1144042956669141064) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244301) (lf 8781370836397368541204) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 1080976070084001868) (lf 1812111379) (lf 1812111379)) (node (lf 450611) (lf 8633995053186144632872) (lf 450611) (lf 450611)) (node (lf 1558312547387064394) (lf 9372063014101892137072) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244351) (lf 6051252716781923729434) (lf 3244351) (lf 3244351))) (node (node (lf 119307817394327) (lf 756688303235072024) (lf 119307817394327) (lf 119307817394327)) (node (lf 12752126112) (lf 1053958868151468076) (lf 12752126112) (lf 12752126112)) (node (lf 109412288167125515646877738) (lf 7305631303900850290696) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3285391) (lf 8781505956480817807402) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 9060286492) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9372026936926361485336) (lf 1351717) (lf 1351717)) (node (lf 12249124496039062568972) (lf 136347495497786) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040503) (lf 7305649320498383061004) (lf 1040503) (lf 1040503))) (node (node (lf 918813498284261508) (lf 1008906381418037302) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 24741897609229) (lf 139646433280028) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 1144026463994691660) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 7305703368091958116372) (lf 3195163) (lf 3195163))) (node (node (lf 1946361877) (lf 1144030862913814612) (lf 1946361877) (lf 1946361877)) (node (lf 105015642841255) (lf 1008898682353614888) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159933730974) (lf 936857582399258694) (lf 123159933730974) (lf 123159933730974)) (node (lf 3162443) (lf 7969759136447480545306) (lf 3162443) (lf 3162443))) (node (node (lf 85231410240267290920763402) (lf 918817891967926296) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 42336097181763) (lf 1144042956669141036) (lf 42336097181763) (lf 42336097181763)) (node (lf 62129856929895) (lf 6494019600652427411464) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424633) (lf 7674737351848366751806) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 819747500218302504) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 4832198684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 1144037459110920250) (lf 14027448523) (lf 14027448523)) (node (lf 1007675) (lf 8781541968785162420236) (lf 1007675) (lf 1007675))) (node (node (lf 1433739) (lf 119856096297018) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 1116985074618040360) (lf 7449468971) (lf 7449468971)) (node (lf 1540295949652901910) (lf 9371999948313946046548) (lf 1540295949652901910) (lf 1540295949652901910)) (node (lf 3211559) (lf 6051225692985136201750) (lf 3211559) (lf 3211559))) (node (node (lf 2080579607) (lf 1117015862219309152) (lf 2080579607) (lf 2080579607)) (node (lf 3691323417) (lf 100060390408236) (lf 3691323417) (lf 3691323417)) (node (lf 1859683) (lf 5682263782215928414216) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 7969741127546529169444) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 8633895965198249279512) (lf 1302559) (lf 1302559)) (node (lf 6912794691) (lf 100062403821622) (lf 6912794691) (lf 6912794691)) (node (lf 140203907735759) (lf 7674737322161552801800) (lf 140203907735759) (lf 140203907735759)) (lf 3441023))) (node (node (node (lf 40133852209157) (lf 1080956277062172683) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670245) (lf 4832313372) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192781) (lf 1053958868151468104) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195139) (lf 6493947549655459119124) (lf 3195139) (lf 3195139))) (node (node (lf 3288604689) (lf 123154631229512) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 1008898681950650408) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426865689) (lf 1117015860944093280) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244337) (lf 7674593214670058078230) (lf 3244337) (lf 3244337))) (node (node (lf 48930482233367) (lf 1117024657037197323) (lf 48930482233367) (lf 48930482233367)) (node (lf 11732696719070832541726) (lf 116553870278700) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 61029808136231) (lf 7010438362724686807048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7453277330577507614758) (lf 3318163) (lf 3318163))) (node (node (lf 1564831) (lf 1008889885857742872) (lf 1564831) (lf 1564831)) (node (lf 48933703852041) (lf 8634031089679745056822) (lf 48933703852041) (lf 48933703852041)) (node (lf 13577312605488510795824) (lf 7453151215494289850380) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819738704393715736)))) (node (node (node (node (lf 1106053) (lf 1116976279800709144) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 1008889886260592664) (lf 2885984291) (lf 2885984291)) (node (lf 8043708269824413548682) (lf 9150639002936354357302) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 7969687071156861091852) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 136347495268363) (lf 1269899) (lf 1269899)) (node (lf 58827831894059) (lf 1053958868151468060) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 8634031101774372962380) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 1144026463994478603) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 8265096200508301541416) (lf 12282388627) (lf 12282388627)) (node (lf 14698569931) (lf 936825696562053132) (lf 14698569931) (lf 14698569931)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 119307280490633) (lf 7527028270378879615000) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033746499) (lf 119853613269036) (lf 5033746499) (lf 5033746499)) (node (lf 130857656139978) (lf 6125057697579801018376) (lf 130857656139978) (lf 130857656139978)) (node (lf 3408241) (lf 7969885246033140170794) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1409359877) (lf 116557292929052) (lf 1409359877) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 92362869375004) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 114362968260804) (lf 1080976068271767610) (lf 114362968260804) (lf 114362968260804)) (node (lf 974903) (lf 7305658327697637818380) (lf 974903) (lf 974903))) (node (node (lf 385041) (lf 1053942375476805643) (lf 385041) (lf 385041)) (node (lf 59926672416805) (lf 1144046255204073500) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311307530437) (lf 9372062994310682837068) (lf 119311307530437) (lf 119311307530437)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773))) (node (node (lf 5704491029) (lf 1117012562409111559) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322663) (lf 9371954888128416448552) (lf 135802505322663) (lf 135802505322663)) (node (lf 139652608147614) (lf 5460866824533992112136) (lf 139652608147614) (lf 139652608147614)) (node (lf 3375437) (lf 7674728324857902694426) (lf 3375437) (lf 3375437))) (node (node (lf 86871821664394) (lf 83569729175576) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289283) (lf 100060390441014) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897071) (lf 7453277314084833198088) (lf 62129856897071) (lf 62129856897071)) (node (lf 3187075) (lf 7969885260326791331908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 92368305455144) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 131948911886364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893198023) (lf 1144042956669141050) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884832141422) (lf 6124994653782087483412) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1695879) (lf 128652189450298) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 7527091329569755938856) (lf 11879702699) (lf 11879702699)) (node (lf 5973385289) (lf 8855446081551400173658) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 7305604289999667413014) (lf 3326247) (lf 3326247))) (node (node (lf 100615985504407) (lf 131948912361483) (lf 100615985504407) (lf 100615985504407)) (node (lf 1405189058061467672) (lf 1008906378532012076) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1925347) (lf 6493920521460625080328) (lf 1925347) (lf 1925347)) (node (lf 3424599) (lf 7969786163542802956324) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 83567716024344) (lf 2080595991) (lf 2080595991)) (node (lf 13356253318) (lf 1144014369366540342) (lf 13356253318) (lf 13356253318)) (node (lf 1144046262788374734) (lf 7969930263337716285448) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 9060286475))) (node (node (node (lf 79791760605864921497911300) (lf 1144006673658003496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 136347495383068) (lf 97318121824421) (lf 97318121824421)) (node (lf 101553310987325458780586000) (lf 1080983764853276744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 7674539170375017906196) (lf 3318163) (lf 3318163))) (node (node (lf 10805715085) (lf 131948912115719) (lf 10805715085) (lf 10805715085)) (node (lf 62125695639569) (lf 1144006672785031208) (lf 62125695639569) (lf 62125695639569)) (node (lf 103972048137830297449857048) (lf 9371999954911015813216) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3391797) (lf 7305703369191469744150) (lf 3391797) (lf 3391797))) (node (node (lf 18143619751945) (lf 1144050654123114616) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292335) (lf 131948912115756) (lf 12819292335) (lf 12819292335)) (node (lf 13208400242012120989734) (lf 7674521149379438624776) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473761) (lf 7305766428382346068006) (lf 3473761) (lf 3473761))) (node (node (lf 10625473221738958618640) (lf 1116976278525247512) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12101460473106039078920) (lf 8265123229802647207990) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175194289) (lf 5682272791614206427148) (lf 16175194289) (lf 16175194289)) (lf 83572212432920))))) (node (node (node (node (node (lf 155653) (lf 954846693215076376) (lf 155653) (lf 155653)) (node (lf 10625756950164750401552) (lf 9150503878454858579992) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 99739700883462732043010058) (lf 9371927874227233570870) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947))) (node (node (lf 6198790635083801870468) (lf 9060286508) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 131948912115740) (lf 11342766217) (lf 11342766217)) (node (lf 132506252353743) (lf 1144037459110920264) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211529) (lf 6272613642368306118676) (lf 3211529) (lf 3211529))) (node (node (lf 14026940553) (lf 136347495497739) (lf 14026940553) (lf 14026940553)) (node (lf 16174686383) (lf 1053934678895558696) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007636) (lf 1117021358502264934) (lf 136354476007636) (lf 136354476007636)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035))) (node (node (lf 48930482233353) (lf 83567715778584) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551833775) (lf 1008918473160097836) (lf 140200551833775) (lf 140200551833775)) (node (lf 16644964520) (lf 6272586614173472079880) (lf 16644964520) (lf 16644964520)) (node (lf 3424615) (lf 7969876236634862157862) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204359) (lf 2953019403) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1080947480969658392) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 112155286896698) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 6493974566855176880140) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 42334217674757) (lf 100064618414134) (lf 42334217674757) (lf 42334217674757)) (node (lf 95668988559498) (lf 123152148201500) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 8855419052257054507084) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 7969741118750436147220) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 1008922874092453972) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9371900844932887904296) (lf 1499191) (lf 1499191)) (node (lf 17114603739) (lf 792721503602212896) (lf 17114603739) (lf 17114603739)) (node (lf 3227975) (lf 6272631660065350516762) (lf 3227975) (lf 3227975))) (node (node (lf 972865490711134344) (lf 8633832914803465977880) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13624729795) (lf 1080987063388209196) (lf 13624729795) (lf 13624729795)) (node (lf 7584194667) (lf 7969732104954111623176) (lf 7584194667) (lf 7584194667)) (node (lf 3391859) (lf 7969876242132420296752) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630618117) (lf 123154631229468) (lf 4630618117) (lf 4630618117)) (node (lf 56627600613411) (lf 1008898681950502940) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 1144030862041055290) (lf 1695823) (lf 1695823)) (node (lf 2039929) (lf 7969759128750899150860) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 918826688060948520) (lf 1433647) (lf 1433647)) (node (lf 118761551708308) (lf 9371954912317672259668) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211553) (lf 8781541973183208931348) (lf 3211553) (lf 3211553))) (node (node (lf 83572884127876) (lf 123154631278688) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974220161174) (lf 8855491090059883266088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 193520556703776) (lf 6272523563778688778248) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211601) (lf 7305793446681575456800) (lf 3211601) (lf 3211601))) (node (node (lf 18143888236565) (lf 819738698957897752) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295801989) (lf 1053942375476838454) (lf 14295801989) (lf 14295801989)) (node (lf 69826438291503) (lf 7674701293364533772296) (lf 69826438291503) (lf 69826438291503)) (node (lf 3441021) (lf 7674755370644922777670) (lf 3441021) (lf 3441021)))) (node (node (node (lf 581639) (lf 1008898681950502923) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 954863182198259740) (lf 1384489) (lf 1384489)) (node (lf 1958095) (lf 112157031759944) (lf 1958095) (lf 1958095)) (node (lf 17114783983) (lf 7453160227091591118868) (lf 17114783983) (lf 17114783983))) (node (node (lf 1187857) (lf 139646432919563) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 8633895973994342301736) (lf 12819226795) (lf 12819226795)) (node (lf 6510288921) (lf 8855491117547673960538) (lf 6510288921) (lf 6510288921)) (node (lf 3326251) (lf 6272631657866327261206) (lf 3326251) (lf 3326251))) (node (node (lf 819742003734659206) (lf 139646433280011) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 1144014369366392876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859781) (lf 7969660047360073564168) (lf 1859781) (lf 1859781)) (node (lf 3293529) (lf 7969885242734605287460) (lf 3293529) (lf 3293529))) (node (node (lf 12819112095) (lf 1053925882802421784) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 8633995060882726027318) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696787118) (lf 6051198665889813790732) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 756688309341978648)))) (node (node (node (node (lf 155659) (lf 1008889885857349643) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 8634031073187070640152) (lf 10805780625) (lf 10805780625)) (node (lf 120410416455883) (lf 9150593966940080570422) (lf 120410416455883) (lf 120410416455883)) (node (lf 1007699) (lf 6125012663782550487052) (lf 1007699) (lf 1007699))) (node (node (lf 756688309946753158) (lf 123151745122315) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879653513) (lf 112157031759900) (lf 11879653513) (lf 11879653513)) (node (lf 132506252353681) (lf 139646433280072) (lf 132506252353681) (lf 132506252353681)) (node (lf 3326217) (lf 7305631310497920057364) (lf 3326217) (lf 3326217))) (node (node (lf 7674638256168252833928) (lf 954875280517398604) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 7822338313941447966760) (lf 16174686353) (lf 16174686353)) (node (lf 1117015867454554264) (lf 9150666053121420951658) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3506491) (lf 7674755344256643710998) (lf 3506491) (lf 3506491))) (node (node (lf 84122774184073) (lf 1080947480969052184) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564833) (lf 1117004865827602476) (lf 1564833) (lf 1564833)) (node (lf 109412288176133265261609034) (lf 7969687068957837836296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457387) (lf 7969930279830390702118) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597579) (lf 100064886702108) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 9150638986443679940632) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 6845694010) (lf 44535388872717) (lf 44535388872717)) (node (lf 991351) (lf 7674566187574735667212) (lf 991351) (lf 991351))) (node (node (lf 81000834017446539126980612) (lf 954863185889493046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 128649974824988) (lf 26941055131685) (lf 26941055131685)) (node (lf 981901281160872082) (lf 9371954907919625748556) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227927) (lf 7674611227969055965204) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 1117009263874179083) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 8855419032465845207080) (lf 34638307680295) (lf 34638307680295)) (node (lf 17114554575) (lf 792724802137096230) (lf 17114554575) (lf 17114554575)) (node (lf 3424585) (lf 7305658335394219212826) (lf 3424585) (lf 3424585))) (node (node (lf 32437539397651) (lf 819738698689380376) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 136347495743532) (lf 15235375299) (lf 15235375299)) (node (lf 7584194605) (lf 7305658325498614562824) (lf 7584194605) (lf 7584194605)) (node (lf 3252619) (lf 7305793463174249873470) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 136348770959388) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1116985074618007580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 1144034160575987770) (lf 5302214727) (lf 5302214727)) (node (lf 1040507) (lf 7453376395475658784780) (lf 1040507) (lf 1040507))) (node (node (lf 1433745) (lf 116553870163979) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 92365822197800) (lf 7449485359) (lf 7449485359)) (node (lf 1540295949653000262) (lf 1144030862041202772) (lf 1540295949653000262) (lf 1540295949653000262)) (node (lf 3326241) (lf 8781587009179482718228) (lf 3326241) (lf 3326241))) (node (node (lf 116558232961156) (lf 1117015860944044039) (lf 116558232961156) (lf 116558232961156)) (node (lf 450601) (lf 9372026945722454507560) (lf 450601) (lf 450601)) (node (lf 15101206689) (lf 7453115184498247565320) (lf 15101206689) (lf 15101206689)) (node (lf 3391829) (lf 6494001601647080685604) (lf 3391829) (lf 3391829))) (node (node (lf 1279039888305635348) (lf 8043600154838469885976) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5302198343) (lf 954863182198407222) (lf 5302198343) (lf 5302198343)) (node (lf 140203907735787) (lf 7674728314962298044424) (lf 140203907735787) (lf 140203907735787)) (node (lf 3359103) (lf 8781623070961850581072) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1630343) (lf 92368305700904) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 1080963973643681820) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1144026463994478664) (lf 62128917192783) (lf 62128917192783)) (node (lf 140204243271870) (lf 6051225691885624573972) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214731785) (lf 116557561364552) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 92363809046568) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332425) (lf 9372026973210245202010) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 8781388851895389683734) (lf 3457325) (lf 3457325))) (node (node (lf 1677910037) (lf 1144042956669141003) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 131948912001068) (lf 69823216705591) (lf 69823216705591)) (node (lf 15168209060) (lf 6124994647185017716744) (lf 15168209060) (lf 15168209060)) (node (lf 3473755) (lf 7010528451209908797478) (lf 3473755) (lf 3473755))) (node (node (lf 1302683) (lf 918817891968155672) (lf 1302683) (lf 1302683)) (node (lf 48933703852101) (lf 8043735279319965663286) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129722499121) (lf 7010429357724455305228) (lf 62129722499121) (lf 62129722499121)) (lf 83572212203544)))) (node (node (node (node (lf 548883) (lf 1116976278524854279) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 8265123213309972791320) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 129207314784459) (lf 1116992771199909942) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 7231817308207136849932) (lf 679987) (lf 679987))) (node (node (lf 352267) (lf 128652189450284) (lf 352267) (lf 352267)) (node (lf 32438747504683) (lf 981901273039798300) (lf 32438747504683) (lf 32438747504683)) (node (lf 8855446076609906966672) (lf 1117024657037197384) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260685) (lf 6272631656766815633428) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1117004865827602439) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 8855355982071061905448) (lf 483379) (lf 483379)) (node (lf 1558312547387064346) (lf 747672313188892680) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3277119) (lf 6125039693076896153626) (lf 3277119) (lf 3277119))) (node (node (lf 119307280507017) (lf 6715371531134182948888) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 1080980466318344236) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 7674566185375712411656) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 7305793452179133595690) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 4832067595) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020202019) (lf 9372062965723380514840) (lf 3020202019) (lf 3020202019)) (node (lf 12249124497688531337228) (lf 139646433034298) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523800631) (lf 7969732107153134878732) (lf 8523800631) (lf 8523800631))) (node (node (lf 112159850864778) (lf 100064618659894) (lf 112159850864778) (lf 112159850864778)) (node (lf 59926403964965) (lf 1080992560946429980) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544182333624451366932) (lf 8855491109851092566092) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277083) (lf 7674638249566820237332) (lf 3277083) (lf 3277083))) (node (node (lf 46731190542357) (lf 1008926172627337306) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 8634085125178692206632) (lf 105015642841239) (lf 105015642841239)) (node (lf 139653010899102) (lf 972886379418288198) (lf 139653010899102) (lf 139653010899102)) (node (lf 3195211) (lf 7305703371390492999706) (lf 3195211) (lf 3195211))) (node (node (lf 85232590831888008332066826) (lf 954846689523761176) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1117024657037197356) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574827) (lf 7305676339897124077576) (lf 69826572574827) (lf 69826572574827)) (node (lf 3449251) (lf 7969885257028256448574) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 819747494782369803) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196643) (lf 112155286667292) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027448519) (lf 136347495743546) (lf 14027448519) (lf 14027448519)) (node (lf 1007725) (lf 8781559983183671934988) (lf 1007725) (lf 1007725))) (node (node (lf 1695883) (lf 123154631229498) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1144006672784916520) (lf 4228243495) (lf 4228243495)) (node (lf 1540295949250248726) (lf 9150666041026793046100) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3227943) (lf 6125012669280108625942) (lf 3227943) (lf 3227943))) (node (node (lf 3691192343) (lf 1144037459110920203) (lf 3691192343) (lf 3691192343)) (node (lf 335897) (lf 918834384642424876) (lf 335897) (lf 335897)) (node (lf 7181492323) (lf 5903624711100845686792) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 7305676355290286866468) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 8855256894083166552088) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 1053942375476953142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735727) (lf 7969885227341442498568) (lf 140203907735727) (lf 140203907735727)) (lf 3473791))) (node (node (node (lf 40134926082057) (lf 1080956278874701864) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 116553870163996) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 1080980466318344264) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907))) (node (node (lf 5436088337) (lf 9060532296) (lf 5436088337) (lf 5436088337)) (node (lf 26941055115281) (lf 92365822312488) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769417) (lf 1144037459110969440) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260721) (lf 8781397859094644441110) (lf 3260721) (lf 3260721))) (node (node (lf 1677910025) (lf 1117024658312331376) (lf 1677910025) (lf 1677910025)) (node (lf 11732696719070832476190) (lf 123151745351724) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13208400242012121219142) (lf 7231799291609604079624) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375457) (lf 7674638259462424887334) (lf 3375457) (lf 3375457))) (node (node (lf 1318945) (lf 83569729404952) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095364) (lf 8855392018564662329398) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1657386792661942320) (lf 7674512144379207122956) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 83566776221707)))) (node (node (node (node (lf 1138821) (lf 1143997877296545816) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 8855446045267516456984) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 9371999931821271629878) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023603) (lf 8781343810401557757964) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 136348770959404) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 1080980466318344220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 696403) (lf 8855392030659290234956) (lf 696403) (lf 696403)) (node (lf 3244303) (lf 7969732111551181389844) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 1144026464867303500) (lf 12013707411) (lf 12013707411)) (node (lf 100067571941522) (lf 954855486825070632) (lf 100067571941522) (lf 100067571941522)) (node (lf 14698569883) (lf 891794098334777364) (lf 14698569883) (lf 14698569883)) (node (lf 3178821) (lf 7231844337501482516506) (lf 3178821) (lf 3178821))) (node (node (lf 119307817394313) (lf 7822176175558769311768) (lf 119307817394313) (lf 119307817394313)) (node (lf 13356277955) (lf 1053962166686400556) (lf 13356277955) (lf 13356277955)) (node (lf 130857656139946) (lf 6272631650169745866760) (lf 130857656139946) (lf 130857656139946)) (node (lf 3457393) (lf 8781541985277836836906) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483101701) (lf 116557561364508) (lf 2483101701) (lf 2483101701)) (node (lf 11342749859) (lf 92363808899100) (lf 11342749859) (lf 11342749859)) (node (lf 936861435992506508) (lf 1117004865827602490) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114800375) (lf 7674593209172499939340) (lf 17114800375) (lf 17114800375))) (node (node (lf 647185) (lf 1053942377691824182) (lf 647185) (lf 647185)) (node (lf 59926672416781) (lf 1144050653250650140) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311307530389) (lf 8855419056655101018196) (lf 119311307530389) (lf 119311307530389)) (node (lf 3440925) (lf 7969876226739257507860) (lf 3440925) (lf 3440925))) (node (node (lf 5704425477) (lf 1117012562409111563) (lf 5704425477) (lf 5704425477)) (node (lf 135802505322647) (lf 1053934678895804456) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 5534653800828964536328) (lf 1843297) (lf 1843297)) (node (lf 3440973) (lf 7674737332057157451802) (lf 3440973) (lf 3440973))) (node (node (lf 981871590588432522) (lf 1053925882802307096) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13758931139) (lf 954863182198292534) (lf 13758931139) (lf 13758931139)) (node (lf 69826572574799) (lf 7674638242969750470664) (lf 69826572574799) (lf 69826572574799)) (node (lf 3219847) (lf 8781541999571487998020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7231862348606289805445) (lf 954855485616750603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 783718705347707014) (lf 136347495268380) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1695947) (lf 1117024657037197370) (lf 1695947) (lf 1695947)) (node (lf 14093884496544902529086) (lf 6272568606372032331796) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433759) (lf 131948912001035) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 7822239234749645635624) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 9150593986731289870426) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 7674539171474529533974) (lf 3162411) (lf 3162411))) (node (node (lf 6715326495144419672198) (lf 136347495743495) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 100062403674156) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859779) (lf 7231790284410349322248) (lf 1859779) (lf 1859779)) (node (lf 3473751) (lf 7305793448880598712356) (lf 3473751) (lf 3473751))) (node (node (lf 4228112411) (lf 918817891968040984) (lf 4228112411) (lf 4228112411)) (node (lf 13826056326) (lf 7822338321638029361206) (lf 13826056326) (lf 13826056326)) (node (lf 1144046262788374702) (lf 8781623031379431981064) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 83571943637016))) (node (node (node (lf 79791760605869320014209030) (lf 100059182366731) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 139646432919580) (lf 92919941079177) (lf 92919941079177)) (node (lf 101553901283135817486237712) (lf 1117012562409111624) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3350935) (lf 7969687075554907602964) (lf 3350935) (lf 3350935))) (node (node (lf 11879456909) (lf 131948912115723) (lf 11879456909) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 918826688061177896) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930389) (lf 9150666047623862812768) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424565) (lf 7969786155846221561878) (lf 3424565) (lf 3424565))) (node (node (lf 2214797333) (lf 756688302966538264) (lf 2214797333) (lf 2214797333)) (node (lf 12819292319) (lf 136347495497772) (lf 12819292319) (lf 12819292319)) (node (lf 2040049) (lf 7969669054559328321544) (lf 2040049) (lf 2040049)) (node (lf 3490145) (lf 7674701309857208188966) (lf 3490145) (lf 3490145))) (node (node (lf 87046200935750735069642768) (lf 1143997876692123672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 981884781170737206) (lf 1663051) (lf 1663051)) (node (lf 132507191877809) (lf 5903633720499123699724) (lf 132507191877809) (lf 132507191877809)) (lf 918817891967762443))))) (node (node (node (node (node (lf 286725) (lf 981868287690473483) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 9371864807339775852568) (lf 10805829785) (lf 10805829785)) (node (lf 99740291179273090748661770) (lf 1008906378935009334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 7674521151578461880332) (lf 974931) (lf 974931))) (node (node (lf 684626317392527492) (lf 9328721964) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318121808009) (lf 136347495497756) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 128649974825032) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227913) (lf 6493974571253223391252) (lf 3227913) (lf 3227913))) (node (node (lf 11879587985) (lf 136348770959432) (lf 11879587985) (lf 11879587985)) (node (lf 11879653521) (lf 1080956277062434856) (lf 11879653521) (lf 11879653521)) (node (lf 123159866671256) (lf 1117024657037197414) (lf 123159866671256) (lf 123159866671256)) (node (lf 3391803) (lf 8781532967083465801750) (lf 3391803) (lf 3391803))) (node (node (lf 5972959257) (lf 981868287690506264) (lf 5972959257) (lf 5972959257)) (node (lf 140200551833759) (lf 112157031759916) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925227) (lf 6493947543058389352456) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 7674737338654227218470) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335431) (lf 9328492572) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1116976278525493272) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 116553870278714) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 7010483400919983849484) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 100064886849590) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053937981793255562) (lf 1080987063388209180) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 9150566957436944203852) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 8781397857995132813332) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 1053958868151468043) (lf 12013756563) (lf 12013756563)) (node (lf 4228309031) (lf 8265123222106065813544) (lf 4228309031) (lf 4228309031)) (node (lf 15101288607) (lf 891800695404544032) (lf 15101288607) (lf 15101288607)) (node (lf 3293511) (lf 6493992588950267789338) (lf 3293511) (lf 3293511))) (node (node (lf 972865490711117960) (lf 8855193843688383250456) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14161600707) (lf 1117015860944044076) (lf 14161600707) (lf 14161600707)) (node (lf 7315742797) (lf 6494001586253917896712) (lf 7315742797) (lf 7315742797)) (node (lf 3424627) (lf 7674737344151785357360) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630683653) (lf 128652189450268) (lf 4630683653) (lf 4630683653)) (node (lf 56628540153895) (lf 92365822165020) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 1053962166686400570) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 7969786150348663422988) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 1116992772475125814) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 954855485616783400) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 1053958868151615572) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244321) (lf 7674755343157132083220) (lf 3244321) (lf 3244321))) (node (node (lf 954846693886673028) (lf 1053965465221333003) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 9150638995239772962856) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401054597152) (lf 6493884492663606050824) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244369) (lf 7674728328156437577760) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236557) (lf 819738699897421848) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 1080963973643714614) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 110621361578709332567834702) (lf 7969849198544423469064) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3473789) (lf 7969930297422576746566) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122439) (lf 1008898684836642856) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 981884780365135900) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 1053954470104891464) (lf 1712209) (lf 1712209)) (node (lf 140204310388927) (lf 7674521155976508391444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1140957193) (lf 139647305891898) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 8855256902879259574312) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 9150639022727563657306) (lf 8120901705) (lf 8120901705)) (node (lf 3375405) (lf 6493992586751244533782) (lf 3375405) (lf 3375405))) (node (node (lf 1253401) (lf 1080992562758418538) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 4832313388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859749) (lf 5682272789415183171592) (lf 1859749) (lf 1859749)) (node (lf 3359067) (lf 8781541981979301953572) (lf 3359067) (lf 3359067))) (node (node (lf 1319071) (lf 1080947480969297944) (lf 1319071) (lf 1319071)) (node (lf 48933703852103) (lf 8855355989767643299894) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974385) (lf 6124985642184786214924) (lf 1974385) (lf 1974385)) (lf 756688302966505483)))) (node (node (node (node (lf 286731) (lf 83571944243224) (lf 286731) (lf 286731)) (node (lf 123705863905425) (lf 8855392002071987912728) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206509478091) (lf 9371954895824997842998) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007667) (lf 6272586616372495335436) (lf 1007667) (lf 1007667))) (node (node (lf 1138699) (lf 123154631229484) (lf 1138699) (lf 1138699)) (node (lf 792726454291169416) (lf 1080976068271767580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069898670284) (lf 1080992560946430024) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178765) (lf 7674566191972782178324) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 112157031759883) (lf 1204243) (lf 1204243)) (node (lf 1080961229026295952) (lf 8265060171711282511912) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1794139) (lf 9372026982006338224234) (lf 1794139) (lf 1794139)) (node (lf 3522875) (lf 8781587010278994346006) (lf 3522875) (lf 3522875))) (node (node (lf 119307280507029) (lf 1116976278524887064) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819243169) (lf 1144026463994478636) (lf 12819243169) (lf 12819243169)) (node (lf 109412288176133265261609002) (lf 6125039683181291503624) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506539) (lf 7305703380186586021930) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1335443) (lf 3892543499) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 9371999915328597213208) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531386436) (lf 128649974579258) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147447) (lf 7969714092754625363980) (lf 8121147447) (lf 8121147447))) (node (node (lf 112709673787525) (lf 981884783653765174) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941055131661) (lf 131948912361500) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 1080976068271980620) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 7969759133148945661972) (lf 3277079) (lf 3277079))) (node (node (lf 1946329107) (lf 1117009265149542484) (lf 1946329107) (lf 1946329107)) (node (lf 34638307581975) (lf 9150566937645734903848) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114554527) (lf 936839990213214246) (lf 17114554527) (lf 17114554527)) (node (lf 3457353) (lf 7453232287984164061210) (lf 3457353) (lf 3457353))) (node (node (lf 50031738724379) (lf 83566776385560) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1080992560946429996) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315497005) (lf 7674593206973476683784) (lf 7315497005) (lf 7315497005)) (node (lf 3375481) (lf 7674728344649111994430) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 139647305891868) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1144006672784883740) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 123152148201530) (lf 7449731147) (lf 7449731147)) (node (lf 1007723) (lf 7674737324360576057356) (lf 1007723) (lf 1007723))) (node (node (lf 1695889) (lf 116557561364538) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1053934678895329320) (lf 3154468903) (lf 3154468903)) (node (lf 1540295949653000214) (lf 8855491114249139077204) (lf 1540295949653000214) (lf 1540295949653000214)) (node (lf 3227941) (lf 8781623037976501747732) (lf 3227941) (lf 3227941))) (node (node (lf 116558434312324) (lf 1117015861950873696) (lf 116558434312324) (lf 116558434312324)) (node (lf 450585) (lf 9372062974519473537064) (lf 450585) (lf 450585)) (node (lf 123709622460577) (lf 7674476113383164837896) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424597) (lf 7305658340891777351716) (lf 3424597) (lf 3424597))) (node (node (lf 1279038238836817932) (lf 8264961083723387158552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630151028807) (lf 981884780365283382) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192090831) (lf 7969876220142187741192) (lf 132507192090831) (lf 132507192090831)) (lf 3383707))) (node (node (node (lf 1122313) (lf 1053934681110429736) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1116992771199516700) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 1008922871206674504) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162371) (lf 6125012668180596998164) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 119856096297032) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 918826688061063208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769429) (lf 9372063002007264231514) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 6494001593950499291158) (lf 3178801) (lf 3178801))) (node (node (lf 18143619768329) (lf 1144042957541720170) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705567) (lf 136347495383084) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029808365607) (lf 6272568599774962565128) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490139) (lf 7674611237864660615206) (lf 3490139) (lf 3490139))) (node (node (lf 12819095703) (lf 954846689523990552) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 8265096208204882935862) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792662171728) (lf 7231790286609372577804) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 819738704125280280)))) (node (node (node (node (lf 548899) (lf 1116976279532273688) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 8855419023669752184856) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 1144014369366786102) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651140118577370775602) (lf 7305604284502109274124) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 614411) (lf 131950724382764) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 1008922871206674460) (lf 32438613270563) (lf 32438613270563)) (node (lf 1080987069898670224) (lf 1144046255204073544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 3422740499) (lf 1117004865827602443) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 9150503887250951602216) (lf 3959873587) (lf 3959873587)) (node (lf 1558312547386998810) (lf 972852294557827080) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309887) (lf 6272613645666841002010) (lf 3309887) (lf 3309887))) (node (node (lf 88520954912905) (lf 756688304174596120) (lf 88520954912905) (lf 88520954912905)) (node (lf 4765294659) (lf 1117009263874179116) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 7969714090555602108424) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 7674728333653995716650) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 9328721948) (lf 1089541) (lf 1089541)) (node (lf 3020234789) (lf 92361929850908) (lf 3020234789) (lf 3020234789)) (node (lf 114912724082885) (lf 981896874993221690) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 8781388846397831544844) (lf 974951) (lf 974951))) (node (node (lf 112159649513604) (lf 100062403674123) (lf 112159649513604) (lf 112159649513604)) (node (lf 59926403964941) (lf 1117021358502264860) (lf 59926403964941) (lf 59926403964941)) (node (lf 1531270608053633044) (lf 9150639015030982262860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293467) (lf 7969786154746709934100) (lf 3293467) (lf 3293467))) (node (node (lf 5704458261) (lf 119853613269003) (lf 5704458261) (lf 5704458261)) (node (lf 100617327796375) (lf 8855446054063609479208) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465285836958) (lf 972891876976427088) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3244363) (lf 7969786158045244817434) (lf 3244363) (lf 3244363))) (node (node (lf 85232590957989897410068490) (lf 981868287690637336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 42336097181701) (lf 1144046255204073516) (lf 42336097181701) (lf 42336097181701)) (node (lf 62129856929871) (lf 7231916385199915925512) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473785) (lf 7969930293024530235454) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 92368305340456) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707747) (lf 116553870049308) (lf 100616656707747) (lf 100616656707747)) (node (lf 1712335) (lf 1080992560946430010) (lf 1712335) (lf 1712335)) (node (lf 25502367852) (lf 5682272796012252938260) (lf 25502367852) (lf 25502367852))) (node (node (lf 1302663) (lf 6845579275) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 819747495050919976) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 9372026969911710318676) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 6272586621870053474326) (lf 3260711) (lf 3260711))) (node (node (lf 84022336846697872777953286) (lf 128649974824971) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 991273) (lf 954863182198259756) (lf 991273) (lf 991273)) (node (lf 6913024067) (lf 6051198663690790535176) (lf 6913024067) (lf 6913024067)) (node (lf 3359063) (lf 7969759141945038684196) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 9150404799263056248856) (lf 2214846487) (lf 2214846487)) (node (lf 113263053914246) (lf 1080963973643829302) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773485263) (lf 8781541966586139164680) (lf 140203773485263) (lf 140203773485263)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 1116985075625295912) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2751766537) (lf 119852807700508) (lf 2751766537) (lf 2751766537)) (node (lf 53331750363153) (lf 1117009263874179144) (lf 53331750363153) (lf 53331750363153)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619))) (node (node (lf 5436219409) (lf 6845693963) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 1053934678895444008) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287234073) (lf 8855491120846208843872) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 6494019608349008805910) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346057) (lf 1144046255204073483) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732696719070564040734) (lf 6845693996) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13208400242012121219110) (lf 7305586267904576503816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 7969786164642314584102) (lf 3408225) (lf 3408225))) (node (node (lf 53328528777241) (lf 1053925882802536472) (lf 53328528777241) (lf 53328528777241)) (node (lf 12101460469257547055112) (lf 9150539923744552026166) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1657386792527724592) (lf 7969660049559096819724) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 83572212318232)))) (node (node (node (node (lf 1204357) (lf 1143997877564981272) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 9150593950447406153752) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478226456714) (lf 9150666024534118629430) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 6051252709085342334988) (lf 1859795) (lf 1859795))) (node (node (lf 1663115) (lf 139647305891884) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1117009263874179100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 8781388850795878055956) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 981901273039798283) (lf 14161191059) (lf 14161191059)) (node (lf 417813) (lf 8634031081983163662376) (lf 417813) (lf 417813)) (node (lf 14698504347) (lf 936830094608564244) (lf 14698504347) (lf 14698504347)) (node (lf 3195205) (lf 7305631313796454940698) (lf 3195205) (lf 3195205))) (node (node (lf 720660063086346376) (lf 8043537104443686584344) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624713411) (lf 1080983764853276716) (lf 13624713411) (lf 13624713411)) (node (lf 130857655943338) (lf 6493992579054663139336) (lf 130857655943338) (lf 130857655943338)) (node (lf 3482023) (lf 8781587021274110623786) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 119852807454731) (lf 4630585349) (lf 4630585349)) (node (lf 11342749829) (lf 918826688060915740) (lf 11342749829) (lf 11342749829)) (node (lf 114362968260748) (lf 116555078336570) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130743) (lf 7010528436916257636364) (lf 16712130743) (lf 16712130743))) (node (node (lf 385055) (lf 1080963973643681799) (lf 385055) (lf 385055)) (node (lf 11068532859376786292772) (lf 819747494782402600) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490077) (lf 7453376399873705295892) (lf 3490077) (lf 3490077))) (node (node (lf 83418980732527781374738436) (lf 1117012563684425818) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 1080956277062680616) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287299617) (lf 5682227753418909384712) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 8781541976481743814682) (lf 3457357) (lf 3457357))) (node (node (lf 119857371897994) (lf 1080947480969183256) (lf 119857371897994) (lf 119857371897994)) (node (lf 14295802051) (lf 981884780365168694) (lf 14295802051) (lf 14295802051)) (node (lf 69826572574767) (lf 7969786148149640167432) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375485) (lf 7969903274725300846660) (lf 3375485) (lf 3375485)))) (node (node (node (lf 73735) (lf 954855489308098600) (lf 73735) (lf 73735)) (node (lf 819747502366670982) (lf 100059450884124) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 16040714443) (lf 1144046255204073530) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884832141374) (lf 6493929535256949604372) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1695903) (lf 131950724382778) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8043600163634562908200) (lf 12819243183) (lf 12819243183)) (node (lf 5973385241) (lf 9371954915616207143002) (lf 5973385241) (lf 5973385241)) (node (lf 3195179) (lf 7969687076654419230742) (lf 3195179) (lf 3195179))) (node (node (lf 711652314142883974) (lf 136348502524006) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 1053942375476805676) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859747) (lf 7305577260705321746440) (lf 1859747) (lf 1859747)) (node (lf 3490135) (lf 7674728330355460833316) (lf 3490135) (lf 3490135))) (node (node (lf 4228112407) (lf 954846689523875864) (lf 4228112407) (lf 4228112407)) (node (lf 113263053914246) (lf 8043699250522946633782) (lf 113263053914246) (lf 113263053914246)) (node (lf 1080995317913600174) (lf 5534689831825006821388) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 83564762955787))) (node (node (node (lf 84122371432581) (lf 100064886702124) (lf 84122371432581) (lf 84122371432581)) (node (lf 11342766245) (lf 112155286896668) (lf 11342766245) (lf 11342766245)) (node (lf 101553901350691461298454544) (lf 123152148201544) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3482023) (lf 8781343814799604269076) (lf 3482023) (lf 3482023))) (node (node (lf 14026940557) (lf 131950724382792) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 954855485617012776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622493337) (lf 9372026976508780085344) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522869) (lf 7674701301061115166742) (lf 3522869) (lf 3522869))) (node (node (lf 1677893641) (lf 83565836730392) (lf 1677893641) (lf 1677893641)) (node (lf 17114325175) (lf 139646433034284) (lf 17114325175) (lf 17114325175)) (node (lf 1974441) (lf 8781325793804024987656) (lf 1974441) (lf 1974441)) (node (lf 3514795) (lf 8781505954281794551846) (lf 3514795) (lf 3514795))) (node (node (lf 10625756950164884652056) (lf 8265060162915189489688) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 50033081294923) (lf 8634058111277509328950) (lf 50033081294923) (lf 50033081294923)) (node (lf 16174948529) (lf 6051207673089068548108) (lf 16174948529) (lf 16174948529)) (lf 918817896196046872))))) (node (node (node (node (node (lf 548869) (lf 981868290979348504) (lf 548869) (lf 548869)) (node (lf 123705863954585) (lf 8043735262827291246616) (lf 123705863954585) (lf 123705863954585)) (node (lf 99740291233317385788735498) (lf 8634085132875273601078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 8781325796003048243212) (lf 974899) (lf 974899))) (node (node (lf 756683911430455428) (lf 112159514787884) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879653541) (lf 139646433034268) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556881) (lf 131948912361544) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260681) (lf 7010483405318030360596) (lf 3260681) (lf 3260681))) (node (node (lf 14027071633) (lf 139647037456456) (lf 14027071633) (lf 14027071633)) (node (lf 16174686377) (lf 1116985074618269736) (lf 16174686377) (lf 16174686377)) (node (lf 136354006204568) (lf 1144046255204073574) (lf 136354006204568) (lf 136354006204568)) (node (lf 3440955) (lf 7674737329858134196246) (lf 3440955) (lf 3440955))) (node (node (lf 5972893705) (lf 83569729044504) (lf 5972893705) (lf 5972893705)) (node (lf 1144019320927797406) (lf 1053954470104891436) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61030211084363) (lf 7010456377123196321800) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 7969885243834116915238) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1204363) (lf 100064618266652) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 1143997876692369432) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 119852807815226) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 7231844329804901122060) (lf 8523817079) (lf 8523817079))) (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128654538793098) (lf 1117015860944044060) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698569923) (lf 8855446073854818779212) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 6494019607249497178132) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 1053958870366240852) (lf 14161240211) (lf 14161240211)) (node (lf 4228309015) (lf 981877084589342760) (lf 4228309015) (lf 4228309015)) (node (lf 17114603727) (lf 936836691678330912) (lf 17114603727) (lf 17114603727)) (node (lf 3342663) (lf 7305649328194964455450) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 9150341748868272947224) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 128649974825004) (lf 15235342531) (lf 15235342531)) (node (lf 7315742765) (lf 7010510420318724866056) (lf 7315742765) (lf 7315742765)) (node (lf 3473779) (lf 7969885249331675054128) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9463472261) (lf 131950724382748) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1053934678895296540) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 1080983764853276730) (lf 5436465223) (lf 5436465223)) (node (lf 16712130777) (lf 7674728317161321299980) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187975) (lf 4832313355) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 981877083783659560) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 1080980466318491732) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277089) (lf 7969903248337021779988) (lf 3277089) (lf 3277089))) (node (node (lf 116558434312338) (lf 1053965467436007520) (lf 116558434312338) (lf 116558434312338)) (node (lf 1107989974220062870) (lf 9371999924124690235432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272273) (lf 7231754255613330292744) (lf 15101272273) (lf 15101272273)) (node (lf 3342673) (lf 7674737335355692335136) (lf 3342673) (lf 3342673))) (node (node (lf 15944730714125) (lf 7527091320773662916632) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1116992771199549494) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 7305793433487435923464) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506557) (lf 8781587036667273412678) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1237127) (lf 92368037265448) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 1008906378532012060) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412361) (lf 1080976068271767624) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783935) (lf 7969669061156398088212) (lf 17114783935) (lf 17114783935))) (node (node (lf 2214731789) (lf 112159514787912) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 9150404808059149271080) (lf 12819226791) (lf 12819226791)) (node (lf 5973286937) (lf 9371999951612480929882) (lf 5973286937) (lf 5973286937)) (node (lf 3391789) (lf 7305649325995941199894) (lf 3391789) (lf 3391789))) (node (node (lf 18143619768341) (lf 1117021358502264843) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564735) (lf 112155286781996) (lf 1564735) (lf 1564735)) (node (lf 15235326117) (lf 5903633718300100444168) (lf 15235326117) (lf 15235326117)) (node (lf 3391835) (lf 7969930278730879074340) (lf 3391835) (lf 3391835))) (node (node (lf 10671579287) (lf 1116976278525132824) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 9150503894947532996662) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856946257) (lf 6272559594774731063308) (lf 62129856946257) (lf 62129856946257)) (lf 756688309610414104)))) (node (node (node (node (lf 548875) (lf 1053925885017407512) (lf 548875) (lf 548875)) (node (lf 15100813465) (lf 9150539907251877609496) (lf 15100813465) (lf 15100813465)) (node (lf 120410282221763) (lf 1053942375477198902) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 6493947545257412608012) (lf 811091) (lf 811091))) (node (node (lf 106507) (lf 6845464587) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 1117004865827602460) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 1117021358502264904) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 7969714097152671875092) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1053954472319729740) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 918826689806041128) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 9372063010803357253738) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162431) (lf 8781623039076013375510) (lf 3162431) (lf 3162431))) (node (node (lf 88520954929289) (lf 1143997876691763224) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450145) (lf 1008922871206674476) (lf 1450145) (lf 1450145)) (node (lf 109412288176133265261412394) (lf 7231844327605877866504) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539307) (lf 7969786166841337839658) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597587) (lf 9328607260) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 9150666008041444212760) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386380) (lf 131948912115770) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523800679) (lf 6272631652368769122316) (lf 8523800679) (lf 8523800679))) (node (node (lf 79174300680324) (lf 1008906381149601846) (lf 79174300680324) (lf 79174300680324)) (node (lf 59926672416811) (lf 136347495743516) (lf 59926672416811) (lf 59926672416811)) (node (lf 1531272257522516036) (lf 1117004865827815500) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293463) (lf 8781415872393642328084) (lf 3293463) (lf 3293463))) (node (node (lf 5704425491) (lf 1144030862041055243) (lf 5704425491) (lf 5704425491)) (node (lf 65425170161703) (lf 9371927866530652176424) (lf 65425170161703) (lf 65425170161703)) (node (lf 139653010899150) (lf 972885279906660420) (lf 139653010899150) (lf 139653010899150)) (node (lf 3490121) (lf 7305676349792728727578) (lf 3490121) (lf 3490121))) (node (node (lf 50031738740763) (lf 83567715909656) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1117021358502264876) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 7969876249829001691198) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 92368305225768) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 100059182366748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1117015860944044090) (lf 7449731143) (lf 7449731143)) (node (lf 1007707) (lf 7969885229540465754124) (lf 1007707) (lf 1007707))) (node (node (lf 1302667) (lf 119852807700491) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 1080956277062205480) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419557378146326) (lf 9150639019429028773972) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3162407) (lf 5903651740395191353366) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 1117015860944044043) (lf 1237015) (lf 1237015)) (node (lf 991287) (lf 100059450884140) (lf 991287) (lf 991287)) (node (lf 123709555343520) (lf 5534689829625983565832) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473749) (lf 7674593222366639472676) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305586188) (lf 819738701910687768) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 6912811079) (lf 1008906378532159542) (lf 6912811079) (lf 6912811079)) (node (lf 132507192090799) (lf 8781532959386884407304) (lf 132507192090799) (lf 132507192090799)) (lf 3408255))) (node (node (node (lf 22541666164741) (lf 1080956278606266408) (lf 22541666164741) (lf 22541666164741)) (node (lf 2751782921) (lf 1144014369366392860) (lf 2751782921) (lf 2751782921)) (node (lf 62127843418185) (lf 116555078336584) (lf 62127843418185) (lf 62127843418185)) (node (lf 3187075) (lf 6272586620770541846548) (lf 3187075) (lf 3187075))) (node (node (lf 5435957257) (lf 123154362794056) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 954855485616898088) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 1080987063388258400) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 7305658333195195957270) (lf 3211569) (lf 3211569))) (node (node (lf 2214797335) (lf 1117024658043895920) (lf 2214797335) (lf 2214797335)) (node (lf 11732412989545260630046) (lf 112155286896684) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 56631493189671) (lf 6493929528659879837704) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539291) (lf 7305703377987562766374) (lf 3539291) (lf 3539291))) (node (node (lf 1302679) (lf 981868287690866712) (lf 1302679) (lf 1302679)) (node (lf 48933166948361) (lf 954863183406465078) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792662171696) (lf 7305577262904345001996) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 819738698689216523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278524854283) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 9150566928849641881624) (lf 2617548835) (lf 2617548835)) (node (lf 129207314768067) (lf 8855491097756464660534) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 7674539165976971395084) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 136347495268359) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 116555078336540) (lf 58827831877675) (lf 58827831877675)) (node (lf 1080987069898653840) (lf 1144050653250650184) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 9371864816135868874792) (lf 12282388643) (lf 12282388643)) (node (lf 12765696388194831515674) (lf 666609718919331852) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3350935) (lf 6493974574551758274586) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394325) (lf 756688305114120216) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033730115) (lf 1144030862041055276) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 8781370829800298774536) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375473) (lf 7969876238833885413418) (lf 3375473) (lf 3375473)))) (node (node (node (lf 872488965) (lf 112159514787868) (lf 872488965) (lf 872488965)) (node (lf 3020201989) (lf 819747494782369820) (lf 3020201989) (lf 3020201989)) (node (lf 112713566560397) (lf 1053954470104891450) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 6272640659568023879692) (lf 7986798647) (lf 7986798647))) (node (node (lf 253969) (lf 1053942377423388726) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 1117024657037197340) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 9150666036628746534988) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3375389) (lf 7969849205141493235732) (lf 3375389) (lf 3375389))) (node (node (lf 1946329093) (lf 1053962168901124186) (lf 1946329093) (lf 1946329093)) (node (lf 105015642742935) (lf 9150593959243499175976) (lf 105015642742935) (lf 105015642742935)) (node (lf 139653010800798) (lf 1071971068778758224) (lf 139653010800798) (lf 139653010800798)) (node (lf 3342667) (lf 7969849208440028119066) (lf 3342667) (lf 3342667))) (node (node (lf 120407194820755) (lf 1008889885857513496) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953832472922519257092) (lf 1144050653250650156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69826572574823) (lf 7305703361494888349704) (lf 69826572574823) (lf 69826572574823)) (node (lf 3506553) (lf 7674737355146901635140) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 92368037019688) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 123151745122332) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040730831) (lf 1117021358502264890) (lf 16040730831) (lf 16040730831)) (node (lf 2089087) (lf 5903633724897170210836) (lf 2089087) (lf 2089087))) (node (node (lf 1433735) (lf 9328967738) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 819747495990444072) (lf 7449600047) (lf 7449600047)) (node (lf 6510288981) (lf 9372062998708729348180) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 6493947550754970746902) (lf 3309863) (lf 3309863))) (node (node (lf 100615582834835) (lf 131950455947366) (lf 100615582834835) (lf 100615582834835)) (node (lf 991257) (lf 981884780365135916) (lf 991257) (lf 991257)) (node (lf 6913024035) (lf 6272559592575707807752) (lf 6913024035) (lf 6913024035)) (node (lf 3408215) (lf 7305703376888051138596) (lf 3408215) (lf 3408215))) (node (node (lf 4228128799) (lf 9371765728147973521432) (lf 4228128799) (lf 4228128799)) (node (lf 113263053914246) (lf 1116992771199664182) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773485231) (lf 7674755336560062316552) (lf 140203773485231) (lf 140203773485231)) (lf 3539327))) (node (node (node (lf 79791760533807327459983364) (lf 1116985075893731368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670217) (lf 128649974464540) (lf 3288670217) (lf 3288670217)) (node (lf 62127843385361) (lf 1144030862041055304) (lf 62127843385361) (lf 62127843385361)) (node (lf 3260675) (lf 7305604288900155785236) (lf 3260675) (lf 3260675))) (node (node (lf 9731940489) (lf 128652189450312) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1116985074618155048) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526426767385) (lf 9150639026026098540640) (lf 66526426767385) (lf 66526426767385)) (node (lf 3375413) (lf 7010528442413815775254) (lf 3375413) (lf 3375413))) (node (node (lf 5972893719) (lf 1144050653250650123) (lf 5972893719) (lf 5972893719)) (node (lf 96114251522628260181950494) (lf 128649974579244) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400238163494748198) (lf 7453160220494521352200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440993) (lf 8781442903887011250214) (lf 3440993) (lf 3440993))) (node (node (lf 53328528777233) (lf 1080947480969412632) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101460473106039095304) (lf 9371900852629469298742) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194321) (lf 8781316788803793485836) (lf 16175194321) (lf 16175194321)) (lf 83571943997464)))) (node (node (node (node (lf 1335429) (lf 92361661317131) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 9371954879332323426328) (lf 11476967587) (lf 11476967587)) (node (lf 8634058123378647646346) (lf 9372026953419035902006) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 6125039685380314759180) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 100059450884107) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1144030862041055260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 745555) (lf 9371900864724097204300) (lf 745555) (lf 745555)) (node (lf 3293455) (lf 6494001592850987663380) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 981901276328181844) (lf 10403111059) (lf 10403111059)) (node (lf 303125) (lf 8855392010868080934952) (lf 303125) (lf 303125)) (node (lf 120410617757850) (lf 972858891627593748) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227973) (lf 7674566195271317061658) (lf 3227973) (lf 3227973))) (node (node (lf 972865490711134356) (lf 8264898033328603856920) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161584323) (lf 1117012562409111596) (lf 14161584323) (lf 14161584323)) (node (lf 129207784521898) (lf 7305649318299359805448) (lf 129207784521898) (lf 129207784521898)) (node (lf 3506545) (lf 7305793455477668479024) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409392645) (lf 119856096296988) (lf 1409392645) (lf 1409392645)) (node (lf 92370051022980) (lf 954855485616750620) (lf 92370051022980) (lf 92370051022980)) (node (lf 112713499443340) (lf 1053958868151468090) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783927) (lf 7453250294686092181516) (lf 17114783927) (lf 17114783927))) (node (node (lf 647199) (lf 1080963975187660854) (lf 647199) (lf 647199)) (node (lf 11068532859376786292748) (lf 92362869407784) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311307415701) (lf 8855446078252865290324) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522845) (lf 7674737328758622568468) (lf 3522845) (lf 3522845))) (node (node (lf 117108257235091) (lf 1144034161448697946) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 1116985074618515496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 193520556769360) (lf 5903588682303826657288) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490125) (lf 7674755346455666966554) (lf 3490125) (lf 3490125))) (node (node (lf 119857170497674) (lf 1116976278525018136) (lf 119857170497674) (lf 119857170497674)) (node (lf 14295867589) (lf 1008906378532044854) (lf 14295867589) (lf 14295867589)) (node (lf 69826438324327) (lf 7231979435594699227144) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391869) (lf 7969930296323065118788) (lf 3391869) (lf 3391869)))) (node (node (node (lf 188423) (lf 981877087072370728) (lf 188423) (lf 188423)) (node (lf 819750800968704134) (lf 100060390408220) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1695943) (lf 1144050653250650170) (lf 1695943) (lf 1695943)) (node (lf 1720444884832075838) (lf 7010438369321756573716) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1695919) (lf 136347495383051) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8264961092519480180776) (lf 16040468655) (lf 16040468655)) (node (lf 6510288969) (lf 1117012562409209946) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 7969714098252183502870) (lf 3244331) (lf 3244331))) (node (node (lf 819738705199775878) (lf 136347495743499) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11585104751532957909018) (lf 1080963973643681836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772442819) (lf 7453151213295266594824) (lf 15772442819) (lf 15772442819)) (node (lf 3227993) (lf 7969876235535350530084) (lf 3227993) (lf 3227993))) (node (node (lf 10805829787) (lf 981868287690752024) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762365821102) (lf 5682263784414951669772) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 83572212072472))) (node (node (node (lf 92919001325701) (lf 3892674571) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824393) (lf 123151745351708) (lf 97318121824393) (lf 97318121824393)) (node (lf 123709085573325) (lf 1080987063388209224) (lf 123709085573325) (lf 123709085573325)) (node (lf 3514795) (lf 6051252713483388846100) (lf 3514795) (lf 3514795))) (node (node (lf 10805715081) (lf 136347495497735) (lf 10805715081) (lf 10805715081)) (node (lf 11216124826914795094032) (lf 1008898681950765096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762026649) (lf 9372063005305799114848) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277113) (lf 8781505945485701529622) (lf 3277113) (lf 3277113))) (node (node (lf 5972893717) (lf 819738698689249304) (lf 5972893717) (lf 5972893717)) (node (lf 17114325167) (lf 954875276826345516) (lf 17114325167) (lf 17114325167)) (node (lf 2039977) (lf 5903651732698609958920) (lf 2039977) (lf 2039977)) (node (lf 3359079) (lf 7305793449980110340134) (lf 3359079) (lf 3359079))) (node (node (lf 10625756950164884652048) (lf 8633995044390051610648) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 50032947060803) (lf 8855419040162426601526) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124760752) (lf 6272568601973985820684) (lf 132507124760752) (lf 132507124760752)) (lf 954846692946640920))))))
set_option maxRecDepth 524288 in
private def p35144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19be02e80950cde4482892c05d224944fe03483daa1f343e4100511b8732446a89ec05d030209bc03a800504911b3e36780c2a2770b3484447338f761cca89cc09b05b2038220ec09d083944de19b8386a26b03ec8984421813a1082899cb3d168616fc5a5513180d20b6c070512fa1b20802896c53b08f944ae22a8538a2530cb484c51278b623242055c0370155449613682ff20464222890c44500ba0e64890512380ba44861f383d2a23b4474061511f8e8211ea849d0930185447634d868500f11a8635080c2a2371624203511985560bea88bc69701854456846824a8f4705cc84c46d78f821e8c30a4695814e1a5436b511380ba09a401d8074a2230d6c1b7510f8d0a1bc2886c16d01d609b4163909980ba42ec3b886d7049200440029098a177017434486af21751b3e367824e8e271e44389510b8bfa0c32850c0170186428433846e18ee21b82884c06703de057238fc7ab0e3d1c9e38b87268cf719ec0615107843e08fa34cc6990185441686c81f8a207087411f51018d0a1a4287fc11302a90a6e1ad829aa1fb127c289507d80d241f287dc09305351c163e08704a1f342cc36246958ee21a52865c09701f6432a87bc20f0a9d2a6687b8131026a2a6287bca0b0272262287ac2db04b143ce32a87af0f821efa041c0c901aa020a33fc67f0ea141f616d907ca1e3125c2a050ef8f9e1d9e3e087668f631ecc3d8469f8d3e030a810c75d0efa1f523a5c7c10e951b6e36d902105f543b612b83408cbb18c432e50eb86ae2742874c31506d60d7a834c0f921011f2e3e687cb20d1439e22b80e0a1cb0124044467981ee19e2871c29d21c3030c85086dca1bf1ee436d5029809640a286ec21b0ae2094286dc7ab0da5436636286858f561a12381c7cd0e05435e06e8386a1ab1b7485b82fc8d1f1eec34750d3a10a0bf27f8c6150caa3fc43d050d1a19a1972867d069219b19547f887caa197014405750c18126018410d90c1053a1b44858c7bb0db91b3e85886d28d1b0184860467b8d2e1ee43464679812e011c057466f8e4e030c33d86a0800f1b3c36b866f0cf21a043928006a1931a6c0614007800e01e2863c0c307a61a6c391c7ab0e45431636b87710e49430e22d8538a183086c12549ff8b12109c4ff50bf82e642aa80ec049203942f608990ae8ceb017c076827702e6030c34b869b0cde19d434086ab217701d40018154a00b012c80250b9814e0bec34790b78f761bba041c049010542d604e845101c142be85780c2a1671eac35550b18f561a6a857c69d2036055237ac6790de9001e00383d2a103025c84046a78f721a9a856c05f007603ac0b690ab80ea420e06190830d011ace3c886b2a153408c17d5095a12a1b3a853c1d902a902160328084a14b1ee436750a380ca020a358c7bb0d611c863dc8720a1431eec34c509f8d8207ea849d0930d3d42760fc80c321061b020dec0990379426e08b815a8d5b1ab43c886d4a133055403a90978d4e42563dc86808d471b0c3dd86a2a117026c8455017813a405a849c249212319e436b508f8f9e1e263e08788a11b1b5c06186790d3d422e17182a6838302640e05089843609220e0c11f0381421e17d908581861bb4841c7b90d2d420602780aea0ff03240658386a0fb087412c408980ca022283dc06905ce087412d50798fa61e6e2f7867d8cfa1e6a32dc6270cb63f8e7f18644a0ef0084018823ea0eb01347ff507381320702838c4f308e640d282bd0570e05089e11382290c4519fe33f87b6a0df02040d1506d8c521912835c1ad039541a631390588df31f0437c5067882610f2832c635079e132a82dc6550a86416c3df50638c7a1922830c2210065417e2a0849b0eee1d34258505d8a7e1d2c82dc7c10ee94166325865ca0af1f3437b50558b6e0f3c7e347a58f4a1852829c4890bfd414635d874d8f661d32827c63b0cd541363b6877d0e15412e3a487658f9a1d92824c5130c2a1da43d987a4a08f132c822c7490eab1f343aa46fb8f661bea821c30b06060382820c63909c6054c266503f85c60a8a81ec2e1054940ee1df8438a073104c21c50378c9619642f687cb0f9a1e5a81ac645206714fc24bc7b10f661dda246c48d019a125a818c4d9205f126c257502d803a00bc1e2502b843e0a8a142c06502020a14041502980ca0a2404450278236050a812c1170285408e36790218f721bb2387c7b90e1d407e06680dd0425407603280ff032a021280dc7910d5940660f7852f0c7e058a111c0d301b200ca110c2210446188a1eac06b08b20f5280bc45b08410f7603583dca02b118c070501388aa40460f28530a01f03fc032819b0109403631d8648a017152c804c4550929401e0328101050a021a802c0650512021a801c2df0bc13fe604e839d1ff14006229853380d60e6c1eb452f8a6603742974fff80ca040c0434ffd83ca152c22a85349ff7019408180849ff310d422884189fef114c1ea4ff58c9e10042d28ff38a2219543b28ff18f9a1ef27f7c2e5054d3fb611282a29fd7193c2d284010b1d3fa615e8fe78caa1bac3ce87c49fcb193c20085169fc71eb47f0c7cd0f953f7e28086488377049c0dd4fdd89c2136c65f4fdb894612940194fd9844a0b841304fd78c9e127c2884fd589be11b47e64fd38b5210b27e8c4e109ca2f3a7e7c46f08e632a27e6c3cf07e5) (ReplayFast.packedGroup 6 0x2c21bbc35b06ed475620e8421073a11028a0c3d3228201e27d3c1e5020e1aaa7d1c1c9014d3e7e01e83e307a6450403b4e539ca63e9c1f78f9e9ca70f8c1f48fa29c97394c2b88e4aa3a7011c05851d185be17ec22b85dca39f079c08f81b88377146c0dd51cd850e442a8e5c32702a946d6080804d236947263118221238f156c01951c583ba0cb40aa51c383be06e28e0c2ab043243528dfc30d01be1242849c09100c20b4c0ed9092a2bf15848af51bd865a45a21d2c3a7074a188a870c093059e0d6c87051bb865a43fc3568248a37309bc89d51b7873e0f128dac28b010d46ce10b9113212a09228d8c46107b946be0138162a35b03ec84051ab80ce07b4070509f8d4e427a8d4c01b010d40960249024a34f0b7c2fc830ca34b0c9489d51a381be123a8d0c6930d8e07e28cfc2dd03e2450a8c3c1f1230d46760808084a33717340705199822e058a8cbc02b07b946561eb815ca327012c043519183da05728c7c01d010946368be835ca307118c8c1518b88be14ca809c50d2025462619d83330c45461e1759014a30b117c1ed46918d4a1a42812c18b204907ee86c81faa30719a48bc51818652429a8bfc31306b9005e80d8016a2fb1c0c3de5177a2ee1a228bdc3f100f5447e398911ea2f30bac2f051778dea0bfa8bac5590b3d45ce1918162a2e31a1403c516f88c214ca8b6c39507a5435616290d5053945ae3ae8614a29b03dc04346db81260aac10c86da873f0e841cf8622a28b01d484b90a6a27b433432c51258f86448e3bd853ea2370b1c13290b981d2010415b90b8a22f041c2475115822e0572886c73f0f8543a60258084a1bb09ac12450d182da429a867c0fd015d4316028915c867f0cfc30d8346a18343141e9469780d21a5a854c06121511b6e16286daa173023c85c4695811e1a5234ec08f0d3942b603091148d9f018436750198c9643427e9c04901091f36075913c8cdf112c33747c9858e4492003c063000d1f1e0ea90ac8537024c14d47c5812a446a3e0c06321b91efe32590ce8f7707548a6469b80d61a6a3dcc06b22891ece0ea910c8f57111c89140ab811e02aa3d2c2cd21811e7632890e88cb7192c32d479580ce406203cc05d00f101d602e807480ef017403b407b80ba01ea2c7c64d0b1d164632685908b1b19342c6458b8c9a162a28ac64f0a2914463278510836302440d8424980c2092214ec093053906ce04881b2836b02440da43d380c60f4a053c08f014d101604a8404849b0184126425180c20942125c0610495093e030824e82ab017c0aa4403812a100a054c08f01511e4e2388fd2853f024c14f4407812a101a32cc64b0cb10d76328835c8a2f193c28b45138c9e144a1b2c65106c90d8e328836286c319441b0435f8ca20d7a330c64b0cc1197e325865e8f231ecc3d247838f661e0a3acc7b30eb11cae3d9872a8efb1f043df46e78f821b9a35cc7c10d7119ce3d586728ebf1eac3af46cd8f561b32352c7ab0d491cc63dc91168cdb1ee433647198f721cc2386c7190e191bf638c86fc8d7f1c6435f477b8efa1dea3b6c77d0ed91d763be875c8ea31df43a8473f8efa1cfa397c77d0e5d1af63be86bc8f171e743c547858f3a1e1239ec79d0e791cb63ce872c8cef1f3433b47878f9a1e1a3bfc7cd0efd1c5e38b87948e8f1c5c3a347718ee21e4a380c7710e011d863c887608dff1e4437f46c78f221b1a338c7bb0ce11c763dd871c8cab1f2432a47c38f8e19523dfc7bf0ca91ef63de86548f531f1432a47a78f86195230ac7a90c291e863d386148cef1e8430a40178cee005a339c673002d19c633880168cdb19b400b510581d60174882516986b6076c167836ea277018489d50a78226017c853513f88a644fa87ac06921e943f632790fc8cbb192c32e503d813640f281fc09b207d409e02a9026a057026c8154ff780d63fda805c1072015106604e8418816b025c05a425980d2096220dc09d0835107e04e841e84c301a4130425d80d2097212dc06904b5097e034825e8547026c15142a581360a92153c09b054d3fb604d8fec8553026c154415b80ce056a0b0c06702c1058e03381628117019404540b1812e02c2059c0970165057e033815e82bb019c0ae41bb813206ea0dcc099037106fe04c81be87b301ac1ec43db80d60f6a1eac3a307a9459e0819004a2cb01348074fd980d23f628b1c04701ee02128b0c55b075944168828074a137078403381892135457e2af80328dd71e74375515d81f202be04b80aea2b7019c0f0818f02b54566164915781e20bea36dc6db053942de19286d28dbb42dc36e5155851208fa87fc1db00c20cb487f50138a96404a1ebc023005e0f5a8a9c54d092944460f28549042542260f285388f4709b43d147158ee21c523d1c0ed0f451b4e169806103b644443699088a1330ca484c46d38da61eac38847378e2e1cda142c04b050942a6844829721511a5616380e921120ab434a515188ae10f28a7c08f01d20adc02080a6a29b043c0b38154a29702640f59142810f019404350078096401a8a4c46322614386870829e9fdf026c7f7514785ca178a287c50f1fe11a7615b80e9210d030e34e80c2a28b042422980e09feb127c7fa514382121aae22a80e08d370a2c043469780ba030c02e86970d361ee43d586810d5601d40aa8263064609628a0c7210d01)) (q (ReplayFast.packedGroup 6 0x20de23785ec8143034c06780a10a610f26013801b072238840a5814309fe068c8da84c0852b03440148260814320ac3288e73013a026494088ab0c92135428f8499052a02844468887112a3894051c47122490286324829501a6031404e80970136123c050883b1246242c47580a508da390414b92a081430a5426a80a31e32194405087c30ea21dec90f853f08e204e441b429581a6031404e80970af649ba051c4d50c720c54328809d013623c44a190650eae1b5c2a99175128d0286050857b1221028606980c5012e0234015801b013602641ee848f078a02842bd88fc81430ecc2368f391e063e547db8e4703b2044c02f8293052a0f241e580a30142428244ac57b112922ae06980cf10fb18ec29b482b90fa25b4458929d115a4a04455865124e61f0c3a884d7093612c409c882aa53b4a7441552afa46a150294ec1ad10fa49cc328929c92db49c4462887d1ce6034c067896d0a1a4abc27d92b18c9218ec29c52af915620ac0d680c5004e006c04c92af0c76192428087f1028a02140998d5102e63952957c50d24ff034c067853892db20ac06980cf013a009c00d809b013222b494085230a3e186430e86490a02494c0a2859f12d949c6328927f069e49cc4159271115618ac26d91e6a55b1ebc3225271a50222b40d69273013a026c189917d052e49c2955c20f033d4aa67f08660a54f027404d91749f230dac7c852a59bf20ca470546158c2a1d4425752a3813a026c2d3917510894a868ba89269e3316b478c529f835a43f294ec7bd25371d9487e52998c2e167a94bc5af25170d9c335527f869e21f2712c09d013616948ba88929c433884712835b24fd37ee94581c3038e37ea94ac7710d3d4a4e73f81c51bc547ee8fd8654a4ff025c04c927f1c493b3e0e48ecea5230a5c8be4f15813a025c242843c92db388414b896c9d070a5c710496d81a2033c49b8523070e25b47124e2181363c5471081c5038e3a0a710cf15012e026c6f381c31c413c9604b809b013206b40528f251c1e0aac7064f19813a026c2d38f18a51f1004288528d893a12c2940c09d01324a02945ce551bba071472b52898936137425852878c72054c26e8133099a4a1682284b0a5071bf43a94f25812e026c04c8e091e460ab479252818942147a93fd27b065a395476781c91bf149f601b8074a4f7025c04c8f131cda072470552798f5219f42f6517d8ca245f41b152778b4e0a5c1b1858d24c71e2c384479b8f361ea278ac097013602647068f15039239ba4b6c8bb06d625b28f5c93f06d622b28c6d1eb0b19433686686608be31ea433e85f09e3345d448749659e3225942d588929e33168c2d388949d0f19448c64e25812e0264708ce1124c63a1c0e38e249c23384478c52758b521f0a939c09d0136169c938d175117549be24a843ca4db19fc258526b8392070c70b5269813a025c21e52678cfa1ea2932d209095d46be2e585fe9ce7033c8d74e119ce607247085263838607146f54e2d838e38b2930c2e1044a096a92fd09702a9497616d821d04f2096a301c6030c1e132a92dc64b0b4e16fc3be87cf249d46362d3829723194966115822d0c45495e23186690bc1495610e827d04b5124e29b80c90925494e2a48536a4a3018410b866ca49f18bc330524d820a078c070524b820a49260f280e0a48f11841ed52458bfa114c248524385b240aa920c5b719251f2e3e587aca47f109c2128deca47b19f43da41759bea05d46ee50efa1de144a91dc10701f237ca91cc2c705963a92349c6b30d2602a291bc1d9022606c291ac77b0f8548ce04d82e301c148c608781131bbd43ee06680cb0cd2177a36ec2c505f61b7487d522f858a0864155829ca45b037c066922b84b6007c04352298bd20bfa913c1e7023e058a912c2db04fe0c327c8c2970b663e42911c2dd070d48860f98540a43f126c26b84b0a40f126c903521d8ef61f52903c4d70cba12c43a687d0829b04640dc4147829a00740a352058b6619828f8c6b90ee9258e25084c092bf0b9481549598982223e30c864886c30d8444749558f5219f42fa48f581fa02c2434c053086e0e741e2436186c2258c47a895f0c96023c04989550f521bac15f857b0afe256417a886892ab23d44af85ab0af6256249ac4a1098524362d1920691eb23d43d7876723e224343d68fe106c2258c313864b012202543be888f0b4e255432c85150b5e24d42099204a437128426251f191ea1ebc1b089630c9647c43be521989420efc26248f586c2258c31388f509ca191290bcfe7058148563d4878b0b21484e3138644a423104c28f520f877e15aa906c4850a9d482e25892098ea21f0a903c5b30b1d48162d38955240715642cc52018d7a1f0a8ffc7750a7d47f606481b8a3f71afc0e651f988e247de2d4842ea38f15748e351f583d206e28f9c5d301c147c62d6888ea3df04e40e651eb8f161ea246ac623116b04940dc436191aa223c8f588b50122025404985ad0b4e16ac486895512b215642e585990cd60d9c2098361126a1c2c3b68514a3db0b8c81551eb8122024c46a91e98ca21ef4189870306c5479e8798644a3cb0c4c1b151e3812a023c238842e916b18ec4af863f069e22d28f0c455091603828efc49d0a2d477603087250e464244864800d0495476e04b80f901c1476600e823e8f431e143d051d780a6) (ReplayFast.packedGroup 6 0x209e6b6806900ca209c19483270716369a413c8270272229a479c34701b20354035806900ca0f7c6d585371ada215a437cd5d07be356a433c06700ca3bf21a8c3511ada3bc21a8c87d068e01ac0338e4706a221bc1f383ed02fa05cc73084bf1e010d460b280d5018e01a4033806506a235ac0b782131b190d4643388a306a217947b588f290cf05941a38f6d08e60d4445f85811c810d460a980d901aa01ac03380651aea14dc19283511ae219a46be857110ce16044ab4f6d80d6019c03288af02a635d41e789409ed7035c035806700ca0c941948d711aea495c2b88d7c9c8f21f40b2850490af15fc723885710c13ce62bf8e4090df0d344514809901211cc40848578af6215c239886e9c8f15ec7238f3908e622fc12289569dc313247704f69872a3e7a7aecf4d04e63dba6dec26504d236f279cc8af048a250243ec0d901aa21f43244d6782ee359a77ece571dfa05ec77fc16f1a9d3bf60338e5700ca3bde6b3816b1aa5395e0c0817d02e6395a1a3c3471de3036406a85369d9f416472fd1230fa9224e0b681791cc920e641c88929c8f228c12288f29c8339041a6834b0fc539063f6835310a10d1e06c80c7068e15ec24a4dfb80d237ec13b82751e9537ee03480651b4a09c46cc48b38e5a1d6a1a3c347209e37ec1be88b29c4318d48b590648ee7126c832853f0eaa1dca6fdc06b00d201947108f851b5a15fc71d83e31f0215a47a78275079e37ea71dc34b10ad3886035806700ca0ca46bc8f071e1a09bc2b88dfb8afe219a459c8a31c4222cc03580651ba209bc2bf8850868f18ec03480670cd20d1c6fd8e210afe37ec063806510a209ac13791a71b753886451806b00d23e14459c3cf116537ee0348dfb064e0ca47bd4dfb80d2019c77883251df935b6034806706fa0cfa4b9c28b011525b603280870116006c10380e0928f0b1c856494382e6426249bc007049524c60c9815c924f085c48fc2d5049524462608148921f11e4485d1710e8923f602680888e3f1c7c39a422384460f72478c2e7226d23ae06680cb0cd2178a46ec39d08311e960eb909c8dc718fc33545c783ba043c0b591ca85f30eac311418983120572179c2cd04a10a760318571012a162410d829d215a092c3d286d905ee1c5c2e3429d85e60a7437190b10e2e1a6417c85c685e70bd417992950b8d235e1e180550ad5233622e85930756106a458c70b0eda144a3b5c78b0ed522868ea843c912b06b493b48938fb604e43ff4839826204d441c489180ce057401380e0911b01a412d802901c122263278315035a4122440c1e3246521162ac917512be1662417c413087d20ae2d680a5101f1ea439e84328f2744343c947fd8b62154c2c547eb80a602d22efc2ef0bdd0f2627f8648852b1df430584b08143028414a88e1069e228214ac0a111420a541e485df0af6235c44080d301a2031404e809b11ba1fac42a830d05ea09147b891751ed223642ee85891eed1fae46e88d301a6031404b809b1192125423983291eda38ec15682b11ee60a1c7a745df81420f2406980cf0bbe4a0429845df814220bc4508295110239cc013801b119a052c04b809b0bbe04e472c8ddd1cb60c941568e5f071a39722efc097013237ec44643c9914220bc1e484fb0a02233440787f487930a544508e7301a6034406780270036192430c863b11d6235c2f1838711ca23642df83c902a61fd4107819f0722068c8da84c102950f2677f83251de5028641580a10bbe0a541e487eb0c9223ac3fe88928fd7209427d850111121fac407c49b250d1ff62c28e7301a60344067863b1122178c1c3889d0b7e0dac77f83291ef90f2614a8e7301a2033c04d83c9254e211414b87fd0c9218ec1c3884d06d622523fec0c5004e006c04d84fb0a0205143ef808502a6396c0be8d6c87930a5473980d3019e0f2428681ad2562026404b92a5014a009c00d809b09f614040a2888d0a9a4a9c934890f0ffa0a5c0a98ed4879339cc1e488b1052e4a9c40748eb813a026c94c480f813a026449b92810a3e249c24c8619250e1924280880e87930dac47583c9013a0264291851f1262126430c92870c92140440e48eba50213ec80691ea87930d9c14a802b004e47ac255863b0792152432448b1852a0c5473980d1019e026c1ae87070e9a22541c3863b0a46192427d8501123e201c456c133251122567b583291ded177e050882b24e2034c06880cf0136226c42588951e2a25cc456893d0a464a9c1c389790bbe3e444b448ad91363c544b985ab10960c540d692a7252225a244ac09d0136245c0528895052e23f244ace7301a2033c04b809b013238346ff81ad064e24f471e8523070d028693880a110560c5444a809d013623f444d85a7052e4a0449e917d035a212a455c6370aa63fc244ad271014222544a8882b125a22c444d809d01362414275917512d223ac45588ad12f20a5c18a86510e9e1d243c587030cee23c41ae8625251523f68ba896891e316bc14b85a711561632475c09d012e12bc1d7843e9163027404c8499093a147c49e48ad862a0dac7434895a4e2028444d882b1ce62252455c55312c1225648b892d12a2034c06880c5012e00ac00d809b005224141e2848f08da0ecc44a8f951c8e096415682b11f4209e47ae489588da0ecc7c083291e05223604c8097254a49ec1948ecf1ca9))) (q (q (ReplayFast.packedGroup 6 0x41a4220532982564c9e26a84c2a613128402c805509894b0696082a4a06740cc909508fa612423c99152fda5fa1912960c55d25814c960958320863b1f0c7f88751063a12c2991c5bf0c5e1962990c49d24c94c7e1a78b5693832d8c0a989c0a63b0d5456950f5803e43d298dc63d06814c663da87850ae54c5e18886370ced4c562a985bf25854b363bd875d0ea218c424d92cca6271bec3a686138c260c82988c6bd0f194c3e1a78bf6a61b014405a530b893612c217cc3a905f14c1e0188021260d4c262a985bf0b1510c60528430a60f0eac1ce856b0afa08fa982c3c50ad53a4673e8e91038a37da964c4512591482690484b6a60704e490553018936482a97fc43508a2130425184a108414bf63d787671fad4bee0668420a5f30d3c1aa8a36a5ef0d3c1aa8ae4a5eb0d3c1aa8ae2a5e710842288440a5e307d47b55295813a00cc0a19294892f150424b8644a5df04640a1504da09a0d8a976c76723fd4bae0169072a5d30d5459152e787561082972c7d50cb14b8e3b58516a5c318fc1a052df869e2fca96ec355168d4b6e2db865a8383079c0e052d9846215aa309c61309614b5e22092d5820e1252969c4731ed5333631785b70cb1331666685b71989321e2d985bf190d4b462d985bf198d4b3e09c8135131d4b3625784cb07be14fa825c49d23be412c25752cb89024b2622e85fea40f481c0d152c786ae0d544d152c58b62332a961c3cf0ae54b0610f856aa57f04e490f52bd8ea21edc9094c85990a323295dc14f09994ae626a8648a56f04e41e78ec0a56b136464752b3956e04e4669524f8b6e493a94ec4e1253948563269214a563192c3be87af24254a961a7835706aa264a950c1f3072147ee09c91faa53b16dc7f141fb81d607ea487c0ef121d0a76162829ca53307bc0b150e183b6438234ac0610d29417e075905e9ab718bc6ad496d81fe25b24a1c26f128548a607a9228892711542494377859e0dda8ddc2d323751e8e16387a29fa7040c7e9466f81de19ba3e4c0ed0f91369e0888da6a48b0424922524d85ba4932929c1e524a5473608491cc9f4700fc7d151cb83ba472a8f1c5a923c50a6e167829a8f8b112c3e247c185a21f02881c27b22054276222909ca44b066c84c504583d641127a1c1eb1e85375e01f8dd6831307840c448f183da23c23fec5a30ff9453608092248f77017c3dd469b82021a6a055c0e5015538962d68e24808f011c8a641bb83d606ea7f6c2e11fd9107620e841b09424a561ce84c4a52315c449b528b8122024c8f2528988c60b94070528788e214fa7f3cfe7057d49ee3188658a4ef0df437152738f3217ba938c2db04bd49a610e825ca4af0d1c12652358c420d12881c04b220541f613c907ca40f05848cc81a4a3d703f40595159855645628e9c45d05ca165c2ee4937868e24da8d9c21704ce092229ac46303e219a429a42f384360bca790c055029538b65c885ab1999386670c8e2d1e4145f672b8d7b02d6358a401c81909b6200a8b8c6350c5618c4684516b82fe353a893cc85224e322a642c5b70b6632128a0c139240d44de10b82d3049144a607b91d2a24707ac0a64fe38c4e3f8c32c509f93ae0d3c519509d872e1094201503d844a40f27aec2d3064a1b3a70acf5d04da385284cc0ff0115417e0ec816d213e4342824c18101d601d2822c45b0a3a14d27cfc55f082216622edc09d00ce0cf419a82270c460eac01945d98bb2037c2ed4f958c2e187414082271f230b6c12d4f7d80a602ba7bdcd6302e6399a7bbc4dd09c613a46604f73809a02127b8c6f505f525ce0808972923f15c448f4f6f893a12ba4a4c21712913db63d7874b20613dae91a85449e9b151c7a2c50d0a613d0e28e90729e3b12ac3114e198392070c70c4efd886a3fe449a83c49c8f07744534e3b8936388270ac2691ead375e0e480e70151369e01f81c70279364e06a80230371363e30e84c49b1b363c6c983df1b2135fe1ef8d789afb008c00c814b09fa050a6b8c32d0f6507ee0b681fb00e9356e2db85729aa71cbc1f94d3d843642b2346c2cd0d19255e13491b2929309944a3494182e207541004929855a0adc6cd4921856236c2483cdd708523532301c6030ae523ce7a183e71e8923be2b48d548e5f1cbc3db48e98e661b42453c2d322510d460e4835090fb21f478e81c71c5121f60e481c31c29215e31386589013104c2cc469182960672341c6831aa634e40e28d508d071a0c69f81c71afd1a0e0e481c31a790d46054869102790d1e00a8005228100e61a8887d068e00e427f88090fed12ce1db871d0d0500e601c812b096623bc474885700d2019c6b6833f120e0d9c90348578afe38ec45144b38af600e40958347114e12cc4908473125112ce43e84d5068e215c23984b2914f0d1c1f688f2904f126c83244b3893612cc3a4875520ca250201cc03910fa13541a388270afe15ec453847310ae24a2453c06b00d201944308941079e3a841378d5c90af25244ab883189364194822921e904f00e41a8887d09aa019c03287f711de23a40ce81f320bd00e61a88347104e00e4418834700d601a41f383ed1efe15a418f8f4c807300e4077864304de01d434386ff06b20c8c42b4827904e20c647481391061209e1a88347104e20262bd8808904f019c032819d068e01a403380651de235b441388571ad5) (ReplayFast.packedGroup 6 0x22ec45b852728fe0e442fe8583060214a48a1547f870251bc0819206a8eb51d44e8547da08617faa3dc057078951d6a3a8c1928f318ec7ef5475a1d6153c26a84fd17e22f4c24d8be30f5e51d25f1c74b0ece148c5fe8f6f0a220ebc1d983fb08722f8aa3ad06d181d439e08390e6a1d743ac2a494750c9151de27e84c2a8eb18ec875cc19041e43aa8f9c5d123e551ce24e813309624144835547185be492aa37c38106fe0382a36c30107211f2e3e59212a8d70d5c1aa899aa8d3025c04e843ea8cf026404e851ea8cb0f547fb8438a8c7186430d8128a8c3390c28f545f82b2068aa2ec17902ce35baa2dc61f0c2e0d0a9c9c49d09694e2e9c59392a8b312842529072a8af1574a205447a44e06829d2c5cf289a17fa975c29705793e3e02a823e8d471a8c09e4c598ca2193462c4c4b8c9e19446254f55877a128c262442d88da4e94216860b2219391697582a29c870274a234e339c663e3c72282b11eb138ce71982ab056e390a719ce33055a3d52a2ac4550a6d514e16c82a6a8a34c1c210544fa60e106aa26c2d905be166aa25c2d90545512614b835c83cf079c0ae4f7b843e0aa20b5cf7b02fa05ac6bd51d9805a4762a23c39d006551161ce92c90831510e20f855b073a15aaa20c01f00624c12a1fc35506ae26a2a1ec3a9083150ee0918162a867131426386190c4212947ed84fd043a46461a2919106814e2e9c584f328654f7e06493dea8730c4c7104e3b8aa638eaa11c2e704b54e1e9c3851ea8430bac2f14fa5a8462eda7d0c5592406167c10f94209b7736ec7d083e31f4950de9d4851ea86b127c24d8cbca8672f2c5e784ed17ad50c62d68b16a85f2c1c59b846d162950b63c3858ca8574a640ce5429a842480a9b8c4e126e1509e1a294258246188aa11cd0f052e317aa10c59f283f173c1514b7196e613b45b85415862e5052a0ed4170bfd506e5bd8ba509d62e52a0cc1ef0345505e06580cd0bc5505618c8032a8271154247541185d2096aa07cc570b7e314aa06c49f20c9502e3108340a7274e4c5fa54098636188aa00c6410c4514d629a9400a80f18f4a02411b82360474311540586320d02a01c31306222efaa00c1ef067d4ffe10d90e0a7fb16a48f353fb88e631e463053f9a7f613649fc53fb9422139c63b53f989ba27ea9f7c5b3206d3c0e8d3904e98e313a45064a0ba7de13747814409887a4754204901689ef13dc27784f113e913de63884f714154fde27284e9135d4fd626d84e516e14fce26d84e518e14fc624e93b6a7df283c2738c749e0713644fc4d739e0635cc1f38f00a7db0d2c9f5c34d134d4fa61a78bc8a7cf189c3168c1e911f223c26153e58c56479a9f1c64b0c9a33429f0c5b125854ede9db87bca7b318c49ec8658a1df18c424f90ef0cb14f7e0668538a1e3121c23f80e08ed704ac261458b83e643c228ac58b0ed614527f2c64d1fc94f763a484b0a7b70ee426253d9a04213329ebc34f15d14f2e07a85e90596434a954c49f2796144a3cbd2a90f2d287e1a68a1e942b0d3450a4f6b88e23daa9ead0fd19d54f4e2d993d18c6244f29e7c49f0f21338e327864d19c54f36231904ea7974cfc26653c98ed6162a9e3c03109554f16200842c9f7b0e941ee4e4987663efc7de84271c914f0e237842ca78318e426653bf819a14da9dec0df0a614eee9d8853ea7730bd42f753b78eca144a9dac4eb20ba40c29d9c64f0c9a32829d8c77b0f3d4ebe20087fca75b1dfc3cb53ab8c96193468742958a7e1dd43a58294a753116c20d53a7876640c238dd353247a41b2336c66d0e360eda9d2c4eb076611b4257842d19331cf43a74b91993216b42d28b90993332642d38b7ea74716cc2f653a1803e00c41e2539f8c0a4992673c64d19cd38b671685a30b4e2e4a9cec5ab23cd4e6e2ae823b0ad54e663198660a72f11cc17a8954a72b0d5457f5393981613ac5eb539197ea0d2c590538f869e2b6a9c6c34f15bd4e2e5f684ef179d4e263aa9064a70f116c29b526f812e027406280d324dd4e1624d9264a7074e1426b84e127053dde9c284d709c23ddc5075385a70e136c9c2538799821394636538589b232029c1c4df18e94e061a789aaa6ff189c316862918294df60ae833ea5db4bb487e537b8aa616c42c6537986ce0e429bbc2ef07214dd62d98fe2a6e7118c808537189d213944f8536f819a14c29b6c46f101d4dae1698956a6d3193c3268ce4a5e74bcc21f4fe58f7a1d947f2536791860d3440a5365877e4d8e1ce841aa6c30d3460553498b66215a5dac34f26912ec65d885a70b462ed29afd2ed1fad427e1ab909ea6bb0d5c5024b87970e16942d385a3171142f602f90bc98f311c42368c788e1f1c3c3604cb39966169c2d18bb2a6b74d6c2d285a717154d6e5d785ad19694d662d385a316bd4d5e1a78bfea6ab168c2d38ba2a6a716dc2f65351869e2faa9a7c34f18054d362708fe2a0ab11bc82a534b844208fa9a4c3571399339e325864f19cd4c863279320a68f11c4052842e9967342c2d58bae976334342d58bb0975b34644154b87970e32cc2d68baca68b07d49575343873a107a5c3c5a90b562e1a9a0c4cb267f1d643b4533d8c52479a99dc64f23cd4ce60fa81ca93730d344dc533781f617fa86bc0df21ad4cd6236853ea66713548f3533181ba41ca997c35712fd4cb61a78bdea657)) (q (ReplayFast.packedGroup 6 0x37a46f186db1bcd0d464e080a517d2054c502429d821e059a088c031005e396a004c1f31ce6040c2a784fd009a022413180f7097e12e427d918b02020324065853b095a0e444ff8009022219a47018387063204a2088c5ff022207540b792310402398c36486f5053a0d446f48df3245237da1a8c1c30d290a7670b8e0f2452386a088ce051bf237747008e07038605ec2f4898a801312b40268e73020603dc08081f30a9e462c25c84bf09fa022413189ff072213ec06680c90196019429d811106460e1c29186670cd217fc004829d0546395446e83511712072401f86a302f6080a351c6c50d4a0d3409e435180be07540b386a3011e07cc0e28e911ce239e4737844920a90a760f9853b095a0854113822124b20d440ea81671caa237435181c51d2239b47388e791cde39dc79684490539395621e8ff508111a8e0b78695869e26320b3c1d502ce072401f86a304010d460478e55039200fc73481d303fe1b14352817b0279002604781f3072204340088e7d044e08840044111811e12b40268e73020603dc08081f30a9e462c25c84bf09fa022413189ff072201941a8810d0022380c73e86951fda087c004c0091caa0444734c31f1da10026004808f1cd139f606292950066147c9ef866706fa396e18d839e8d2b0024086808f009a022413181010206031403280311cb6199c45d82270d2a39a60ea810f022639c473c8e7d1cd6112415b93ca9cb703349ef851f1fea4d9234ac0110006023c72a81c902223b5476b86951da5380e06480cb018a0134032866927be0e1c28f839d1c86505412a9147068a185c72d4351895a0134739810301ee04040f9854f231612e425f84fd011227fc1c880cd0192032c06280651c060e741a88669070e50540948e4304aa451ca1085931cb740a411743519ce6040c07b810103e6153c25c84bf095a01348c584fd0112098c4ff8e03011e0e4406680650a7617fc72d903f1fda085492c866729820d4472ace651cc2397472a8e691cb2111c91c81d30ae242b272dc2630a7612b47fa91d50a46530404783511cca398472e8e551cb639a4031844703a6415615693ca86a305ec1a84ff58b36187c2b081292529380e0f98391019614ec21e851f27be19a41be85ff045a167445b94c1171207245328ff514c127fe0f983910192032c29d81bd0372148c28e802d021a0e1c21e82a3064645d4a0b85ff1c0653044ff4e6383aa43e24ffc9ff02f62e267328e631cba396c73484270bd20ab45c449ff86a239947318e5b13fe39a21a8c3510392260c4c5898f20aa261a701d4c11c0a37747018e011bfe381c2f4817b0b1228a2a60c1d502de43e687c8154a10f024c16282ab210d39ce0f98f731ce6473c89194c09ce707cc7b984fd0a9e532c83a8065072239cc0f894c529920de42528163033d39ce83a845500ca0e440f894c529921aac250819f1ce60df429c54cb83e63dcc27e854f051641d2a64c4bd03e20534a62c1f108aa531421a851f0a7251bc33494c7a4ee0282a62c4550afa1242a61c51f0a713cb61948f2c9ef30ca47bc54c189fa067aa5fc103011552f611282e104b1020e08b808302b5079e08f81e682bf05840af80c9231d003e8ee83d3001e005485654bb9f2a49742b54cf9873a4ea2516ccd1145a13f467c54b9822e057aa5bc2e904bd52d60f68160a967111423d52bd8936136c95e84b0a963187428f83ab275152be22d84188bbf0e442ef87b48f63290c3d8857d15491e863d085728f6352bc3d88aa6a947192c86647b1954633343e887b1294641b2a57c57f148552b62d7865aa9574b242e68598a9530814a53c37b072152963c287d2a947139453f53538b5211bc9a94d539aa61912a50c34f15c14bc602c8e42a3731944978511d96022c0c2d88b049de3017488e496f844e09724aec27b043a0962480c32923711aae081806503e21aaa45fc09b05c20382116c2a7054608b42cc48a3823e3d0a430c17902da3972428c5590b3500e6778803910a235b4461834b10ea15f4778803910a235b4461896f10c20364063806b00d2019c480849512ba11cca5048519de221841a783550c5635b442888a320e215f445f54a1879e3c1c1948f84a93f13fc80647298e961ca2a4ecef11ada5234a4e834d00722052a4ec0391185526e0768078a9330d3446147938b521e4aa4bc59b051e4792a4ac44f042e4302a49c3fb0b3152461b387caa91f01a4033833ea91b0d3c1ab87eca9170c4c1af4f79864e3de286cd0d900ed52261948f08929b04e425b45df8cfa177a457c61f0c2e0d1233bc651062619da430c861129a0d3c0348067115e0cfc45780d901aa0df429b5483804600640a550599fc24162430d4830afe2182936d26d0c89521e2e59202a90b1d2c817548380720d544a654819b1e15aa8a3c59708c600c418b822d084214643118663228d51fe92c82a4a4530b2c914437783b60dda3d1c3290f453e8e0738fa29897192c6254c598c9631620c4c1170311468631e8fde91571934455450f8c9e143a857c17b234142a602f90ae85330a648544351807e0d42875c325226d43062b890c1123d2f8e1f6803d00ed22ee0259060916f22dc45d90eb09aa2f4c27d8bf109362f8c3ab9065181d51d68168144a1d722ec875854e917722dc2a3900c916f30641ab94750a8e2744a3c90eb28ea) (q (ReplayFast.packedGroup 6 0x13e40738009038a380c0f984bf071212f402b853b224625048c581170286059405e8d851c0e28146588d830ad2360413882c505f61bc43668041043208e2658d259207d28160f8833b240d02f60e280e7006e28141f48f3304ee01d434386890d8e1bd410080bd05f60ab415b8f2f23da3c9a502c037038a039c79a827700ea1a1c34486c70dea080405e8cb09283448c22a8057038a039c0f981a3140a050c016810d207e362c01b89411e6a3cc413b82ad058a01d44d7d10f05f525060178a0507d225041ee875e928300dc07389410d8a1a1403a826323b240044d74d8b940a039c6b28d8b1b0a360c73189411c0e0b1436486f506960bea502ca051b1605b476e4e03802607cc1c8876388aa1d8a6fcd0b3239527ce0738009200227cc6c4cd511cee0fa42a38e7a93e727cc6c3c1bb098527ce2a38012938317f424849af9b123c9c7998037110709cc03a475f9aca3b741f48ed88cf71b1c10044f98cf612fc02b80e7001214ec891875f09f11f860f7837d06f237e48d5475f838a05940a18117140a270227cc4f901ce00240f9867b0026115429d875f18d61a1c363820103a2220c25f912308aa12f402b87e1027e068c033919906fa0ccc19d83790a7237e41cf862321e200cc2b094b08fc31fe43f087f721e20d3c1bc89c48ebf13e40738009038a07cc33d84bf2246004c22a84bd00ae1d7c1b3888387221d8e08485fd077e12423b0c36725411d7e6c383891b0a381c4d78883110a0d3c09f81a306aa2d44560833706660cec8e4828c89f3039c00481c50cf612fc891853b095a27cc0b28e0309f21d8c3af87610dea1b143438201017a075c6358d87071236147038b7b05f646841a58b509c0f0ab415b8d8323da3602701c0e71b1600dc03b86870d121b1c37a8201017a075c79b83891e6a09dc658c2fb055a0adc79891ed1e5131ae01b807693e712fc02b81c50286045c4e089f3140b060c0b88d6493e70efc3f049c181ce362c76e803703aa05b486c82008cf7039c00481f30bce0efc0e481c50cf5224e06480dd092119ee33d87e193d602944d745e789fa0692228c45126c5057e64993d3192d004e073800903e6153c27d84bf09fa004c0e4918b038a027c0af82bb03d606f428e843d0cf6280c1afc0a5137d0d461f38e6082bf07240e2867b13f1004e0738009039207cc2a784bf09fa462c0e2853b0026057c73b8e791aa20aec2238037030226bc1aa80a5121d057e0e4809f0a7607ac0f381bd0372148c28e810d087a0d7c0af8d5d1ac2357c21383cf1961057e0e480e70bce39940af832306a1179e1f38e611d7a05b42138a0486bf2df40528c6a857739dc73c83e71aa1059e18a835e8027224c2f380e7001207240f9854f097e13f40e2853b0fc216bc00983910bfe0d9c4de87bf069e0aec0b347e183e6153c15ac4d51fc5004e0f9854f09aa189c95680e703e6153c8c584d509fa179c449864b038a14ec382877d069e0d5400987e113ca0ad44de47e181ce023c18387cb1fc6075c16b82010d821f842e087309127039c00481c903e6153c25f84fd038a19ea15ac313056a0d8a33dc1810d3a079c6a845e783e6153c25f84d501ce00240e480e7011e1f2c7f192b103ae16f42dd85e70b5616a46b080ab00ba19ea1d0c2a31aad057e4498e631cc9004e0af809f03e6153c25f84fd001214ec1d081c50392059c1c4801303ce38446a881d7006e41240c0912e80271a744e081d51cc6080408680130d8a1c8c4f989ff83d606e24f9ce771cf21eac6a849c18d3a353c7308e6507ce27ca0b3ce7103d6079c0dc81671cba0434731494783de05821d0c1f30a9e13f427d83a090c305ec34e43a1930e0d5c557416790c251746ac415f82be0bbc0f9854f097e13f427d800907220d9c0b383a1038a072434e89ab13860adc189832120ae0d7a34ec1f31cae3bfa1d0d32f14d9059e0f982ef072207c4004809f0216153c25f84fd097214ec1bc837d128e37e41d081d3038a1a748c38e0302ce27fc11d8a4482cf12b40b38339073e2702701c4ad06620c5c4ff81668d3b219c3ed43a183e6153c177839103e20df46fc809f097e12e4004810b06f2251c0dc83a106620c5c81f85690d3937e60698b89a50214e21d0c1f30a9e12fc27e8b8905de0e441bc81f10012027c08583a101c12e26433880c874307cc177839103e2027c2a784bf097200240858379128e06e41be836709f6036422d8463087a08b42ce85ff170e0e8431183390d3a27fc11d8b410f7e2cfa4ffc059077a00ca1d0c61707420d144e0c227078600ca4a3c02700460c6407081290a4206f20afc2ef02bd1bbe19b839082bf07cc2a784fd03de058488480270012027c08586ef24ee057c47883908ddf019c8c3839082bf0e44090833b0ddd00260f98e730192040c080854f09fa00240af815d06320e4419d83370ddf158ca13469d8dde0b1434e46ef9e460c7c737469d855a0bec37886ef21b61a3c3468fa31cd9059e4e08061058e059c4a3869d1d85251e0e4829d22363baa34ececb1d3a111c34e4167858e018404789ff0ae2113c4a386dd0d3a004477481671d3127fe163806113fe072414e911b1dcd27fe74b8ebf08921a724e0c9c113fe3a8414e8eee93ff0b2c0478063089e1a7436e8f4e93833bcc14e8ea48dbb0b2c84292288d47086415586dc8d2b) (ReplayFast.packedGroup 6 0xefca3448d18c9e19444684e63880216949e485109c470ac41568e949c3f4bac14b942d0dc9387605284329a8b17842ce4d439d0a388c0e38f169a834a4c735493f9c3a3c440e38e7e8357034c067928109f614c20d4c1a90356428248dc1c71c3d21f600d8029047d0da643e836891cb350c4728d4105563512472c2ad0562367244ec8e5127e246c44e8f25109936c606291a89b3721b4427829710a9350e6a18d9b056e36c2730c031005e0c6a6c7c3bf1b1e483a72ec64d0b4a1df272dc02f094e39564ff851e9c4f49847ca859a9c2f11748bc40aba20202aa709c2410ae9383e4e4813912fd382e20685989c0f14748084e0386aa2b6a554c355132d1ec63d88aa89baf1a0403a4db9954e04e46604da7826a2a726c5c02d04c1362609c8a428dbb03d436e45158a2a10047f5860f25c514562d284010a29361e1898d85852e0d8a6c1c6330c960dac8664d8188de25526bdc33f280a44226bcc3a90a3210826bbc341068a07b4a13815c9acb12842618d5fa246147a6a8cda107d23d826a7c04f016931ae32891e6940b03fc10949f3877e1302494c46328e1248622384491f5123be01b8273135d220ea54837d0dc60e4410591f2814f18ac81a403f839200fc07380a70b5a375a38fc397080a1c7c1db484780ae130241fd02f104b126c82347e186d60c541ae47db893e4a3a3b8c48508711d8e0e481c31c151d7e30c940a8d97113c94844b3807a0e5c21484b301ca01e2361c4630bb91a9617282a48d3b114c1ed468f83de251c29c83790dc519ce33981c70386389a339ce1303923c6a1b4c3691bdd0d461a88de48be3071473845c5a7ea226a1ffc1031fee00ac01080e1010e0de4a3643fd9bea39ec0e28e8e879739d40e28e8886d33a2c0e28e7686a339b40e28e80852737b46f28def089e085c1ca83e1218108e6610834b169906c62c488f6806f00ec4414013807601da004c0e7001200dc25f81b1002602a60b78181030a35ea009c1f301ce00240098037036214ec10186c50d861a3c149835106d212fc2a784550d821a1489180a904720f2c0d1897d0ad2027c71983fd1b3a0fa47ab43fd855a24a41f48f52879707cc0738009006e06c425f823900ae0f2a1e6c063079a1cc21e5c1a30722050c1d0c02d207d0a460168142847312fc3b1854e822717f42a740a98082029c0548423022604242488307034608d44bd41138082029c8a7808f07420a4411c8d851b7236dc7f68113073249446d24291856208c404f82911fda38cc1f48f8c87433bec6b783e91df10da60f98037097e40042a7435181ce06c40f98037097e00240d1801313050aee25f81a28527004c0f98037097e153c02b809d086a3fe422885250a460a4c3ed8455028600b40ff8391207e21448c3848b22f107fe2ac81fe853b046c0a1429383e600dc25f80e7036200240d14291808231ac03a91131c2a0fa47ba41b183e600dc25f854f097a015c00980e70012019c08b81ef0362027421a839d1c8611442b09199282a188c19d839103ff51348a141b183de12f40d8814d0a3d06c625f854f03de045c033846500ae06c41c882ef02860a440ff85af05be450c41f8825108e193c95185f083ff07bc22a81ff240d0a460f7806708aa410c2fd80a103ff1b8c29c41b1897e153c0f7811708aa015c0a181b103fe0de48cc42398082453c49080a683ff07bc033854f08aa0384903837d27bd06c606287e1014105e60f7813d82ca057205ed259054500de01b817b01ce00240098037007e12b429d829d017a07cc2f382030d8a1b0c352868f027a369c054810d02f2151c8848d791aca109c7a18d7682f3153c6c389f31ac902f6256853b01ce00dc14e803f03e600242f3801302f2080c36286850d4a31ac03a8da706aa263427d854f20c6361c80089470ebd00de0f980e70012179c00980bd0a9e13ec11c81b1231600dc148818103fd0a460e981d50576079c1a88e6483ff44141aa898c8363039c004801303e6179c05e82390a7606c41488d4e836335848c58d5d088e018c073808f03ce442415d802d021a074c0ff86c30d821ac4347873103620a4c053804111dd0a4e161829307410a460738009002607cc2f380bd0472462c6ae83cf130e053c34e42398a76260c0c08d610d3a462c6ae844701ce079c8848d51021a074c0ff86c30d961ac43a381b308f2143421184271abe07ee22d88dc817b039c004801303e6179c05e81fb0302260a0fdc54713e6358c6a78171130502f611c900103e6039c00485e70026023c29d80bd03a607fc36286c30d821a3c0fd8d5d006e02a4053842300ba074c2a3845513e6130c49a8ec11cc250f40c181131d7a26141ff83fd0ce61cc410a829105860a8c75441fb81ce00240f985e703f6151c4f98d8083f70da40738009017a074c07380130a7607fc361868f006e02a421180a707d21b243b8800903e6179c2a3845503e227cc26189351cce45f41c48539287a07ec4c28eb50cae19a476382f507960f3c20085c51d990da603180e7002614ec00480bd03a607fc36186b10d82023c5028547126a3fe46c083e91d6e3b1c733844b246e417c1b487309b03358c2648d4e940b039c00481f30bce27ce2a381ef09862506252815c89f30a0412d40bda0023622009c1c50392004c27c80bd13e51b3608681b88473151c6c340bd8026))))) (q (q (q (ReplayFast.packedGroup 6 0x44be2fc85e0a237019408080e0a2230f9c1f48df30a8e37d2887c731001a092284ec1091be6038c06680c91bda48fc5f183ed0d021a2c38c8747213a11e4286853b0a61441634e8deea20337a40b280e3006e3baa87dc1d701260b3c061871322d243d60dc8dde919b165c15247cd8bee042a369c093059e43221ffc15900ce05941918443074a34e41ff8df521ea1f346f7844b089e1b4c6f88df71bca027417480e08f9b110c1ed43ffa1b20e9469c844302b2019c34e8def0896113c6f88df70a8e0ffc04e85370a62379431f8519066a0ba431180e1119a164c24486c2874b064c1d243ff80da02fc060844308ca055c0ac816506460ffc6f590fb1bc206942a385370cae0dd4388868521b61f3287dc06720be48ec3698df4a1f3115c33485470a6d0ffe0ac80670886112c2278df11bee027433491870a6e151c87a43a5831e42846f983ff1bd60ccc19d83a51bde113c79182eb1bed0e961d28ff6a1eb42b40d2810321b342846f950ada47642862238445212b3bfc6f743ff87fe040c0d243ff87fe0692369c0bb0182110c1f4844b089e37c46fb809d01c20b9416f8de71bd2086c1368249212a01ea1ffc15702b2019c191844307fe37bc225844f1be237dc04e80e105d20b9416f8de51bce37a413586d3210b3d0c6ef505f8322442282bc069006e01d46f18035043a00f4019839f1bd91d060cd80ff222109ee0318445012a03cc13d83df07ca37b46fa91b51bd2411c20190c90e621a6486d86c10dda1ccc3a0902308e60bfc1388eeb8ad2378a201c1d103aa074c6ee8ddf0326047c0ae427b81e60e640318445012a01942018de9208e09ec39a87452192075c0ea81d31bd637746ef811f1dd611f482acdf503264422775c099088a17942f48df7230e43ec2c284070a1a0702201c46507f646d421d923f02020a2c802808715f6378c00f82671f22379213dd04721b609ec0eb81d503a637ac6ee8ddf244e0c8c19b8de5236609ac1248de3042a012c8aa427ba08e11141cc80f300c6025439886990d821bb43998eeb1bc640a4802902301960324066853b04f614c46f2850d04d6100c23882fe9dd7411c0318095088a03cc39886ed05de07cc13886dd05fe37dc82a83908e831bb48148de3230a37bc3a08eeb0a7623f40458ded019203347a2909c8e8340a46f184450e821bb477588fd1bda48fc1ef84789dd7411c13182831dd637946fb90eb05fe37ac82ac5e52305411e16182c5058e379c6f28225206b0a0c12d502382ca08027fdc1931be93fd66f48ff51bca3ca47f54ff59dde37a407a8273007601e434486f51fca3fae2318df69fcb37a413980f505963bcc2f4926105fa0aac6f34fbf82c6377276bc0cd1dad09ee10e827b04b53ea600882489ea73d4c7df8ddc9ea713247d48df5033625cc22a8de91ea637ca7dfc0ff03c2063c0ae801d1ff6428c6f98eeb051637a27d1c4631f5237740f08fa29f5313246fa819b22ca1524808921b0a093e8e07f818f02ba079c0b08891003a377c19182df05d60b941748ffb214637a46f58de71bca37cc13180f50436424a7c6c0ef00f13d861c68dea9ea73bac9124eef87ce0f941ef8d391bea45946f64eeb9dd63bbc69c4f3784fe43d40434ee982b20d0a69ec0931a79146e02c81d103ae07540e98deb1bba377c22a854700ce026408f85370a62489c333851b066608847744dd7849e1b3c85280011bad3cd6132826d1bc634e4799cf2d22ce37ca796c26b1e5a3cbc798c6f124513cbe2b8844f0e46436c1e98015123d3cb67948d390512012c16a857107ca02246fa81931bba0ca49149023049d3ca607a82d504da3c9e1f386ca88a310d42284f2588aa0bac33485f70bc13c8e22584471be237cc04e86aa9e3710d46f64f1783b614746ef4f1187aa37ba77fc3d51be11e8e3d18ddc9147228c6ef4efb9bd60e2c6f04ef9a45e3bde7f68de69de737a4777c2cb01ea098c1f386cb1bca17a413e8de3007645dc03c4eeb859617a413180f505060a246f28de30ae2249c86d86f105fd0f360f68161012207b40338eeb1a72064c0c78df51bc20f941f081d31be637b4081916720ea11548da92331bc6098c1418de91bce0aac6f282c701e2455c34683cd0dd93bae0f683e907c60f9c6fa8ded1be611542a392990a6e048409186670ac6188a774c39f00653b9e8038edf84ce378a700c14d0985376607091f31b9b11542ff4d959b2a37341f38fbe9b2b0f7c1f18dd8988b19346224d679ace36540b98ede9acf061c6b34dfd9bfa0ac41558e009bfb37f41568ee49dbb4b3c5084ed19da204c409a8a549da326cc09c897c988b193c3288c449d8b3b4476284291be53b4621584251be1242e077890b1da13b6611494409daf00c41ee447d888e14f41f2847c821f043c8544743884a3b442c487430e66101276ac26f00f53b4e02b814a9da31094a594ecb933604e44bd4ebd809a021a754c987026a2a5a619c64b0ca230ca72bce5710c23bda752c41327bd3a46280852e9d0b18bc24d865920424192740c38f10cd39fe2d28fe49cfb0c4c2a988949ce7083c1c848d98ca2193446c492389b613844914e71814a04e40e7483ba502136c41d4e6f8936136c2584e6d82723a4270cc49d026612c2706c297013a025c04d8099014a38fc7068401035a23621fece1907f939ae953886c9cd3) (ReplayFast.packedGroup 6 0x34e407a8de10d5a05bc35746ad8d5e07ac6ef81f11bd6078c6f2832d21fe1ab40f18de503be34e48b3923683bf077c0f88dea83bf077c357c1ef1bb9077e95081e31bca0cb416981d10d5e077c6f080eb12851abe0f18de50d5e424413781e31bca0cb40e880db114e44dc0768de3239a37a22fdc5fb092908964668df083c7078c1128de101ea07849498d38844b078c11281f3214e34e413f816f1bba07b41c850a78302078e11281e3214d465606e80c90929078e0f1911981e203b477ccde101ea34e20f1c1e30de21a148ca8d3901ea0bbc0f8839083c7078c1128ef904fa378c7ec8de7058a44628abc2c50556455a8cac225050209f46f48de301da00da8acc5331bdd078e112827d044a378c0f190a7850237a20efc1e103be37748538dde83c7456469c803b06463be407680750d021a9c0f18ef71bd5078e0f181ed03d237848ca8ddc9def03b416488ef05563bda8acc22501ea09fca53514987b637ba112c1ef044937e610e825a844b089495142b382de3782112c0c9003e021c6ee8d39044a45246ee422582e64a8c6f081e31bd6077c9188ddf1df2345c10a821d044a378c6f3835b1472073c35f865505660a6c6fc86dea29334e477c80eb02da48ac6fb92a3043a08946f18de7007601d434486f5229237ac8ac9238a45734e40b680eb03a24254928922b0002000c01d90a91bc60b2c1688de92486379a915c16d1df2494407581d1245601d4005925ea4574a8402e8ef903a203ac92891452156377c16b81e91bd53be677c82630192036c9154ef981b634e492a8ef8a547036c12d5239a47237a2950c1811bc20784949c1731bb94a460c08de0a12b113c2269094a51f0a041c852518646036c12f52398192469a8ddd2471bdd46568688ddea0fb41f46f188ef05563f646f3507d83e641f41c8518f864609828a7c0871a7145261128de7043a378c0188029004a46c46f784c91bea118c8c3866903e2004c92990f90215403e0f681629e8737cc7fb8dee86e309fc1b84ef984ea378a126c26305060a0413e8d391bd2378c01d824d1bde0f9c7c6868121be118c6f482e90bba161477c424d807611942308533049a37b42c283ed1f1a1a0486f8719245e379c8e98df11d8a11141cb8404849b0ba423085dc83f307e46f58447049a37941738f43050648aa7a1c24d1bca03d46f080f303aa018c0808de9210e379c440c28324c1093607a8de100ca09342b88df704f637c47a181011bd20b1c44091b29e8702748c3424d842e0934440cf430da91c060fc8deb04c6099c1388de51bd20b9c080922a83f303d46f0816f03aa018c4408df3088e03cc8078de503f2098c1388de906e3040416d922a86df007c12d41f980c603d46f081d502de111c079900f1bca0c9c7a191490d5e42cc38a87010d8a1b4c1ac81f91bce08941b7809101860b2416b8de91bee09fca08436f839a1adc7f0870323ca0dbc1b882d710ad452607a8de103aa018c0aa800b2462030c04c81eb05920b5c6f48df7020245227a1c0f51bc205bc0ea901b02aa04349188f43229b09ec6f8500f864e085c13382d304923e8e36a90db203643247a9c00b02a9220619380f51bc205bc0ea88811bca085c13382d3049246ec36a8ddf0e260dd432b81eb0a8e5152440c0f506ce0e442fe914c8e8309fc1c843a3a2de37ba07ac0f51ea637ba07ac0ff01ea379414191470042021a07ac0ff200a378c12088811bd60b4c7d18263051637a419290eb0daa436c37f86f10e8237dc8c791b11bce00841d182ab010a403c17d818f1bea03d48a78ddc8e8303fc8028de31f46098c4408deb21d6436c37886d50dfe0a2c6f48325048248a46f991951bba1d048a78df4a32b03fc8028de31f46098c4408deb21d6436c378828b1bd248a46f9845303c2063c8ca514f829e05dc19f83590a963f427d1c8811bd6090407f92251d7a022c0438df51bda063c010914f1bba0cfc1968ad707d63fdc6f94f539ea637dc7d184471be617dc8054fa39ea63e8c6fb5237a366378a440c45f110142ee1ee839b1bd91d060ee82c90e8234e4076894302e609dc6f290bb0e2a1bd41ba82ff0cae17947f68de7012619d422185bb1bee0ba42f0518f88c203fc032809b05ca49228add02b1bc522064408def1ea637dc1758f231f45220603280ff1102379c8028de3246e0a2c6f482cd042e098c12081e322b6092436890b1245e463c6fb85891dfd48de03280ff03c640146f18241244a3af40438df500360084070826705d637dc1ee8292a31f0bac8d88461005603828adc32301fe37941948ddd22b6063c8c74f1b9e3612428eac35b036947261558273158146a62f285e9092a37ca8bec1d503ae45de6ee83371bd53b5e09094248f8f01743e387311bba074c0eb8ddf1bd60cdc91342cf84320b34134824a802704246f990a101c6040469c81051bc245dc6f28093019a032c0098def1dae096c13082630f8e0b3c6f5912d86620ce47de4013820a37840808d3902da0754049805d021237cc07180cd01920f9c00986810d161a1439887470da60b446f58df7230619a42f2912d0a6d45de0ea82cd128545560b2816d02b6377257dc1f10cd2165ca61443b9286379207acdf11be603d40798de91bc246d414592251bda10ec91f8df507d62bea76fc2630206464c76f514f80963b7a8a3d22d07b9)) (q (ReplayFast.packedGroup 6 0x3c191909107993fee14d86691bd51bce195802f0de61eae1ee8dee8de7009c0e8832b0d5a37943798df71e6a37a488d86e08de70cac3568de5053637ac33485e10bf209ac6f443778cca0cec1c3432b8d5a3794195845f1bde0ddc7f546e184de34e2195c32b065f117c6f7432b88aa37cc3568de50656379c7f5821b003a247c2b886d90e4e0cbc1cc850f88b637c21bbcf351bd209bc7738d388657116c195432f888603341e987ab07ca34e47fd80848657118c016920305490a6e8bd8463004e008c0e880e10de61acc8bd91a9023e377c0ed86ad1bca048c090810d005e00b491c829b1be2497c15290171bce14348ea429b805e45ec8d88def2352047c6ef80910172076c3568de500c2048409180270046074407092390d421cdc34f86e10de61c4c359810d005a0e6492882a50bc6379c32b866304360d6c1bb829b0c4643840da832f065615442d3850ea4a301840e88585080e143495086230b2a4942950c6630a714a4e2c28407073248aa92fc0610b0a165c928d3ff1bcd48e60e891b11bde111c6f99239089637c291cd2390912122c9d485cb0a6d1bce8bd91a9023e377c0ed86ad1bca018404880b9018642840178121024645ec08f8ddf03b6024405c86ad1bca01848d480c3004e008c0e8844301c21bcc6f99143020637a469c826d05fe17948d88def089648e46f848cd919a379a91cc5dd0bc2164c91bc6630c4548ae8d88deea353008c01381d101c603bc07084571be545ee011802703a2362c6fb86ad1bca018408f8ddf012202e40ed90950d3e424401783d91bde15c41928f5d23663cd41378de31bd245a68038d389e8711242278f42a2af1a7c38a91688d5b008c01381d10d5a362e07180ef01c211546f946ad89f237bc031811f1bbe362c19b8deb03b60484091833d0c460c8c04880b90d5a37dc8ab8df3088e1a7c38a802d22d2379c2ca86a4a2af047c6ef8d8b06460cdc6f584f91bde1ab46fb8023004e0744873845701c2042437746ad80c6076c04880b9005a113c34f871522d21ab2887c2831a720a0477944f9805e0f621d0c27d1bc502e601682c3074202e4130430983a2055426485371bea152415940b986320c8c27c8df706120e8405c82c3005a096c13182811bd20b141648de71bd6165419b83390c4637740938ddf221e0a0c69c510f82e6451401d8f5289f30e84161802d059613e46f4430987420c246fb82d1207a379a184c46307420b0c0118027005a074407082a51bce0b146f485dd0612096a57dc66915f612a429c43a19bca0b4c6f582cd0742379a87fd1d31bcd434e01883d8a12707440b1501585be4052843cde101c637a40b681d506460ba40e88f2502aa406c34380371ea749546f14f25821a06e4918417980c2086c077826f064a424c89d8ddf21b61b4c0eb81dd1bc2377408f905f02f245ec6fa4ef985b2473234dc26d293511f62b88de505024982201c46103a20b7c88d801b0d350a4e6f28def042e247c36a901b21b6113c16a816500c203d46f081e31be603bc1498df50326100c6ee90c906523d4a149c0ef1bca37bc10b891f0db21d1c07a8de1052611f42f491b51bd13b7e3698de6830703ac0c18076910322046f28d7985b60a0418648818dda34e422380ef00c607442b88df708c60b7c2ee91830b0a37ac440913901c2379c04c821b21c2377a440c2d300ce37740ee89428ddb074407a828b1bc236c413d8df108b644c488d8de505be1bb233dc0f51bc209ec6f8845b013a074433d8de9020244c42fc8de50ddb15c46fb467b8cf61abe35782711bc51abe80280cb24aa09ac6f2467ba08e179407a8de10806111c07780630cf6378c80290290196064c92a8ddd1bca0bfc19486f10dda436c887467ba08e179407a8de104f637c422380ef00c6019433d86af1bce35e46fb8571110237926bcc0cb08b6165ca0b8d790cc651fa33dc45b013a111c077806303a2038433d8de50ae237dc17290871bcd19ee0e888bf05d2379c6fb809305564f2a0f1d1851bde03d46f084550206078c6fa84030a8e12548b385fd1bc637a413880f51bc217f46f480f10bee37dc165844f22ce378c2f2810300c601940e8867b1bca22fc6f386af81260aac869467b8bfa37a42fb8df70596459c6f181030d5d078e0818455230a37bc03281d122ce378c0f18de9051646d46d88ded01c244c41ca83e105be37946fb8edf2929078e8b38de3020611548c28def01ea3784078904703c641d413182831bca1abc6fb8f250bee37ac24a81d721d614ec33d46af81ea378410b80f100ca074448f86d521b61b1c378915705fe379c8d492330a7637ac0eb820083c70bbc8b38de3020611548c280f500ca07440f18df1013a038413886af1bee0a4c17383908d5f03d41778f250721078e8c28def1bda0f8482380f51bc203c48b38de30206115403281d104e2078c45f82831bce0aac56041e39bde112c04a806301ea37846f282931bee3c946f581d7211a43aa077c0ef01e63be20e8c1d11bde03741ed41df84de24da0e8c6af03be37cc22381e31bca01840e881e51bc203cc0f881eb1bd6377c91882d3065a024486490a921b605940b68d3903c6379406490e90116378c1319136a14f008404246ad8546379a33dc67b0da9077e0ef8d3903c637948538de9058e1ab2853c0c901b60a2c88546ad83be) (q (ReplayFast.packedGroup 6 0x15c423c90c921521b3c39190db02ca3cd41288de9002a085c8a583d31bc637cc1f382851a7111e627c8def018611e46f243d78186379427c8def07ae024c6f382e51bee11e62b8836087af0f5c6f480cb018637940078ddd00be02e4086801d219242a486d816508f237dc1728de72276098c13690a31a7111e627c8def017215c479a824e87af030c6f284f91bde003c6ee805f01720b7c16c8df71bce15c4049908d05e50c260448d388187030c1708de705d237dc04980b905b637a488c800f1bba017c1738deb03ba1a8439b83770e621b0434f871501be07441848de103ba14c429c853b0cae08040a9837486ef01846ef84f91bde143428e87c51be10c2606182e11bce024c05c82db1bd244640078ddd00be0b9c6f581dd0d421cdc1748df701be01846ef84f91bde13246fa85490b2e40446f8850d0f89030e1bb84f91bde00b40618df7221e096a061c00f1bba0f5c0a881530d3601846ef812509f237bc02f80b9021a00b4094846304c2030c80d83090cd218fc1a143d787ae34e4016903487af003c6ee83770d3602e4086802d08f20f5c0ea81dd1df519ee231866924a5165e22d8e0688f313e46f783e700c2377c01781d1012a00046f8807708b6147420c868b0a62108c3a3853b08f10f5e8c790a886ef1a6c0308ddf09f237bc0078ddd017204340118027005a07446f98fa708aa378407081d5020634e40b684c91bea151c298851d1be2025434b8225807a00ec7758dec836b3d846f04129805a024c04a82251bcd018603083771bee04a46f2800f1bba076405c802703a20b7c8d481b52236250c69c41b586ee3faa030c00f1bba04a46f283291bd201840948de509f237bc0078ddd0046009c0e881b51bd60f5c22184471e46038491d8d390f6637821ebcde9036a37ac88c83771bee04a46f2800f1bba076404881a709f237bc02f80b90046009c0e8869f212213246fa8463230e460c33488eb21f2494c57d8df30216379c33d82f2836b018488c83771bee04a46f2800f1bba076404884f91bde017c05c8023004e00b40e881b50d321a7c34787330e2a379c23182a501c216142cb8df10732101c28693df0cae0dd20dac4f91bde003c6ee8023004e0744221844701c237cc081923b1a7235c46f04061a2320ddc6fb81291bca003c6ee81d909f237bc086802f03a2037c17582e51bd6379c196835b00c21a3c0da844b0a1a37c421085d70a710dde0948de5001e37740ec809109f237bc05c8571089e1ad43588de922320ddc3568d39065a0f5c6f546b18d6a037c27c8def025237940078ddd03b204340e882d905ba379c6f5835b065a13243e086ad1bea1b4407786b11be63d340da46b58d36003c6ee81291bca0ca4356c4f91bde113c0078ddd03b202e4048805f0d421c9c34f9091025237942b8810d21521b3c1288f35002a085c6f483d31bc601cc8b4469b8046009c0e88d8a8253008c01381d1025203bc88c8df31bd20b6c8a141298d36003c6ee812905c20b9c6f38deb064e1a3a094c6ad1bee003c6ee81a709f237bc01681d104c2096c18c910f025237cc26484a91bea1ace22a85470a611ab6048800f1bba076405c805f034e1a6c061901b28c613e46f7810d005a0ba413083230632118c184866906851a6e27c8def001e37740118027005a0744221844f088e37dc6f982e921ce450c13080e10206421c69c468f801e377404881d90172017c8ab43d785ba0b8c6f48de7223209b469e43cd84de37921b9c00f1bba008c01381d1233e04246f59131065a3792195c3291bc9047e08f8078853709b434d811f800a0922030c6b50e2a46f2007c02f065637dc915800f065637dc16f8de905d2379413582eb1bd60b946f391a5001e0cac6fb82e91bca018408f8ddf05d637ac1728de706b6086c16f8de922320a6c06f80910172043401786d121b642c435890c9053e06d4225858506e50cae1e686d1001e0cac6f482db1bca0b746f582d91bce0f5c6f783250f810f5e00780df07ad0f3608f8ddf001e0cac6f482dd1bd60b646f3835b05b6379410d829b01be02e4086802f21621ac414f81b50b0a16241b9c50d084237c2195c00f01be00bc3d5810d023e377c007832b1bca0b9c6f582e11bce0d6c14d9119012202e41e68d3900ba113c06186b3036a1434389827705de0dcc36e86571be63ff41c843cd801e0cac6f282e701ea4dda195c00f01960074195826304da453a1bbd1190ae225247998de2865700bc7a1806122320a6c007811f1bbe024405c802f0d3e42441958deb0536047c6ef8091001e037c01783dd1bde15c47ae432b81be0b8c6f3821b123e1eaa14dc00f01be032c08f8ddf024602e40178023004e02dc0e981db1bc237ac8c380f5249a0b9c6fb8d391bd2379413683dd1bde1b2c79483e907c644446f98df51bda504c0c884350a3e1a3a007c02f06561eac1bb8df70de6009c01181d106560384071829b1bd61ab46f2811f1bbe02e42b8844f079a37840e9800e879b038c07a923b1dde1b2c69c43778de6009c01181d106560384071829b1bd61ab46f28061023e377c0488123024202e40178ffb079a16148708df106ee48e43118595070e379c191821b22761b4486d90b10e66432414f81af25250dde0e8829b06ee37aa870c59306ee188a1e6cffb06560a6ca108dea801f018404886cf0d3e) (ReplayFast.packedGroup 6 0x3d46f081d503c637cc0778447219242cc39886c103f237dc13d8df108ba0744811853b0a6214dc28e86692462472c6f542fb83c637cc0778447042a377402f80f51bc207541498de9208e1cc4360869f0dea07e46fb827b1be211746d88065001e07441ef8ded073a23f4811853b08e614c429b82ff0a32198c13888bb1bc507e61498de9042a37748c28def03f213246fa41f99bde078c6f981f91bca3cd417982fa852703d46f08db103c637cc07782151bba075402f8101067237dc2249007010e022c0b78de30042067c1498def228e379419482d51f4646ca149c1e31be608546ee83c703f21c04149433983c637cc07a8de103a2100c19c914d1bdd078e10a8ddd01ea37840b781e284034464100433988ba0b7c88d4215801e07440b1815d06de37cc07a91851bde378413d8df106e608546f483711bca46d46f68101013a03bc1d286ed08b60ce4773911b058647721b9cde103a6228a1b7c16503c5085610a8331a30a37ba10ac00f03a208541f289311be9085610a80f51bc2003c29e9054842b03d46f0827b1be2003c1b78ded00ca01347218215208e11940e8837321b6058c0ae832303260cc486e8de486e703bc00781d10d8a04f4100436f801e074449883df01ea378413d8df1088e018c82380ef1bea14f40c2836f0402379436286c90d8209ac79786f50e620bfc6fb80930bca43fa1b7c0f51bc237d429e827b1be20f7c232833181ea0a0c04e8065001e0cc41388de3043a40140258033019602241d4895d0bb6067a198c54f15fd07e614183c70662064c6ee81f91bd248b435782fa8673111c1ef916c83f304048038f371bc60c8c38081f886630a0c18442fb9bde0cc46f28f2d0ae2378c17d8926866303d46f0827b1be202742f482cb0b5e0194223806301de11940e8828324521bd418481931bba075434f947d10e10c26045808901960dba179cdef1bca0bcc6f1821708c637dc48f82fba1b63cc2179cf2d1fd50abe8c58dec80df03ac191805d001e07441578de921f601bc86c42b3a4ba378a037c10903a2110c0379130855f0bbc3b042859bd209dc0c0917d0646446400781d101361d846f5833706720cc46ee90570d021a9c7928154802704146f0818100260a049384013a4ba378c01d81051bc204246f9805d01c645f413a807505021a1493090a11bce1b4c009917684a3003c0e884c91bba0cdc0b1417584da0b1c88c800f03a21a1486d807b053605940ba832302b5090e2ac856a82e300ec16591190d9601e46f2868100d2437c0e882cb245e1b2c6f388bf1bc904a61d3856a824f0ba444640c3820e17dc22b9152818303046f485f708ae119406180cb2476040c6f08d39024e37940b88de702520b1c0c091190646255c8ad41299bd2378469c8de5025237740079092844715a41464171818237a423280c3247637840818d3908ae17dc0938de50252377400781d122e603046f482c704ee44642d784651a2e44ec3e490db0de20bec157927882530ca43d941279bd209dc6f081810196446492a85dd1bc6161434a8fd9210e3bdc8bb40c39bd217dc22b81d1018637d409481271bea0194033806b1a7206840ba8def07d21fda094d11905860bac17282e91bd6379c6f2832504d644ec86d90a50de21a0417d82ab1bc6459c69c818700f60fbc1f483a31bd9030e2fb84570185049e2ee92a701c1047e3d18d388183115c08485f70182030e2a384948183115c2fb90030182019403380691a7237740d081751bca0ca46b687ec818347440e892a700e502ee14090d304b502e68fa8dde80c30e64226872107a615c46f280630e32437c04a800f03a201846f387c50b12143405c8de905b60a0412d8215053e0d6c8398dde8173446439881dd03b637740e08dde80c30e64226872107a615c46f2809505c211f493092551bd23bcc1318de3223237cc3e38de108ca48ec38c806903a2115445f8de720261f1200acd39017602fc060806100de074400a807385be450a037c00f0052006c015809d1be2112c1118dee80c301a421d40159bc234e46f480150886074407080611bca01bc8438d3902da02ec060907c80df378469c844303a20054334853703a247848c14061817602fc0608942802b0ba41758de51ae237aa007c1d1004e008c017800f1bba13e46f780611bbe049409380150886113c22584471bee37c46f9851d084210642c986230cc63ff48228de10a8e43c46fa82e905be0bac0b88de51bd237ac0f18d711a7100560618de509f237bc0078ddd03a213246fa801501de446434d8df31bd2037c2a3837305be0b642988df71bce15c417988e906ed005627c8def001e37742648df50186379405c8023004e00540ea81dd1bc237ac07a867b1a7237dc0378fa71be63bbc13786ca80df037c1bf9252802b003c6ee80c31bca0ca400a8deb09f237bc0078ddd099237d405c810d07ae0a146fb81290cf60acc854401589f237bc0078ddd0186379402f80b9021a0cb41eb82851bee04a4864869921521a1486d8165002a0f3c1e8806f226e047c23c8de280df05940618de5001e377402f810d003a098c121867100de0c2200ac00f1bba02e408690a902ca017c86490db0e46030c6f284f91bde1b3c1288015042e0f4c6f1807308f340a469c428587ae030c6f280611bbe13e46f7800f1bba017c05c810d0046)))) (q (q (ReplayFast.packedGroup 6 0x111c07a8d3907ce001c163826d2232017400781d10e62432434090db00f609240b28153066101860158de50436024c22380f51a720f9c00382c704da446402e800f03a2018439890c90d02436c03d824902ca0cb4198406181ea34e41f3800700563794163826d2232003c0e881dd1bba018412490a50d0204f403d406180560c946f2402b81ea34e4003911900560b0c1748df705c2379c0308df3017637bc1f3806f1bc615a46f6803d04ee03d403c8d38817701846f9802b05c2379c1748df701be03d469c85331bda0f5417f8df080f30abc34486f5245101be01d8273055626bc03c406180c244fc6f7406180560b84174806100de37c4428845080df00ac1708de705d237dc2c48061000e446417780bb0ad21a52030c02b05d237dc1738deb05c2379c1618007223203d469c8ded007a0f8c077806f1be20184340827700f103be88c80f51a72098c13e80791bc61a241558f7080df03d469c8ded07c600ac1708de7000e01bc93491c91bc501be07a8d391bda0f8c01e802b05d237dc22782e11bce024c1738deb0586001c0378de104ee446407a8d391de23c5c93b8ffc817703d413b8d38805701a400380f51a72074405d8df3216a37c40158def04ee03ba015c0bb1be601a40e8845301c200ac7fb40ef817637cc034800703a20fec22a88bf01c2379c0608df70b1203bc0608df708aa001c07a8d39092a44440b883a110b103be0608de7223217948e0859d1bc609f443640bba30a37bc00382ef01ea34e40e892551bc600ec13982af0d121bd47f280bb1fd6223205dd1851bde001c17792551bc603d469c827300760abc34486f51fca37dc88c824d0bca03bc6f380bb1fb103be1628200817701a400382ef01ea34e40e888bf050a3fd46f040079bd2001c07780bb1bc903be07a8d3904de049c6f98de9000e01ac14980f51a7207440778de3036a379c34690a50d02077c0d88df1013a038416f82dd1bee37ac2248178836303bc6f181b51bce37a4149868d214a1a040ef81b1024e37cc003806b01ea34e40e8844502f237ac16e886b01c1077e6f4845f000d06d60d881271be637a4003806b01ea34e40e89139056615a422c85e51bda37c401e83ed121503be0938df31bd2001c035829301ea34e40e880ee8363049c6f98de9000e01ac14980f51a72074413182870502378c6f280ef81de1a0485282cf124e379c6fb8461227103be07a8d3901de003c0e8911302ca05cc19841279bd207440038453042a37942fe800708a603046fb81d100d644e46f382d10526049c0fc830c824f086c07a8d3903a2098c14383010496378c3dc90a5007602643408ddf209242dc0da4007852603d469c8def000e049c06085fd1bee0b346f282d505fa07e48e6830d1bc6098c01d821703be092c0d890a51bc21a0482441f985b2379c16e8deb01ea34e400781d1037209bc0fc42fd87320e5478d8df0859b001c0e8821585020b6c44641df889e4304a4a821b1bc63be46f341b181ea34e41f484950a9a37d2093c0071bde0a4c0e88df303be37c40938de7013644e48988de500ce377407a8d3922421c9c34583e701de06c433782d31bd60e344338ed4836307540ee81b4824f0a3c0ef8df11bde03d469c8df307ce001c0e882151bca0a047ca8127226216840d88df6842b0a4c07a8d3922421c94848826f0d19077e6f9800703a202748988de51bde0a4c10a8df705be038401288cd088e03d469c83e701de0b340ef42b385b20c3210ac0f51a720b5413780f51a7203bc79340d981ea1b82003c0f51a72001c13a826f0429001e1498def01ea34e406c8df301de0f9c003845d1be24484393868b00f60e3c94840078a1e110c6f7829301ea34e406c8df307ce03bc1a380071bee247c6f291210e461c9c6bc87450d161794157847b00763bac91f40d98526036406f910a81b3037c06c80d301ea34e40e88263050e0a046f18de50076118c6fb8927214a1a0415791431be50abe1f38f8c85270a4c1598dee85270a4c6f9924520020f5421f429381ea34e417e82871bc600ec1318293088611642308df11bee0abc17dc46507da3b1448583971f1a16c4340871908090a4e07a8d3905fa0a1c6f1803b0526379413181d10a6637b41f68f8d0d0242948758deb05ba0bea159c2931bca0bf418082b31be60c1c440433182ba3772184d1551bc10bfe2c48465089a00f41f68ec50e3d0bf61498de505fa17e41818df70ae237bc0e8845f05f50bf61498de5234e0c346fb80df05ba0b642b88de71bde14cc6f6858307ba0f548279175072637c417e8df3087e491217ec44d01ea34e407783ed224e1d0a17dc06b232e0382159c1d1018237dc2b88def08a6465c3dc429385020b6c149910b1be50a4e14092611bce07441498df705b6223405d8def01ea34e47ca83e708b6167c6f8858901ea34e492e8de3050209d458142938502469a05dc2db017509ee113825a842b0acc6f2420185560bf20fcd0b71bbd078e36e8df681eb03d46f082151bba017c0ea81e31be603bc0fc826305160a0c1448de91bca378c0b79047065246cc36a90db2122406c36386f102aa080417f800b08d61a7a0fcc33101ea378410a8ddd02de078c6f980f51bc209ec6f8800f03f2024484241f9852637a417d81f9132e0c248148de504ca378a0fcc2931bd2411c10a8ddd00be) (ReplayFast.packedGroup 6 0x16c42a98e1e800f05ac0bb818722d500161928374800717642f0845d0b3d000607a80030002001c0028de902160b2c03c4005800a004c6f240058002003c1698deb017200346ee8329000e001407a8d39000637840b680e3044a4512002c0f51a720f3407a80051a71000e0008007020a37a41648deb059637dc1638de5000637bc128867b1be9000e00082c91bd60b146f382c71bca001c066912d1fb100060038001215a000407a8015000e042c0018df100163c42001c00d1bba03d42268002802b0004003810921b1002e0068ddd000e03d4223844f1be648ec001c0151bed000607a8d3900023794001800584c609dc13a8de91bc608747c84003801a377407a8d3902e6000c0068ddd03b2377c005800f23e9000e00580011bca00140068ddd000e038c07a8d3900ba42ac001803b2152378c19180be800b003c04880b8800303d469c800d1bba05cc0058001006e1a02000c0d9000e038c07a8d3900ea00ac0008004806f1a9c0068ddd001e460405c402b800e00346ee81d51bc248ec07180f51a722f8c03d8ded1dde462c6f7400581b2001c07180cd01ea34e402e8731219242ac34090db000a01ec12583cf2291002e0068ddd000e038c06680f51a7201746f581dd001637a408481051be637840b680371bca0cb44ab802b1bc500de00580131bd1002e03780f51a72002c139826d0176378c10e8de48017001c07180f51a7201740068ddd1bd6077400590c921b642cc398868100de033401b8ded00ee379419688a70536018403882af22b101de03780f51a7201dc01d8de3017f087400380cb04c101de0068ddd1bd6077407a8d3900ba001c071800b217d00de07a8d39007a01da005c06f1bd600346ee8007018e03d469c800f01260254000800b1bce37c401b8de3043e4bc46f680bb00ee1a043538173239502ee00380cb01ea34e4131826d04b2379203bc00701c603d469c800f03a2030403a923b061100de6f580f51a7200346ee817301ea34e4005800d1bba077400380e3064e00da037c06f1bd500de0aa9097006d01be03780911bbe003c0e881b880c300346ee800701ea34e400781d124760182037c00d1bba077407a8d39064601bc33a8de880df001c07180f51a7201740068ddd03ba43248598323001e074408280619bc2434487a402b80561cc4854868100062f8c03b8ded07ce4562015c007021237cc0068ddd01c603d469c800b02aa15a480d8ded0d0e2f8a006c0070196003c0e8816302ba01846f4800d1bca0cdc6f58f5302ca03d477b8d38801b01846f4802b1bde003c0e8816302ba0ffc0b28323000e038c06680f51a72017413682c700de15c405d8df71be6042c1f3820d023e01ec0ba8681214a092429b800d0cd243246f581db21e901be0308de9058e03d469c826d005637bc00781d102c605741ff81650646001c0718f69049e37b48528681220101860158def001e07440b1815d07fe0594191800701c603d469c81091be60f9c0308deb066e3794137807b0d02429492b8007019a032c2b88df70cd244ba030c007020a37840848df3005637bc00781d102c605741ff81650646038c07a8d3900ba075c0098de505a6255c6f180610ae237dc2fc85691bda42745f18df10d0a474c76f4061800e038c07a8d3905a6255c6f18f690ad237b2009c00701ea004c69c402b801e07440b1815d07fe059400380cd01ea34e4015811f0a661a74085909d1dfd00ae00781d102ba001c07a802b24760692015c00f03a2057400380f500c200ac6f4406181ea119400781d102ba001c177820b021500ae08281a4800f01846f7845f00c237bc07a8d390056379407780071bba07746f581d100d648cc6f381270d0242944804007817e37cc03780611bde01ac003802b1bca0b1c07a8d3904da003c0e881630646049c34090a5227609241278de7000a026c1ea853301c237c46f682e505f637da093c0bf1be601846f780f51a72001c0158de504da030485d40ef817e37cc03780611bde01ac003802b1bca0b1c07a8d3904da44640e880ef1bce049c6f6803d07da03047788681012a00348528df10492116491983251bd5049e0308def073601846f783dd00c20cba077c0bf1be601bc0308def000e00ac6f282c701ea34e4136911900ba024c8648685018237b41cd91b103c5030601e83ed1f1902fe030910480df42546fb91bb00c3003c0e88061017e01bc0ae83ff02c5018600781d100c20c8c7df806100560caa030c0ef00c2059400781d102a20cc2030c02b1bca01846f980bb01ea34e4003826d058e093c36c871701de44640608df7126e0f8c6f683e91bea255c6f1851b1bc2115480592530bca195c2e4411f83220572077c02b1bca01846f980bb000e0b1c07a8d3904da446400781d100de058c0ae832302ca375a05dc57100f303046fb406f800e00ac6f280f5023d01861e380070056379416380f51a7209b488c81d11e520bcc1f384471bee01846f3809b05ca03840338ddd00de1f6402e873121923bc434090db000a01ec0a9824880df077403c8dea80c300ac6f280f51a72001c13682c7088e0f9c7948df7078e0bcc007821b00c237ac175806f00f237748d58099013a377c6f881d307323784334905f284205d42c286df0e6a0a7c0d7840680f30bac0e881d91bbe02646c980e080df00ac6f2821b0126)) (q (ReplayFast.packedGroup 6 0xe206bc20301ae031c034806700ca008c00c81430a861d0441c8007051a02bc3f487ff0fee40ac27782ac8a87008c00c81430e86527221dc1f30a8501ae101806900ca01ac01c87310e8621d41468065087601a403393670ad20e94262474380ca10ec03480670e820a342b484c5074a5232398c06b0072008c00c873102851d061ab87e280d7520c03380650e8201ac28181a080d71d04101806b00d2019c032850b000e1f8c3fb828d0ad202ea3a0c06700ca1d043a187f70a0e001a3a1c741040601ac034806700ca1d0c05d800704461f8a3a1c5070e83019c032820f0339080e1aa8263004a0d2c0fe820311851cde01c820f00ce01943938d7d03391c7640a881110364b6c40642038712523a012c019004a08fa0fec71d04de37ea05bc203016e07f239ac3e31e8d1cce28087268e6313f4393c06700ca083c0d1472589d2136c3ff472384d23bb2390c50d08311c7e2d388aa8e3b01946fd82670e3309ac6ce47178936185238ac5a30b6217b21cbc555072d1c4e1398dae8e0318a43168ae088d716642cf82e501790b8e171846a8deb1bd46118471185d1bd6236847318711bce1fd908e8de303fc0cd8ebd098d1bb62d488368dc3046c25e83d2839307246a046df8dbe071c0e28e8c8dbf00040e18e2a8dbb0d3c5ea41c9927e07240e18e088db3029400046d5929a04e423d44299c9a3f0c2148fb68da7024485e46a98a32116ca1e43b78d521c741db46d19fb613121cac395089f018c22790c68d9f16dc42b46cb8c461b2625484a700651b1e33585388d8b047479046c183ca153a35ac559055d1ac67908ed30ad51abe12c8c4e8d5b122c2ff46a78c96194462f46a19fba33ec26b8cd28d3f136c638469b81364a2234ccbcf079e3012276c4ef09da2dca156c0011d5a0ab475a4697827a04e44c546959d4e3abc2f48eaa8d27388c000468f96c20d344df468d925219aa345c10909291a269b88c8109c627e2166c2cf05991a160dd912309851a0621e8f7d087110760a8841c8cf717e4428467589b240c439483f28ce3154c30a466f93e61874907466d89be127c710465fa5064a32308c1eb0379181623991b88c071c1c3a6928c8af315e43d745fb94e204c44ec45e7875e090a2edc3ef07c235722e7d2cf1dba04c454f45c9805e00840a545a1a4d20bb22cbc8b102cd0b9e07a82e70749162e53d8139188516168168ed281cb039493e45798e964a322bac5750262369a2baca0f0272263208fc11f145d15863be8775076611b427592090a8a0724407453da2c623f4a5f84408a3715ac12194b08a1f143c53981351301143e09c813113b913e653b8139187d11f67ec826105d2214223dd283064107a60f488b488f3040c146446b8c361884a3f44618242403a22cc49f0995114e1b5865c88a3127c9a087da889b04fc0a08032859318bc164444789b24b32222c40f1cb5110e2d392ea8877083c2f3442781b64ef2165c1090595101e04b91348107062c04144058cae45c2201c64322e10ffe18c942685370a6c50543d7869e4fb21e9c05520c10f3616d924a878f08141c843a9a166436c7d491c4874f147480b43a58c3248d205dc0bb1b2a0fa41f283e11b9502ee05d83a507de0fac6e843a59f6e0fc46e340bb81763ee21d1c2e704bd0e8631493fc85270a4c1b1439b8efa11cc8ff43978aae19b21c9c58b0c890dde2db829e86eb1cb43bc437389324aec07a43718b52028a082c1e5020905c62d4817086df0f3c41f434789f6130a19cc15d2342058a198d43b2332130a197c36b20310cae12b85dc861306b49db4133826649b217fc5ab0f4d0bf6029915c85f70e3c2ff42f3894605449ed42e18c62126c265875d25c902ee05d8fc485b3188418b81b928c10b562398fcc85a333ac0d68ab8859f0b3c68285bf1a150b3e2d985b71a050b366848d110b62343a165c4570bf50b262a985bf0ae90b1e0eb87ca858714ac29680e0856716b43be42af8b3e166417285e0853f1e5c2f6429b89ca13a426d89ec8527024c87141f983f237f46ff4285a3b23c8213dc057097e51d212cc313064109461a1834505ce09ea127c2e704c1093683591f10a8108962db822484970dac5b642498ca20c5436b4225a0f2197a10dc4df2249085e25084131abe131200ac5590056090c417821f00a2005210ac6350eaa1dfc30142019b96109c6e441f9813e37f477182b71de9078e75481390262282207cc0f90165077e328877c83bb172c93b41db831e0cfa0eacd571ab20aac6aa4079852e01e20e8c741067d06d6105906e836713941e7931920d906c62c6926306b906be900906a8163013c0584187a7f631e4651417980620a8c15482e51f3d039e2b0802a8087010c07381c50d2606ca0bbc1991fa505d6025808882e311c42f6416d8b9619aa0b5c5cf2335055630286012415054e099920a82a300bc0108142827b04d40988a9a824f027422d9248823f04c455b4105a03e14da07ac6190c420d0a077c0a51c9903661ab8a3081830f3c2bc40bf88de20aa05dcd9507da374a05cc109201102a60548d6680f716b4052921680f3168c9bd40778c2215441df920f098a08c499240718b5e2142037c5ab0ca9018614b87e0806f07c429b402b8826167a00ac0af019603f481c82a4802710e4867843e801f193c9f8400d8c3e185c1a0400b8b56) (q (ReplayFast.packedGroup 6 0x19443268b689a2f0e147744c7190a245d42ea8418828b046c0a24be398e22f8a689c61f04a11b8e86584408ba70e0c2e986e283a307440ce4d01894a30ba5c2c5ab0b522e12675d02b000531e62d38b7898e3168c2d58ba6988728a42d389bc9867192c3268d0c985f08f411d803296cb1d145b2400380062142616d20522661982615c1a520ea153a613c379067d308e06d80c9061929f630b861f0c3a094408b815d01b607b453e4b43959e169c5a14be39a02169c5d4492789b6249a5dcd43115a50cd619a81a096cb1134a3b4b03840e067257fc48b090646aa57dc33f153f4984a08859a8b9b173446e44b78e961df425b8b9094fb157412d800c94f71944621491f86f6247a539ca510b5a29f2538c55d08991206244848101c128461aa8b0894170a3c03d4a09926e1a024f6c357144d27661ab89a0935f1d7c19f81890985262e22d893e930308b42ce495d833e068c0248ffe891f123c88b81090721255e27e90f69293362458c4943833a3af4262493f8942357a49bc0c9277d24c62508622925352143e7492789c22c6248fc159067d242e10381a2908f211c261490789b613a4508490188c649da0a9c49b02a523ae1828390889f0e6422748e98b523daa23dc49b027211ec25848cd8f66188a461c34f271504ce27881328397083c9064009839600240e648bf882e166220ec41d2751220614b88808fd30e243f448bb8616414a458c34d13f1229e295852d11471d1c3ed4883905e0e42440c401093e06b4826851690eb142449a4871835a2ee2436c30506020382433c37d24ee01cc1c848578d8619aa41cc47114f920de012833e8d1b07840b0442ba4c2167a212c38d0d19008e0118907084a10ac6a5482f86fa02843ec481ba6e619aa40ac4fb201920463d98344901b138463e47ff8a4e1d1a3fbc21101c11b8607d80b28033006437046d180321b4234dc0190d351b2e00c86ca8d93006436443d380320f4a346c0190d190f3600c83cc889b006422642d980320b62161c0190585049e00c812682d700640b54073803201ca3f6c01920291fa600c8dd88fc700648e347db8032220a0ffc01903fd1f6600c946e8f930064a3e47c7803247ca3e2c0191c851f0600c94328f73006487847b3803250523d5c01925291e8e00c91388f2f0064919477f8032476a3b0c01923c11d7600c91868e8f006482140e180320382019c01900651d1600c8fda8e871e243c0474196020d2c5e84737a3d64cdc059473380d64f92398c54f041e0a6a393c5070a9d1c961ab834f13891c7601693c68deb06b405281cc8bd307cc82d45df82721ac400045438786235c26242ad816a1fac02784c4840702d43f580510485080620991830b3907f61228d2c829300648af40e7851e01c2035c6510c9e30cc613806b0a4630a2035c6510c9a30b4619806b01ce30c40ee814881cf0064328864d185a30cc03581dd1772193c61385cb11921604827852b15d630ac1bf8381048a097c82185ff1a561aac13b8d1280d701ac61986510c1a039c31d8b6514e207d44ec83c9184a04e490f87530dfa0c8411a857f15d5039e3288c3301ce30bc61884e103fa0df40a441fd8ca230cc3268c2d0c9e309c0fe866b0c2e20220fec06b03e6194432985af1856177c83640e78ca230bc611820301ce30c410084e103f9080661986510dc608045dc40e7986618ec82785af2572039c94342038ca230cc1be8bb90cce080495c853b091a194437a8c3306fa2ee4100837f184630bc3058601250e1ddc3ac84cd065234b42bf825e840319441a78c3083fb16bc615906d247a05c2073d3b102e101ae00c81fd0c9e19446138c330c9a30b40358c310c7614ac46485230a5a30a4073868b0402413c34685d71a4e038437a80fb20cd080600c865128de0e3407d8d2720ce1bd2073c0e7003219443278c271866148c614852d0c9a30b429588c90c16180430485af0bae19a461580e10722082c4ec84e30a821ddc3ac8783208213345dc814f1c260cfa073c64f0ca2309c619852303fa30bc0358c31209e49dc1c58d231a5217a4693848d0c9e19446138c330c9a30b42958c2b07b634942b88d211fb2039c12741fd8032193c3288c2718661934616806b186218ec29588c903ba16042e5816d17722bac615837f28de091412f830b1a423e9c2ff4149869e2ee2035c64f0ca2309c61986010a4630a4270849680d3193c7f9406787721302032c271217100e6322923d0dd9009676b815c804708046a3401980720194035803900ca1ccc01180190c9213ec0a4820310ce01942bf803900ca1ccc012806900ce39043f1833f071207f2101c03900ca1ccc03480670afe0e2c19f8e4080d7191c035402580ca15fc01240d787c63e0206ac55327c101ae032872720c63ce2032c0650032008c39b81431d02035400c80230e6e050c0348067291a35b41d2806b09aa130c392406b80d2019c035833f06ce019418387370e39035600c80230e6e050c39b881500ca01a40338867071a0cfca4c406b8e6e01aa063c6010c1649b2035c2030559019603580d700ca031c00c8023028613541018867072220543f18367291a15f46b6871c818f0354063854d0425019606b8065041e00e2032c06700ca06746be8038855b1d0443a40d780ce0194011801901ae0ab40a180071029035e06b82ad8e4e) (ReplayFast.packedGroup 6 0x3cce1e0856a8c0b13d43024f31a752357a797ccc9079e31d2796cec501be3582794c25504ae3b12776cfd91dd93c9e239846f15113c9666484d719e13c8e2cf85990bae40aa6ecc63f22120d0a339cc71073a45d21e5c67307960002130c261049e376278ec6510c9a315a61acfef211619aa363c2a3207e036c06f85d70d8d27f6010801f0bae175415184190b3d27ae2d685ab196d25464fe89ea809f4bcc02790cf015e10e406692e68073193c328895100d600e461a4e938d263a4a78dc1fb0b310e7e1cf8f1c9e33198ca5785989e2f14a43e34f13815e03ec77b4f1198b23bfe20191e6917f05ac2cd417983220cfa0a4c14902f200ca2cec59d0136052445f803298e7136c63943838c7e0e0c87648f3a50223ca670d2b10f4e479c3a6862919c2289c6658e1915613bee23182ae9df326d494689b29def505c3564d8d89e62e0a479c14912611cd66c688f307da1cd226ec559045e36ba0a9c4dd02a53bce1ea916f0b31239606f826083f3118c29c416983f205a44724ed5945628bc2d98a329b7f36fc7798ed49b7f3eac6df83e91f5d3bd6a0c92069dd740747754ef387de0f846e04a09a8aa2822778c1ef23313bbe08580e09ddb512c1464eeb9fa6153a6fad40f18bd33466678df51881331666892d119893a2e2af817982f23a2a774c0cb019a1782773c2890175334666a92c519a13b8e325913c8e5f1cbc3224edf8c96193c6014e25882e1b2472a48879e3238944434edd8b3e23b42cc49f19f9e27c276cc0c702a937167da8dc507ce3eca1eec3dd23620f5406f89808f8b1f14a144ed7805e3aaa76acdc507c63eca623c64f0ca231224a8c64f0ca2311a491c923125a135c4a84ec58546000a755c4171ca93aa631890189d1b0c046fe43778c5e0dda745c4110b3d3a26657807b155d3a0623889549ceb11cc6d04e5b933216b49584e43852e29e26d6ce3f0d1536866d0827504de3d3a6d1c68304de0d426d0cda104ce36b2442cda31109390622a84909c7f037c066830c985b30b43414e2b9bee2d12500ce2b14020f8c1f68fb09c573eb46df83e71f5538363ae85fe9b7b0da434183e30ce600046de81c51ce9358646e82ae90df21bc6b04dbd9d120f8c74549f1992631a42388c8093d727dc4f5847113e130b60e4826906a12cee61691330b6e2cea500cdc107be370a4feca01143611bc4fe4d7f87aa491c9014d73a97a52dc4284d3b9ae634ec6bf8d748d1336f43444e01898239a43a24dbb818a03441864db581ae09ac6a38db71b760f7c6da4dfd9c260e42643c4e51c0132166438c84940311b42398a009b7b4dc46fe4da99b560f846d44daf84861f148ba4da39b4636b41f78f809b470fc41f58da891db0b94151459d8b36167404e81488e271c4c6de8da304da3d62389cf750e263d420a2c0570289239e6d18f6707ce3d8a464c2110f8d22167158dae906b23dc47388c9110a20d470688ec9c573e0c1f68f8a9c4f389c6d683e51b55389e1f483f11f09387e70f8dae9c4736bc7c383e71f150eb692383ac9a9b4fcc95a8cce81af035c6a64e21945216ac4dd4e1f9f060f8c7c34e138196036c1094e098aa616c43d04e0784ee09d41378f4a9a9b36b46d483df1b55351e13780d781ae0fb41f38f7e81af035c7c24d3f9a8e35341ef8d48990f449c6434d3b87da0f8c783416f9a7605bc69f4e0189ce269a6ffc109237d0a7e2d9829e9bfb137c2738a1c9bf7123405d4df7962a10045964c87990e32526fac297172920e62368cb68beb17d423988388beb4eec2fa4df385be17726f8c6512415324623783b31c3932166428c909bdf11bc6f6c3b30ce937ae32685a302a91fe627484e50ff103f66c783bf1eaa4bcc02880af019a03f4210903a9bd312846e3839d0a3d379e22287b282ab05548f34de58c5613848f34de38aa24b626f0c4ef2561377e11882c09bbb09bc2bb4dd985d219aa6ebce691b1e483c09f81410fc530ae2a8856a8d4b1e6461542e38c361a94171866a984b13946124c7389ca31ca6e4c553093e4c5a615c5b30dd923be15588ee8de313f42638dc90de230aa6e4c4fd098606940d084a5040e058a6e3c4a1286d26c62d385a5136136c627289ea930713944c146978b4a2b0a09ec697027a283238ac4730e29369e32685a70ef9116631884589b3b087476c40a789c2029a6cac48508811186199846082bf01ac0af41a9812206a2184c6510611364e326918c835f19440d7421b8c9e086a16cc31905b110b61d9842c800b0b4c0024d8ba8b238025b8c2811c4d23be07688ee89db13b4a0d498b8b5a4d1a0ffd2a703fd035631a80d489db2dc427684f3171d106e49f898b083512f6311839f097a51ea6c4c4e509b631da53bc64309aa130c14d41338ca21804305864d14ee30fc09989e29afb0d9c9bb4d7983e2488a6b8c49f061107b690381ed034535b6095921a9acf0d3c45b4d57827239ba6a5c20f034935061a78a6a9237069408b81a28ec70c445e2435186a21d8c48d8f1298cb19443268af498bb192c3268c1a9623169c5884b7798ba2dbc2d28b7698bb169c2d68c6485a30b4462e4d3d869e0d5c4e94d39852e029471f4993869e264a695c75d0721264e1ab89929a5313f40e54c8d869e2b5a63ccd2918f23232694c5a30b562dda693c34f17c9349605281390001348e30584ae9a43)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154c56a849b1cde19dc3a442bf857e0b0262ec6a5069e00e412185850fd60d5451b8ad91a4a2af261bc4e515f928f651e8a3b07663dba5c1c6430b052d4e2d585a916a52dbe1aa938c9623172c42849938ca22bc2352c0390d4a0d541a78adf15b22af42d68ad50ca237923d1cb6f0f451a5e2d485ab1705194e32986971599194e32982b316211a9601c89930d4a255c27e820f12ba41d40c584c693270d544c984fd17e3083c77a4bcd8202022c75e808709fa2f325edc5290ffd2f360a084c691930e440f885389187082446448938bfe153c3608871842205aa3fec957112611542488103041e13f490346a591fa4394a4041df8ca22be201cc57d0ffa190c0ef88c303be1ff401c92df09de1b7201cc1df00722e1c3fe88710d4a01ac1a7877d17b22f4c3e793488d4b13bc9f1834f0efa2fdc5ed86a517e121c62918871069e2f6c2778bc890e313941a788b7179a2f2c52f849d10e239fa50acc9908611ff62be81df0ffa28541a78c07981213cc5ea4a158ffa077c26a803918c2349c5c38ce30f520d3c39e8c1714d62d7c5ea8bff142a029420083eb085d1ff60ef8039170e30dc62e8c0703be135401c8b87186e31743fe8c63926a258c1de841a98bb135462e8c61926a14844b19365127d31766738c5d069e1df43e784e526922f6262ec34f09ca2f4a61bc1df186e2e62603d32d09e64fa23fecc070c9a1ea43c58c5d08021ff41a78c0509e62f4262ec34f17f213cc5e64c07869e301c2798bd2986f077c01c8b870a4630dc9d987bd1ace13946308c631b922f2261bcd670c9a1ea43c5834f09ca2f349d78bd097870d3c62e41df9786077c322906d0c5a2f820efc7af00722e1c3be81df0c9a30da5e1c62b0c8a00e45c387af03be39741a78bc29c4b30cc5c391e6942b10c470e840108ca2ffc4ab8a149b1b13f468ac151083532ae641846f19552dbe2d485ab1b1a2dba5c6c643213d2e16325864f1fe601aa367c5a90b562e143678b8c89bb22d49c34039807215f41218559254e13749d0847d1a2a385e7628e25060201341464d15848613749d080390afa156479644dd8c8600e4320857d0486156426e84a108d6105468a8f191dda214470b900307213bb692c8cb128960e4268ac22708f913761de85591ac2118ca5792028073190c01c84dd2706319e29189fc89bb00e426e8b99869e3f423d1cc670b5a3faa26ec2430a4619cc7ec87a2841b139427489f68073090c01c820d274240b426e88510b3a013477644dd8afa190c1218039041a4e8423e8523091a140c816862b0ab23bcc1d785d70c8a1ebc3a5831b054613740268a5323ce40bc5bf4a5394a601aa106c0390486190c1e184a1041a10542918b9910a23f646998f1911063bb468a8fda9e330e3c78c828d203a130a699c875028600b4151903f1d192e66106841509420f0c2ac8b991a6629d61028a749fb700b4a154f19871e45941464d33910634540ce942b024248da68ac4bf1de2068a441c28b0102220a5ccc8750286198c08d4a7584163eb2529cd151a660f9c69a4039848615f401c41fb8ca229d201cc62b03f6480c2d780390c5619148f387af16ce1d9c5298b988f47090c1de86730ab24a9c072837f07120e2c14686ab0a9e12e478c80bc81cb19cc0fd92030baa03941c883050a521e8a072c20904223eb2055c0ab01c9389681693a11c4a0f12106c4a10ab214b47ed851f116a24c2103c207041a05aa7b7ca411ede28fa653c1a5034207840b14c6798ce13cc6534ff389e633727f5cba309e62de27f2c41310120abc7748fdd88ae1a02691cd230ef927f61218559274240b461c85d713fa0a8c6d74fd387f63f4a7edc66324052e661a78be494a716ac2d48b99253e294a7e9c5af24053f3e9d087c4973b46d4a0e8ebc8cff484c33f8b80973702cca0b87369703479c5ce8b911ede2e042d28b9a9f8712bc5c84fbf934626444d089a500f226527dccb7709de2e424d8c9b1137538862fb8ff924052d769ac8b5d0b56305a15fc271057d19eea25867a9873214490182a301be23725b3cc3916ce16a45b54c439886168c7104fb7876620fa427c0970e26213a7dac79927713ebea0887e38e3a089a114c2290fc6034412d484f9c66213a28ac2970a293e362fc8f8c869318fc1a446c78d8e0aa27d6d2a71f010d2688483489f5702d4059801d23f93ea6064936e95871c4c5614e4981f247ac2a74ac39c66213c5618ac515821d847244451879e11427d3ca170802280a7d1ca4b162a02945684dab9c2a36ac1328db69f1b17dc08587c694a3295452993a714a13e0e7378ac497532ea47ea8b789f03175c2ea80e09b0b0c546c24b93852e3a1c94b8d9296ff2dfc64d85ad17252dfe2d585a916fd30e62d685ab187114560d685149eeb0d8c8ef8f71851e3dae1fd917497cb2d7c2d68be49527126c24f8a929ed32afc6d38af49ecf18e431a8c1281fb486407e4f519ea22b3c2d68b129ec3011c8ae81a4924f249c59b84d716413d7606d82a2958f2b1c94f8abe9eb3104c4224ca19cae1f9c6d187de973b2e442d685a71ede32824f5c9eb171616a45d94b998ca62e645ce83a117013d4e7eb8ca29ea316ac2d48ac29e9f109c8154f4d956a35c46724f4b8c9e19444ef4f478f7210f27a1c3cf192d345e31f8d169e7313ac9044f37873e15aa79ac49b0969) (ReplayFast.packedGroup 6 0x4e1c24c8fc323cd04ce09980e906fa49dc74686c281d343cc16140e5828e01b4a2b82a90bca00e41918b9b287e38cc9098ed10f6a000474d8ead1d6a1e14074821904e2435455f8acb05320b22032d0751739010601c806d008215ac032857d01ca0cd40df806d188a2e1c67041bf8c2e187c1be838310ad039601c8065008215f4321806d0ad6187c30b855d0552156c30e94b11e62473c7d58343068a0e2c1418e5703fe141c71989bd1da226ec6f589b280cb190c01c806d008215ac30f86170aba0aa42ad861d00ca510c12880e5003a055c08b80b501120f642838e331da23a6c0008ec11d6a3b1c6b18ebb04e20f8c25940e580ca01042b586170c3a00e430f8251038201b4a2186430b061574154855b01ca083ca548e730dde0f641bc837d17363bdc16281bf031a2b0a162c0870326006c57f90f6837f016c0198835110e4ac46de884c81cb019402086430b0600e4036856b0c3e157407285d306fa096c1a440e5828e190c2c1856b0ab615745cd8ef70116016c019888725622272032c041007201b42b5861f0c2e1874a588063a39e0942020d18b0fd61614072902d274201b4321833328860aa40df858304c60cec2838e331da23a6c0008ead1d823ad47638e7b008203a410c82c500c61a8c1cc844b0352019219dc03900da03941998335988a2e1c739837d1dfd0cce072806d170e148c78841ff841e041614686ef033903969d0806d0072190c3f580e50ba60df493b8529054a39cc2be825b0a0e23f442788c31f1903962c283af00da00e42be8ef71d7a041467380e5287e40b41078391033a0ccc19d8563073d04162be8ebd0fd616149d083af00da00e43218c59055204142838e331da250fc90984b70f5d04161078391033a0de4199833b236e006c29091aa81cb189c33f406d807215640ff8243077a4a9c1e187b300da04149b884d501ca46d419e83350a5d0cf619e838f28bd039603680390ab207fc12183bd07864a9c3d9810509aa4dc4a54833d066a2e14072857d1ac2037c001828f1e520a340ed83670f461ef4381917f0f7e138462841db83b60e42072c03900da090c0ff83bd254e0f0c3d98559020a4dc426a94a9067a0cd42018b85075e190c2c18e21295617fca2280e50b5e167c1c8828f06ce11e42ce87bd06aa1c0c8bf8af88b3b0d545dc44798cc21f3c3e883550e0a1cac8bf86a4867b1284498863f0233362c9c34105820a00e42ac81ff04860ef495383c30f6601b41d781190afa0cd46b080df00060a3c20186450f5a3f843da872d0f5e1d9c38284790d9e2d9c19e91e507f60b4490185af1fc511e66258efe867b1b3c7a985ad0e022e8a19ac37d0c7e49dc63883431f5207bc34d411980da00e4321858303ba14bc082c64300724a9c121855900da07fc1e183bd0f6604142be89310c7e128419a944d0502000c08c891f1a650cd631f8f29051a046406494a91ee504669c391cf03720cfc016837908f1041695380390ab2190c2c18105071217e42cc8b71082a0cfc0f78746820b190c12181ff077a4a9c01c83c30f6612842ac89310c7e01b419a8875028604649c38105294d0cd62ac8643048607fc1de92a700720f0c3d98583295624c431f806d295214da0ffc06d0c864e0c0ff42c3a42641b44f641ff848607fc2ac93a10afa4a9c19e8335289a0c141618559289a3b1219ec57d04864e842ac89fd1e590cd6121902d27420cd40268daf11da167219ac2030c8607fc0368039048615642be85030b0a3bcc246902d075e4a9c1468a5304ae0cd48848fed000e38cc4a88ed11d910cd60d281a1066a082c19e82c30c46100c24c86450f5e1d2c2578b7f23cd1f368c481a28e5f3fb43af41ff8c8601b49c181fe88f31b2c31f8ec483ff090c2c2806d205a4e841d78559254e00e43218583153e07747e7867b009a52ac0ff850b0e2651aca1f92130f5e1d2c1ab894d12f507fe48f80e50a060692072d11704163172036c559048600e403684d50f9a1fdc2be80e50942148c2908f291e3214942a781ff08f21242274c4e9130513c62748db087f351ac27884ef15510e861aa8f5080db156412192a700721f341de83c30f662ea42be80e5094224c431f8f291e3232642be85590072090c1e192a7077a1ecc498863f1e5218942508ef304060ebc14694a7072201b41b383791d8a00b472a81b9082a038404087cb02860e845588ab9150e2a4423783cf1aa50e861b4935d0e5e0e841fc846f079e341a1d0c06b192a0e8464540e58afa090c2ac80e51e5235847968ce301ba00b41c4937d09fa07fc87b40e586fa0392671cf291ac20a340668f7309fa115487b4c99a89a0c142908c678a4a03825d4c7cd048600e43fbc6430b06080c2ac92a718ce38849d287f70bf23c6a3fbd4ab175208243fb4c6798ce17e42fe85990a4a116c3e44c67a9562ea4104854b042231760b585fe9753529c1c8837901c2122c4ab88fd02151f362ac8243254e00e43e6857d17511f3601c86430b06080c2ac8243254e515c54f902d285219ec7e792c9009a2f941bc838b207e0dec42887cd01c12f961c8833f041e08240ae4ba998ce4e847948e171e592d4e5a98be495db193c3288bbc95d7109c15342498aa20922380c5ad17511a965788aed15d63f54579403980721a941a78e03069e00e462e8355146e2b8c57087010272)) (q (ReplayFast.packedGroup 6 0x25b493b87db1f52469a113c3170c7e089c34f4255959e27b456441d1999a2e9a0a4d27706fa240480885310722247c0ac8d17060e095413c832b03a20c6401c81410291042608480e109060c324f7c40d130127b6315907093b3430c34049c189b630da4dec2971f3126ee1aa89d89367011c8c9810382061102406c4e5101920761ab881c9363036c06e85e28773056458143ad87723e7c20883ac935f3bec2cc420d9682083457c49838e024a9217cc22107a60c6c17c496d98460e424a8cf811c15241e2098d6491ef1c0473948f189fa255c97f8d6491871c041c848b789fa153a3d1c20f0f46255a15ac485081643dc2d782b4913b141c90641fb8c9e07ea443c8b71835102e24285251e2a22ec2ff868108161d1a438c20910e11d8e189876290eb18a499d45798af2484a427c355069e2b62426c35527ad20de1aa8b30906b0d3c4e1417f830a05fc0e747f982723b620dfc1bf01c11fde10888ea837f0df431f92770bae095c0df8836836716dc0d947bf860a0c0463347a389fa258c83a8ef48e63040c2484711805a0aa2380c3050602028407046d386aa21e2352c6a50d9f0e442a585fe8d6b0c4c23d41d383a61c42352c6ad0bfe120c41746a389423b5a196c3bf1c010b8e11582e283a70cb40e940678946019a197c631065d19b6327866c8d3f0df497041d983b21b4a1d4c0df0d690b4e3188ece83a70b4c1d4404383a6010a0d9c62b036519fe10583908ca70c441898ad48bf7154c2e6c49f1cc5145695e8b1c89ef1fac6a780b324364f7a25bc4f3266912ce73082f888f3136c612444b89de0ecc19d441d88aa153a1e6c6ed278616bca494399a05e33521c6c3cf1c9d0e0e27288f68693188c53884c2868b258c90d844d0a110cf62ac859f0b9a214219dc33b0f5e1914300939e86771d2c69143358ca2193461f42d1893619da152c1470c9a2a6468f4299998a13bc642427f9c2a36ac6cf420d80f22d1a0ffc2d127a9072630e8d1280db215c6f98dfc80b72e1c3be4041a07a0a94016937c807300e4072927700821354036864300b607fc9c1820d039224046118c630a610836321803900da0104072837d1202016c9c184d50722318c80841ff8072039493b85f900b601049b88643007201b4020805b27060394480944f09aa1f6c6b281fe80b700e4036804101ca09fc29192770b5e0df426a8643041a072402d8dff0e6108365c384d51ce64fdc27484f1041a0294622865524f21afc232846f0a9e07cc0e781310bf627d428a89ee84ff14a493b837d0ba609fc2fc8e7284ff13543fc88c303c31d842a740e5808207840729370843309fc0d14119877a1302072c0e5071e00e4036804109aa04640f080e5071204cc8da83bd034a106c29741e182320394177804109aa01b40f0805b060e31845c38ce709e208343cd895508de321202dc04109aa00e402d8dbb1bfe38fc2a783cd071a26ba02dc04109aa016a08cc0e505de01040368fb9023213dc483864d04321a7c18383f8823301043219383008201b47dc804101ca362403693f318b20bbc08c8c73043316cc3cd41198082135407285fd21ed0396020811926e2010408c84d500da392462c84e927ee13c42d680a501ca15f410686550d7e086493c84e5190908662ec84d508ca11bc2a78c8503e638d418f81ce836b0824a5340e58c86160c08c8041007201b40da84d527ee13a427880a50b5a31640728d6504a20a641d7821908ca203a10cc5ff08c6422208cc1b50082135403680392952086429784a102310cce27084e5190507fe2728834836b01b40208fb90c8607fc9c1857d0072010426a806d036a13dc483869f0c4e08a62d98ee2836b083c2a784550922040c0da86ef051907fe3218041270600e4036804109aa0fe4107854f12ba11548e78157119252c4358851b20ea352a0e4c2df060e1b0a0e0c11b0d61044e0e48e110d064dac1a8405b871e044a020c04100da00e402d806d038208a20f0c957021211544e041338ad652ec00640e983c20cfa02dd27705be17e43614041808201b401c864303fe016c1be863f12020e4461a841d03ca03a4099853085b30cfc18b825a81d30df41c881e5120249dc31f82110a9203a442b82e9001a20da074c5d31e2e15f44b6888d109d016e03681ff00b62e1c62c80e880b707fc036857d287e016c95882c58b4e4b1a02dc05b25610a662a78483119109462b58a7d290107fe020806d007252a40ff825106fa18fc93b890110ae39cc1c882e9202200341a0875f0ad6150c16c425183fe01b4114cb871e210866a54820f09fa255c22a818b119233e44b141ff807207041be87db1ce600a42be81fe838301b42be8c59080619143d7877d06aa194a0c5c4fd12ae359489541338a123592072d2c9289d016e1ab89b080830104036803900b615f45c38f1106fa49dc480832b0266076c146405b8c86160c32180390082140ca2b805b01ca174c1be863f04b635ea02dc643007201b4a2b82a90082140c0ff84031736191471987af0e961d9c52881c11c6615ac30e861f0c2e09448e7851b158e016c478838b0e26062c1fe405b8c2e187430f825102ae0e44006818f0312016c11441ffa952174c1be89010fb6096c298875f28cd070603686430072515c15480410a061fac7198d21295240b40dc83af080619143d7874b1702) (q (ReplayFast.packedGroup 6 0xd403a8da30482089c5398a011a8e1cd469f886f03ae42bc01f424198522a245528a951a8e0ecc2378dca844f17d454d8a83085a2a3203ac3591ea21bfc34380750d0629242fa8a42830f00340ff80f50afe15a42b2907720c618f41e484d5048241ec1bc902b000609dc83d836720ee0f646f591d907123c840c3822704a231e213bc04b03262042113c36707b206748c48499044e0946a2a8db4844f31646428227150e4c0c63b424181ea15fc6f583911c7e14da07ac57f20c618f40c880f524ee0df461b9411067d089e31890cc81eb418c2bf91d9238606446f5838b01ea4e1c74841ff83fe00342bf85690aca418c282863d041a41ec6bb8c25204e1312106c3911846497461f41ff8afe34ca0e8d423066e007c0168690830f31645a187a90f7a1e2c7f081ff0c622cec8664171a7423b12006c57b0019044e6a28276801b418c006927706fa24042bf8171022617746f982e902f305e41c84113a0c605c413c8deb02ca0df493b863d0646175c53a8f810ab20b641c8886701c606348e7819301f607441138ce104b6044c0c38a8d14922a94541846d1b41061e31e817106fa418c2ac81d119c249dc2eb82d90326473c0b28323031a29d4113825b02260e4417784d5030e17d45398d251ea107463af85190855061e1be92770bae0b648e7863d0646089c670825b0226290c5448a7f08de36820b8c37d24ee18f403685d705b24424016825b28090036831863d0afe09446f5800d02e20d9c1c481870ad618742a8855d0392508c8e78193270e1c645a18ea9165e2be459c8b4117722c220c3c57f04a205c41bc800d06ce31648318deb0c7a0f2426a83af0ac60ffc0dc8187270e12640e88bb124ca1df45918cc519aa3ed45cb41ff95a608345a541d1875e07447168be3095e18bc82c874883a331649328631198a43320c3d0630ac60ebc62c863d079213541cf88cd193d05c600690631bd618f40b881d106860d040c3819129761bba0e8c62109b9061e8318563075e316431e83c909aa0d0c1a0862303220904377849905de07445d89265030e33520e8c1ff1c5a31e45f184af0e9e1d243c28fe10592074457f8cf483a316ac0e841ff98b207fc93287c30c6233143a8839883ff31640c3d2650efa33149394171801a31648318deb0c7a0f2426a8cc307220bbc0998e3f1b5a0ebc2038b8715f6016c3de87990eca07fc0b889552642061c6554407919a22842038340998718f41e49063001a316426a819103920d0c2b588cd075e327e5c38afb00b61ef43cc876503fe4e140b8ccc5193e05c46614afb8f861d448178631198a3b8a006c63d0792090c2ac800d06f23b141ff831727423f9479b400da0c6156431e800d032230dc57d42518afe09425a1cb430b56168c56648cd87760f043d94251a0c6141412890630ac62332006c63d072238fc8018b71001a1d7c77648cd8c7a0f0c25c83bd119934ce699906282a7054c5904dfd9a9e06926f5cc23295137266a68c57156a1ad46674dbb8fae19726d8c3130c62192c0d6849f21de4a7c2d787690ede1e443868551292d36be55a8139199d36966648139155d018e34d92110c3e185c0314d9994962c844938b849b17192c3068cff19ae2aec26b847a9ae304e45904d67972a04e452d4d6586a628ba4fcc35313f135861a98a1c9ab3464483d8df90686036c0ae41df8c96077a614ca7f18521ad463643ff8c7a00b412d83fe85b318f416c83429aab051c18f8d5380021a4c15b8ea684ef3a5413b8d548dab266c36a897a9a8b09c413a8d589a67384c1c580e98c7a30dc12d80e9187d30de0168317186d1c666938e070e323662693c27104ce09d46d24d259e4e3682691c02d062e3762006c3890b362dc40064d2181a6034404e809b1a89345e52d8131137d344e52d906b173d338e0d6948a99c348448e781eb116a0d0a64cc0cd081a3f744c04c8ba4ee0df429688eb1f0114d6480837d24ee404429a853098cf192c3288c5080db49dc1be890100d9318606e80db0bc2260420c80310abe3b1262ec9010a6130fea03937c8a6b4a3c29a447f819a103423f868093b313ec83149078722529c1bc87b904034f7c4ec41e7894248447f289070a92079c30b945b1dda080261bd05f068530d6328864d13c5309631e861d0c4235da5dcc3130cd92ea63188ee2974716dc771415f82be323a5cec8a70a712e1624d930294f7192c53d4ab98c964492494c92924f51c5655c871497030fec9af431d89360c725b3c64b0b6e49e257fc4eb0c5e0dba563c41308d52b0e32585b727a12ae69d680d493e311b49da493389d6209a1cccee30731242e0ac890a91a7120407092cb0d0123460dc8806907327c467d883919251a6e404802b242224dc0f5869a90873d0c684481d879e32ba403c4a1270d200e66f8caf08da086a3faccaf266a32223efc81d0c860264067809d004e05743ef851f01ea0d9c3e5835710051f7e1ab88d1100e1fd46b887de8fef234427088d3126635c442141bfa4ee0df448085290fee3c5c0df4a9190da18ac1c9c393072129c61aa8357132127061aa89c091e313f448388f08433229c87b8455043127f64538d8893eb524473948a786fa240429487db90da39ca10cc20f119214e448f815904310c661aa83191f051a7e453827886332b1409c8a3484f30df448090110a62) (ReplayFast.packedGroup 6 0x56446843378a12050c49a414d894227cc031814d0a110b161628a70865715f4020c04103ff00342c140418292005c279800d0a5e0104195850303fe35fc1ac8039091a15a477341ff89e618ac32287b703fe331c2238d0683ff13cc19b8cd5176207fa19bc4f30c5619143db92b1088e38b2195c62b073200e411e823b1c4a0aee2ac89af082e00cc7948ec502ae309a020c4f30c5619143db832b008104de8c58438825b32b4a068ca280830d5c51884471419005e0a4800d008233ec00b857d001a2cdc34f8d60802f0104006814919f62a9c5d280170afa2cdc6b08235025a10ec660412d99e20f3c67f8631174a313c0968cf70b4e16fc14b8553262a1d0c2c6412d89422e9459b8235154e15646bf80630406150c6548159014a4e1c71891d90371005e020800d19b6127c0a48cfb19fe18c4553864b174a253c4a58cf1079e15f459b8235189e0c4c0d685130ed21dbc37d87590f221c3435784d30aaa155ca45812d026e005c2e342798aa6364a020c33706a600342168279057614ac19b83db0ba6098c006869f06fa14b40ee842b0d12142451289e700821a1c51542bf8c621ae215dc00d066e0d4c2fa82bb27060afc281827904c60fdc11a8d8b0dde1a8c6e485a70de62aec66b86b518bd1bce3be87c30f9e111c9918cc88ddf0d4c3778cb91a12335c23683b31e8619d2377c601122a244c64e8251195d1a8e2ac8063002a00ac18e841309520f04769926105ca3d8448f848108790fde5db8899112e2e541288baa857f28cc4098817141e094451242bb801a0cdc1a9827904c6128435182bb0dde053463184d50de64d6c55d8cb91a123e946878635079e11b40528553057e1ba439587831bba0fda379d35b0d4e1df43ba87cf0fea4cd49918cb4829b12846eb80fd261205640a688068ddf2ebc5db863117561ae699194a526290aee006833706a617d413c84a10d46098c2ac85430d720566064815906f608141e3891f010e250c15d94ba8d73201c0dc802d208a50a2351c42b146614244f98601140517d619b800d085909e60a483370a5e09e41a98263001a1a7c93b81dd0856285c4c68a250b5e279c73e8a2a84f3098c00682791ac9038e2ac90771f42038c20c891f01be03342f9d02b117d0cde2f983370bea00343518b2109d605245a48b3f0a56140c1ed83cf0d3e15d40a38ec08d4705240068b490ba618fc29584a1017a00345688af702922d245888b45052e2cfc1ed84df079e3e6434f85088beb15f42fa4687879e26f22fac149001a17d4343469b891a3f1234bc1c11d811a1e66984eb256620c468245f5801a05e219bc5f3001a17d45688687066d1a462ac8ac68ac316b42b0433796422d343258d990c02111c2d38b150faa2d1419b927a8d0f00342f98b4d15a2180458a83bf24362cfc2508b4d00c62d146af85a70de5180626f85ad08da2ae22fac5f30c0200340a4857d0be9182ea0f8fee8beb4e0c68885f519a6192c22387d50f8649ec19b8cb28c03137c00685f3073205242be85f59a2220e44f58ab88be70524006852f0be62d245688b2d167e49dc0ee85af15ee292c73e8b448be714d429744dd8afa33a223ac57d1765119e6eb80388877313c9c186b488570d4c4df434389420d0a0a4c149001a10aa216c2630b0510ae13185e50b05101e2d5939687ff1f2c34d802b06ce1cba0bcc1790a690cae284834112c609562b48038829309540068149166e2b242d5862b09ca264c8f3414984aa0524195439fa56233cc628862918d505262f2862b001a0d5c0a4869726aa16ac1cf8ba1136e19143d7874b075a2e3c6ab8a56875b15641df8dd7273608f43a286d1075a11320a4c62b02924e0c8f386450ca2182c3d69389189905262f2814902f2319c20184e523cd05261ff8149080e1df4325864f19b9101e3e787af080619144068ccd06650ffe3448a1910ea284a195c255001a2e942d5832b2706330424d8aa719e2419409c928486570ffc2f284a1080e05e631f927706fa2404296807510da0e64631832b02f201b2203c5e519fe192c678877d0f4e2d9c1e787810df620e403b8d5a87ff14d467f8631174633c21a1d309269509561ff84f30686179412a90710b5618041cd43ff868611cc0068ad10b56137c57b865122490e661df939b088a0d121a1c343001a27b423992770b5e24041be85e5073216ac4f58cb316da175c1cf853f0eea1de435c867d0be60bbc1c881f314ea4b540f2877f1a2e10f42098d12873f13541a084ec873349dc2d785ed24f21e7c78e8c470ef610ec645434988e62d9a1a1c34906850d662ac8fe4868711cc00683590b56137c1a1435989be11cc29f91250eee192c305875920ca34221a4c40320e10d0e5db818717550d06033866f1a0227ca19bc5af063b156440442278b5616dc113425189d6111c49987730faa1d5c3ac847508ce49ec32e874b0eee170c90f854102721e92120c5ab044f499c9dc421d8942258c42383bd0f660d220ffc635186634342a9831c830f14fc90e8ccc81eb16dc81b40e3843a2a7a03ac4a10ab224c435185430f6500fe76885ab027900d61c48c23187d00362bd800d0462418c26a863d0c860c8c0ff8165079215fc83b91d91bd615a41ec80f5030e49dc1be890104f2219c0dc8f2107220bbc3f6925d200e37cc86580e326363d6442287b307f6)))) (q (q (ReplayFast.packedGroup 6 0x51c2bd863d023e016401a81b5072214f41b383790f72080429080e1021602b46f380e9007610ec09e8ed1007e173c0f182f5044903a68ec8d58806b308c8d0863d071200d416d8f95004a0b6201dc00d023e016421191a113b2051c83184d50af614ec0da83910a7a0d9c1bc87b9230a08048c1844306b2422c01d813d0b9e078c2db924f0f9e1e247df817b02fa365a01dc1d50892137401d82ab01d1137674b8e991d3a0f9c88e44498d2a44cc75740e99d663ac449083e7121d0166831863d0a9a0e2c0748c37047e0164862844081d3418c2a68209234218f41c58449187e03a461b844124c2504406f83c1119a158c42886cb1141112617e915d0ad6007482f81c88887051c5608ac51da22b3c5658abf079e126c75f8eb10bd637c221dc53d022510e620585210bf250841c8442d890a10ae43882fa87ff0a242b543f788b24084666413787aa1a7409b411f8afa047a0bbc5070aea0a6c0a38176879b050c88a802d03fd0e7e2a5932a86570cac4df411f801a047c8d08219114e1a9c1cf89eb079a324c6888d05196e334c31883cf0766136441f43cd879a325c66b8cb9108637ba1e6c4050f861d445d183a1991233249d38cae873f4684453821d070b0b341cf8cb307090e7e16686a71a12335c62f8d0f108645c424d83130553154c3d0421d914e156423f8fe51e52247c5ce4219841e13f44ab834104321484250821d0f7e1cc430b87cd1ce5047e00681bf0afe047c283829b028e15d40bb85591afe3b0479782a913d611fc7f282af286a0fec25887490eca0e7c2d58fd709b90e7e7eb8b9e8553051c14d85070aea05dc6bf8ec11e5e347c14d930082ef0b342ec8ecc823f003408f857f13d60dcc659411f801a06fc15484f70afe047c6888c97176e28cc6848abb19720f3c273813108de0294000815107b2393c726854d02ee09ee71481811a91047e0df82a909ee15fc1cf8c93176628bc55b811f1a0a32dc1e784e7014a00040a883d91c9e09ec1d082cd0bb239421d0c55904864e6c617811703fd0e7e2bf8405073e0b34771439f8afe156432587a90cfa1cf432a86fd158632245128aaf18a632bc1e6813104b20cce1d78332855315fc0df83bf05e64e6c1ec8373059a17641548385192e34247d283cf1f350e162028ee286e70efc9cd81bf0ab2090c76281ff047a036c88a87c0866f0d541ab8e5a866708c4121432b9406051c2ba80b30db2263216bc6550dfa0aee12c89e683bf10ac56841dd846a11ea0bcc67901f237f2079c2350d6903960318d650b5610aa031cb490b562b4200bcb4d06a628ca006c01700d605e4006862b272a138407986450f5e018c34f81dd03bd018e00b8179001a4e542708a11269a16bc079806b1bca018c81982bb08ca17fc18182d710a20b1481580e485af4e540358de50c56138432282c7866e1eba162c30316e227bc48f8746857713849a690330b5e11942ff814d01ca2ddc9218850829b375c1df86e280c718ac27086450f5a1d547f0943f058a4d3432e90330ab216bc1b3846510a20dcc9d2902b0a5e018c01c40f3801a005c0bc80f30c560df427086450f5a1d541b9863f00d6379424b8c79074207cc348839118463172079c2c7001b005c0358179001a2c1c6408b7b120623fc4fc82350576179434f8c8922e2325c54282d7191e0534297850327061a8c07985ad18d10b5e2df85a71dc5053664b8a85160e08d4035814d18d216b49e880e700f5053664b8a85029a30c46d88c7a81e73b8c80c9125255e16bc2e085c303ae03cc4288a0b223d0aee00b800d16f605e4583823500d6324c17a85ab0efa3fa43d48799051e1bac6188443191e21442d785ee82f315f416b82bb002e003463e8c7f16e616ac035832b02f229fc636938302ab04e40aa432b990616dc3148b730b563b8a16bc57d05ae0aec006837d120205e429a938306550b5e2be82bb058f005c0358403058e0ccc64a939d16f90b1e201838500d613846f287cb1fc6125c81985ab0b5a0b5c16380f3089223e447d911e870b2de494e8b74857715f415d8017001a2dec64985ab00d605e45429383170a31d215dc00d002e325c6498c8916f616ac56141ff9e52309c7624149a75632cc3be87cf059a49ec020cd0f1f4a09e46844017802e01040ff84e502920aec00683850d3e20dc3158645073e1ebc3a583551632355c521439f86aa18ac32287ad0eaa2b24a068b25029a2c342d6839e870b0d541ab899e85770d5459a41ff8afa010400b8149001a0d5c6778a1b03fe49dc2d78aa502f213941e78cbf042a1d246ab41ff99fa33bc31484e520da1ed43d687850eaa4c54a068cf519b20d6401c823d04760aea0eec63f0b9605b45889203070a32c422d85190a6101061fb8041002e13cc0ff81dd0d3e0b1496389bb0c9a4cf20ffc1ff07ef010400b890106fa13cc29a832b8a5a2a4218cc3551681077e162877c80071564001415988263952020c01709e6100c32287b70f5e0cac0ac804103be16743a58355063216b42238b0a83bf479c1aa81de808314bc02080170656056427984030c8a1ebc1ff8c590efa0fdc19bc74b06aa0c6421685a7066d0ffe0068503002e15641ff86a3287d10b63a5835506323da42d38313163a11ec52343f7a63a169c96e4337863e14520acc00d0656005c29784a1029a00e48ec9309066e) (ReplayFast.packedGroup 6 0x49dc1be805880b7005c02d807d287e192c5388643011213c427485ad014a195435f817f15520d546434089866e29c203ec01700b601f4a1f800d0116102c29285af0a421d1c04483f91fc5022604480e88117005c03e800d0c861214045889d04120802045c08927be05c4483407d802e2e0c02dc57d001a005c03e80e50116190c14d91850a420b0c3d780d918b2016a06cc6430536141c01c823b0ab23b1406590e90922294c06c40e5801a005c03e808b0072100c0728c5918c62e1c99940e5847a08ec3648559135e07fc3d581170ad21f02045c01700fa312c04580d9807208c4321829b080619148f387af16fe00fc37c874b0c25022e00b807d0072312c11d823d0e8a100c0458b8723ce13542b484c0811715646308f2d079a131203ec00d002e190c03e808b0a4a148443683590bb203641c883790f721c9a06cc86d04220e2c070825717ca1c44176408b801a005c03e853b06820efc0f384d52436100c161839f0f6a1e1404580d906ae288c4fb93151451022e04584d505861ed43c284ad01ca0d5c4fd8a2d01aa289a072c2c30f6a19f43d786f901ca449c2f78d7d0cb50396250835700ee06cc9ba8a2081170d5c621407d80fa005c62584ad09b6100c16191e70f5e00fc3a58e6e80fb005c006808b00fa0d5c506408b801a312c00b8643080601f414d86450f5e1d2c3be803f0b560d5c77c407d877e0dcc17992f301fa46b48348906806b16b49d383b31429005e01a800d023e005c294927706fa016473987ff0b05016631f8d23282235ea011c1011d79005e02c8017023e0034072807d02a60c0c0ae808b123e042402c800d002e01f40a9811f01ca0c0c0ae808b006a008c14285850b9204cc2b5824307b20d9c4579025031a02ec5bd8c971912496c647402380b2003400b807d02a6047c072830302ba022c48f8035004505be58a8b2d0b9a2d12045cd9d04b5008e107918521ee13540a9830302ba02cc3a3845b08c6148404581bd0045022e8c981931d7a48b4457856a80470c0c011838902dd008e90185691bf2022c6d18a85151e351c011416fa4060c0ca2b813304b60ebc0458da3153a2abc542917106dd022e5688a4b167e2d140458df71c960d420aec95709fa2f34485810882a706d4739837902dd01f60728059001a005c1078035023e0324066830b09163bdc35683db1ce6255c10185af06ce042c87b819900fa13540a9907723b2440c13b81b90c4a0574330884306d22aea0aec7cf0fa21d2c3ac83a102ba05ec54e8827150905ee1b483511e5e09ac6a181390be200020aecb21104e2c1a0a9c55928ae4c142b5802f0f89039602c800d002e1214056867902a61a04072908108b60ee43a34153801a047c00b8059015a19e4107920d09aa34a401a830b11763bdc9ef8e730b5e3d640e88719169a2cfc5908e85160d02b6242843d08b602b407287470a4a228409ec5f9058903960da8e7306f2234a056c30b1d4a3bda045ca4b014a2c5200bc11f006a00340568575028e005c072889d027a0c2c195829b0a0e022c74781811ac504f60da83910a0e0de40f040e5823e00d400680ad002e051c2ba81df04120844072832b01f200041c7829b0a0e022c0038eb502ba0adc8ec8e9a81cb051c2ba84850d020a6c283808b07aa3b247608d6307ce27e458340178aea005c32581df01ca04f44d3823505ad04f600b864b06a6054c52540ad806a047c00b8405001a02b402c80e9061605c427b8389006a047c006813d0a4a077c5e6830b02e203741ed817d13f217f45e686c103de135419f9261297612fc19e8e5702f505f64d38a4b167e2c5458383cf014a09ea09ec00d061605c408f8303006a077c3a38109027a17e42a789f908b6148426a920306a605ee5128a17140611445154171890a0efc22090cb2102363a074c1b507220de407484f702de122c08593df21ca23f490d416f81c2120c706413d934e292c59f8b15160e04c41e780a5000244540a890e502de0f640c08e2881d30e441bc81b5077e234c48380151ded02b61c7838b023e00341048059042202240568a7d222a235c19f814324c200b445f825b1a2a037c29c40ad801a084410480ad0906153407084c312820b9a056c00d041217fc2a4893503f102261088485077e1104216908101f9016601a811f0b0500d6006811f006a27648d0863d0a52148c93b837d1f5e30fa01ac00d234227640a3857b0c7a047c01a8059015a022410691d902ea159498680e906ce0de41bd907b03720ce418b8da31cae3b144c3898912fa496c4c74089a34227642bd813d234227642bd81b50076468431e88fd011215ac00e8339039102b602c8035001a46844ec814720c613542bd863d023e02b4118820d23b205d4074837b06720c3c72b86d5132e26641d9899a815b00d400691a113b215ec08f80ad027b308c1c48133187e4e847c840ad806a047c2bd8f5100b200348d089d9028e418c0da839106ce0de4056846523d605ec0b8908b1aaa3a4c09e85cf06ee078a0b8c55902e2090a0bdcacf15a60ddc56540ad86ce3d440a384d5230a460c221817b02fa02b402388fd0d26090c960844882fb02cc070869308b6480c116844882f73aa42e740ad82164f7c3f58fab0a350166006854920c500ee0a38113027a3b4401f85cf03c60bd432585b70f3500d600691a113b2)) (q (ReplayFast.packedGroup 6 0xf946cf41d181fe3af20dac57b0afa056e0ad818b801a062a0adc355001a323204ec00d013a03349838418813b056c2b2857d013a41dc20f841901be068606e85f283172f5c1a58b0682b7510c121816d0af6237406691d70afa3af419e80dd0ab200e40da818b003e00b411594570342056c0a181d103ab4fac57341d18e320e3c72b8c2d131906860d086410979068646e80dd280212e4a1d81a083930d2c5f341b5836a510c12188dd067a037c06e8e44836b15f483b91d9266210620d9c24b16c10636292874682db0634588816d08b6490c8d785cb0d9e123a0b6c18d0ab2172c0c9857d1622116c1ea809d0ad600e446e852d0a461d1c1d7816d0c7618fc7ec8625235e119438c8b3f160e2b9c0d983cf1f9a3de445984d083672c1c26f8b36832715f40c9856b20ea46d42ff4193a2ce401c2ff418da7520e741d5856b0afa41dc9d4418b8c1630e20c0c00d0c8105f627092fc82f700541df8bf5075e05f4610831d0b5e05ec9c5892882fb29b4609831d0baa15640bd817d002a1284254853317ea1ac45eb938b0a064ada0bec413063a198c0be917482ff19445e3417da42207ac2ca88d482f7148c60983590a46308420984850ee210f4340805322ba03ec90686ad09aa2f5c2d783cf05c240ec5fa4177851e45d20b8d175075240aa022c49b0c5e135c93d892927b21f3c3e887d50e961d643bd921f0996150402287bb07a20eda0b7c9bf052e279a0aec00d26c1055e1a58c0a82a71c7411040d181a2054c0ab82651b5613246b541579b3e13246b441539c2a09cc1368ee081a303442648ee50e4635ba0a5d04f0a523e020a4c45f1f7903ce6e083e51b85032e06591a281b33ea480440d19b563d5a04dc3a3296e413a04cc68301b20f9c1b4409787b60f6406690a680fb27ec1e78a268077115c2f040279b1e00e2006c00d00764a9c01380970036026c014807d0af608fc04c8f150072245c470896910ee212c44d80a5052e08d47174099801a009c06980cf018a0344446809d013203cc1be8c5d0ebe147a079c027001a05242bd92a7124603cc31586d30c8a0b1c95840f391c221dc425892d01e6226a0a4c00d01a6033c9408c5d0a7101f6006803b254e236401380d301a2033c04e85dd24ee01f48d0820f0316055c4b2862b1382479a03ec00d00764a9c06880d30bba49dc01380c50036021c0a94027801a0524953802701a6034493b837d0bba0c1c7394027801a4a9c0a4820f0afe033c04e818b0afa49fc0ab8965004e006c0a5807d0b8a20ec1c18e8308f1055e013801b0296034c06885e3012e02644bc892d059e39b44254149801a4a9c2bf80d301a2055c95388d90afa25940ae892327ca05220aed2a70afa259446c9281029218ac3fb91e682a70314069849501a21774067888d0036026c014816f1cd621ac439887910ca21646cd85bf08e63e7201dc00d018a006c0a990a301a6033c068888d0052224419f803b02ba08fc1c4871882df0c3411f871882bb1f9c1ab887680770034013801b02ba050c06980cf018a03440a9888d11220e9404c809d0a3e0cfc1be857b20c60d1c26a816f018a006c85180d100520c3411f803a82df031400d90a30fce215442f882110ba2184a39415d801a034c06780c501a2054c4468891018a006c85180cf012e009c04c8143042632820a9c153001a4a9c06980d102af49dc2be85dc82a70034953857d12ca15fc0a987df02ed054e06980cf171104ce1758850825b2cfc5a2855302dd047e5838b3f1f46321c1c6411980a24bca084c4d9079e18d441f40e587960da41ef80d98dbe036478f40e388e61dca06cc6df24d639e205bd4232822413a056c3cb07fa0f841b4408ba0ba4a32044c5a32605016e64484d9199101661df8504806b13f45b287450231005e27e8340801b016c02c8017001a022c05680d9006a270402d80170072003402c80d9050a08c490992b10f5e1be43a58089200e0ee43a3852101c62e441aa8613027228f2044ce7302a60d9ca5686ac806b016c00b80ad00720034045805901120364142907707b24c348ec820f02ca4c7450892e9006a0fec7d080e50606401c92e83b90372042429d83890ad21cd406b8dbd140202dc0eb870f000903960448ef702a500d61aa8a4d006a2c5a06cc9570916054c181815c815b003400b808b00b2022402d8d29090a02b44e0867901b20ad44fa80e5040103660068059041e022c04480ad01b203a6789802107821dc421c901681b3005c02d800d00b2022c0448319142202b433c8d2913821214201847f01b21d1c072d1ad0771036610781b51ce608040e88f59002a1c641d7836f164501f6201864500fa1eba045c05b1706005a044c5291202228a02dc57d001a0164453801708060864107805b0072022426a8d8927ea31cc2d5808b05323b8a045c23b0ab207fc7628f2902ae0de418081db1e420692044c039047608c44538403043219143d787ad0df21d2c3aa807d170e2dfc3098559027207fc7628f2914a229cc0ab83790ebe16b42d5812d1d5630ba03ed2b10efa194453d858b018d016e0068059114e005c2018219041e087402d84d513fa4fd463993f30a9e16ac23293ee80b7003402c821d114e005c20182190c8a1ebc3d6874b1fc23c445d88e2d17c6333402d85a71aae2aca02dcd5714b10166006805b037e) (q (ReplayFast.packedGroup 6 0x80c0858d2a81b7292c161827e81a3034404e92a70a96224a068c09d0a9e17dc06881f10679034604e857d0a9e17dc42892612406122c47a857b0ab252ac1ed92a702da036c20b852501c20a841a88569078a00e401a8935023e4454068871286a31564883856a81b717dc42885591c4214e42b580db20550cf62ac94ab10a21ab43cb418d94060d7c4c6409d867a4a9c2fc8b710712027422d818c867b17e49014339803a00bc8ec9304866f3e8483b84188657016c1e78b06863329b41a58a4a85db05941764317801a2ed450e430f801a0d4c56b430d82f63002181c00d171a308212dc35304b50bde5f48471183d0bc6118847a85db0d4c0eac00d254a0752173c00d04b22f1a170c34d001a0d5c53642db801a4a941eb89d485b31da43838f7485af003497b42cf81fa0efc27e814100ce0b1e97980af25f6004a0bec62b014e05f423283fb20750b160068d3c85870f3c54242b7801a2fb415b834b0afe2c6215bc34f19810ad62d582350482039c7f442ada6aa2e842d58cf485574ca45904299801a49a20abc157166d08961898894842718a4109416b83d608940b5920280bb118c3349420807b01741f780eb210600f2148c50d0841060e1ce804d1df900f601e8182823b051c0a1811d0981051630f861b097e051213dca3f0262266a13bc4d9104d09b6206915124050996358819c846712840ac405b80b600341488c1280b72abc5d5805b19e234141368caf014a11c42468233075e1fac5d6423384da016c2468c89001a304c1888d0519e232bc2388bab155e02942d58265046608c49868d190f4e1bec190812b2436200a119c05b19e22eac68285ab04da32bc2388aaf014a256c1218d030c9a203c3d486551b0249e41d883b50e7a1c3417882f70b6a262c2c48c5323ca3a2411981a884db09945d58d050b56016c557800d1826258462986510f861db41a58b3f07324a7c66f426599922abc02d8cf1001a304c1888da51e4a487c23d874d175609b46828bab04ee0bfa02dc26519be127c5578bab18a6016c65785ad0611016e1328cdf155e06b40068c1306222eac4b0834b069a2cfc512801700b633246d2847b251a1d243a987030d7e0d8c15891ee84cb09942ac800d182609ec23f84130a460abc148c57d06962cfa13dcbab195e16b40068c1318a6148c1978d0884cb0034609827b052223c4132429198a6340c5d58297001a304c1888aaf12c233246d2834d0936289402d847b096208d43a48b3f0e0615f41ae838506ce14a429087da84f7314c13d829119920034609831117562abc02d826d08f50a465d58aaf195e02942508c63055a13f45128d150262000213dcbab1a06169c326800d182609ec2918d0884f718cc1b582cf219909de3288c5284e70a3c7b5851684db08d42be8b3e84cb0d34512425b801a0d345744257817601aa109c6370c5e3082079cdc5042603ca125ca6d02722fd2116ce5f24f5089628e94ae82d305a46a98e928433007c148421387e20fa47d841ff9c4e388a0efc00d0141057e286852e82ab1c4c08f406b83ce00340ff821302b6057c0ef834f00722d445e4823b047a08c452f85a9114a01ac052807b0f521cf433e821908ca11c45e7803521ee2f2c26a815484330a3c2d491f707f645d45e985890bd9077e0ff8b7b03be057c0ff8c69001a2f5c0f3806b04320c9c112848d190220e493a86bd045a0e440f980f911d22a1426a80a5105639c470283af18ea426c263422d80d6079c0af81ff18d216a410c822510720bbc4aa422583be07fc482800d17ae056c1098e7318620dac64b821d8a4e14a4436421983be079c0af81ff18d216a40068bd7062224140ad821300d630c454280a50f521ef4743873d0e06323c8bf816704320a3c0d683fb10a231ec8fc845d19021efc73941df83ce057c0ff8c690b5200345eb831100d60d9c0ef8c8116f62a1493a87bd014a1cfc38191f907f630c410cce8722fe05dc64741df83fe084c0ad8b7b041e0d9c0f3815f18d216a40068bd70622241403581df192e0dfc1c08c31043231d424d87bd1d0e1c0c647917f051e214454285d5027237c444184d503d9086610788b709fa1aac90341df83fe079c0af8c690b5200345eb806b0c66077c866415f843a00340af834f1796297c03582190f4e1d346ab4219801a057c1a7821903cd057e10e81ff120a056c10981e7044a13549c1820f0a9e2dec22a84870b5608b40af8529105e1f6a116c1ff043a30c45bd8c7509362a1409c81e70b562a1403582ff06121d3463d84b5075e0052112c1ff043a31d424d8a850272079c03584b10e9a0bfc5bd421d83fe056c109800d03ce01ac7348341002e0eb41cc84d518f21ccc5eb8f6716f6323c63d8c8906220bfc2a993ce84270034392800d11622f5a106c50121ed07fe0f3821303fe13541a5820d0afe087424d82250b562b02112c06b260628ea10ec99709fe2bf2109c1e703fe0d2c10981e703fe0d2c806821d0b6e15fc56085ab175108762bf8b08842715fc58041ff841a00344e28bd104262f642db8ccd0fa619f42bf8ad703fe2d42109d00d293e13545e5849b042508662d58b50842701ac5a8820114bd08360068353069a15fc56b42018b564c0a0ffc5ab2771079e0f08c93001a1b720f0c1e1001a2f520f0c57f06962c120efd2411911076e4738d5107e2) (ReplayFast.packedGroup 6 0x268c1bdc71513410de62d5899086ef08e426f899e86e715ec176436f95c20d344d042ed85da2cd41b7812b06ee0dcc58f43778532099456782ed166a527c27f83c9169618644f981e70c022c4a1b7c2d7169200345728377069a0dbc4d24377963e0bb459a8a4902720dce90f87490eaa079c4998b3c84cb09944d2436f89fe223a00bce69002d0d8e1d989f086bf0034426435d801a2e321a8c5ad08610d067348340867f18ac7b3433d83de50ea19cc5ad1c390cde2d293c4853f168c14f42ed84ca2694107829905b714048d0854f1dea3ffc4ae801d25310afe1078957108e3ffc77a429985ae2d22134c131267109961a6800d15c9097e006938e84ab1794035423982b615ec0354207803601aa0dac1b500d507e631a92c2834300345b740cd8ab23e84983841901be03340d041f18b561f0a0eac00d069630720e4c139056d06e60b58c4f001a0d3c5df416b8afe0034578834b177d05566178582829340fc42840f1895250ec13240e98b6608b2072c00d0d1d033e0678c5d0141036e907803881a719bc1df8565098e235c08e40d18c86008a04ec5a91921019629687c680a7137c1cd404d891a3462010c63b0a0d006e00d85230afa00842bd80530139012e00681d4804300840aa80f0804305542bd805b079e00840aa857b009603a465c857d169a016c032918517362edc0528e39048a0132025c02101d205542bd805b00ca46142be80d1196a2d145cd8baf014a38e4122804a81a305542bd805b0c6a154c2df85730f0a1f4c9914065956a2a1415f8aba80a705542bd805b0afa006c07480210c32187431084a1029218d40b580e50ad6019402982c3156a2a1455d8a4b0216036c2df84650bf2034c6ea4053803605542bd805b0c42034430c814902d6187425384a101d218d407293050ad6014c010857d00ca015c0dd82a081cb006c25080e90d8a4c34074801b02aa15ec2be81c90ad2188406886190292128402d81b9037613542a380e5151e0b0c7db8a9c8393128430e8336837315a431080d1003618640a484a10c3a05542bd805b0afa03a42a781bb08ca459c19b8dbd021505ae00d80e90afa12840b59457001a09720b5c57d053105562be81550036034429185250a422704006884d01421f2c3a3937882ab03a400d84a1004205542608d8d098905560748254827b0f3c647412d86963002078c57b0afa062a069cf891f8e09a41f68f650ad23eea062c0c51b2203c46db40c581da03ac7a0409d801a19044b7405d9f4e28aa014c1c91629006e2be801b00ba00a40f8912b0bfe00346bc40298af6031402d805d02aa0084074801b025a2e6c67380d1072217f42a7861109aa00a42a98023116e50d4006818b069650e45e3405d8036008404e401b80362f6c3528bdb01a2008402e8390818b03a401c801b01a200847bd80c50a4e14a45ed80d3027a1ab2069c7c7105e038493b85a0818b00840dc8207013b26c40fc4029996a339462b8ab5175e02940d68e1a8037034c0678539298e034c06785390af600a4062801b047e02720aac15501a6033c29c85af298d05562bd802102aa06e45ed805b01d205ac6fa41b981d200e42fe91d9200e034400692a5116e0a14a1541558b5e03a401085ff0d5a120c0dc80391ef60554103c5ff0906034446441b9804203442d786ad0af617fc24181b900b505562948155105e16843b041b9801a0e443ec81b90b7e07565a2834b183106e6006823882d70c4c9ad816b1972343c6768abb11022eda0b5cc450b7e3d32057c0af20ee3fda0aac5290ba61d82074c48501d214a42938f150f92034407485f9027b19a41c8412997de047e1a58b1a81d3008406880e901a212140108409087a116c2928f150e8e17fc77b8d2a81a315f4107857b004502be7fb90010251027601085af0f8e3c5401c805b12d2245c2fd893c80a3156c2b5404d801a3082025c00d1831008e17682da80434a9c01084850856012c183804b0ab2008401190cb01f615ac1e080ae8047012c01084850a9e15649d292a71b2a0efc2bd80230a0e04f412f4023804209b49538559090a4e9402680e103de07c42948d95077e012c011854f0af60cfc283864103822c0a026c30b0097008424285ff0096013421e84130ab2483c2bd91af0a9e52ac95393df0a721d741e38506809b00842ac804b241e15ec242856b086e153c2cf85ff11da00b4283857d008e1ac4006942a8097008424291af0ad240e46ca805127be02ba010c559254e0274a5580d100420144025811f009a05549d285251ddd0556026809d004217dc42891ed072101362a5804c823f0344010809d047a047a085ca9d151e0b0c6f6404d813a4a9c43885fe804303442bd801f013a1564a5583db254e15f401c856b153e013402983c3037217fc01082070536141c0aa4021813a1564a5583db01a215ec2be8039003e2a7c02d856b009a06e406d805300ae0084953810b02d60a820dcc0d10ab215ac0298057009a15ec04e803900b6007c2be8a9f003a52ac1ed85f710a2075406d82a11eba06e20eac5590ad60344026857b013a007c2be8a9f041e1c640ea42a1985a0cac1b440d181a202742be808701fe3ffc8d780c90ab24e941508390866f31a45bd8a85014a31d419c85de854300341c3427f8b5a1e9a08fc55929560cda068c09d01a2151c2ff8549254e))))) (q (q (q (ReplayFast.packedGroup 6 0x36fc1d1827d05020a4c7b1401f80d635d46ae83271b7e093c00f802d12220e2c0d1429f9fb20fbc1f48f931e020c9c6df83a304fa0a047ad829391de394a056c3290ae23c246ba83ef1e0100ee70f8da907de0fa47bf403180d601143248619201a418c2ec92471dd202ec01d845705d60b7c174849509220e446df84c1015a0c9c19281470d1a3962017c02f00623f247e083e31bb500c60188fbb07d2373a018c3e107de3752017c3d90d3a0f6c018802f01ba22140b183291e0a3c3c1f58f0c80630f641ed803111c909ee1c890d722f10726056820d08aa1cc2094d063025215fc13d90630af615fc14f829303910a7e831857f0e810a4e2399063201a15fc08f864b09be14fc3bd81f116b60d2c565427b980a0d2c59841c983923042094c12904f6192430c90630afe0afa13dc57f0c92186409484c1068e015c0a1802d0ad215ec83190e504ba0dbc38c838f0a9e19bc6ff41cb869a03d2094c57b0252418c608834d05ba288a0e4c34b167904a683185e5025216a42d185ab03922f842bf834b161d07268318ba716b602b44dc4129808a4034831857f0252047c3258183a60204be26c81b4823f30541a58b40815b418c1078ef50c92185c8068fe508fe0b6c14588c880bf192430c834720c63bc2023c20f2556352c9138046808b0a4c02f900d065e0a4c02f812f015a0adc0228cc7152e004461e4045852602b402f80450b02047a056c12f015a0a4c02f8139150207241b18a8a825f02b41b6812b041e09ec16d40ad86da0a4c02f812b0c92189430c900d20c60cbc09781c90396083c9558d4b21ee0b6c20e9227051619e4232869d119239cc28f841306ce060c14f8139015a31ba14fcaad053e2aaa097d00d00be0a4c197853b025d0cbe5588139199507260e48aa2825f0a4c095836d00be01143248617201a0dc419781390936135c556812f0b662aac7f2852e865f017c149832f0afe2c6a1b8c581023e04e41a58a4486db0a4c02f81e283b70c7c0ed405f8afe017a13dc5811a960204720820c80bf017c022900d05260b4c197827b045a08e415b83a106e50cbe1a5804485a70d2c591405f808a403402f81390afe0d2c526405f80be011409a834b0afe03d4116c20f05b5017e02f857f0af6011409dc34b05d904be93d93d90faa053c3bd9221033d017e02286490c4a403409c812f02760c4402f834b0f61017e2db849b0c96135c66683a11252061c9ec87cf08e2017c36b8833072d0116831822d0af60b4c197813914d60db40228a6686db418c1978139026a0b744bf432f85a60a4c116906314c608a409889c905bb083c2bf82da845308a415b42d38526418c5f782c7827229a2149c6490c321daa023c04707f908b680686490256418c30c8a6f0272130c5fb404589ae16dc1d0818708e20112114c57b17e60e845e5420789ca081c0fbc00d1731019e03380fd077e05044b182c683d70bcc02741d98f8e038433582dd0bfd07161e78c10838719440f84115801a2b7a087c5ab073502c64e6857f016100f61e4949f0c3230342bd8c0513e6192c6048bdf26a600f493340b186a62b7a01ec5ab16b1004631886570c9614ec2f280e90b5211c41148ba90b6e16ec2de837120321ef43e1832f20b6138c26f836d0e061af439f81f723c6108c2498937002214dc22d845f0162071421983af007a0e5421491291ba102c6058810f239e3cfc2278f3a821f3c2c2278f068163132485486cd1e75004621181eb03de02c476d805f021e42a40e68011022a029414940b1838607140ec8e6501623812074c3a50bca0b4c1b5800d00d611cc1d084df01d208b429f85af0eea1d9c94f8bfb063a303a169c5e507620b4c239806a8763179426f806a8757137c55c43a58bca01ac23983a109be0b4c1b5800d17c10e8626f8376873f0f3c0da41fd873a27840fe857b13c907f602989e903fa13541cf81b907330ddc0da41fd83fa0e742c080f520c60e621cfc01b03fb27941ce805313d2192c4f0857f0b6e03d412089ac80a7014c1cf89e480a70e840da80530372148c7a581fd13ba1e9c3ac80530372148c4ef849d09b241944f041fd80a606e440a839c80a70e7c4f281fd13c6168c61a8053036907f61ce863b0c9207f44ed839f13ca06d4239853b09aa01644ef83a504862e0442243a58a7607f44ed805913be13541cf89e5075e0efc4ee9321074316ac4d6405980b200520fec39f13ca0e740da84730afe03d44f0853b084612341d283a1001a270c6b981fc874b40341ce43a1873e27942d481b509aa0e6a1cfc57b073b279c006883487330d2c4e1438d939a0e1e1a5857f01e9047608e84c6870b19bc01c438386d64e621bdc0a90e3203d21bcc563023503d6011821b00360bb407a89a906f226644d0823908de0f3c6f6881513350de64d0821b01ea26a42918239026e20541e7899d028e25ec76589950c2206b473b40f58436006c176863106f6266411c853d070613ec1df806728ca268405d837908ca03d21c1c21b0472006c176864b1336126c26c89910b564c0c4bd437b8436006c17685a90c6208e423780f51341086e0118373134208e410d899b133e11cc26b877286ef11cc0c3421b8046267c1b98379047211cc2bd8377043626741c18999091a0dec4d18d7f13420f3c698837086f708e41bd899e870708e44cf83bf002a) (ReplayFast.packedGroup 6 0x4a2c38586bd23de09a440087ef00ea15ec03640bf81da18ec048808f079202fc945870b0d7a47bc00688a8817f18ec1e48091011e02fa079c0ed0c760244047834d01e60f24084928b017f232c09c91ef20a202fa084c091011e1c2c35e834b23de15fc42d40f3869615fc3f240ed8afe207c1a5800d1051039601d87f2817f231c01888ca815b253c4458841003e135405680bf0122023c15b813923de4c4c35d40bfa93e025a056c2350afe218a04bc03b1015016626a801f053500ee1a680590afe0d4c01d800d15c1016601d835700b500ee04b80bf02ca025c07280c5015a0d4c00680ed0afe2b543298adf007619440fa84f50af6099438a866d11d2016457140ed812e15fc2a9860902ca025c07280c5015a04c41a9800d15aa2b7c571803b03ea13d42bd826511d2093402ccad900b22b72072c0ad012e05941a9800d017e00ec26a857f15aa194c56d847b008a0f3c456849b04621d3c3a4872d0eaa19dc267855302e62b8c2f383f4818b13ec00f40c1983e303438a8c1a817f0c3c2c0806a815b025c2bf8353001a28da04bc2e1001a0d5c0b280230afa307407285ab036a025c0ae8605178d025e04b816506ae008c072800d178e0cfc00683570a4630042be8c1d036a0c4c0d680bf1b0e522c8f28c1906ce0a3c03880ac817f06b40988357001a1c1c384870b0df61d343c586bd05ce01e483581cd046230640c280a5048638645f383bf17e902b600685231802193c46283cf093e1e842a98c191afe02b41c88527016314a438040ad8a4608441048f81037a3cf204bc00d06ae0594011857d183a03942d5830304262e8a03fc28d06f501f60dd884725de130a02fc4a12255011e0f28a04808b18d431c8ae08087383c098813514c500be3258226803f15ec00f802f0afe04ea017c57b003e418c017857f15c900f61ea92470b3100be00f857b20c600bc5f98a6b0ec62d7c11a847b09b2079a017c02f12b100ee2bf90630af6007c176834b06a6274a017c57b005e15fc00f813a805f007c8318b5f0afe15a40f0918b05da071411a8f6306a6137c4e9822d1811007e2bf801f007a00ea00fd0630c920114094801f007a462c02381b5005e192c1d785e50c3215fc2b488fd00fa017c1e1834713e6050c016825d00860e3c38c8a3715b202fc55e407d828e0f3c6ae8ec11d2e139c13a80f4808f00f4017812920c606d41d080b0807b00bc00f83af0252418c023857f045a06d403e83a1007901f60848228808f15fc00f900d20c601f41a5804680fb46d40e88ebd20fe0e42023c22d0bca011c105801f231604a40178f7d071608e42db864b00fa03cc1b583a1037101f62f28465091a4b541368b4324f1011e83181ed12da481a01dc34b039500be01d900d008e00bc50f900d0bca007c8c5804700d604a423983cf09be3f148ca9454805f01f412a84df0076011c806834b005d01f6023801f231600ec2f2906300fa025c0f6920707224654611828100fe01ac19280f2812f011c01d801f075e04a480681f30afe0d2c11c8b3908e60b541ba854480ff07fc035407d8076007c022807d03a240740c782831d460ca4733407d803e46d48069063072241fc2bf8ebc80af3f147e585711f15011e00f918b00760114806804700ae0b74775809680af011c00f918b00760114806906300fe025c02b94b9028600b403e8f09064e0ca47d9824f1f0d025e760807d869a01f2023c01f0ad2011a03fd06317e1011e00f85e50c92186480690630afe08b447e93f900be0f0c4f98347028600b412e8043071e1c6411c84e701e9010e1bd8dff0a9d00ee00f86490c324034831857f0ad206d48c58043007613642738bf7057e275a01dc129201a418c0da83cf0afe00ec57440438252403483181b5079e15fc574801f231615a460684df00773d8c11a8b62803f007c8069063007604a432486190afe06d457483cf0086096c4eb82dd181a11cc38a8c1b1afe35cc1218f871f8a09bc8b38dd2808713642608bf68077179403581290b6e179402286490c2e186480683cf0afe15ac260828520ee0f647608ec31d723ba48c985da803f15fc83181290bca0d2c00f853b008a403411c84730076137c1e78715168e35fc6b98fc51d823e1c8ca9199291100ee094801f074208e2018c4d92615007e32481290bca0d2c1a68031003e01ac3128ccd0fa21d643c183cf018215cc194860f09a5007e00f85e500d601143248619201a1304017803b0086051c04b93f900fa3b02021c28905060a2c2f2806b0252192430b861b201a418c10781c900fe0834739918504f619e422a80a111921cc4845850d0846111421f822f074e00cc08683cf1f763cf47a480431ca100ee0948045201a0b4c1e784d9093608549ee4031a0c6192409485e506960d3400f806b0c3240342db84c1005e00c401d857f05a6293426c804680770d341c340318092051c2bf8fff041900be2bf8b38803f17940358129008a192430c900d20c600c401785b90b6e16c48c2806b005e007c056803b064a15c46df900f022e3ae42ed8ec0815b3f640d1827d050202b41e78d9f1b6e36cc6ae86db03120312056c28104fa02b472983e907c603b47cb86db1ebd068e4288b46815b09f41408e5301da02b41f78f930db63d6a056cf990db63d8a00fc06b015a00ec7ec83cf003e0a7c7cc8f09064e)) (q (ReplayFast.packedGroup 6 0x124064c3550036003402d815703160f3c061849f00ee41941fd87570eb6521c37387850096154c0fc85770b0e1624135824504ce0af45b040c3801a04b2056ca4b15a200a4715804b1a722bda002c2390016008c04c800d0142012400d8005040a1f1c298845505f50016005801b0046003405080530a06185c04c80490076195c1c89271234e17f40a687370326461430880ad0ad2476439a80d714021e540eb800503a634ea056c0db0ad6292c25f82a081330c2c33f40538cd6118c2fb85f9078e0e4410581d8801715ec80684d5009200ec00680ad01ea014c7a5834b0fe2274c4e7918500d626ac4bf86110b5608d417a839b00160e344e888150a92052c2a38147072203ec0808098815b4f3402494790a62308c1e340958b5211c474082ef0bd20e42048c00d178e0d2c57b4029801a00a2043c85705be0e4a032c1d505d9012602481df010e082c1028065230a0242032d225201a01942c186170f8e064a048c087009208140ef820b0122148c006809500d6160c00f863b209e026c7d684d50186109405687190ad236d2056c2ed18ca2d0c1cd8b3116660adca018e3a812b021c024820503be082c0488523001a1f1c827866b0a06186430b852b012a1d1c2b585ff282610d46af94470a3d0256006919323b20a146534091810e0124a4f82050416128494085230b061f1c1c785ff28260efc4f981970989019633580650b05021e02485230076003401180f52132007c31d904f0a0a52dc0d5842506861c62024c523007600340248023036a03d400f863b209e0e441a5850512e652dc2fc82cb139a274c1a18e74809302442918049010e003482785031de9021e024800d01420e44048852305be0b2c8d385f9019203ec90380870a06191c04a819d244e058c28f802d003a048436585930d8502568918285012a0de476940958882146a043c00d0c3a03c2024c3910122148c08080491e06140a024c3910202021c024801d001a067c296816281230e44a4f852b250214b43a3858280fb148c30e84a909421ac4281833d033d01be0f981f7092d017601d8009801202b402e84a101220fec28f850900f901760048a1d01a628bc04a8a0300de28ac2d2864d00ba1ea439e818d23f1034e4c6806f145626fc0b78095140601bc515864d00f608d42be89a6812b02b4004850901a502460378a2b02de01bc51589bf0b4e48542a9805a80b3070c39f91f8801300240c6806f00b201745018a2b0b4a193400d8a2f036a11bc886842e80b3016400d8a2e80eb11bc19c40598a4628cc0378a2b0b66002450185a5175100261ce89bf0012148c03a4009812226fc02c82f3131a01bc5158a17035a361c38586bd039a002404f92f280b326340378a2b141e01d42918a17035a361c383874d00b24a3203ac06f1456169c519801b1daa01d2048c06f025603f42ba406f83fa025411880910aea01bc12c4091812a08c440c80910df60aec0958023047a08ec3a280bf8ad21312048c0bf1406024451785a903fa19443d340bf817e01be37e81fd0ca20244517806f137d02fe17983bf012a08c440c82bb0256008c68084c4812b025412183af03fa19440488a2f015a0efc0da8a03031a4db2056c09503fa194450785750305025e0d693930e9a0b6204ac091145e16ac4df409388e216a412183af0f263f4c93c40759b0601d2048c57d0045023e2918f7680eb00344ea406d801a023c036809101260d3c460889f00ea21ea047c00d0afa01b41a7885306aa01b2046c5231fc901de7eb849f0c6a0f3c26f934080eb16ac8f4406d80da01d400f84fb0a0201dc01d880080ef007c26a850100ee00ec3ee407780ee1aec3a68139261501de048808f23dd01d6036884900ee259c00d897100ea24ac2d1864d0122023c8fd40759092226403b896700da006c4b885a301220254047809311be361c38486eb0e7a1e2c03a82c11bc6164203bc849113201b4048808f0126237c94587090e161bac39e86bd23de24ac00d807512e2090c2d58dde80db01b403b893b012a3f5c03680770ede1c3494588de80ef024403b808d007643f43b7870d25161fca046c0770076201203bc01f0122023c27f8077123a233c945870b0d7a47bc41e4077803e13fc03b876f0e1a4a2c03b87690eb2232c463827706c101de04a8fd680db01b404680ad003e135403b81b911c6192c04b80bf119613fc3f99345105902fe048808f23f620b204bc5ab10fd01de05680770122023c049928b0e161af48f791e90b56208a03bc01f00ee0adc27f809680ef02b40068077003e4a2c384873d23c602fc27f80e500761fea072c4a1082608cc90881b7141102fe05685e506b2242203bc095012602fc94587090f1601dc492890d125d01de94587090e7a478c38687d70f161c1c37d809501261284072896b1232168c03b859081cb0254049890d08a622e205fc0950126254c4a2928b24c62432056c57b12ea236c056800d118102b60488093062a0dac1b2870d1b750236424894f00da25dc3258091011e226404686550f8647ec35f873f1256073403a8d6c811b22644bb85a70b5a259c48a801512060ebc1df836115fe24aa036c091011e02b403688df25161c24385873d0d7a21248f781cd125604ac90d889900eb0ebc04a8351077e2452036c0f3017e039407680f3017e18ec0468091011e) (q (ReplayFast.packedGroup 6 0xbe20bbc09902eb0e44143858282df190c291850882db00ec07ac00b01e905ae31a82d082d313541969382824b140c6eb850881f713cc2758cbc81db007c32383430a0902b645381be814f05a41a68abc8133032c0538099077e4d0c2be857b078602d42b1856901b6006c57580ac814f02642b1857d019605ac1df83bd1b8e24c409289fe8133032c00d80a72502258c250921b1abe4c1c20d852b0af614241a28dd7032e08840768441210222ec332809881db17f424487d90721033e02a934a814f03ec1be80ed0ba2006c06584272582033c1c0857b0afa51440b6816f014d05ce2519160814f520498680a682df03ec1be80ed0ba2006c06584272582033c1c0857b0afa51440b68d4f014d05b6240903a81db15f400d9277014203b40b5c667000903b6213866b07023ea43f440a7814e02b600580ac814f068411c80a701d9032e00d85591622032c2be816b0ad6441c8159309084d05ae065948716220f0c1df816d207e00b41158389288a199c47940cba90e172c58885590036032c2b5821f205640fc213831d02d9032e00d92a7290e15f45888569019646bc185867b28ae10343ec8004819710d406593a105450596799803882c741dc8ec84aa82bb140c6fd414d8b4e315209dc1c1000d04d60ba88fd0ad504c627982b681af08ec81f866910a103061a78a4e813740b49d0831a81231d2c3be84af14aa16ac54d408b8e061d940d6827323c9020e09c865f064100be15b847b154d002e00583550105002e006802f04c6026c2bd81b5201a1354005834b06a6022c4e789c313a60c4c048881513920f3c6f789c70a7a0e244bf8d2708f5024600689c30ca215ec4e9900d09aa273408789aa8117045c017863b1fbe403426a834b001a022ca0182b714ce07745ac408b805e045c0068263013615ec806800b036a13541a5800d011629745358651021e293a045c1b509aa0d2c00683890116099c138831f1a4e066474f408b81161944189847b17e6043c5aa408b97762f145a7847b0c1a043a017c57b00d600bc1a9800d0696022c4e989d70c96101c4d5408b80d600bc29d834b001a045c045809117ee307c2398c1501820f3c2ac8ded1fca2fa2048c02f022e01ac00f84d506960d4c006864b00da101c1bb8b5a805f0d2c1a9800d0122275c4e6800d06960d4c4d589cf005e006c4e94091803e0d2c00681170a020adc5ac82350696003400f84d5280611ec5334083801a0d2c5b0800d01060d2c1a9808b13a9020e131800d0106055c1a5823501220d4c4ea80d717ea062c536824b0ac204c45f3408384c60d2c048800d06a6275400d80650106148c6108b6105ea0ad412085b31831045e27f801e81af0d2c0068a6d04c600343d1815703160d2c04884a1022e13141d780d6822f098c08b80918ca2024208bc34b001a2d8411a812b026a2f9c08b827e826b0d2c0068b61046a04ac098c17b1832169c3d381178df60b9a06bc3bf17ce11b44158b6081170d2c041c3550116098c0418117003e04d2041c01f001a020c7e880d702ad020e00f800d041e006c03584e509b22fd44ab86f11dea020c4ae408b869604c42bd850109fe13540358165022e098c006808b056e1a646048c0507ee3034005836702d609dc3ab8705291606b4533408b84c6003424f808b00160d9c09d8c11178a1d8c83280770cda1d5c1fd85530e0a305c0bb917e8277127c006847325da14fc3bb875920ca2f040d68a688117127c006806d08e614fc3bb875920ca2fbc163808a80db00345f98c1f182222f4036413189aa045c131800d06960d540ad8131012104d60ad800d178e04c624f805b14da419499f929e825b006c2c140a7801a029c0be846d109d045e1a5800d06aa300408b81290076272a094c00d17f6007c26a8bff09fe14045f5806b17f21c541e7847317fa19d42ac83af177a15ac18982f114c9045e006857b06aa3002036c06d04a10436064863b1fbe00ec2bf80b7070e272a05bc37d016d0426006857f16560d2c5ff41018b4e0c4c5c940fb8afa0012079c00d26ad03c600680ed86aa0d3c56e40e5940e0d345f540b78c76348c05b8d7a81930324597800d0696300a069c2f104850326064800d269d03262bf8cec8187198c2cc4063853216c45a240498a5614b43a34023840e479a007c0c31659001600580c901220124623800500ca0034011815701a607cc0728b2d1496018c0d68309035e003c957849905550396623800d01860d2c5b08a6d0b560c240d792af093204ac993824a81a7012400280230722308c71f85308047002c00280c900460124006820f072202840488c2301a62cb45738a4b15a2127c31c81ad111243f42cb85510ede0c9c38692a91b0a479426a804b051e43dc039859a81a70244011800d01860d2c5b08a6d046a06b487e87690df60b9c09586f104950326002804900df0b5c1aa800d069e2b7455e8a3715aa127c2d5830880a70034a504005819200140058023001a028406981a10092039404c833f00a6469c30b819300de3bd2064c0490016008c00680a1019203960698099078e1f1c6e6853081930e3c002800d0016008c02d833f009202440648b2d15ce292c24f88890aa2154c02585cb03263bd2064c00b0092008c00680a101a6055c19f80c901af137c0c540d3841e2f6c1c84005800a1354005800d067e) (ReplayFast.packedGroup 6 0x252011c48d10720b0c5478ab7154e34c42d484df25a500861bf81271301006601080190716413a00cc01900420794953863b084a29d42eb85d50efe156409a801f0716141401280b7103635cc07684a1126215ac38c80bd028a029c10d40218196160a00cc211254e006c1c5814b0b05001e01080230032003400380490ab6009c2b3803f009e03f2013c027007d011e1078d4b083a220a003c0230042011c0248007007e036c07e83410476046c25d9408809315f4023c00d0032008c0108047004e18ac1038048804f036c6eb8027077e07aa023c0210046001c8ec804701fa01540a180cf0976019a023d0770042008c003801902a608fc1e0811880430034065806b09ca008412183af0ab2036c06580190c560d3c0238d4101e61d8c5f98bc50272025a023caed0c8a4e743d68b4f16ae293c019c49f0115008601080cb04762e0a010c0231d16032c9538643008e00842528154804315640038019004200cc00c80070d8e214433485291f5a08440474033808e00640118e8b0956048c0038559004208f436388510382190c0b48503006629d40cf40478046001c2ac86230636476495380190d8e21442eb8669011e206c86280aa806715a42ac86430a06032c003801907fe04ec7a5807e8047001c00c8039001a008c2ac8f230d5212cc11086c718e1008e011801b008d008e01980230132011e00c8c45040e2e1c9f24033803200e47a780070ab23c8c638800d0965008e00c8039046231140118b87001a01ac3be877500660adc27984b70736326a019c4ef0896479c303862d17ba020c53040238afa00e40038019004600342b280208047006401c8f4f20ee31c46228099170e003410381a1109e028c16b4021a3b2054c0b19408800f008c02380870072001c00d86430b06023c11d86650291001e023820f0c7e08240b08211010e00e400d86250c320064054823d010a00cc0a88f5514ee00840038f4b058a0d3c0484033810e00e40548047041e00cc2b48039047a152408e4033810e00e4054823d0476011c107863f0412058400c8147014206f4a3180328153011c10780d0810f011c31f86170032028404382090422083c1c781bd02c202a41df83bb07820bf40a3808528c600cc05580d1017308ec129828c8157084410481271e8d02a62b590c50a961102048d39d1355021e023801b0c2e190c333808702ea15aa047c2870721021e0238529008e190c096863f0cce0efc03e8455118501f631f854f0042149c47b40478c4a185c00c86430046032c023837f070219940de920310a240ac151803901b6090c092802d27061ac41d7843707160ff40fd8086808f011c01180cb0c2e0064321807d012200e47918f4f07aa2144339848d14ea0ffc9b88509011d024603e80230196185c048856b1e46431420692d68123185c011804700fa02446bf80cb0c860efc28193830152082c083808e8153185c011807d254e006480880dd12a10246953801901fe0ffc1e08085040a2544298407d808e008c30b807d01220a2c1c8407d803200e47a7867300fa0e42048c0470046032c30b86190c8635fc1c883050602326424a807d01220efc281409193e602440d2891b0d6102463219383011f294c03f408795260244956407d850e15aa023c02301962e0a011c0230c7e0d3c31282070c8a1ebc3a580990afa002c0238a36804718fc00c8c45004500ae231866a8033006429186430a0600ac1038019001a18ac024c6450f5e1d2c97c80478016355c12f402b805600642be800d007f081c01f804380864f9201fc6510c9a0cd427c80c6805700fc3218559008e00e4015831d001a0b9453a807d0155011e06585230c8615a400a848d0b060a246bf82568047008c021c34f16b9008e3158022807f006429186430a160064321808f008e010c06581e3007e18a48f386510a1d010e1528042808f0064321808f028e347c0238049019601fe006803b058a4f942d593808093051c7bd8ead00920d3c006803b13550126321834f001a00ec4e882970739010e7688a990b4e479c006862d0085011e00680190072190c0478147088a01fc1e085230a16011c31084a90092030468f8e9b1d6a00ec9c082b927c9012629186430a160e3c1c4919d1bb202844a383d9009202e405481db0369011e03f85630072006429186430a160f040a3808f010e18fc4a38667008e0e3c8ce80a901830d3c02140a98152399c75b8e8f1ac6002c00280eb1c8e0a0475140478c86006401c808f00fe148c2858563010e199c31f89470782108c1c8915d1c26011c055c2a3054e00b40ac40878072519c00c85230c8601fc28583c1088a051c04786230d221ecc171808707160e240f4851f086e0ff471980c0810f00e400c85230c8601fc2859467078211143d989470d220b8c295808f084614b445a851f086e260c023c147072238cc0238ed10226001c00080ab1ac501fe01c80190c86023c291856b0aba14ac0b7807f0ad6185c33582430c8618ac01d8317000a15f4043407f86fa0e2c1c4824f105e52d403f80f7020505be291850a8033148c3218177003214241c24019a61205dc94084a10a4605bc49a896313e60ef42b380190432357c68a823f0a5a1054331866710da21441c88e13205505be0b78177a502128432184670ad2486c4b18197027e357c0bb837d0cce)))) (q (q (ReplayFast.packedGroup 6 0x11e2db805a804311bc0da400f801a0124039800f00e6012402e804900e62a8402c8ca5036a01dc1df8cbd0272158c1d78c0100b618dc03a8b9f0b560c4449c8c471892021c0648023231618440e0808519b6011c01084d50e2e0f3c23d85570aaa19d47508e77046e11a423b82470351021607d839a80ef01cc024805b00b232946008311154201dc66d8017197a021462440878b6e360a042c13909b200c423d8749046230ac0b5407780ea01cc024853b08e62e7c2d58c4724f216bc2d88ce504863d3c428405980e601245cf8aa100ea029403b8cdb036a311c62482b300b21e641fd86ed00b616bc2d8920319c901de024807300ee2e7a03fc09d036901f621187fc80ef0124039842300ea179403b8cbd0ffa017203bc1b5009201cc5508075027202741d9873b0e9a3cd2039c075263e16ac03980070192189c325877d0f5e06d432284ef26a101ce00380c900ea01cc0da86270c960d3c5fc8b5709e64e72039c1b500e6001c0648075069e2d5c03b835706aa272c00b8adc80ef16ac325803917ba08c43be846f00f61e649d185ed051e01c45fe4075809201d467480490afa003a03ac0f30afa03c2024c075003e012428084fb01ca0124086849b003e1354280864b0076261410089b48093012403ac57b02110126024800b0afe2c9a024c075036a01dc23985e500920f3c38a8675075e01d4024801f09aa15fc0948311069629040698b288093045c2bd8049197501de005857f164901d601d857f01e901ce1a78a6480cb002c17640638a9250aa027c3272781012602486510afe002c5774049836a15fc15b801f09aa043c0058ac4807f08f40b2402f8baa27ba013c4ef0261009601285ab029900965b585a316d1008e003863b00ba008c00d863b0b06198c01180250a4618fc30b9203004e3fe41ff85290a961acc77a40278046083c333852900f9009600380230036148c31d805b26d2009c68585530c76008c00d8523004a016ca1a863f183a4c5c3a481e7256600c2013c0230a4618ec9b48027005e008c31d8523286a016c31f8b610aa6189418886d70f0203545bd402f8c762eba013c0230a4618ec02d863f0cae009c4438c010b6218ec02d85530c7e29b41128bc6804f008c291863b286a016c0128311004e1c7c65a8c8f027a37ba013c0230c76016c1a585ab0036009c03185b1027a04dc1a68009005e15b4291863b19ca14a41078ab5037a315c33381ad07220a04795402f8046148c31d831126d250d43128ff0804f0c4431d805b0696008c29194350c4a00bc013871f168900be9b481b519ca0f3c1544027804604dc18885230c764da4a1a805b0c4a0d340048027079e1e842a989690a52083c55a81bd18ae199c0d6839100fa01cc79e402786221c7c64740258046148c31d863f0c4a006c003805b286a32f45fa8cd30c9e0c440128ccf0aa61b5c3c080d518e9009631d80070c7e2fd4011834b16420d34004820f004a035c0474025800e18ec011801b19a62e542918cbd153a50d4620808b18ea1ce412183af004a01d464e40258c76001c011863f17ea0d2c590834d0012083c23f866701620e42011c007004618ec027802f0092009c012806500ee168c31d803f00b501de02d8cf701c6323a032c025009e00bc024863b00b601dc15b4025804a18ec032857d19a50196027802f0092009431d806500d715f46854065804e009431d805b007e169c23a403f8622126c4554027809e00bc024850d004a18ec011863f17ea00fc013857d1839009e31d864d0c7e009a017c0250c76008c31f802f17ea2f9c2be8c1d0c7618fc03283b317ad01962d4863b0c7e126c0bf9264805f18ec0328ca900d633ec2d482b709360c4402d80230c2e2e9403f8cf7154e00bc1018139014a08c400085850ad501fe18888aa80cb0194035c57d0049019631d805b00ca334c0358077999e1c5463a406b8c76019464e8cd308e2008c2818f2f1afe1a6a032c06500d601dc011849b062218ec02d863f0c4a01fc30a918b0a06123441c93a11f8a11f42b78f8a80ff008c31d8503091a20e469a407780d6008c032849b062218ec312805b0a06123441c918b1f8a34d4338813c80d7008c032849b0c7627ac93285031a5d019624d8311004a18ec02d8617075e27ac02b88ab196a0ffc6348d7f02b9015e1d981b4809f013c0da863b004a016c011863f0c4a01942be805680cb4da4a1a8065181633dc1e783111c11019623987150ee6333a02bcd0b19f630746748553062219b2027c63b00b6013c0658ce903ce33ec30b807707f6030a027c63b0046013c15b85e50a0631d47978d7f08e603647e2404f8c76008c02d80570bca013a02bc63b190218ec66d9435154e04e40188749011606e2027c0e300d5012630b8663101100fe1868c18804b00942f2863b0b05009e60c8a6d09360222012c0250c7618fc9c84025804a18ec03240258c76016c011863f01963c74012831100162d1471d815a804b002c57340238c764e0a010c7e304c1006600c857f007607cc003805b0012083c06581b5107235fc2468023004232a41e780f901de2e92010c00700b600ec004820504163eb4065820f107235fc246800d0ab2166c7ec8025036a00fc0108c1d079e009a01fc05b001a2f9c40e80279f0a137c194805703223c1a012cd2d1a6e15c469840218042) (ReplayFast.packedGroup 6 0x4e404640ed81d609e2071c1350c4502d60588117016d018ea5180a2803b01c4107912902f21b8405a930d1a9e0074082806281af001c01380c581de060a056c089014a035a040c0ab0b56028a00bc017012d01c62bf8072809304843114017814a0272003c0c50092001c107857f01d9001e003857f0189001e0628049025603b40038071004e008c24e813901c602140568529025e042c00b852710da39cc4178081033a053c19e8461099a188c124875680e3001c06d8139010a192c02480f7021219543868071002201840a64071809203dc084864b0caa1c34006810b06d61f84319828f00e2528a06dc13900f9001e02480c501ee042406d80a10c96012c0a5830705de02340a881c7000e118c8014151809203dc084864b0caa1c343ce814d801a042a003c0f71fce0a3c428800681b703140a5804901b608720a5c0c50092012c06d80ed1ce60d9c046814b004e02b424f81ad0b2e042a0a5c049011a03dc08480a1003603d4006810b0293011c6c141098b56006c07a40c5809205b416e800b00bf04240674049825603140a4807312ae51dc024805e829314a4095800d029213f419892aa82930314039414780ee01d441580ce80df01bc261414588aa3d1209ec06f250e135434284c119f2003a09dc3f3036904de26f81b4826b143425541338a1a06f2007c51f001d04c6209800e825b103c00741298a5a003a093c52b001d048e95383ac805f037c0174107801a041a08ec3bd02e5046e2ac83fe81ff03fc0da41199f4205c208bc4730369044e2d8805a820309e402d40cb84860ebc79c81b481330284060836b0119020e2bd857d0105024618983110121020e06580110132016c2a980230016020c0808074807f108c1fd8401001e24fc01f4043875606d2003c0070085043e0038db8802f001c00b4047800e011a014c0070051043600383188217001c1254109800e35c2004c0070011041e00381568207001c19540ff800e042a07dc0070365016e003805a81f3001ca174041800e010207bc0071acd03d600392b281e7001c41c40f1800e27aa077c0070d4d03b6003857481d7001c16640e9800e3e92072c00726b5038e003884a81b7001c49640d9800e327206bc00717cd03560038b8a81a7001c65b40d1800e32a2067c007149503360038a8e8193001c55340c7800e2ada061c00714b503060038bf4817f001c59b40bd800e2d3205dc007172902de0038bb28163001c5d240ab800e2eda054c00719f5029e0038c0a8147001c68840a1800e335a04ec0071875025e0038b6c812b001c62d4091800e2f1a046c007188102260038b60810f001c60e4085800e29e2041c00715ed01f60038aba80ef001c58a4075800e2b42035c00714d901760038b208097001c54e4031800e334a008c007002236bc6678baf0096006c03b81b50e9a00c2025c00719ee012c0354011800e0044025c57d009500460038073156a315c02e8d0f1a1601d465a807d002233da03ec00d00f901d60038ab500ba108c03384fd00e901de003805d27560bfc685406b800e01746878d0b196606d41a4805a80bb001c62b8077000e017467b8ccf1b5e487c0258751175e070c0354077800e194402e8cf7036a137c04c8d0b19660e6a02ec00700ba001c02580070036148c4b480ad18320c4403b82cf0ff901de00380770a46003c55a8ccf1a9a020a03bc007156a148c0078969046201cc62b81ad175e08d45a280ad036a01dc6678daf00624a6c3a440778036375c3fe4075800e342c68780e919ed01ce003805c80a30eec028406f8942003a036c6410965001e006800680b3486c007405380162afa021cd6719a204e47218dae807f37a490d40358afe00d201cc0bb036900d6806850102d9009e291800e802f18e4536400780a615f400b82070086001c5e1401780a64a9c2ac8027002e00e401a8007036a00fc107808f19d647b4099403f80760d741a78b531bc2272201ac23b007e190c01a874500da02fa00bc02700a6156401f92a70c86016406d8017077e08ec368806d800e190414e4059800e0164036834f183e2fdc5b18a6f0b561fe2036c1b509de4c3a02cc027036a139402c86270c8a1ebc3a5834f1a822fcc4a68139075e15e400ac015001d0166313864b069e4e745aa8a4f027201642bc800e80b315640464027869e016402981b500da1354279802706822f7c003846f0b5230345b38c0480db06d4036800700de2d4c9588bf708962fa2037c06d000e01640da806f17ee2d8c2d5833b075e005476f937f273901be90987b7256216ac5aa844716b101b602c92a700a600ec32181b500da0eb418b89cf1356001c23985ab0e360d72036c48d16a64ac45a9800716c630345f482f7040629bc0528d191dfd01669538053007606d41628007069e4f9c60f8c070c9619143d78059075a2d4c3be4059869e01b460440538142016497a8207000e0d7c31386450f6a1e143d7800b00a616fc164865b064a369c55e4059840e001c1af8627001606d432287b50f5a19f43aa805900de01cc1df8217001e503402940738c8605b4233800700e60b5c3208343019901ce427800706be002c0da935300a501be005825e80b3001c1af86270c8a1edc0da8059088e068202cc00706be189c32287af0e9606d400d93a7109e01bc00a83af1ed901260f784fd2555)) (q (ReplayFast.packedGroup 6 0x560058075017a01dc05f80f90b5a010a008c0010012160c00d80111b1e03bc08480012902004600080090b06006c2b4815f00b1003e0c083d28013020c2c140018002003c0dc8009011a041400a9383022e0a52007c00f000e000400a8027011a193c0c1400f8002023400a8007018900060048015003a00b4011800d000200ac03e4001802a194400e802d001a008c00081830131000600a86510626007401680230f7a1c0c00485e519c6522c0d380010062512400780108003194400a87bd0e0645fc18986550dfa00740168321046200c4a2482b10022080c0008242806300540c180ba805b001c0874023805a005432887bd0e0600cc01d849f0a52149c034830900460fec0618367006100ee00a801d056e032424e830880670054328801d004e060c15b402d802a1944039801d041e0adc0878182804700344618004803b01cc00a865100120c4c2f28023003a028406d80cb01d2024a00ec0230ca200543be87cf003a0034016401d801a002400e801500570524035401d802a194400487a90f16003401580110b66360c00e808880570c4c32880150272032a011c0150ca21f0c3a887bd0e06008c019802b002e0c4c743803102620042019c0bb01ee487a015c367000a00242f28017004614ec93781270ca20054094886d072207cc9c192ae8047008c00b8651002a00243de87030eca14ec2f2849f0a26144418483fb0186002c067803106ce0d6c015866b0b5e00cc0808010806729d41c888eb0d161a02018c31322fe3a1c1479175002100b600480a1008e0302004c00b001215f4004801b00ba126c0048083017a192c00a892700be482a004c095006200240548651002a1f0c3a880f5243d00260168095016e001c01880c700760024107803f035a00cc35b86f70e9247bc12c928d2726027c11884d5075e10fc0288243083a0a4201fc031002a035a019c703093a06b404580fe805b005400b802d012a003404380a30c66192c32a870d06d61f840738062805b004400a80170146192c32a870d016e005c051800d010e018404a400f8262003c30e89ae802b005400580f1005a16b42be8076805b002c2be80748033013c32e4015802a00442d38019010602ac01680b10176030c8a0800d01f5006600a80110b4e006405b402d802a00442d38019003602da00ac0190ab200cc018849b007e0054016856b0096020402685af24f61f3c3b3851107f60462026c019006600c401f80150ab216641fd8fd7003200cc018803f0ed21d3424d8007025e12c2025c559005a15ac011804b0b3647b4335404b803200cc018803f002a16bc02d839f025e08543a48007251900b600c8033006200fc00a83af025e40bc3a48765005a0fec7eb402d8ab2006401983af006204bc81787490eaa0eec01f80151dba00b409a846b00b6008c1cf8459010100560138131002a0204901812f075e18c42d7902f0e923f8432c403f803200cc01886a1007e00541d780ec807f00fc0198582807f006401986a10062140c07683af023635fc01c9195028900ce2be8e8b07b2006c281938301061564006800b0c82040c02f86968033016c2d580190a76179407885a3002202d42768559030e02ac01181c101ee3a2c1ee84ed0a060e7c7604021a05e1ca401040198b5602c400385ab012e168c00885e501e211fc05d80c30ab2126c09784b10e92022c0138131055d005e00b80190216020c328853b01e600a609b912480430e7c09d40198106006406980a9004e005c189849f016e031c05281ad1102001c0e6801101161ada00cc019006600ec004800d000e009c008801701061ff401080d5018602ec20081ad00ae04bc8254021802e004401f802100521e3c3c686bf0e7e1bd419b8057009500fe06680d9035a04bc3018d868067005c00680190022042c08380d10162500c05382970066044c06480a5009a0b0437486e50df61c0c3c3825923ca163c08781a7007d01360528011052e0c7c02694530dc238f419282811c6d01361c881f300b6073c988807880670064008801706ce5124384878b003900a60088017003b01e402d40198066002c01480750ab2009c01d8009001a020c00c85290ffa04cc06a80bb003a030c011804d00ae07041e5404d80460444816809b01c500a60198029002e0034013803b00120134011805b0ab200642948133003a07046bf8071073e0da40664029802e00340388028809b020c3fe4033802e034405880c9014a01fc02680330e7101fe05880d1019202940418203024e016c1ed807b891a03cc1cf8e4c809b008419c91f7075e0fec200801122ea090c4af9202802f013404e809701060254006803b0012005c0dc80070ffa008424f808d00ae12d43a7873d0672021200bc01702160274041809524ea1cfc0268097010a262c200807b0021013600b810b0106009c04a8097037202740f8873f010a1dec03d807f027a023200bc64d0022080c04280170106025404e864f004e06e4238804c8217020c07840cb8f4e1bec1908231019500062c2800081b7036c05040ad815a01aa084c3af001603e40a340ff9b0e0042076c05b0c6a0e7c41f409380b603b40084071804e127c02d80070126108c0418070812706b4052808b0d6e0732038c10d00e21ff401080fe808f011c1c1407b8f52024c39e823113163dc403d4105810a) (q (ReplayFast.packedGroup 5 0x7c26a8007001a2c6c591839906e5003600080070016001400f84d5001a487c95f857b001e2934522818705d9003600087490936003431c8323000a007c26a8011023e126c3a48755073e132a008c7551fc20062003c001001a18e4005800905ba001400f84d51662001c15b8b39073e126c25887491fc21d54267857b064e493c176400d8002002c16e81150002002c00f84d50012003456d8ae1146e01141cf8825257d001e003800500120adc09c87b0801f001c00482ed022e2522002c00101060014005800e800b00042bf8013000a045c00a8011005216ac029401180020044004863b0c9a002c5778af5027215640e08d1c802b00040098005022e0044004863b015e0054014864d00162bbc5798af5027215640e0839f1a3500560008035010636b424680130b56009455f802f25aa0e441be834b169d004e00281170ca200a42d5801300162b2a009c0050022045c32880290b56168c189800b0002007c26a8009158a2b3423d833300410046002800b0022045c0018a390ca200a42d58a3480230004041800f8afe0bb2002c00b000215fc000800506ce00d400481b9056e290c09c801f09aa05b424d84b10e921c0c8bf828f001a2b7c0b381a70c7219dc2a8831308f608c4007863b048621448ba8d7f166221a453a81c1073e0da2007c001006a15fc007800b1591003e0008083006a15fc156800f00162cca007c001006a06e4041806500020a5c189803500162cc42d8855303620d9c00240098002007c27f816d000715fc000c01100e600240018001001e005c07e8341077e39a46eb812b028204fc0cb8231002630bc04783fb025a0df404883210dee1d947eb400f8012003c00083bf1cd2375c9cd823d0da21134006806d0025003e00180eb01ca2ea4020400380e600240008123000200440398003001a1ff2001c00d002203cc246800f07b2002402d800305de0c1407880b3073e01ec00a8d3112a9005605b80d3014a031a001c0170c820044079848d001e0f6402d801501be03742ac820300063f641cf807b1f0a02b419483251e0e3ec4807943b0091005600880171a42006c00a80090002003c039820b040a065c0cd80e1003a016405c847d0445006e0048001001e004400b8d2100e6006c105820501c20074037844d032a02e200ec0170e420ea200dc017002b00dc1c840118afa0022007c0010abe003c01e811c801f104400b800d00d9002600485830036005400e80111f1e087c02a91d90002160c0a1907707b20efc4d9800f00ce00e42fb8850801f000400e887d0022476483b80090976003a00ec5830036000400e81250cdd00762c180090036) (ReplayFast.packedGroup 0 0x302da00040058009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35144 : (runProg 6 (evenMask 217) (s35144,get4 s35144 0) p35144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h46 h64 h94 h96 h100 h107 h111 h114 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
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
  have good : Claims4 f s35144 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4011,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u32 32),Z4856,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1879,Z5486,Z1879,Z1879⟩,⟨(R u57 Z2938 57),Z6906,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z184,(R (R Z4200 u86 86) u93 93),Z184,Z184⟩,⟨(R u116 Z1003 116),(R (R (R Z4997 u78 78) u100 100) u115 115),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2059,(R Z5691 u100 100),Z2059,Z2059⟩,⟨Z3351,Z7069,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z366 71),(R Z4506 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u96 Z1213 96),(R (R Z5133 u100 100) u115 115),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2287,(R Z5863 u115 115),Z2287,Z2287⟩,⟨Z3586,Z7265,Z3586,Z3586⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4737 u78 78) u93 93),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 Z1589 96),(R Z5260 u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u116 Z2710 116),Z6765,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3786,Z7607,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4052 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4894 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,Z5508,Z1923,Z1923⟩,⟨(R u121 Z2963 121),Z6934,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z263,(R Z4316 u93 93),Z263,Z263⟩,⟨Z1062,(R Z5034 u78 78),Z1062,Z1062⟩,⟨(R u121 Z2115 121),Z5728,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z7100,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),Z4562,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z5155,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R u111 Z2429 111),Z6299,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3642,Z7303,Z3642,Z3642⟩⟩,⟨⟨(R Z596 u92 92),(R Z4763 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1695 65),(R Z5294 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2771 u125 125),Z6801,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3833,Z7707,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4095 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z4913 u78 78),Z917,Z917⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5549 u93 93),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R Z3069 u107 107) u115 115),Z6977,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u7 Z316 7),Z4359,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1101 u30 30),(R (R Z5061 u86 86) u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5772,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3469,Z7154,Z3469,Z3469⟩⟩,⟨⟨Z481,(R Z4654 u115 115),Z481,Z481⟩,⟨(R Z1389 u92 92),(R Z5186 u115 115),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6717,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3689,Z7437,Z3689,Z3689⟩⟩,⟨⟨(R Z651 u93 93),(R Z4783 u86 86),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 Z1757 114),(R (R Z5426 u93 93) u115 115),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2842,Z6849,Z2842,Z2842⟩,⟨Z3875,Z7814,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4162,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u115 115),(R Z4955 u78 78),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2022 71),(R Z5655 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3237 u47 47),Z7046,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4416 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5097 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2248 43),(R Z5831 u115 115),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3524,Z7202,Z3524,Z3524⟩⟩,⟨⟨(R Z544 u107 107),(R Z4704 u115 115),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1471 u30 30),(R Z5220 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2551 121),Z6743,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3729,Z7547,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4821 u93 93) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,(R Z5459 u115 115),Z1820,Z1820⟩,⟨(R Z2876 u115 115),Z6886,(R Z2876 u115 115),(R Z2876 u115 115)⟩,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4022,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z794 96),(R Z4863 u115 115),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1898,Z5491,Z1898,Z1898⟩,⟨(R u57 Z2942 57),Z6918,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4216 u86 86),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u116 Z1012 116),(R Z5005 u78 78),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2072,(R (R Z5700 u100 100) u115 115),Z2072,Z2072⟩,⟨Z3357,Z7074,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z370 71),Z4515,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1227,(R Z5137 u100 100),Z1227,Z1227⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5868 u115 115),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3594,Z7274,Z3594,Z3594⟩⟩,⟨⟨Z573,(R Z4747 u78 78),Z573,Z573⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5265 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2735,Z6772,Z2735,Z2735⟩,⟨Z3803,Z7617,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4063 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4898,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R (R Z5525 u93 93) u100 100),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6939,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z269,Z4331,Z269,Z269⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5041 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,Z7111,Z3424,Z3424⟩⟩,⟨⟨Z436,Z4578,Z436,Z436⟩,⟨(R u28 Z1349 28),Z5168,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u111 Z2437 111),Z6347,(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3653,Z7316,Z3653,Z3653⟩⟩,⟨⟨Z602,Z4767,Z602,Z602⟩,⟨(R u65 Z1703 65),(R (R Z5304 u86 86) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2786 62),Z6810,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3840,Z7717,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4115 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R Z4918 u78 78),Z938,Z938⟩,⟨(R u7 Z1987 7),(R Z5564 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7012,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4376 u93 93) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5066 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2198 43),(R Z5781 u115 115),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3473,Z7163,Z3473,Z3473⟩⟩,⟨⟨(R Z490 u90 90),Z4662,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1393,Z5190,Z1393,Z1393⟩,⟨(R u111 Z2487 111),Z6724,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3707,Z7473,Z3707,Z3707⟩⟩,⟨⟨Z663,Z4803,Z663,Z663⟩,⟨(R u43 Z1767 43),(R Z5443 u100 100),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2850,Z6857,Z2850,Z2850⟩,⟨Z3879,Z7829,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4171 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R (R Z4961 u78 78) u115 115),Z973,Z973⟩,⟨Z2036,(R Z5661 u100 100),Z2036,Z2036⟩,⟨(R u111 Z3257 111),Z7052,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z5101,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2252 43),Z5835,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3530,Z7210,Z3530,Z3530⟩⟩,⟨⟨Z548,Z4716,Z548,Z548⟩,⟨Z1564,(R (R Z5231 u86 86) u93 93),Z1564,Z1564⟩,⟨(R u116 (R u114 Z2602 114) 116),Z6750,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,⟨Z3737,Z7567,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z745 71),(R Z4825 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z5463,Z1827,Z1827⟩,⟨Z2888,Z6890,Z2888,Z2888⟩,(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z804 96),Z4867,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1903,(R Z5500 u115 115),Z1903,Z1903⟩,⟨(R u57 Z2946 57),Z6923,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4236 u86 86) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1024,(R Z5011 u78 78),Z1024,Z1024⟩,⟨(R Z2079 u100 100),(R Z5704 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3375,Z7081,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),Z4544,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5144,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5872,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3609,Z7293,Z3609,Z3609⟩⟩,⟨⟨Z579,(R Z4751 u86 86),Z579,Z579⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5273 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2744,Z6786,Z2744,Z2744⟩,⟨Z3823,Z7659,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4074 u78 78) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z4902,Z864,Z864⟩,⟨(R Z1949 u46 46),(R (R Z5530 u93 93) u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6952,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4344,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1082,(R (R Z5050 u78 78) u115 115),Z1082,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5746 u115 115),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,Z7121,Z3443,Z3443⟩⟩,⟨⟨(R u26 Z452 26),Z4588,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1378,(R Z5173 u115 115),Z1378,Z1378⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6635,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3661,Z7339,Z3661,Z3661⟩⟩,⟨⟨Z620,(R Z4773 u86 86),Z620,Z620⟩,⟨Z1713,(R Z5309 u86 86),Z1713,Z1713⟩,⟨Z2826,Z6818,Z2826,Z2826⟩,⟨Z3860,Z7777,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R (R Z4925 u78 78) u86 86) u100 100),Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z5571 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7021,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4392 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5071 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u43 Z2214 43) u47 47),Z5785,(R (R u43 Z2214 43) u47 47),(R (R u43 Z2214 43) u47 47)⟩,⟨Z3500,Z7174,Z3500,Z3500⟩⟩,⟨⟨(R u43 Z500 43),Z4668,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u28 Z1402 28),(R (R Z5210 u86 86) u100 100),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2507,Z6732,Z2507,Z2507⟩,⟨Z3713,Z7497,Z3713,Z3713⟩⟩,⟨⟨Z705,Z4809,Z705,Z705⟩,⟨(R u43 Z1779 43),(R (R Z5449 u100 100) u115 115),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2859,Z6864,Z2859,Z2859⟩,Z3883⟩⟩,⟨⟨⟨Z156,Z4179,Z156,Z156⟩,⟨(R u28 Z981 28),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2044,(R Z5668 u100 100),Z2044,Z2044⟩,⟨Z3319,Z7057,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z342 7),(R Z4488 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1186,(R Z5108 u93 93),Z1186,Z1186⟩,⟨Z2258,(R Z5845 u115 115),Z2258,Z2258⟩,⟨Z3547,Z7222,Z3547,Z3547⟩⟩,⟨⟨Z553,Z4723,Z553,Z553⟩,⟨(R Z1576 u32 32),(R (R Z5248 u86 86) u100 100),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2632,Z6755,Z2632,Z2632⟩,⟨Z3756,Z7582,Z3756,Z3756⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z4842 u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1836,Z5469,Z1836,Z1836⟩,⟨(R Z2902 u64 64),Z6895,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4884 u115 115),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1919,Z5504,Z1919,Z1919⟩,⟨(R u121 Z2956 121),Z6928,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4247 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1038,(R Z5017 u78 78),Z1038,Z1038⟩,⟨Z2083,Z5713,Z2083,Z2083⟩,⟨Z3384,Z7090,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),Z4551,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5150,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2332 111),Z6083,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3620,Z7298,Z3620,Z3620⟩⟩,⟨⟨Z587,Z4757,Z587,Z587⟩,⟨(R u1 Z1672 1),(R (R Z5287 u86 86) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6793,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3827,Z7669,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4082 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u50 50),(R (R Z4907 u78 78) u93 93),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5539 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6964,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4355,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1089,(R Z5055 u78 78),Z1089,Z1089⟩,⟨Z2164,Z5752,Z2164,Z2164⟩,⟨Z3452,Z7145,Z3452,Z3452⟩⟩,⟨⟨(R u26 Z459 26),Z4641,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1385,Z5177,Z1385,Z1385⟩,⟨(R u111 (R Z2453 u107 107) 111),Z6713,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3671,Z7372,Z3671,Z3671⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4779 u86 86) u115 115),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1743,(R (R Z5419 u93 93) u100 100),Z1743,Z1743⟩,⟨Z2832,Z6833,Z2832,Z2832⟩,⟨Z3866,Z7799,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4144 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,(R (R Z4934 u78 78) u86 86),Z964,Z964⟩,⟨(R u71 Z2016 71),(R Z5583 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7040,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4408 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5091,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2244 43),Z5820,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3506,Z7181,Z3506,Z3506⟩⟩,⟨⟨Z525,(R Z4699 u115 115),Z525,Z525⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5215 u86 86),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6737,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3719,Z7518,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4814 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5453 u100 100),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R Z2872 u115 115),Z6874,(R Z2872 u115 115),(R Z2872 u115 115)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨Z164,Z4188,Z164,Z164⟩,⟨Z997,(R (R Z4977 u78 78) u93 93),Z997,Z997⟩,⟨Z2052,(R Z5684 u100 100),Z2052,Z2052⟩,⟨Z3326,Z7063,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z362 71),(R Z4501 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1201,(R Z5114 u93 93),Z1201,Z1201⟩,⟨Z2268,Z5849,Z2268,Z2268⟩,⟨Z3564,Z7241,Z3564,Z3564⟩⟩,⟨⟨Z557,Z4732,Z557,Z557⟩,⟨(R u96 Z1584 96),(R (R Z5255 u86 86) u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2638 u52 52),Z6759,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3761,Z7598,Z3761,Z3761⟩⟩,⟨⟨(R Z779 u32 32),(R Z4847 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1844 u52 52),Z5481,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2911 116),Z6901,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4004 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4012,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u32 32),Z4857,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1893,Z5487,Z1893,Z1893⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z188,(R (R Z4206 u86 86) u100 100),Z188,Z188⟩,⟨(R u116 Z1006 116),(R (R Z4999 u78 78) u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2064,(R Z5692 u100 100),Z2064,Z2064⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z367 71),(R Z4507 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1217 96),(R Z5134 u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5864 u115 115),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3589,Z7267,Z3589,Z3589⟩⟩,⟨⟨Z564,(R (R Z4739 u78 78) u100 100),Z564,Z564⟩,⟨Z1597,(R Z5261 u86 86),Z1597,Z1597⟩,⟨(R u116 (R (R Z2717 u100 100) u115 115) 116),Z6767,(R u116 (R (R Z2717 u100 100) u115 115) 116),(R u116 (R (R Z2717 u100 100) u115 115) 116)⟩,⟨Z3787,Z7608,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4055 u78 78) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4895 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R (R Z5521 u93 93) u100 100),Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6935,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z266,(R Z4322 u100 100),Z266,Z266⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5037 u78 78) u115 115),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),Z5729,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,Z7103,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),Z4564,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5156,Z1341,Z1341⟩,⟨(R u111 Z2430 111),Z6307,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3645,Z7308,Z3645,Z3645⟩⟩,⟨⟨(R Z597 u92 92),Z4764,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1698 65),(R Z5295 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2774 62),Z6802,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3835,Z7708,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4096 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z921,(R Z4914 u78 78),Z921,Z921⟩,⟨Z1977,(R Z5550 u93 93),Z1977,Z1977⟩,⟨Z3071,Z6978,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5062 u86 86),Z1129,Z1129⟩,⟨(R (R Z2185 u110 110) u122 122),Z5773,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3470,Z7157,Z3470,Z3470⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4656 u115 115),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1390 u92 92),Z5187,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6719,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3690,Z7461,Z3690,Z3690⟩⟩,⟨⟨Z653,(R Z4799 u93 93),Z653,Z653⟩,⟨(R u114 Z1758 114),(R Z5427 u93 93),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2843,Z6851,Z2843,Z2843⟩,⟨Z3876,Z7818,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4163,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,(R Z4956 u78 78),Z970,Z970⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z5658 u100 100) u115 115),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u111 Z3254 111),Z7047,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z334,(R Z4419 u93 93),Z334,Z334⟩,⟨(R u71 Z1169 71),Z5098,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2249 43),Z5832,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3525,Z7203,Z3525,Z3525⟩⟩,⟨⟨(R Z545 u107 107),(R Z4707 u115 115),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1472 u30 30),(R Z5221 u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 (R u114 Z2589 114) 116),Z6744,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,⟨Z3730,Z7548,Z3730,Z3730⟩⟩,⟨⟨(R u71 Z739 71),(R Z4822 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,Z5460,Z1822,Z1822⟩,⟨(R Z2877 u115 115),Z6887,(R Z2877 u115 115),(R Z2877 u115 115)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4023,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z801 96),Z4864,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1899,Z5492,Z1899,Z1899⟩,⟨(R u57 Z2943 57),Z6919,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4227 u86 86),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u116 Z1015 116),(R (R Z5007 u78 78) u115 115),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2076,(R (R Z5701 u100 100) u115 115),Z2076,Z2076⟩,⟨Z3359,Z7075,Z3359,Z3359⟩⟩,⟨⟨Z386,Z4516,Z386,Z386⟩,⟨(R u96 Z1228 96),Z5138,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2294 u100 100),Z5869,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3595,Z7278,Z3595,Z3595⟩⟩,⟨⟨Z574,(R Z4748 u78 78),Z574,Z574⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5266 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2740,Z6775,Z2740,Z2740⟩,⟨Z3806,Z7623,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4064 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4899,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,(R (R (R Z5527 u93 93) u100 100) u115 115),Z1937,Z1937⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6941,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z270,Z4332,Z270,Z270⟩,⟨Z1077,(R (R Z5047 u78 78) u115 115),Z1077,Z1077⟩,⟨(R Z2131 u107 107),Z5737,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3425,Z7113,Z3425,Z3425⟩⟩,⟨⟨Z440,Z4583,Z440,Z440⟩,⟨Z1352,Z5169,Z1352,Z1352⟩,⟨(R u111 Z2441 111),Z6407,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3654,Z7325,Z3654,Z3654⟩⟩,⟨⟨Z605,(R Z4769 u86 86),Z605,Z605⟩,⟨(R u65 Z1704 65),(R (R Z5305 u86 86) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2787 62),Z6811,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3854,Z7769,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4116 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R Z4919 u78 78),Z940,Z940⟩,⟨(R u7 Z1990 7),(R Z5565 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7016,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4383 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z5068 u86 86) u115 115),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u43 Z2210 43) u47 47),(R Z5782 u115 115),(R (R u43 Z2210 43) u47 47),(R (R u43 Z2210 43) u47 47)⟩,⟨Z3475,Z7166,Z3475,Z3475⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4665,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5191,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨(R u111 Z2489 111),Z6725,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3708,Z7490,Z3708,Z3708⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4805,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u43 Z1770 43),(R Z5444 u100 100),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2853,Z6858,Z2853,Z2853⟩,⟨Z3880,Z7845,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4172 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z975 28),(R Z4963 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2038,(R Z5662 u100 100),Z2038,Z2038⟩,⟨(R (R Z3259 u125 125) u128 128),Z7054,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4476 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5103 u93 93) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2253,Z5836,Z2253,Z2253⟩,⟨Z3531,Z7214,Z3531,Z3531⟩⟩,⟨⟨(R u28 Z549 28),Z4719,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1566,(R (R Z5232 u86 86) u93 93),Z1566,Z1566⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6751,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3738,Z7569,Z3738,Z3738⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4838 u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1829,Z5465,Z1829,Z1829⟩,⟨Z2894,Z6892,Z2894,Z2894⟩,(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4041,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z806 u78 78),Z4876,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1905,(R Z5501 u115 115),Z1905,Z1905⟩,⟨(R u57 Z2947 57),Z6924,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4240 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1025,(R Z5013 u78 78),Z1025,Z1025⟩,⟨Z2080,(R Z5705 u100 100),Z2080,Z2080⟩,⟨Z3376,Z7083,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),Z4545,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5145,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5979,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3610,Z7294,Z3610,Z3610⟩⟩,⟨⟨Z581,Z4753,Z581,Z581⟩,⟨Z1659,(R Z5274 u86 86),Z1659,Z1659⟩,⟨Z2757,Z6788,Z2757,Z2757⟩,⟨Z3824,Z7660,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4075 u78 78) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z869 26),Z4903,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1950 u46 46),(R (R Z5531 u93 93) u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3031 57),Z6955,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4350 u115 115),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1083,(R Z5051 u78 78),Z1083,Z1083⟩,⟨(R Z2160 u58 58),Z5747,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3446,Z7123,Z3446,Z3446⟩⟩,⟨⟨Z453,Z4624,Z453,Z453⟩,⟨Z1379,Z5174,Z1379,Z1379⟩,⟨(R u111 (R Z2450 u107 107) 111),Z6639,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3663,Z7346,Z3663,Z3663⟩⟩,⟨⟨Z621,(R Z4774 u86 86),Z621,Z621⟩,⟨Z1723,(R Z5310 u86 86),Z1723,Z1723⟩,⟨Z2827,Z6822,Z2827,Z2827⟩,⟨Z3861,Z7778,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z944,(R (R Z4926 u78 78) u86 86),Z944,Z944⟩,⟨(R u71 Z2010 71),(R (R Z5579 u93 93) u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3181 62),Z7026,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4396 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5072 u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u43 Z2215 43) u47 47),Z5786,(R (R u43 Z2215 43) u47 47),(R (R u43 Z2215 43) u47 47)⟩,⟨Z3501,Z7175,Z3501,Z3501⟩⟩,⟨⟨(R u43 Z503 43),Z4671,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5211 u86 86),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R u57 Z2518 57),Z6733,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z7505,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),Z4810,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5450 u100 100),Z1788,Z1788⟩,⟨Z2860,Z6865,Z2860,Z2860⟩,Z3884⟩⟩,⟨⟨⟨Z161,Z4180,Z161,Z161⟩,⟨Z982,(R (R Z4969 u78 78) u93 93),Z982,Z982⟩,⟨Z2047,(R Z5669 u100 100),Z2047,Z2047⟩,⟨Z3321,Z7059,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4494 u100 100) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1194,(R (R Z5110 u93 93) u115 115),Z1194,Z1194⟩,⟨Z2259,(R Z5846 u115 115),Z2259,Z2259⟩,⟨Z3548,Z7226,Z3548,Z3548⟩⟩,⟨⟨(R u28 Z554 28),Z4724,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1577 u32 32),(R (R Z5251 u86 86) u100 100),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2634 u52 52),Z6756,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3758,Z7583,Z3758,Z3758⟩⟩,⟨⟨Z758,(R (R Z4844 u100 100) u115 115),Z758,Z758⟩,⟨(R Z1839 u52 52),Z5470,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6896,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4886,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z5505,Z1920,Z1920⟩,⟨(R u121 Z2957 121),Z6931,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4248 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R Z5018 u78 78),Z1044,Z1044⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5714,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3385,Z7091,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),Z4552,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5152 u115 115),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u111 Z2334 111),Z6143,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3632,Z7299,Z3632,Z3632⟩⟩,⟨⟨Z590,Z4758,Z590,Z590⟩,⟨(R u65 Z1689 65),(R Z5288 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6794,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3829,Z7672,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z894 114),(R (R Z4909 u78 78) u100 100),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R Z1973 u118 118),(R Z5540 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3045 121),Z6966,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4356,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1092,(R Z5056 u78 78),Z1092,Z1092⟩,⟨Z2166,Z5765,Z2166,Z2166⟩,⟨Z3454,Z7148,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z460 26),Z4643,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1386,(R Z5183 u115 115),Z1386,Z1386⟩,⟨Z2454,Z6714,Z2454,Z2454⟩,⟨Z3674,Z7378,Z3674,Z3674⟩⟩,⟨⟨(R Z647 u78 78),(R Z4780 u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u114 Z1744 114),(R Z5421 u93 93),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2833,Z6834,Z2833,Z2833⟩,⟨Z3868,Z7802,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z87,Z4151,Z87,Z87⟩,⟨(R Z966 u115 115),(R (R Z4935 u78 78) u86 86),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5584 u93 93),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R Z3233 u64 64),Z7041,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4411 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5092,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2245 43),Z5821,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3517,Z7183,Z3517,Z3517⟩⟩,⟨⟨Z540,(R Z4701 u115 115),Z540,Z540⟩,⟨Z1461,(R (R Z5217 u86 86) u115 115),Z1461,Z1461⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6740,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3721,Z7539,Z3721,Z3721⟩⟩,⟨⟨(R u7 Z719 7),(R Z4815 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),Z5454,(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨(R Z2873 u115 115),Z6880,(R Z2873 u115 115),(R Z2873 u115 115)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨Z166,(R Z4195 u86 86),Z166,Z166⟩,⟨Z999,(R (R Z4978 u78 78) u93 93),Z999,Z999⟩,⟨Z2053,(R Z5685 u100 100),Z2053,Z2053⟩,⟨Z3328,Z7064,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z363 71),(R Z4503 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u32 32),(R Z5127 u100 100),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2280,Z5850,Z2280,Z2280⟩,⟨Z3566,Z7244,Z3566,Z3566⟩⟩,⟨⟨(R u28 Z558 28),(R Z4733 u78 78),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1585 96),(R (R Z5256 u86 86) u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u116 (R u114 Z2703 114) 116),Z6760,(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,⟨Z3762,Z7600,Z3762,Z3762⟩⟩,⟨⟨Z780,(R Z4848 u100 100),Z780,Z780⟩,⟨Z1871,(R Z5483 u115 115),Z1871,Z1871⟩,⟨Z2914,Z6902,Z2914,Z2914⟩,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4019,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z790 96),Z4858,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1894,(R Z5489 u115 115),Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z6912,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z4208 u86 86) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1008,(R (R Z5000 u78 78) u100 100),Z1008,Z1008⟩,⟨Z2070,(R (R Z5698 u100 100) u115 115),Z2070,Z2070⟩,⟨Z3353,Z7071,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z368 71),(R Z4508 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1225 96),(R Z5135 u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5866 u115 115),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3591,Z7271,Z3591,Z3591⟩⟩,⟨⟨(R u28 Z565 28),(R Z4743 u78 78),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1598,(R (R Z5263 u86 86) u115 115),Z1598,Z1598⟩,⟨Z2719,Z6768,Z2719,Z2719⟩,⟨Z3789,Z7613,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4056 u78 78) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4896 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,(R (R Z5522 u93 93) u100 100),Z1925,Z1925⟩,⟨Z3018,Z6937,Z3018,Z3018⟩⟩,⟨⟨Z267,(R Z4324 u100 100),Z267,Z267⟩,⟨(R Z1072 u86 86),(R Z5039 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),Z5730,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,Z7106,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),Z4575,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1346 28),Z5165,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u111 Z2431 111),Z6323,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3649,Z7309,Z3649,Z3649⟩⟩,⟨⟨(R Z598 u92 92),Z4765,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1700 65),(R Z5296 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2780 62),Z6807,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3837,Z7713,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4108 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R (R Z4916 u78 78) u115 115),Z926,Z926⟩,⟨(R u7 Z1981 7),(R Z5562 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6988,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4364,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5063 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5779 u115 115),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3471,Z7158,Z3471,Z3471⟩⟩,⟨⟨(R Z488 u78 78),Z4659,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1391 u92 92),Z5188,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6720,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3691,Z7463,Z3691,Z3691⟩⟩,⟨⟨Z654,(R Z4801 u100 100),Z654,Z654⟩,⟨(R Z1760 u100 100),(R Z5428 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2846,Z6852,Z2846,Z2846⟩,⟨Z3877,Z7823,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4164,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z4958 u78 78),Z971,Z971⟩,⟨Z2030,(R Z5659 u100 100),Z2030,Z2030⟩,⟨Z3255,Z7048,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z335 7),(R Z4420 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),Z5099,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2250 43),Z5833,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3527,Z7204,Z3527,Z3527⟩⟩,⟨⟨Z546,Z4712,Z546,Z546⟩,⟨Z1473,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1473,Z1473⟩,⟨(R u116 (R u114 Z2590 114) 116),Z6748,(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,⟨Z3733,Z7551,Z3733,Z3733⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4823 u93 93),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1823,Z5461,Z1823,Z1823⟩,⟨Z2878,Z6888,Z2878,Z2878⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4030 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z802,Z4865,Z802,Z802⟩,⟨Z1900,Z5493,Z1900,Z1900⟩,⟨(R u57 Z2944 57),Z6920,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z194,(R Z4228 u86 86),Z194,Z194⟩,⟨(R Z1017 u92 92),(R Z5009 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2077 u100 100),(R Z5702 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3372,Z7077,Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4535 u115 115),Z387,Z387⟩,⟨(R Z1231 u86 86),Z5141,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨Z3596,Z7286,Z3596,Z3596⟩⟩,⟨⟨Z576,(R Z4749 u78 78),Z576,Z576⟩,⟨(R u96 Z1640 96),(R Z5267 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2741,Z6780,Z2741,Z2741⟩,⟨Z3808,Z7636,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4067 u78 78) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4900,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1945 u46 46),(R (R Z5528 u93 93) u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3022 57),Z6942,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z286,Z4340,Z286,Z286⟩,⟨Z1079,(R (R Z5048 u78 78) u115 115),Z1079,Z1079⟩,⟨Z2136,(R Z5744 u115 115),Z2136,Z2136⟩,⟨Z3427,Z7114,Z3427,Z3427⟩⟩,⟨⟨(R u26 Z446 26),Z4584,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1358,Z5170,Z1358,Z1358⟩,⟨(R u111 Z2443 111),Z6431,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3656,Z7326,Z3656,Z3656⟩⟩,⟨⟨Z609,(R (R Z4770 u86 86) u93 93),Z609,Z609⟩,⟨Z1706,(R Z5307 u86 86),Z1706,Z1706⟩,⟨(R u62 Z2792 62),Z6813,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3858,Z7771,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4120 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z4920 u78 78),Z941,Z941⟩,⟨(R u7 Z1993 7),(R (R Z5567 u93 93) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7017,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4384 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5069 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u43 Z2212 43) u47 47),Z5783,(R (R u43 Z2212 43) u47 47),(R (R u43 Z2212 43) u47 47)⟩,⟨Z3491,Z7169,Z3491,Z3491⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4666,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5192,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2498,Z6726,Z2498,Z2498⟩,⟨Z3710,Z7494,Z3710,Z3710⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4806,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1771,(R Z5446 u100 100),Z1771,Z1771⟩,⟨Z2854,Z6859,Z2854,Z2854⟩,Z3881⟩⟩,⟨⟨⟨Z141,Z4176,Z141,Z141⟩,⟨Z976,(R Z4964 u78 78),Z976,Z976⟩,⟨Z2041,(R Z5665 u100 100),Z2041,Z2041⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R Z4484 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,(R Z5104 u93 93),Z1177,Z1177⟩,⟨Z2254,Z5837,Z2254,Z2254⟩,⟨Z3545,Z7216,Z3545,Z3545⟩⟩,⟨⟨Z551,Z4720,Z551,Z551⟩,⟨Z1569,(R (R Z5233 u86 86) u93 93),Z1569,Z1569⟩,⟨Z2626,Z6752,Z2626,Z2626⟩,⟨Z3739,Z7573,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z748 71),(R Z4839 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z5466,Z1831,Z1831⟩,⟨(R (R Z2899 u52 52) u64 64),Z6893,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z4880,Z811,Z811⟩,⟨Z1911,(R Z5502 u115 115),Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u58 58),Z6925,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4244 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R Z5014 u78 78),Z1028,Z1028⟩,⟨(R Z2081 u100 100),(R Z5706 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z401 1),Z4547,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),Z5146,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6015,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3611,Z7295,Z3611,Z3611⟩⟩,⟨⟨Z583,(R Z4754 u93 93),Z583,Z583⟩,⟨(R u1 Z1663 1),(R Z5275 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,Z6789,Z2758,Z2758⟩,⟨Z3825,Z7662,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4076 u78 78) u100 100),Z35,Z35⟩,⟨(R u26 Z875 26),(R (R Z4904 u78 78) u86 86),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1951,(R Z5534 u93 93),Z1951,Z1951⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6958,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4351 u115 115),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1086,(R Z5052 u78 78),Z1086,Z1086⟩,⟨(R (R Z2161 u46 46) u58 58),Z5748,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3447,Z7124,Z3447,Z3447⟩⟩,⟨⟨(R u26 Z456 26),(R Z4631 u115 115),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1381,Z5175,Z1381,Z1381⟩,⟨(R u111 Z2451 111),Z6675,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3665,Z7349,Z3665,Z3665⟩⟩,⟨⟨Z625,(R Z4776 u86 86),Z625,Z625⟩,⟨Z1725,(R Z5311 u86 86),Z1725,Z1725⟩,⟨Z2828,Z6831,Z2828,Z2828⟩,⟨Z3862,Z7787,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4136 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z945,(R (R Z4927 u78 78) u86 86),Z945,Z945⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5581 u93 93),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7037,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4403 u93 93) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5088 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z5787,Z2242,Z2242⟩,⟨Z3503,Z7176,Z3503,Z3503⟩⟩,⟨⟨Z514,(R Z4695 u115 115),Z514,Z514⟩,⟨(R u28 (R u26 Z1409 26) 28),(R Z5212 u86 86),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨(R u57 Z2521 57),Z6734,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3716,Z7508,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),Z4811,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5451 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2865,Z6868,Z2865,Z2865⟩,Z3885⟩⟩,⟨⟨⟨Z162,Z4182,Z162,Z162⟩,⟨(R u28 Z984 28),(R (R Z4971 u78 78) u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2048,(R Z5670 u100 100),Z2048,Z2048⟩,⟨Z3322,Z7060,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4495 u100 100) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,(R Z5111 u93 93),Z1195,Z1195⟩,⟨Z2260,Z5847,Z2260,Z2260⟩,⟨Z3550,Z7227,Z3550,Z3550⟩⟩,⟨⟨Z555,Z4727,Z555,Z555⟩,⟨(R Z1578 u32 32),(R (R (R Z5253 u86 86) u100 100) u115 115),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2635 u52 52),Z6757,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,Z7584,Z3759,Z3759⟩⟩,⟨⟨Z771,(R Z4845 u100 100),Z771,Z771⟩,⟨(R Z1842 u52 52),Z5471,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2904 u52 52) u64 64),Z6897,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4887,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1921,Z5506,Z1921,Z1921⟩,⟨(R u121 Z2961 121),Z6932,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4252 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5019 u78 78),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7094,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),Z4559,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5153,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u111 Z2336 111),Z6151,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3633,Z7300,Z3633,Z3633⟩⟩,⟨⟨(R Z593 u92 92),Z4760,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1692 65),(R Z5289 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6795,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3830,Z7681,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4091 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z906 114),(R Z4910 u78 78),(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5546 u93 93) u115 115),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3048 121),Z6973,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4357,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1098 u30 30),(R Z5058 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨Z3456,Z7152,Z3456,Z3456⟩⟩,⟨⟨Z462,Z4644,Z462,Z462⟩,⟨Z1387,(R Z5184 u115 115),Z1387,Z1387⟩,⟨Z2472,Z6715,Z2472,Z2472⟩,⟨Z3675,Z7382,Z3675,Z3675⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4781 u86 86),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u114 Z1746 114),(R Z5423 u93 93),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2834,Z6835,Z2834,Z2834⟩,⟨Z3873,Z7804,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4152,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u115 115),(R (R Z4952 u78 78) u93 93),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2019 71),(R Z5585 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7042,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4412 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5094,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2246 43),Z5822,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3519,Z7184,Z3519,Z3519⟩⟩,⟨⟨(R Z541 u107 107),(R Z4702 u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1469 u30 30),(R Z5218 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6741,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3722,Z7541,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z722 7),(R Z4816 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5456,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2874 u115 115),Z6884,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z4196 u86 86),Z178,Z178⟩,⟨(R u116 Z1000 116),(R (R Z4991 u78 78) u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2055,(R (R Z5688 u100 100) u115 115),Z2055,Z2055⟩,⟨Z3335,Z7067,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z364 71),(R Z4504 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1205,(R Z5128 u100 100),Z1205,Z1205⟩,⟨Z2281,Z5851,Z2281,Z2281⟩,⟨Z3570,Z7260,Z3570,Z3570⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4734 u78 78) u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u96 Z1586 96),(R (R Z5257 u86 86) u100 100),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u116 (R u114 Z2705 114) 116),Z6763,(R u116 (R u114 Z2705 114) 116),(R u116 (R u114 Z2705 114) 116)⟩,⟨Z3763,Z7604,Z3763,Z3763⟩⟩,⟨⟨(R Z781 u32 32),Z4852,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1873,Z5484,Z1873,Z1873⟩,⟨(R u116 Z2923 116),Z6903,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4020,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z791,Z4860,Z791,Z791⟩,⟨Z1897,Z5490,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z6916,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4212 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1009 116),(R (R Z5001 u78 78) u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2071,(R (R Z5699 u100 100) u115 115),Z2071,Z2071⟩,⟨Z3355,Z7073,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z369 71),(R Z4510 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u96 Z1226 96),(R Z5136 u100 100),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5867 u115 115),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3593,Z7273,Z3593,Z3593⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4746 u78 78) u115 115),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1605 u93 93),(R Z5264 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2722,Z6770,Z2722,Z2722⟩,⟨Z3801,Z7614,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4062 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4897 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z5524 u93 93) u100 100),Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z6938,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z268,Z4330,Z268,Z268⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5040 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2126 121),Z5735,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,Z7107,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),Z4576,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1347 28),(R Z5167 u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u111 Z2435 111),Z6331,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3651,Z7313,Z3651,Z3651⟩⟩,⟨⟨Z599,Z4766,Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z5303 u86 86) u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2781 62),Z6809,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3839,Z7714,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4112 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z4917 u78 78),Z935,Z935⟩,⟨(R u7 Z1984 7),(R Z5563 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3105 116),Z7011,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4375 u93 93) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5065 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5780 u115 115),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3472,Z7159,Z3472,Z3472⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4660,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1392 u92 92),Z5189,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u111 Z2485 111),Z6723,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3696,Z7469,Z3696,Z3696⟩⟩,⟨⟨Z657,Z4802,Z657,Z657⟩,⟨Z1765,(R Z5429 u93 93),Z1765,Z1765⟩,⟨Z2848,Z6856,Z2848,Z2848⟩,⟨Z3878,Z7826,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4170 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z972 28),(R Z4959 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2035,(R Z5660 u100 100),Z2035,Z2035⟩,⟨(R u111 Z3256 111),Z7049,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4472 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5100,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2251 43),Z5834,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3528,Z7208,Z3528,Z3528⟩⟩,⟨⟨Z547,Z4715,Z547,Z547⟩,⟨Z1553,(R (R Z5224 u86 86) u93 93),Z1553,Z1553⟩,⟨(R u114 Z2596 114),Z6749,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3735,Z7557,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z742 71),(R Z4824 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z5462,Z1825,Z1825⟩,⟨Z2881,Z6889,Z2881,Z2881⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4036,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z803 96),Z4866,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1902,(R Z5499 u115 115),Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z6921,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4235 u86 86) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5010 u78 78),Z1023,Z1023⟩,⟨(R Z2078 u100 100),(R Z5703 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3373,Z7078,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),Z4540,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5143 u115 115),Z1235,Z1235⟩,⟨Z2313,Z5871,Z2313,Z2313⟩,⟨Z3606,Z7289,Z3606,Z3606⟩⟩,⟨⟨Z577,(R Z4750 u78 78),Z577,Z577⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5270 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2743,Z6785,Z2743,Z2743⟩,⟨Z3809,Z7639,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4068 u78 78) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z4901,Z859,Z859⟩,⟨(R Z1948 u46 46),(R (R Z5529 u93 93) u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3029 57),Z6947,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4342,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1080,(R (R Z5049 u78 78) u115 115),Z1080,Z1080⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5745 u115 115),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3428,Z7117,Z3428,Z3428⟩⟩,⟨⟨(R u26 Z450 26),Z4587,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1359,Z5171,Z1359,Z1359⟩,⟨(R u111 (R Z2448 u107 107) 111),Z6615,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3658,Z7336,Z3658,Z3658⟩⟩,⟨⟨Z615,(R (R Z4772 u86 86) u100 100),Z615,Z615⟩,⟨Z1712,(R Z5308 u86 86),Z1712,Z1712⟩,⟨Z2825,Z6814,Z2825,Z2825⟩,⟨Z3859,Z7772,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4124 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R (R Z4922 u78 78) u86 86),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5570 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7018,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4391 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5070 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2213 43),Z5784,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3498,Z7173,Z3498,Z3498⟩⟩,⟨⟨Z493,Z4667,Z493,Z493⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5208 u86 86) u93 93),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6731,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3712,Z7496,Z3712,Z3712⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4808 u115 115),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u43 Z1773 43),(R Z5447 u100 100),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2855,Z6862,Z2855,Z2855⟩,Z3882⟩⟩,⟨⟨⟨Z155,Z4178,Z155,Z155⟩,⟨(R u28 Z978 28),(R Z4965 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2042,(R (R Z5667 u100 100) u115 115),Z2042,Z2042⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z341 7),(R Z4486 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5105 u93 93),Z1182,Z1182⟩,⟨Z2256,(R Z5844 u115 115),Z2256,Z2256⟩,⟨Z3546,Z7220,Z3546,Z3546⟩⟩,⟨⟨(R u28 Z552 28),Z4722,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1574 u32 32),(R (R Z5247 u86 86) u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2629,Z6753,Z2629,Z2629⟩,⟨Z3741,Z7581,Z3741,Z3741⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4841 u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1833,(R Z5468 u115 115),Z1833,Z1833⟩,⟨(R (R Z2900 u52 52) u64 64),Z6894,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4043,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4881,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1914,Z5503,Z1914,Z1914⟩,⟨(R u121 Z2955 121),Z6927,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4245 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R (R Z5016 u78 78) u115 115),Z1032,Z1032⟩,⟨(R Z2082 u100 100),(R Z5707 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3382,Z7088,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z5147,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u46 46),Z6031,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3613,Z7296,Z3613,Z3613⟩⟩,⟨⟨Z585,(R Z4756 u100 100),Z585,Z585⟩,⟨(R u1 Z1666 1),(R Z5276 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,Z6792,Z2761,Z2761⟩,⟨Z3826,Z7663,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4080 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z881 26),(R Z4906 u78 78),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1957,(R Z5538 u93 93),Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z6959,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4354,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5054 u78 78),Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),Z5750,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3451,Z7141,Z3451,Z3451⟩⟩,⟨⟨(R u26 Z457 26),Z4636,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1384,Z5176,Z1384,Z1384⟩,⟨(R u111 (R Z2452 u107 107) 111),Z6687,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3670,Z7366,Z3670,Z3670⟩⟩,⟨⟨Z638,(R Z4777 u86 86),Z638,Z638⟩,⟨(R Z1735 u50 50),(R Z5312 u86 86),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2830,Z6832,Z2830,Z2830⟩,⟨Z3863,Z7798,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4142 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z948,(R (R Z4930 u78 78) u86 86),Z948,Z948⟩,⟨(R u71 Z2013 71),(R Z5582 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3211,Z7038,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4404 u93 93) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R Z5090 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2243 43),Z5788,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3505,Z7177,Z3505,Z3505⟩⟩,⟨⟨Z522,(R Z4698 u115 115),Z522,Z522⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z5214 u86 86),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨(R u57 Z2522 57),Z6736,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3718,Z7515,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z713 7),Z4812,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5452 u100 100),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2866,Z6869,Z2866,Z2866⟩,Z3886⟩⟩,⟨⟨⟨Z163,Z4184,Z163,Z163⟩,⟨(R u28 Z987 28),(R (R Z4975 u78 78) u93 93),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2049,(R Z5671 u100 100),Z2049,Z2049⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z361 71),(R Z4500 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R Z5113 u93 93),Z1198,Z1198⟩,⟨Z2262,Z5848,Z2262,Z2262⟩,⟨Z3563,Z7229,Z3563,Z3563⟩⟩,⟨⟨(R u28 Z556 28),Z4731,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1579,(R (R Z5254 u86 86) u100 100),Z1579,Z1579⟩,⟨(R Z2637 u52 52),Z6758,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3760,Z7587,Z3760,Z3760⟩⟩,⟨⟨Z773,(R Z4846 u100 100),Z773,Z773⟩,⟨(R Z1843 u52 52),Z5472,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2910 116),Z6900,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4051 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4888,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1922,Z5507,Z1922,Z1922⟩,⟨(R u121 Z2962 121),Z6933,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,(R Z4315 u93 93),Z247,Z247⟩,⟨Z1049,(R Z5020 u78 78),Z1049,Z1049⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5716,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3388,Z7096,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),Z4560,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5154,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6155,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3635,Z7302,Z3635,Z3635⟩⟩,⟨⟨(R Z595 u92 92),Z4761,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1694 65),(R Z5290 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6799,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3831,Z7705,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4092 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4911 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5547 u93 93),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3057 121),Z6976,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4358,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1100 u30 30),(R (R Z5059 u86 86) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2177,Z5771,Z2177,Z2177⟩,⟨Z3458,Z7153,Z3458,Z3458⟩⟩,⟨⟨Z470,Z4648,Z470,Z470⟩,⟨(R Z1388 u92 92),(R Z5185 u115 115),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6716,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3677,Z7383,Z3677,Z3677⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4782 u86 86),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u114 Z1755 114),(R Z5424 u93 93),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2836,Z6848,Z2836,Z2836⟩,⟨Z3874,Z7808,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u115 115),(R (R Z4954 u78 78) u100 100),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5586 u93 93),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7044,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4415 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5095,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2247 43),(R Z5830 u115 115),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3521,Z7198,Z3521,Z3521⟩⟩,⟨⟨(R Z543 u107 107),(R Z4703 u115 115),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1470 u30 30),(R Z5219 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2550 121),Z6742,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3727,Z7542,Z3727,Z3727⟩⟩,⟨⟨(R u71 Z733 71),(R Z4818 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,Z5457,Z1819,Z1819⟩,⟨Z2875,Z6885,Z2875,Z2875⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨Z181,(R (R Z4199 u86 86) u93 93),Z181,Z181⟩,⟨Z1002,(R (R Z4995 u78 78) u100 100),Z1002,Z1002⟩,⟨Z2058,(R Z5690 u100 100),Z2058,Z2058⟩,⟨Z3337,Z7068,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z365 71),(R Z4505 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u32 32),(R Z5131 u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2284,Z5852,Z2284,Z2284⟩,⟨Z3585,Z7264,Z3585,Z3585⟩⟩,⟨⟨(R u28 Z562 28),(R Z4736 u78 78),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u96 Z1588 96),(R Z5258 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u116 (R u114 Z2707 114) 116),Z6764,(R u116 (R u114 Z2707 114) 116),(R u116 (R u114 Z2707 114) 116)⟩,⟨Z3784,Z7605,Z3784,Z3784⟩⟩,⟨⟨(R Z782 u32 32),Z4855,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1876,Z5485,Z1876,Z1876⟩,⟨(R (R Z2928 u118 118) u128 128),Z6905,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35144 ok35144)
