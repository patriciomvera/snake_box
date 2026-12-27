import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s43135 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8781442900588476366880) (lf 286725)) (node (lf 1319069) (lf 1035926879670681652) (lf 1319069) (lf 1319069)) (node (lf 1597507) (lf 8486511174787770613804) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 1103475378200330276) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000833945388945089052676) (lf 3522875) (lf 7305793452179133595690) (lf 81000833945388945089052676)) (node (lf 7046733833) (lf 1008922871206674443) (lf 7046733833) (lf 7046733833)) (node (lf 1044949476048404616) (lf 9150666023434607001652) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 57731139018789) (lf 8191246156226359771144) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14161191059) (lf 3506539) (lf 8560289168072744091736) (lf 14161191059)) (node (lf 4228243495) (lf 1117021359777448042) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 8634085135074296856634) (lf 16040845519) (lf 16040845519)) (node (lf 16175177963) (lf 8560199054298754662412) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537361555) (lf 85771235917852) (lf 10537361555) (lf 10537361555)) (node (lf 105015642841239) (lf 8855401011470265925660) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 8191291199919214952470) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 3424531) (lf 8781695102167609573408) (lf 1204363)) (node (lf 11476983971) (lf 963870385144250422) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021381) (lf 8486322028001467220020) (lf 55531042021381) (lf 55531042021381)) (node (lf 1826911) (lf 1103512766159634536) (lf 1826911) (lf 1826911))) (node (node (lf 385041) (lf 3342667) (lf 7969885249331675054128) (lf 385041)) (node (lf 102815948431523) (lf 1008923973604081750) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608643239) (lf 7231799293808627335180) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10537312403) (lf 3408249) (lf 10537312403) (lf 10537312403)) (node (lf 7583703057) (lf 6862999529118679597084) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 963882477154910284) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090831) (lf 7453205263087864905748) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85837127537679366701088780) (lf 810742500255236140) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 34638710399027) (lf 6715425585324827770924) (lf 34638710399027) (lf 34638710399027)) (node (lf 135804653068439) (lf 1117019159478976612) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147495) (lf 8560009910810986151962) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000375941) (lf 3244321) (lf 8560081973902582349860) (lf 10000375941)) (node (lf 98967590576290) (lf 954865384912748602) (lf 98967590576290) (lf 98967590576290)) (node (lf 12027736550504384708614) (lf 918833286741590068) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332690018337) (lf 6051252706886319079432) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695903) (lf 3490133) (lf 8781541999571487998020) (lf 1695903)) (node (lf 33538124898341) (lf 1035951068658057312) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301387) (lf 1035927976699265078) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243941) (lf 7231844329804901122060) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256777031044682629126) (lf 3408255) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282405043) (lf 8486322014807327686684) (lf 12282405043) (lf 12282405043)) (node (lf 5704933395) (lf 9150666036628746534988) (lf 5704933395) (lf 5704933395)) (node (lf 1657386792662138960) (lf 8560009908611962896406) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 2214846491) (lf 1035922479140667399) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 819749696892747820) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762043093) (lf 1103466580496564236) (lf 136903762043093) (lf 136903762043093)) (node (lf 2039929) (lf 8560081968405024210970) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1188959098322862084) (lf 3375413) (lf 8781505954281794551846) (lf 1188959098322862084)) (node (lf 1035927981531652230) (lf 963882479772155980) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638077639) (lf 8855401024664405458996) (lf 15638077639) (lf 15638077639)) (node (lf 1013430876934635680) (lf 7674593206973476683784) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14026940557) (lf 3514795) (lf 8781623065464292442182) (lf 14026940557)) (node (lf 97318390243469) (lf 136347495727111) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 9150503897146556252218) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 7305676342096147333132) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14563860617) (lf 810733698323546123) (lf 14563860617) (lf 14563860617)) (node (lf 93091568025196665124454420) (lf 918820092602056732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076821) (lf 8855473099850629562452) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367650955440) (lf 8191210135125922136086) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14966579355) (lf 954862082686615559) (lf 14966579355) (lf 14966579355)) (node (lf 4228309039) (lf 8633995055385167888428) (lf 4228309039) (lf 4228309039)) (node (lf 16711950553) (lf 1103489670777962516) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 8781587012478017601562) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 7674737335355692335136) (lf 286739)) (node (lf 15100813469) (lf 1053941278180196404) (lf 15100813469) (lf 15100813469)) (node (lf 6644359235) (lf 1035922479141126188) (lf 6644359235) (lf 6644359235)) (node (lf 6241820701) (lf 999895882152001584) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293082253) (lf 3350935) (lf 8560181056392919564330) (lf 95118293082253)) (node (lf 860169) (lf 1035944471588290644) (lf 860169) (lf 860169)) (node (lf 1663051) (lf 837769592960401462) (lf 1663051) (lf 1663051)) (node (lf 13134604253569890156580) (lf 8191291192222633558024) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 12013756563) (lf 3408241) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 6715389547731715719196) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 1116994970223149114) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 8560226075896518934540) (lf 16175177901) (lf 16175177901))) (node (node (lf 12550627475) (lf 1053928083772227612) (lf 12550627475) (lf 12550627475)) (node (lf 855784546461073558) (lf 8634085118581622439964) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775720983) (lf 1035951066443448416) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 8560262110191096102934) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597587) (lf 3227927) (lf 7453232293481722200100) (lf 1597587)) (node (lf 15235113123) (lf 100062269456395) (lf 15235113123) (lf 15235113123)) (node (lf 13758931139) (lf 7527109350565335220276) (lf 13758931139) (lf 13758931139)) (node (lf 12913153249393488019486) (lf 7674476113383164837896) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1187979) (lf 3457357) (lf 7969930285327948841008) (lf 1187979)) (node (lf 129204361715875) (lf 1035945568885194763) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 8855392018564662329398) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526599) (lf 7969669056758351577100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10537312389) (lf 3506553) (lf 10537312389) (lf 10537312389)) (node (lf 16174686383) (lf 8264952078723155656732) (lf 16174686383) (lf 16174686383)) (node (lf 14027432081) (lf 1008918473428697164) (lf 14027432081) (lf 14027432081)) (node (lf 131407411994831) (lf 8560081965106489327636) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 85837127663781805736230924) (lf 837764098019508268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576115755) (lf 7896017206044386557996) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076770979996205891734) (lf 9150666050922397696102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974935) (lf 6494019610548032061466) (lf 974935) (lf 974935)))) (node (node (node (lf 13221666949) (lf 3408169) (lf 8781695104366632828964) (lf 13221666949)) (node (lf 98967590576260) (lf 102263910334522) (lf 98967590576260) (lf 98967590576260)) (node (lf 14430036163) (lf 9150503893848021368884) (lf 14430036163) (lf 14430036163)) (node (lf 12986944728738600517712) (lf 6493992579054663139336) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1140957193) (lf 3490135) (lf 8781587035567761784900) (lf 1140957193)) (node (lf 33538124849165) (lf 1080987064931844192) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301325) (lf 8634112154473037873206) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161895) (lf 7969714092754625363980) (lf 7584161895) (lf 7584161895))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 12550856883) (lf 7527109337371195686940) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 8855401042256591503444) (lf 14295916739) (lf 14295916739)) (node (lf 132507192107241) (lf 7231862349700968775702) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080595991) (lf 1080958477897957420) (lf 2080595991) (lf 2080595991)) (node (lf 102816283967642) (lf 9150404810258172526636) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272279) (lf 1103486371706159116) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 8781532969282489057306) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 106507) (lf 3522869) (lf 8560181054193896308774) (lf 106507)) (node (lf 2617548809) (lf 112159514984524) (lf 2617548809) (lf 2617548809)) (node (lf 15637995657) (lf 8634085131775761973300) (lf 15637995657) (lf 15637995657)) (node (lf 6778806339) (lf 8781397851398063046664) (lf 6778806339) (lf 6778806339))) (node (node (lf 14027071633) (lf 3424613) (lf 8191291228506517274698) (lf 14027071633)) (node (lf 792728653582860428) (lf 1053968765702455398) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 8486457139288823463994) (lf 6375989319) (lf 6375989319)) (node (lf 1630361895557480490) (lf 8191120057635816423436) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14563942537) (lf 819740903416971292) (lf 14563942537) (lf 14563942537)) (node (lf 1098977826827436180) (lf 9150503880653881835548) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 9150666041026793046100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974947) (lf 7674728322658879438870) (lf 974947) (lf 974947))) (node (node (lf 1318945) (lf 963869285364187188) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 954857685714108460) (lf 12819325103) (lf 12819325103)) (node (lf 14832787611) (lf 1103503964429336596) (lf 14832787611) (lf 14832787611)) (node (lf 210014640652350) (lf 8781695098869074690074) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 8781559994178788212768) (lf 1138821)) (node (lf 15100813457) (lf 1116991671687872523) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 9150638997438796218412) (lf 15235326147) (lf 15235326147)) (node (lf 1810637) (lf 999907976779907142) (lf 1810637) (lf 1810637))) (node (node (lf 112710479093893) (lf 3227973) (lf 8560199070791429079082) (lf 112710479093893)) (node (lf 32438613270563) (lf 1053958870366240852) (lf 32438613270563) (lf 32438613270563)) (node (lf 13893214411) (lf 9150422830154240180278) (lf 13893214411) (lf 13893214411)) (node (lf 61029942616103) (lf 8781695088973470040072) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 29139004465171) (lf 3506545) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 7895981168451274506268) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192721) (lf 7896161338824648720460) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929895) (lf 7674521155976508391444) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 18143888236557) (lf 1080949679992307723) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220062870) (lf 1053928081826021404) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151174) (lf 8634112177562782056544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958565) (lf 6272613645666841002010) (lf 958565) (lf 958565)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 8560036937906308562980) (lf 4630585349)) (node (lf 3557138469) (lf 1035927979182309430) (lf 3557138469) (lf 3557138469)) (node (lf 13758931077) (lf 837768493448773684) (lf 13758931077) (lf 13758931077)) (node (lf 14967038159) (lf 6124994647185017716744) (lf 14967038159) (lf 14967038159))) (node (node (lf 1695889) (lf 3211601) (lf 8560262124484747264048) (lf 1695889)) (node (lf 8633859947400709554314) (lf 1053959969877868630) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132458639373) (lf 8486466144289054965814) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407143297191) (lf 6272586616372495335436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14295408773) (lf 3391869) (lf 14295408773) (lf 14295408773)) (node (lf 16174686353) (lf 8855247889082935050268) (lf 16174686353) (lf 16174686353)) (node (lf 16175079633) (lf 9150593979034708475980) (lf 16175079633) (lf 16175079633)) (node (lf 8855513644349823500462) (lf 7674539171474529533974) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86322065875085) (lf 954857688331354156) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455804051498) (lf 8633886968994110799916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287348821) (lf 1103464381204840456) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 7674611231267590848538) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 188423) (lf 3326251) (lf 7453277330577507614758) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1053944576715079738) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909063) (lf 8486457135990288580660) (lf 15503909063) (lf 15503909063)) (node (lf 123710025212113) (lf 8191093033839028895752) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2214731785) (lf 3244383) (lf 8191264204709729747014) (lf 2214731785)) (node (lf 11068316684945203691532) (lf 1117015862219309152) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707800064226900869260) (lf 9150639002936354357302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121032805) (lf 7231862344203410636812) (lf 8121032805) (lf 8121032805))) (node (node (lf 14429708439) (lf 123154362793995) (lf 14429708439) (lf 14429708439)) (node (lf 12550824083) (lf 837755299309240348) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 8634085149367948017748) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 7969741119849947774998) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6375596055) (lf 1116987274916986924) (lf 6375596055) (lf 6375596055)) (node (lf 4094124061) (lf 8264979109117012951084) (lf 4094124061) (lf 4094124061)) (node (lf 15101272277) (lf 1103500665357533196) (lf 15101272277) (lf 15101272277)) (node (lf 1121531563521933528) (lf 8191246166121964421146) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1155211) (lf 3211577) (lf 8560226090190170095654) (lf 1155211)) (node (lf 319497) (lf 1080976068271767563) (lf 319497) (lf 319497)) (node (lf 14564237449) (lf 1053941275965554740) (lf 14564237449) (lf 14564237449)) (node (lf 6913024035) (lf 7453277314084833198088) (lf 6913024035) (lf 6913024035))) (node (node (lf 1543675923) (lf 3359079) (lf 8781623067663315697738) (lf 1543675923)) (node (lf 1062946280693858444) (lf 1117019160485757030) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448519) (lf 8265105217603160948794) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962027) (lf 7453277316283856453644) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 118757323341960) (lf 954848891969896476) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691405335) (lf 8486457122796149047324) (lf 3691405335) (lf 3691405335)) (node (lf 121510599237781) (lf 8855446079352376918102) (lf 121510599237781) (lf 121510599237781)) (node (lf 811059) (lf 7674737329858134196246) (lf 811059) (lf 811059))) (node (node (lf 10625756950164884652048) (lf 1008905279020367883) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015911309471) (lf 9150539918246993887276) (lf 105015911309471) (lf 105015911309471)) (node (lf 14966939803) (lf 1103475377529241626) (lf 14966939803) (lf 14966939803)) (node (lf 3162371) (lf 8191093047033168429088) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 8560262115688654241824) (lf 1138823)) (node (lf 11208532131) (lf 918834388870463542) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 7822239241346715402292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 999913474338046032) (lf 15101304989) (lf 15101304989))) (node (node (lf 7526974222789667537028) (lf 3260743) (lf 8781623050071129653290) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 1117009264881107028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 8486421108292781178934) (lf 15772262603) (lf 15772262603)) (node (lf 108203214782563847118798886) (lf 7453151215494289850380) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46731190509573) (lf 3424627) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781505959783715651750) (lf 8633850931400998748188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 8634031101774372962380) (lf 14027448525) (lf 14027448525)) (node (lf 7584210991) (lf 8191048004439824875540) (lf 7584210991) (lf 7584210991))) (node (node (lf 33537319477269) (lf 1116978478823964700) (lf 33537319477269) (lf 33537319477269)) (node (lf 991287) (lf 8855473069064303984668) (lf 991287) (lf 991287)) (node (lf 119311441649815) (lf 9150639026026098540640) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 7305631313796454940698) (lf 2007253) (lf 2007253)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 7674611236765148987428) (lf 9463472261)) (node (lf 55528894341157) (lf 1116992772206690358) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 9150422829054728552500) (lf 1630279) (lf 1630279)) (node (lf 53332690051161) (lf 6125012661583527231496) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1302663) (lf 3375445) (lf 8560262132181328658494) (lf 1302663)) (node (lf 1417261) (lf 1117010364392734806) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458444) (lf 8486511180285328752694) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9076843046387410583718) (lf 7674539165976971395084) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 117110136348821) (lf 3506557) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 7822239228152575868956) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 8634112166567665778764) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 7305631311597431685142) (lf 1974385) (lf 1974385))) (node (node (lf 990879889489084556) (lf 1008900880973791243) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11584834533905444192282) (lf 7527091331768779194412) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1549304248486510676) (lf 999873891919446024) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577781975) (lf 8781415875692177211418) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3457325) (lf 7305766428382346068006) (lf 1237127)) (node (lf 127005875364007) (lf 1116994970222805003) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564253893) (lf 8265105214304626065460) (lf 14564253893) (lf 14564253893)) (node (lf 8302034753247350751392) (lf 6494001586253917896712) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 5436219409) (lf 3408225) (lf 8191291226307494019142) (lf 5436219409)) (node (lf 130304007577771) (lf 128652189450340) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 16712016103) (lf 7453232280287582666764) (lf 16712016103) (lf 16712016103))) (node (node (lf 10134659209) (lf 136348502523915) (lf 10134659209) (lf 10134659209)) (node (lf 4094074917) (lf 9150422815860589019164) (lf 4094074917) (lf 4094074917)) (node (lf 48933972369477) (lf 1053958868151599188) (lf 48933972369477) (lf 48933972369477)) (node (lf 132506789224625) (lf 8560054944608236683286) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819112095) (lf 837768490630152203) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 1777877) (lf 1103473178103300116) (lf 1777877) (lf 1777877)) (node (lf 761917) (lf 8781559990880253329434) (lf 761917) (lf 761917)))) (node (node (node (lf 1155085) (lf 3391803) (lf 8781650069469870669862) (lf 1155085)) (node (lf 3288637449) (lf 1117004867103031372) (lf 3288637449) (lf 3288637449)) (node (lf 15638077577) (lf 8855473082258443518004) (lf 15638077577) (lf 15638077577)) (node (lf 15772442819) (lf 8560145008904202862600) (lf 15772442819) (lf 15772442819))) (node (node (lf 82814444134824463330082835) (lf 3359083) (lf 8781623070961850581072) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 1080992560946429963) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 8855401027962940342330) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690218) (lf 7674737324360576057356) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10404098780955983101962) (lf 1008892087498440732) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7986405415) (lf 8265105201110486532124) (lf 7986405415) (lf 7986405415)) (node (lf 9003002018649834406036) (lf 1080981565830103126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007267) (lf 7674755344256643710998) (lf 2007267) (lf 2007267))) (node (node (lf 10805829789) (lf 98962757812235) (lf 10805829789) (lf 10805829789)) (node (lf 1556656) (lf 8634040091381441675308) (lf 1556656) (lf 1556656)) (node (lf 122060556288154) (lf 936833392740794394) (lf 122060556288154) (lf 122060556288154)) (node (lf 3326211) (lf 7969759139746015428640) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286727) (lf 3178761) (lf 7453367399271520305184) (lf 286727)) (node (lf 15100813469) (lf 1053941275965161479) (lf 15100813469) (lf 15100813469)) (node (lf 4765294659) (lf 8634085127377715462188) (lf 4765294659) (lf 4765294659)) (node (lf 6510321741) (lf 1103509463061299236) (lf 6510321741) (lf 6510321741))) (node (node (lf 81000834017446539126980612) (lf 3244351) (lf 8191237167718802685994) (lf 81000834017446539126980612)) (node (lf 401417) (lf 1008922874092453972) (lf 401417) (lf 401417)) (node (lf 1044953874094915720) (lf 7527109351664846848054) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13134604255219359170628) (lf 8781541966586139164680) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 10403111059) (lf 3539307) (lf 8781650096957661364312) (lf 10403111059)) (node (lf 7449600047) (lf 1117024657037197323) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 8855446063959214129210) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726093) (lf 8781559983183671934988) (lf 15906726093) (lf 15906726093))) (node (node (lf 12550643867) (lf 1035913685262712860) (lf 12550643867) (lf 12550643867)) (node (lf 105015642742935) (lf 9150548916650155622428) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721043) (lf 8855491115348650704982) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023603) (lf 8560226081394077073430) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 3195157) (lf 6494001601647080685604) (lf 1335435)) (node (lf 12013854883) (lf 1008906381149601846) (lf 12013854883) (lf 12013854883)) (node (lf 11953940565911115702338) (lf 8633895980591412068404) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6510338135) (lf 6124949611188743929864) (lf 6510338135) (lf 6510338135))) (node (node (lf 385055) (lf 3375437) (lf 8191246178216592326704) (lf 385055)) (node (lf 129204227498147) (lf 117656804687958) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679437) (lf 954863183272247350) (lf 1679437) (lf 1679437)) (node (lf 135805726957799) (lf 7305586270103599759372) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12147925139) (lf 3424633) (lf 12147925139) (lf 12147925139)) (node (lf 11216124826914795126800) (lf 7527082315773431414812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353743) (lf 8486466156383682871372) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090799) (lf 8781370836397368541204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 85837127663781805736280084) (lf 819749693805658123) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638710399019) (lf 6862999537914772619308) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076798002144061571270) (lf 1117021358502264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 8781370839695903424538) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11074117765) (lf 3277089) (lf 8781442902787499622436) (lf 11074117765)) (node (lf 94569074278532) (lf 963872584167505978) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736550504854511622) (lf 8486421107193269551156) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695919) (lf 3359063) (lf 7969903274725300846660) (lf 1695919)) (node (lf 24741897609229) (lf 1035951066443415563) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1053942375477182518) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755045) (lf 7305631306099873546252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777044238822162438) (lf 3441023) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550840499) (lf 8633895967397272535068) (lf 12550840499) (lf 12550840499)) (node (lf 5839151123) (lf 963886875201421396) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662138928) (lf 8781370837496880168982) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214846487) (lf 1035922479140667403) (lf 2214846487) (lf 2214846487)) (node (lf 104466155454634) (lf 8486322023603420708908) (lf 104466155454634) (lf 104466155454634)) (node (lf 14564384981) (lf 1103473177566429196) (lf 14564384981) (lf 14564384981)) (node (lf 8121147481) (lf 7305793443383040573466) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1122437) (lf 3391797) (lf 7969876236634862157862) (lf 1122437)) (node (lf 8486322024707295297670) (lf 1008918473160097803) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382921) (lf 9150548929844295155764) (lf 14027382921) (lf 14027382921)) (node (lf 1859683) (lf 7969741112153366380552) (lf 1859683) (lf 1859683))) (node (node (lf 11879456905) (lf 3539297) (lf 8781650087062056714310) (lf 11879456905)) (node (lf 130304007577765) (lf 136348502524004) (lf 130304007577765) (lf 130304007577765)) (node (lf 5302214727) (lf 7896161328929044070458) (lf 5302214727) (lf 5302214727)) (node (lf 1630363545429098570) (lf 7453250294686092181516) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805747849) (lf 810733704162213916) (lf 10805747849) (lf 10805747849)) (node (lf 99517816152213) (lf 8486421093999130017820) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 9150621005030519259220) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 8560145016600784257046) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12819095703) (lf 954862086109429812) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 9150503889449974857772) (lf 4228309023) (lf 4228309023)) (node (lf 2040025) (lf 1103490770289606676) (lf 2040025) (lf 2040025)) (node (lf 16376496348) (lf 8191327230915257237530) (lf 16376496348) (lf 16376496348))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 8560181050895361425440) (lf 548883)) (node (lf 1319057) (lf 1080962874132037643) (lf 1319057) (lf 1319057)) (node (lf 5570650179) (lf 1053936877919043628) (lf 5570650179) (lf 5570650179)) (node (lf 6241755165) (lf 936853183950094398) (lf 6241755165) (lf 6241755165))) (node (node (lf 112710479126669) (lf 3547567) (lf 8781541985277836836906) (lf 112710479126669)) (node (lf 10920940892388130586632) (lf 1035944469373550603) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 12175202411205714526218) (lf 8486340043499488362550) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13134604255219358924836) (lf 8560226073697495678984) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 14161240211) (lf 3441009) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 6862963500321660567580) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 9150620990736868098106) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 8781587004781436207116) (lf 15906480301) (lf 15906480301))) (node (node (lf 6862900449933387776138) (lf 1053928081825431563) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107989974220161190) (lf 8855446047466539712540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106488855) (lf 1053965465221365856) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019663920054450) (lf 8560289131788860375062) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1597603) (lf 3277079) (lf 7674593222366639472676) (lf 1597603)) (node (lf 8338730055520019054755) (lf 100064887078966) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295802051) (lf 7822257255745224917044) (lf 14295802051) (lf 14295802051)) (node (lf 15101321431) (lf 8559919828922833928200) (lf 15101321431) (lf 15101321431))) (node (node (lf 1187975) (lf 3490125) (lf 8560226095687728234544) (lf 1187975)) (node (lf 129205167055019) (lf 1035945571368353878) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 9150539923744552026166) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526567) (lf 8559964867118130970636) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12147990677) (lf 3187075) (lf 12147990677) (lf 12147990677)) (node (lf 11879686289) (lf 810733701544968220) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353741) (lf 8486511192379956658252) (lf 132506252353741) (lf 132506252353741)) (node (lf 131407411994799) (lf 8191237155624174780436) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88521223397525) (lf 918828887084204043) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576115739) (lf 8264952087519248678956) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061472918) (lf 9150666053121420951658) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974903) (lf 7231889373497756303386) (lf 974903) (lf 974903)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 6494019617145101828134) (lf 13221798021)) (node (lf 6912532515) (lf 1035930175722176523) (lf 6912532515) (lf 6912532515)) (node (lf 15503777987) (lf 7896161325630509187124) (lf 15503777987) (lf 15503777987)) (node (lf 12986944728738600517664) (lf 7010501413119470108680) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 2214731789) (lf 3227993) (lf 8781623064364780814404) (lf 2214731789)) (node (lf 11068316686594672508964) (lf 1080987065200279648) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130306155323533) (lf 8855473083357955145782) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032807) (lf 8781370831999322030092) (lf 8121032807) (lf 8121032807))) (node (node (lf 12282159251) (lf 85770966892555) (lf 12282159251) (lf 12282159251)) (node (lf 12282388643) (lf 7822257242551085383708) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 8560027923010472411158) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4228112411) (lf 1116987273641295879) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 7527109346167288709164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885015) (lf 1103490769752735756) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 7453376403172240179226) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 221195) (lf 3408183) (lf 8781541983078813581350) (lf 221195)) (node (lf 7046750245) (lf 1035940071326973963) (lf 7046750245) (lf 7046750245)) (node (lf 15638077637) (lf 8855446060660679245876) (lf 15638077637) (lf 15638077637)) (node (lf 6778806307) (lf 6494019600652427411464) (lf 6778806307) (lf 6778806307))) (node (node (lf 14027202705) (lf 3457381) (lf 8560226109981379395658) (lf 14027202705)) (node (lf 1062946280693907620) (lf 1053968763756265483) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731143) (lf 8634031091878768312378) (lf 7449731143) (lf 7449731143)) (node (lf 131407546245347) (lf 8560054939110678544396) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 87970997764232) (lf 837755296490422283) (lf 87970997764232) (lf 87970997764232)) (node (lf 134152566636692) (lf 7896161312436369653788) (lf 134152566636692) (lf 134152566636692)) (node (lf 102762974708232082422267924) (lf 1008923970986836054) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 7969876227838769135638) (lf 974931) (lf 974931))) (node (node (lf 53328528793629) (lf 963869282075574283) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819325087) (lf 8486457131592242069548) (lf 12819325087) (lf 12819325087)) (node (lf 14832722075) (lf 1103512760522489876) (lf 14832722075) (lf 14832722075)) (node (lf 210014640521278) (lf 6125057710773940551712) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 8191291205416773091360) (lf 1204357)) (node (lf 2885984291) (lf 1116991672963498036) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 9150666019036560490540) (lf 13624729795) (lf 13624729795)) (node (lf 1810589) (lf 1071965570817966150) (lf 1810589) (lf 1810589))) (node (node (lf 112711552835717) (lf 3162439) (lf 7969930282029413957674) (lf 112711552835717)) (node (lf 58826892337187) (lf 1080980466318344203) (lf 58826892337187) (lf 58826892337187)) (node (lf 129206509478091) (lf 7822338321638029361206) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273252903) (lf 6051198665889813790732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46731190509587) (lf 3539313) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 8264916049926136627228) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 8265096220299510841420) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7584211051) (lf 6051225691885624573972) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944730714125) (lf 1080949681804935196) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 1080949679992897564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 8855473106447699329120) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958549) (lf 6493974574551758274586) (lf 958549) (lf 958549)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 6778363941) (lf 1053942377423388726) (lf 6778363941) (lf 6778363941)) (node (lf 14295801989) (lf 8486340042399976734772) (lf 14295801989) (lf 14295801989)) (node (lf 14967038111) (lf 8191029983444245594120) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302667) (lf 3244369) (lf 8781623053369664536624) (lf 1302667)) (node (lf 8633913991695816810634) (lf 1080981567373705302) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12249052440094493458500) (lf 8855401025763917086774) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9076870068535266394310) (lf 7231817308207136849932) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14295670933) (lf 3416479) (lf 14295670933) (lf 14295670933)) (node (lf 1080961229026328720) (lf 9150395794262824747036) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101206673) (lf 1035940071327170636) (lf 15101206673) (lf 15101206673)) (node (lf 1080995317913600174) (lf 8559982887014198624278) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 88521223348365) (lf 963864884028997643) (lf 88521223348365) (lf 88521223348365)) (node (lf 11584834534455804051482) (lf 8855247897879028072492) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426882133) (lf 1103473177297993736) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 7969759136447480545306) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 319495) (lf 3375405) (lf 7969786164642314584102) (lf 319495)) (node (lf 100617059360931) (lf 1080966174479351866) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 8634031088580233429044) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025179297) (lf 8560027915313891016712) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5435957257) (lf 3293535) (lf 8560199086184591867974) (lf 5435957257)) (node (lf 11068316686594672459788) (lf 126450683117579) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707854109071898132620) (lf 9150666024534118629430) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121098345) (lf 7453223273088327909388) (lf 8121098345) (lf 8121098345))) (node (node (lf 14429905047) (lf 126452897726475) (lf 14429905047) (lf 14429905047)) (node (lf 6863008549520194945170) (lf 8486340029205837201436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728707) (lf 8855446078252865290324) (lf 1728707) (lf 1728707)) (node (lf 132507191877809) (lf 8191102048734865047574) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375858207) (lf 819754097288069172) (lf 6375858207) (lf 6375858207)) (node (lf 4094074925) (lf 837764095402262572) (lf 4094074925) (lf 4094074925)) (node (lf 136904298930389) (lf 999876090942701580) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905574121688) (lf 8560181047596826542106) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 1269899) (lf 3277113) (lf 8191327237512327004198) (lf 1269899)) (node (lf 860199) (lf 1080976070084001868) (lf 860199) (lf 860199)) (node (lf 15637979273) (lf 1080962874132430900) (lf 15637979273) (lf 15637979273)) (node (lf 15772475619) (lf 7969786148149640167432) (lf 15772475619) (lf 15772475619))) (node (node (lf 1812111379) (lf 3408231) (lf 8781695125257353756746) (lf 1812111379)) (node (lf 1433647) (lf 1117019159478976523) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 963872581550260282) (lf 14966989007) (lf 14966989007)) (node (lf 131407411765419) (lf 8560081960708442816524) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 118757994446984) (lf 954848892238331932) (lf 118757994446984) (lf 118757994446984)) (node (lf 4228309031) (lf 8634031075386093895708) (lf 4228309031) (lf 4228309031)) (node (lf 119311307415701) (lf 9150593984532266614870) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 7969885235038023893014) (lf 679987) (lf 679987))) (node (node (lf 1297089471455674384) (lf 1008905281906409524) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 860289795624386718) (lf 8265105209906579554348) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14161633435) (lf 855768599447978010) (lf 14161633435) (lf 14161633435)) (node (lf 3195139) (lf 7305658338692754096160) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3260687) (lf 8781623044573571514400) (lf 1204359)) (node (lf 11476967587) (lf 954863185621057590) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 7896026217641687826484) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 1071971068376105040) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046280383705464964) (lf 3342663) (lf 8781695107665167712298) (lf 7527046280383705464964)) (node (lf 96218878664867) (lf 1117009263874179083) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198019) (lf 8633995060882726027318) (lf 13893198019) (lf 13893198019)) (node (lf 108203214755541699262988326) (lf 8191020978444014092300) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8855211860285916020764) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 8855392030659290234956) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449960551) (lf 8781343814799604269076) (lf 7449960551) (lf 7449960551))) (node (node (lf 33537319477261) (lf 810742494416699399) (lf 33537319477261) (lf 33537319477261)) (node (lf 991285) (lf 9150620974244193681436) (lf 991285) (lf 991285)) (node (lf 122609976631495) (lf 9150666047623862812768) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 7453205266386399789082) (lf 2007221) (lf 2007221)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 8191120070829955956772) (lf 10000343173)) (node (lf 99517413499043) (lf 1116992771199516683) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687883331) (lf 7822338320538517733428) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690051153) (lf 6272586614173472079880) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1433735) (lf 3391829) (lf 8781623061066245931070) (lf 1433735)) (node (lf 26941055131685) (lf 1117010363385823243) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052438445024641036) (lf 8634085132875273601078) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9076870068535266164902) (lf 8781343810401557757964) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 7896026204447548293148) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 8855473095452583051340) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 7674566193072293806102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 990878240020267148) (lf 1008900883859898412) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015911276715) (lf 7822239236948668891180) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248956297302) (lf 1103509461182251016) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781943) (lf 7305703371390492999706) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1368199) (lf 3506477) (lf 7969849215037097885734) (lf 1368199)) (node (lf 819750800901554310) (lf 1116994971498381370) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15637995717) (lf 963869283015376948) (lf 15637995717) (lf 15637995717)) (node (lf 1013431976714764448) (lf 7010510420318724866056) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 9731940489) (lf 3440993) (lf 8560226107782356140102) (lf 9731940489)) (node (lf 95119232770189) (lf 131950455947364) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 8486421110491804434490) (lf 5436465227) (lf 5436465227)) (node (lf 16712081641) (lf 7969741114352389636108) (lf 16712081641) (lf 16712081641))) (node (node (lf 14563860629) (lf 774704900767711243) (lf 14563860629) (lf 14563860629)) (node (lf 4094074901) (lf 7822338307344378200092) (lf 4094074901) (lf 4094074901)) (node (lf 51132995625029) (lf 1080980466318475348) (lf 51132995625029) (lf 51132995625029)) (node (lf 1085498367919587536) (lf 7674638250666331865110) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966595743) (lf 837768496066019380) (lf 14966595743) (lf 14966595743)) (node (lf 4228341815) (lf 8265060173910305767468) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 1103475377126588436) (lf 16711885013) (lf 16711885013)) (node (lf 208914994659388) (lf 7969930273233320935450) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 42333143932933) (lf 3440955) (lf 8781695105466144456742) (lf 42333143932933)) (node (lf 7046832165) (lf 963886877550231636) (lf 7046832165) (lf 7046832165)) (node (lf 15638143113) (lf 9150620987438333214772) (lf 15638143113) (lf 15638143113)) (node (lf 15772442787) (lf 7453367386077380771848) (lf 15772442787) (lf 15772442787))) (node (node (lf 10134659219) (lf 3391851) (lf 8560289163674697580624) (lf 10134659219)) (node (lf 3154468903) (lf 1080992562758418538) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 9150548933142830039098) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458493610) (lf 8560181039900245147660) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 102815008792731) (lf 1008892087766876188) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 963856088875843612) (lf 34638307581975) (lf 34638307581975)) (node (lf 9002984002601856041108) (lf 1117010363385938006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007251) (lf 7969903249436533407766) (lf 2007251) (lf 2007251))) (node (node (lf 1319071) (lf 98965375451188) (lf 1319071) (lf 1319071)) (node (lf 1556640) (lf 8855401020266358947884) (lf 1556640) (lf 1556640)) (node (lf 120960373571738) (lf 936836691275677728) (lf 120960373571738) (lf 120960373571738)) (node (lf 3449251) (lf 8191120068630932701216) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3227913) (lf 7674728328156437577760) (lf 155659)) (node (lf 10805813393) (lf 1053941277911760948) (lf 10805813393) (lf 10805813393)) (node (lf 5033730115) (lf 8855446056262632734764) (lf 5033730115) (lf 5033730115)) (node (lf 6510321693) (lf 1044926380867649574) (lf 6510321693) (lf 6510321693))) (node (node (lf 81000834017453136398098442) (lf 3277119) (lf 7674737340853250474026) (lf 81000834017453136398098442)) (node (lf 860209) (lf 116557293060180) (lf 860209) (lf 860209)) (node (lf 1044953874766020744) (lf 7822257256844736544822) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13134604255219359170596) (lf 7674755336560062316552) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 12013723795) (lf 3285391) (lf 8781695132953935151192) (lf 12013723795)) (node (lf 11879702699) (lf 1117024658312331376) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 7969930265536739541004) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671579283) (lf 1035913683047514123) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322663) (lf 1008892085149630492) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 9150639020528540401750) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 8781587010278994346006) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597579) (lf 3227925) (lf 7010510435711887654948) (lf 1597579)) (node (lf 15235080355) (lf 1008906381418037302) (lf 15235080355) (lf 15235080355)) (node (lf 11953868503918561476612) (lf 8855256909476329340980) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6510338127) (lf 7231754255613330292744) (lf 6510338127) (lf 6510338127))) (node (node (lf 647215) (lf 3391821) (lf 8560181059691454447664) (lf 647215)) (node (lf 129205167038635) (lf 117657073123414) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921925) (lf 8486457137089800208438) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407277777063) (lf 7453160222693544607756) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14295408787) (lf 3449251) (lf 14295408787) (lf 14295408787)) (node (lf 11879702701) (lf 7822230220953321111580) (lf 11879702701) (lf 11879702701)) (node (lf 15101206733) (lf 8855401037858544992332) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058063) (lf 8560036929110215540756) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 85837127663781805736280076) (lf 819749699509993516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 7527082324569524437036) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191327264458147414166) (lf 1117024657037197412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 6272631660065350516762) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 8560145024297365651492) (lf 13221601413)) (node (lf 98967120789636) (lf 1008908580441292858) (lf 98967120789636) (lf 98967120789636)) (node (lf 98531217821735768159698950) (lf 8633995059783214399540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332555735073) (lf 8560009900915381501960) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7600842271574581133446) (lf 3408215) (lf 7969930296323065118788) (lf 7600842271574581133446)) (node (lf 33538124898317) (lf 1035951068926492768) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 1080963973644058678) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274597) (lf 7453205258689818394636) (lf 7047274597) (lf 7047274597))) (node (node (lf 10256777044239291965446) (lf 3473791) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12148170915) (lf 8855256896282189807644) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 8486466160781729382484) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792661942320) (lf 6125057705276382412822) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 4228128799) (lf 1053936877918584843) (lf 4228128799) (lf 4228128799)) (node (lf 104466155454618) (lf 8633895976193365557292) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272279) (lf 1103475376589717516) (lf 15101272279) (lf 15101272279)) (node (lf 8121032793) (lf 7674728324857902694426) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1187977) (lf 3424565) (lf 8560172046994641551398) (lf 1187977)) (node (lf 3288653861) (lf 1008918476045942860) (lf 3288653861) (lf 3288653861)) (node (lf 15638143175) (lf 1008905279289163828) (lf 15638143175) (lf 15638143175)) (node (lf 6913040483) (lf 8191102041038283653128) (lf 6913040483) (lf 6913040483))) (node (node (lf 14026940553) (lf 3375461) (lf 8781695123058330501190) (lf 14026940553)) (node (lf 130304007577741) (lf 136347495727115) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 8265096210403906191418) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098538) (lf 7674611223571009454092) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14563942549) (lf 819740903148535836) (lf 14563942549) (lf 14563942549)) (node (lf 134152566751396) (lf 8633995046589074866204) (lf 134152566751396) (lf 134152566751396)) (node (lf 51132995510293) (lf 8855491114249139077204) (lf 51132995510293) (lf 51132995510293)) (node (lf 974965) (lf 7305793441184017317910) (lf 974965) (lf 974965))) (node (node (lf 14966579351) (lf 954862082686615563) (lf 14966579351) (lf 14966579351)) (node (lf 11732412989545260630046) (lf 7896161321232462676012) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967087307) (lf 936830094205911060) (lf 14967087307) (lf 14967087307)) (node (lf 7449862207) (lf 8560262112390119358490) (lf 7449862207) (lf 7449862207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 8781541979780278698016) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 1080962875944468532) (lf 15100813457) (lf 15100813457)) (node (lf 13624713411) (lf 1116987273641754668) (lf 13624713411) (lf 13624713411)) (node (lf 1843421) (lf 1071964471306338372) (lf 1843421) (lf 1843421))) (node (node (lf 112711552868493) (lf 3178821) (lf 7674755355251759988778) (lf 112711552868493)) (node (lf 1400875) (lf 1053958870097805396) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 8633913996089433210934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892455) (lf 8191327221019652587528) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 7527046286976412385308) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395921) (lf 9150639005135377612858) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218401956012) (lf 8781623033578455236620) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1286173) (lf 1053928084040663068) (lf 1286173) (lf 1286173)) (node (lf 1107989974220161174) (lf 9150593952646429409308) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 47834326425623) (lf 1080987063388242016) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 8781695096670051434518) (lf 2007157) (lf 2007157)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 7969741127546529169444) (lf 7158066364012550996100)) (node (lf 1351717) (lf 1035927978913873974) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 7896044232040197341236) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321423) (lf 8191020976244990836744) (lf 15101321423) (lf 15101321423))) (node (node (lf 1302673) (lf 3539277) (lf 8781587024572645507120) (lf 1302673)) (node (lf 129205167022243) (lf 1053959969609433174) (lf 129205167022243) (lf 129205167022243)) (node (lf 51132727140421) (lf 8265105215404137693238) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805726941383) (lf 6051225687487578062860) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14295474325) (lf 3219847) (lf 14295474325) (lf 14295474325)) (node (lf 16174686381) (lf 8486313007608072929308) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556881) (lf 8634085144969901506636) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080995317913796814) (lf 5903651740395191353366) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88521223397517) (lf 954857688062918700) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576050203) (lf 810742497637990444) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 1103458883646619656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 7305676349792728727578) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3260715) (lf 8560054953404329705510) (lf 1105927)) (node (lf 3691372583) (lf 1035930178205564986) (lf 3691372583) (lf 3691372583)) (node (lf 14430101703) (lf 8265096207105371308084) (lf 14430101703) (lf 14430101703)) (node (lf 12986944728738600452128) (lf 7453223270889304653832) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 3288473613) (lf 3342681) (lf 8781695121958818873412) (lf 3288473613)) (node (lf 11068262641749675245580) (lf 1117015861950873696) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 9150620988537844842550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 6125057699778824273932) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14429642899) (lf 98965106622475) (lf 14429642899) (lf 14429642899)) (node (lf 12282388627) (lf 7896044218846057807900) (lf 12282388627) (lf 12282388627)) (node (lf 1761491) (lf 1008922871475208276) (lf 1761491) (lf 1761491)) (node (lf 132507192107185) (lf 6494001593950499291158) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 6375596059) (lf 1116987274648551468) (lf 6375596059) (lf 6375596059)) (node (lf 4094124085) (lf 7822257251347178405932) (lf 4094124085) (lf 4094124085)) (node (lf 1777879) (lf 936825696159399948) (lf 1777879) (lf 1777879)) (node (lf 136905708437736) (lf 7674737332057157451802) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 352267) (lf 3424567) (lf 8560199068592405823526) (lf 352267)) (node (lf 401447) (lf 1053954470104891403) (lf 401447) (lf 401447)) (node (lf 14027366537) (lf 9150593965840568942644) (lf 14027366537) (lf 14027366537)) (node (lf 7181492323) (lf 8560054936911655288840) (lf 7181492323) (lf 7181492323))) (node (node (lf 7674638256168252833928) (lf 3506533) (lf 8781587038866296668234) (lf 7674638256168252833928)) (node (lf 1062946280693907596) (lf 1080990361923141643) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 8855392020763685584954) (lf 7449862223) (lf 7449862223)) (node (lf 130307900137643) (lf 8781415867995595816972) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 972865490509791368) (lf 837755301926486044) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1499191) (lf 8265096193911231774748) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 8486511197877514797142) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974899) (lf 8560172038198548529174) (lf 974899) (lf 974899))) (node (node (lf 53328528777233) (lf 963869285632622644) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819292335) (lf 8634031084182186917932) (lf 12819292335) (lf 12819292335)) (node (lf 14967005387) (lf 1103486372377247766) (lf 14967005387) (lf 14967005387)) (node (lf 210014103650366) (lf 6272631663363885400096) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 8560226086891635212320) (lf 1335429)) (node (lf 2886000675) (lf 837769595309211702) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 6863008549512073887796) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 936859781019861066) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552966797) (lf 3211591) (lf 8191291210914331230250) (lf 112711552966797)) (node (lf 58827831877675) (lf 1080980468130512980) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980291) (lf 8265060179407863906358) (lf 13758980291) (lf 13758980291)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 774704904525938716) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220432) (lf 954875277900152908) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211047) (lf 6272586620770541846548) (lf 7584211047) (lf 7584211047))) (node (node (lf 33537051025421) (lf 1116978478555529244) (lf 33537051025421) (lf 33537051025421)) (node (lf 450613) (lf 1116978477548732444) (lf 450613) (lf 450613)) (node (lf 103367511432038389123694614) (lf 9150621011627589025888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 958517) (lf 7010483408616565243930) (lf 958517) (lf 958517)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 7231889378995314442276) (lf 4630618117)) (node (lf 6778429477) (lf 1053942377691824182) (lf 6778429477) (lf 6778429477)) (node (lf 117111747289221) (lf 8633913994989921583156) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008928926440472734) (lf 8559964864919107715080) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1433739) (lf 3260753) (lf 8781695110963702595632) (lf 1433739)) (node (lf 8633913990596238000266) (lf 1080981567642140758) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344237589254090412032012) (lf 9150548930943806783542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266394278) (lf 7305604284502109274124) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516339626117) (lf 3441021) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 6863008536317934354460) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 1053954470105088076) (lf 16174948497) (lf 16174948497)) (node (lf 1080995317645164718) (lf 8781343815899115896854) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 720662262378037388) (lf 963864887586111532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11584834534455803985946) (lf 9150395803058917769260) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769431) (lf 1103486371437723656) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 8191120065332397817882) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 581639) (lf 3391789) (lf 8560081975002093977638) (lf 581639)) (node (lf 127005338427555) (lf 1116994970222804999) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 8855392017465150701620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025113761) (lf 8781388844198808289288) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 3288604689) (lf 3318163) (lf 8781560015069509140550) (lf 3288604689)) (node (lf 97318390292645) (lf 126453166162020) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 7822338323837052616762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803303) (lf 7969732107153134878732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7896026205551422750854) (lf 128652189450247) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 8633913981795782049820) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 9150593983432754987092) (lf 1728659) (lf 1728659)) (node (lf 132507057856721) (lf 8560036930209727168534) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805829787) (lf 819754097556504628) (lf 10805829787) (lf 10805829787)) (node (lf 4094074909) (lf 8633913990591875072044) (lf 4094074909) (lf 4094074909)) (node (lf 15101272277) (lf 1103503963892465676) (lf 15101272277) (lf 15101272277)) (node (lf 958557) (lf 8781541976481743814682) (lf 958557) (lf 958557)))) (node (node (node (lf 1400971) (lf 3309881) (lf 8560262118987189125158) (lf 1400971)) (node (lf 7046750217) (lf 1117004866834595916) (lf 7046750217) (lf 7046750217)) (node (lf 15638143185) (lf 1116991671688265780) (lf 15638143185) (lf 15638143185)) (node (lf 15504007363) (lf 8560081958509419560968) (lf 15504007363) (lf 15504007363))) (node (node (lf 1812127763) (lf 3424615) (lf 8191327260602071187536) (lf 1812127763)) (node (lf 3288719403) (lf 1117019160754192486) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 8486466146488078221370) (lf 16040730831) (lf 16040730831)) (node (lf 129207851638955) (lf 7231979437793722482700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118757994430600) (lf 963856091224653852) (lf 118757994430600) (lf 118757994430600)) (node (lf 4228309015) (lf 8855392004271011168284) (lf 4228309015) (lf 4228309015)) (node (lf 121510330671253) (lf 1035945568885309526) (lf 121510330671253) (lf 121510330671253)) (node (lf 13651122103079349665842) (lf 8191246163922941165590) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1297089471455658000) (lf 98962757812231) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12819243169) (lf 963864884968865836) (lf 12819243169) (lf 12819243169)) (node (lf 122060556353738) (lf 1103486372645683226) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293443) (lf 8560036935707285307424) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 8560289137286418513952) (lf 1335431)) (node (lf 12013838499) (lf 954863185889493046) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 8264961099116549947444) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832803997) (lf 1103509466550960216) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582794) (lf 3195211) (lf 8560145030894435418160) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 1117009265149542484) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772278987) (lf 9150503894947532996662) (lf 15772278987) (lf 15772278987)) (node (lf 108203214782563847118569510) (lf 8781316788803793485836) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801122309) (lf 3252619) (lf 46732801122309) (lf 46732801122309)) (node (lf 7583703087) (lf 9150359765465805717532) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595533) (lf 9150539935839179931724) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449960495) (lf 6051252713483388846100) (lf 7449960495) (lf 7449960495))) (node (node (lf 51129505521677) (lf 810742499986800684) (lf 51129505521677) (lf 51129505521677)) (node (lf 171531867439156) (lf 9150638988642703196188) (lf 171531867439156) (lf 171531867439156)) (node (lf 122609976631447) (lf 1053968763756265572) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 7674566195271317061658) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3178785) (lf 8560054952304818077732) (lf 11074084997)) (node (lf 99517413499013) (lf 1116992772475125814) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664488512300269574) (lf 7896125296833490157620) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332690051105) (lf 8191047997842755108872) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1695879) (lf 3424597) (lf 8781695118660283990078) (lf 1695879)) (node (lf 33538393350187) (lf 1117010364661170262) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249052440094493409292) (lf 8855446061760190873654) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9076870067985174806694) (lf 6051252709085342334988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 8264961085922410414108) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 9150621000632472748108) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 7969714098252183502870) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 990879889489035404) (lf 94564711235595) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015911276699) (lf 7896026213243641315372) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 1103463281961631756) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 7674638252865355120666) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1630343) (lf 3522861) (lf 8191210143922015158310) (lf 1630343)) (node (lf 1035923583015338118) (lf 954875280517398604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13356277897) (lf 8486466143189543338036) (lf 13356277897) (lf 13356277897)) (node (lf 1013431976714698912) (lf 7231871349203642138632) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10805715085) (lf 3473761) (lf 8781587036667273412678) (lf 10805715085)) (node (lf 130303739125925) (lf 131948912345099) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465223) (lf 8633995063081749282874) (lf 5436465223) (lf 5436465223)) (node (lf 136355549880550) (lf 8560036924712169029644) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10805764233) (lf 774704907143184412) (lf 10805764233) (lf 10805764233)) (node (lf 3557072917) (lf 7896125283639350624284) (lf 3557072917) (lf 3557072917)) (node (lf 46734814781461) (lf 1117009263874310228) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587504) (lf 8560081966206000955414) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671579287) (lf 918833289090400308) (lf 10671579287) (lf 10671579287)) (node (lf 4228341807) (lf 918828888695078956) (lf 4228341807) (lf 4228341807)) (node (lf 16711950553) (lf 855765300913094676) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 8191291202118238208026) (lf 2007277) (lf 2007277)))) (node (node (node (lf 42334217805837) (lf 3473723) (lf 7305703380186586021930) (lf 42334217805837)) (node (lf 303113) (lf 963886877818667092) (lf 303113) (lf 303113)) (node (lf 1044953874766020804) (lf 8855491096656953032756) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 57731139264581) (lf 7674728314962298044424) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 10403094675) (lf 3441003) (lf 8781650092559614853200) (lf 10403094675)) (node (lf 4228243499) (lf 1117021359509012586) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1008908577824047162) (lf 14966972615) (lf 14966972615)) (node (lf 1062978719843958954) (lf 8781541968785162420236) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10671595675) (lf 85770967482396) (lf 10671595675) (lf 10671595675)) (node (lf 93696104730988573316399126) (lf 8486466129995403804700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002017000365523092) (lf 8634112172065223917654) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007219) (lf 8560199059796312801302) (lf 2007219) (lf 2007219))) (node (node (lf 15100813471) (lf 1035926879402246196) (lf 15100813471) (lf 15100813471)) (node (lf 12752126112) (lf 9150548925446248644652) (lf 12752126112) (lf 12752126112)) (node (lf 122059885199514) (lf 999887086058979360) (lf 122059885199514) (lf 122059885199514)) (node (lf 3482023) (lf 7305703374689027883040) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548875) (lf 3260681) (lf 8781532972581023940640) (lf 548875)) (node (lf 123705863938193) (lf 1053941275965161483) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 9150593961442522431532) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 1103509463195516966) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787525) (lf 3309887) (lf 7969885246033140170794) (lf 112709673787525)) (node (lf 7046832137) (lf 116557561495636) (lf 7046832137) (lf 7046832137)) (node (lf 1044953874766004360) (lf 8264979114614571089974) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 107598678058756990325784612) (lf 8560199052099731406856) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 6641602571436743295004) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412365) (lf 1080966172667314234) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177933) (lf 8191291194421656813580) (lf 16175177933) (lf 16175177933))) (node (node (lf 12550660251) (lf 1035913685531148316) (lf 12550660251) (lf 12550660251)) (node (lf 135801968320663) (lf 8486511165991677591580) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 9150666042126304673878) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 8191327228716233981974) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335443) (lf 3211543) (lf 7231871364596804927524) (lf 1335443)) (node (lf 12013887651) (lf 100064618643510) (lf 12013887651) (lf 12013887651)) (node (lf 11953940561512599404548) (lf 9150404814656219037748) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6510338079) (lf 7453115184498247565320) (lf 6510338079) (lf 6510338079))) (node (node (lf 81605370723245044590002182) (lf 3440973) (lf 8781541988576371720240) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 1035945571099918422) (lf 102816082649251) (lf 102816082649251)) (node (lf 51132727140427) (lf 8634031089679745056822) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805324288167) (lf 7674521151578461880332) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 99516339626131) (lf 3473785) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 7896017197248293535772) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 9150548943038434689100) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058031) (lf 7453250299084138692628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663780156267462668) (lf 837764092583575563) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064422427) (lf 7822230229749414133804) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798002144061571222) (lf 9150639029324633423974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974951) (lf 8560036932408750424090) (lf 974951) (lf 974951)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 8191291207615796346916) (lf 11074183301)) (node (lf 810742502000967812) (lf 102261292744715) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893165251) (lf 8855355988668131672116) (lf 13893165251) (lf 13893165251)) (node (lf 53332287299617) (lf 6125057697579801018376) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1187857) (lf 3424599) (lf 8191291225207982391364) (lf 1187857)) (node (lf 33538393350181) (lf 1053965465221333003) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871693) (lf 1116992771199893558) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642343) (lf 7674566187574735667212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84023517546408279781031942) (lf 3506559) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 9150404801462079504412) (lf 12148170899) (lf 12148170899)) (node (lf 1745107) (lf 8634040113371674230868) (lf 1745107) (lf 1745107)) (node (lf 1657386792259289136) (lf 7010501420816051503126) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6375612447) (lf 1080958476085461003) (lf 6375612447) (lf 6375612447)) (node (lf 104466155389082) (lf 8855256905078282829868) (lf 104466155389082) (lf 104466155389082)) (node (lf 136904298930391) (lf 855760902866583564) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164312) (lf 7969876230037792391194) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1138699) (lf 3473717) (lf 8191246172719034187814) (lf 1138699)) (node (lf 319525) (lf 112156897542155) (lf 319525) (lf 319525)) (node (lf 14564253833) (lf 8486511179185817124916) (lf 14564253833) (lf 14564253833)) (node (lf 7181475939) (lf 8560036922513145774088) (lf 7181475939) (lf 7181475939))) (node (node (lf 11879587985) (lf 3391845) (lf 7969930299621600002122) (lf 11879587985)) (node (lf 130303739076749) (lf 136348770959460) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 954865382295502906) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545428901930) (lf 7969759128750899150860) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14563844233) (lf 819740897712504843) (lf 14563844233) (lf 14563844233)) (node (lf 134152566751380) (lf 8855355975473992138780) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762974726248130400632900) (lf 9150639019429028773972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958563) (lf 7453367393773962166294) (lf 958563) (lf 958563))) (node (node (lf 14966841503) (lf 954862086377865268) (lf 14966841503) (lf 14966841503)) (node (lf 12819325111) (lf 8265096202707324796972) (lf 12819325111) (lf 12819325111)) (node (lf 14967087259) (lf 1103496267847827476) (lf 14967087259) (lf 14967087259)) (node (lf 210014640652382) (lf 8781623041275036631066) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 7674755349754201849888) (lf 1106053)) (node (lf 1843361) (lf 1116991672695062580) (lf 1843361) (lf 1843361)) (node (lf 14161584323) (lf 9150620983040286703660) (lf 14161584323) (lf 14161584323)) (node (lf 1810645) (lf 936857581996605510) (lf 1810645) (lf 1810645))) (node (node (lf 95118293049477) (lf 3195205) (lf 8191264189316566958122) (lf 95118293049477)) (node (lf 58827026571307) (lf 1053958868151468043) (lf 58827026571307) (lf 58827026571307)) (node (lf 12175328513094792527882) (lf 8855274924974350483510) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61029942616135) (lf 8560289124092278980616) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 7822194192156302082076) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418129) (lf 9150666026733141884986) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 8781695091172493295628) (lf 1957999) (lf 1957999))) (node (node (lf 18143888236565) (lf 1080949681536499740) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107986125593821334) (lf 1035913683048103964) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232641372183) (lf 1117015860944076896) (lf 52232641372183) (lf 52232641372183)) (node (lf 991349) (lf 6051252716781923729434) (lf 991349) (lf 991349)))) (node (node (node (lf 872488965) (lf 3195163) (lf 8191102056431446442020) (lf 872488965)) (node (lf 55528894275619) (lf 1035927976698888203) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295867589) (lf 8264979113515059462196) (lf 14295867589) (lf 14295867589)) (node (lf 15101321375) (lf 8559955857719852957704) (lf 15101321375) (lf 15101321375))) (node (node (lf 1433745) (lf 3178833) (lf 8191327243009885143088) (lf 1433745)) (node (lf 6862972516324592599178) (lf 1053959967663112203) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 963870382527004726) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941351) (lf 6125012663782550487052) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12147925125) (lf 3375485) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 8633886960198017777692) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 8855446073854818779212) (lf 132505178579089) (lf 132505178579089)) (node (lf 1080995317913796782) (lf 7010456384819777716246) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 121506840682651) (lf 954857684640038923) (lf 121506840682651) (lf 121506840682651)) (node (lf 32439015923739) (lf 8486313016404165951532) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 1103463281693196296) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 73735) (lf 3309867) (lf 7231916401692590342182) (lf 73735)) (node (lf 6912663591) (lf 1053944574500093963) (lf 6912663591) (lf 6912663591)) (node (lf 15503843527) (lf 954862083760619572) (lf 15503843527) (lf 15503843527)) (node (lf 12986944727638820388896) (lf 7674584199774221926408) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 5435957261) (lf 3211615) (lf 7674755370644922777670) (lf 5435957261)) (node (lf 11068316686594672508940) (lf 1117015860944044043) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8117504253868195217548) (lf 8855491097756464660534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161893) (lf 6272631652368769122316) (lf 7584161893) (lf 7584161893))) (node (node (lf 12282224791) (lf 100064886702087) (lf 12282224791) (lf 12282224791)) (node (lf 12550824099) (lf 8264979100320919928860) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 8486511196778003169364) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 7010510428015306260502) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4228112407) (lf 1116987273641295883) (lf 4228112407) (lf 4228112407)) (node (lf 4094124077) (lf 7896044227642150830124) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 1103496267310956556) (lf 16711885015) (lf 16711885015)) (node (lf 136905708437720) (lf 7969885237237047148570) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 614411) (lf 3178809) (lf 7969930279830390702118) (lf 614411)) (node (lf 3288653833) (lf 1053954472319729740) (lf 3288653833) (lf 3288653833)) (node (lf 15638143173) (lf 1035926877187637300) (lf 15638143173) (lf 15638143173)) (node (lf 6913024067) (lf 7231916385199915925512) (lf 6913024067) (lf 6913024067))) (node (node (lf 1204243) (lf 3539301) (lf 8560262138778398425162) (lf 1204243)) (node (lf 1062944631225090188) (lf 1080990363735162982) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 9150539925943575281722) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962059) (lf 7305703363693911605260) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 118757994446996) (lf 918820095219302428) (lf 118757994446996) (lf 118757994446996)) (node (lf 4228309043) (lf 954848889621086236) (lf 4228309043) (lf 4228309043)) (node (lf 102762974726248130400518164) (lf 8634085150467459645526) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 7453376400973216923670) (lf 811091) (lf 811091))) (node (node (lf 1297054836638056464) (lf 1008905281637974068) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819292319) (lf 8855392013067104190508) (lf 12819292319) (lf 12819292319)) (node (lf 14967005339) (lf 936831193717538838) (lf 14967005339) (lf 14967005339)) (node (lf 1720439936224313406) (lf 7674584212968361459744) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 8781587015776552484896) (lf 1597573)) (node (lf 3422904355) (lf 837769595577647158) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 7527091336166825705524) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 999910175803162698) (lf 15101305037) (lf 15101305037))) (node (node (lf 6346382602072256233604) (lf 3227975) (lf 8560262121186212380714) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 1117009263874179079) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 918834386253217846) (lf 129206375243971) (lf 129206375243971)) (node (lf 108203214782563847118798918) (lf 6272559594774731063308) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 29139004465157) (lf 3391859) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040583343) (lf 8486276978811053899804) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771728) (lf 8486457149184428113996) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 7453178241490100633620) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143888187405) (lf 1116978477548142603) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120623157) (lf 8634112140179386712092) (lf 8120623157) (lf 8120623157)) (node (lf 122610110881943) (lf 8855491120846208843872) (lf 122610110881943) (lf 122610110881943)) (node (lf 2040053) (lf 7231844337501482516506) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 7453250307880231714852) (lf 4630683653)) (node (lf 6778298373) (lf 1080963975456096310) (lf 6778298373) (lf 6778298373)) (node (lf 954875284410613892) (lf 8855274923874838855732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1843297) (lf 8781325793804024987656) (lf 1843297) (lf 1843297))) (node (node (lf 1695883) (lf 3342673) (lf 8560226103384309628990) (lf 1695883)) (node (lf 8633913991695749628042) (lf 1117010363385823239) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12248998395249496195084) (lf 1008906378800791606) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8781695141208057757862) (lf 7453178237092054122508) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117108525670533) (lf 3473789) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 7527091322972686172188) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 1117004865827799116) (lf 132506252353681) (lf 132506252353681)) (node (lf 1076488969238724782) (lf 7010483406417541988374) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 990879889489084564) (lf 1008900883591462956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11584825526706189451290) (lf 6863008545114027376684) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526963769429) (lf 1103500665089097736) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 8560054946807259938842) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122439) (lf 3440941) (lf 8781442903887011250214) (lf 1122439)) (node (lf 127005875298467) (lf 1116994971229945914) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027382981) (lf 9150539922645040398388) (lf 14027382981) (lf 14027382981)) (node (lf 1013431976714764496) (lf 6272640657369000624136) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5436088337) (lf 3375457) (lf 7969930297422576746566) (lf 5436088337)) (node (lf 97318390292621) (lf 128649974808587) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 7896125300132025040954) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145191) (lf 8560027917512914272268) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805764245) (lf 128651921014795) (lf 10805764245) (lf 10805764245)) (node (lf 3557187605) (lf 8855274910680699322396) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 1035944469373681748) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 8781397859094644441110) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10805829783) (lf 837768495797583924) (lf 10805829783) (lf 10805829783)) (node (lf 4094009373) (lf 9150422824656682041388) (lf 4094009373) (lf 4094009373)) (node (lf 16711885013) (lf 1103472078591655956) (lf 16711885013) (lf 16711885013)) (node (lf 958525) (lf 7674755346455666966554) (lf 958525) (lf 958525)))) (node (node (node (lf 1663115) (lf 3359035) (lf 8560289140584953397286) (lf 1663115)) (node (lf 401445) (lf 1117004865827602443) (lf 401445) (lf 401445)) (node (lf 14564335753) (lf 8634112153373526245428) (lf 14564335753) (lf 14564335753)) (node (lf 15504007331) (lf 8781442887394336833544) (lf 15504007331) (lf 15504007331))) (node (node (lf 3422740499) (lf 3457383) (lf 8560262142076933308496) (lf 3422740499)) (node (lf 4228259887) (lf 1080992562489983082) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 8634040099078023069754) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690250) (lf 7969849200743446724620) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1269787) (lf 963856091493089308) (lf 1269787) (lf 1269787)) (node (lf 3691307031) (lf 9150539909450900865052) (lf 3691307031) (lf 3691307031)) (node (lf 9003002018649834406084) (lf 1053959967663226966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023669) (lf 8560181045397803286550) (lf 2023669) (lf 2023669))) (node (node (lf 10805829789) (lf 98965107015732) (lf 10805829789) (lf 10805829789)) (node (lf 12752126112) (lf 8486466138791496826924) (lf 12752126112) (lf 12752126112)) (node (lf 122060556353690) (lf 1103492969715548186) (lf 122060556353690) (lf 122060556353690)) (node (lf 3318163) (lf 7453250305681208459296) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3326223) (lf 8781650066171335786528) (lf 1597575)) (node (lf 15235063971) (lf 963870384875814966) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 819754094939258932) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 1071978764957499486) (lf 14832738461) (lf 14832738461))) (node (node (lf 7527046286980775231620) (lf 3244363) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 1008923973335646294) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772246211) (lf 7896161326730020814902) (lf 15772246211) (lf 15772246211)) (node (lf 131407277777123) (lf 5903633720499123699724) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10182836931262867980292) (lf 3375481) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7583703085) (lf 6715425576528734748700) (lf 7583703085) (lf 7583703085)) (node (lf 15101206735) (lf 8265105227498765598796) (lf 15101206735) (lf 15101206735)) (node (lf 132507192090855) (lf 6272613642368306118676) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 33537050976269) (lf 810742494416699403) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 9150666010240467468316) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1080990361923141732) (lf 135804653068487) (lf 135804653068487)) (node (lf 991351) (lf 8191075029336124031002) (lf 991351) (lf 991351)))) (node (node (node (lf 13221568645) (lf 3211553) (lf 7453277329477995986980) (lf 13221568645)) (node (lf 810742502000967812) (lf 918836587893719098) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736546106338197510) (lf 8265060178308352278580) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 53332690018385) (lf 8559982879317617229832) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1433759) (lf 3473749) (lf 7674737355146901635140) (lf 1433759)) (node (lf 26941055131661) (lf 123152013983755) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 9150593966940080570422) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 6272613637970259607564) (lf 1908841) (lf 1908841))) (node (node (lf 10256632915856606773254) (lf 3383707) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840787) (lf 819740900799725596) (lf 3959840787) (lf 3959840787)) (node (lf 5704933443) (lf 9150639015030982262860) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 8191075027137100775446) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302559) (lf 94567328940076) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 8264961094718503436332) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 1103464381473275916) (lf 14564384981) (lf 14564384981)) (node (lf 1117028512710705334) (lf 7969786158045244817434) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1122313) (lf 3309873) (lf 8560145025396877279270) (lf 1122313)) (node (lf 1035927981061849222) (lf 963882479503720524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564335815) (lf 8634040095779488186420) (lf 14564335815) (lf 14564335815)) (node (lf 1013431976446263456) (lf 7453232278088559411208) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879456909) (lf 3490145) (lf 8191327255104513048646) (lf 11879456909)) (node (lf 130303739125901) (lf 131950724382820) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 8855355991966666555450) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 7231889365801174908940) (lf 1925227) (lf 1925227))) (node (node (lf 14563942551) (lf 810733703893778460) (lf 14563942551) (lf 14563942551)) (node (lf 33538661720085) (lf 8265060165114212745244) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076869) (lf 8634112170965712289876) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919390896) (lf 7969849206241004863510) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12819095707) (lf 918833285130780683) (lf 12819095707) (lf 12819095707)) (node (lf 4228341791) (lf 8486421102795223040044) (lf 4228341791) (lf 4228341791)) (node (lf 1843417) (lf 1103486372243030036) (lf 1843417) (lf 1843417)) (node (lf 2007261) (lf 8560226083593100328986) (lf 2007261) (lf 2007261)))) (node (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 8781505956480817807402) (lf 80999653353768227677749252)) (node (lf 860197) (lf 1008922873824018516) (lf 860197) (lf 860197)) (node (lf 972891882010476680) (lf 9150639001836842729524) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 55531981545509) (lf 7674737322161552801800) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 12013707411) (lf 3457387) (lf 8781695128555888640080) (lf 12013707411)) (node (lf 7449468971) (lf 1117021358502264843) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 8486511182484352008250) (lf 16040714439) (lf 16040714439)) (node (lf 1071985919098699946) (lf 7969903243938975268876) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 102814874558611) (lf 85768618082315) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841255) (lf 8634040082585348653084) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834291348) (lf 8855473100950141190230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023651) (lf 7969930271034297679894) (lf 2023651) (lf 2023651))) (node (node (lf 15100813471) (lf 1035926877187244043) (lf 15100813471) (lf 15100813471)) (node (lf 1441952) (lf 1008900881242652716) (lf 1441952) (lf 1441952)) (node (lf 1810525) (lf 1103473179177041956) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 8560081971703559094304) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p43135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x456603a9158a2b701d48ad51358f2e44d204fc071013d026e038809a86d31e6c1b4425b80b6096a250c0770941098e02d826284bf016c12f425d80b60972130c05b04c10ade03a82b6855f01d415742b180ea0ac2159c0750565446e03a911a856b01d415a45798f3215e20aac05902a902660388098812f01c404b409d80e202722bfc7990afd15ee3cc857a8aef1e642bb457d8f3215f21b3c79b06cd0dae3cd836a8f9b1e5c3e647d18f2e1f420c5c073031545ce3d99172a28f1e6c8a3510980b6442292dc31723cd496633c802c90b3243c42c4f218e160baa3e5c5cb0f6a1f2a74ccf210322063c74c4f219d8a064c7905257a40e07ba22ac05d08a9495631a92538a9a17ea443c8d5110d494613682711ce1228644488a0a49f149c266524d81e204fa925c029086d492603981e12475491e0eb80c4a48b0864121524388a216a2920c7ab223948fe1888736903713f435e40a79036029a91ec5df0cc148ee075923989e60312405c80b010548de2988660a46b1cf428a48939126200a919d20703e548c644a889d925a2272917c075060a0312916c32f018948ae0af848490bf029c42f8140a4531b5c35c522780b60c1c0625225a3ca07ca911c4610d69488629480c4915f00bc0414815814e205449588af0a29117e22f8172903f207c053521f8dae1aca90ec6e1091d145e3218516a4372054053521983d20ff248bc933122e1dd290bc713199501860278060a42b013c0188060910b241444252138eb20cca8dcc0a7237207ca908c30923d946fe00680a7237e1fca427c8d5109d483e185873691232474448512b84360bb244dc8891135202e40580a6902f205c0534517814e145c8958814a41b013c064807f00c2482e402880ea34b016c8d2429780da0a5a904c94110f324cc43c520790522102902c8b71112204a8ebc07101be0b848eb520383d20fea900c84f001a23543fa51ff860e096a8fec7db124224cc49851fb8e1e1af28fcc4510b591ffe3ff88c0a34b0c1c8d24923924a248a40ec81d014d47de1ec83faa3eb23244708946917724cc45d51f3879a0ce41d951f184120ff28f7c7a90c461faa8f6c1df07e547ae8d583fea3d30cec1ed83b2a35703748d5493d927e24f48ca51e789ea03128e7c0db239d212e14c80a7237e212a423c91d108d47964208805923a201243bc93f10ed478e06083f2a3c30e3c1f9480d925a203288ec7750fb6447448a51dfa3b61faa8eec78f232a476e3ed911d1279476688788e4a36b1a143ba91b511c9475e0218096a3ab24b442551d384120ffa8e8c1c10322029c040880b902a24ac40551cf80e200e404b51cd962e2cb411c8b8e9033206405351cb814e10fc40c8897923a225a8e4c0f50fed471e03b84ef01891fde3fb80a69053247441451c58dae1d7242fc829123a20623fbc81b105604fa191c0a70e7a207419187f710bd470e38d8baea35701c40d991aaa35b029c8d68802a383072409f484592562112417c92d105d224e4958892a37f24b440b51bd81aa46ee0f780a7237346b441e51b787e620fe18483fe904707bc08f883f125a208a8dac93f1229092603a8248a3670c4c1c751b18dc646be4a088fb926623ea124c30f056509061208015049146b64958814a357010404b51a9815a02bc1f951a780b60c4c8d2c21904b5468e02d831304320972486c9450e861ff63fe890ca2231e7c3f48801a2221f1a3fdc93d128620043fd890711ea1d0c1368698a343038c199519f8f7a054c1a5838ca33b1e64217861b0aed1f3e3cc85c10f9d089611182250f15457e30f915ea3371e5c2eb86d90f951ffe3ff8928a33307a41ff519782a60e3a8cac79f0fd5218e4998862a32704ac8c8c79b06820d9a8c0c7db0c9a4604498518f8f6e45e28c1d1830c9545ce3cb9172a31b44f4016518b8c961e4c29e88db117a15a28c4c0430485461e3d587eaa30b1b6c3ad51839176460649988d8a27f1e642a285c30c3a04b42bc48658fb644fc432517f8a0a1d6a8bec799068604cc1b3517b8f6a172c8bcc7970f9d246648c8774a2ef14bc3af4835906a22f649288bca2eb1e5c36a87b30f9945ce36a87caa2e31e5c36d87caa2df0824330516d8b2222e4461c93f118545ae1e283c7069e0ac28b4c83522cf2494432516586620ca406251638e921f8a103c61f0116081c0dc516184520c44158515f840a022c0dc515d8ef2447a8adc30f055d456618682b0a2af1c0c3088499099945563f3874122a724f449f8906a2a319248a7c923124a236a8a6c21d04360f228a5c3c5079201d410d830f05610d963cd8364a2932264415c9051055451e1a18364a28b02dc05e802ca2871e4434591418fb623a489fc925126944f610e821f0f1544ee3ad8763061644e628080c4a26f185c26951358f661f42899c029081e104409d83630f1544c630b84d68fa717743e9512f8e161f8a896c7970fa544ae49588aea253048c11d802c8b570c2c39a45a58b561e042d251278ca21f8a892c4570b49448e38591218ef6447e30f87e2a23b24fc497511b84420aba88cc92111cf24cc4735117859644563ed8859121e24da889c51f0a660312888c91f221f24fc49e510d8f0a1e0435c86b3062a096a6b8d10d1aa616cc6b8510d8b6a16dc6a4510b8a92152c016510984420c3413151078c0612ca3e3c78f0f8d) (q (ReplayFast.packedGroup 6 0x15cc20680fd005a3fe47738ec9044e08a411092590f163b6c1df87bd1dee28bc0ab837b1d513fe607e840d009206c42628099015a02c406e818b09420ab47fc4fc780d601bc30785bf1f8d20c64198a8b025a261497788311076443c4719302a5df043c0358069034e0f549775303a606192a7e3d0c31f8e17cc2bb530590662a2c20d8eed106617645454eed8a8e183c2bb48338a0a043c037806d0b6e20cc77688d890674c144195309917a15a2982c10f26094c1e38287e2a60b190c2db930512824c0a982c50500de01b4776c8bb11f615a42b7876f08364bec53591571dd94c0e0f4879f23ee1faa97dc41f15a53bb63748aea906716dc087806b00d201b432586210c462aa42a68eed2602248441988791176069c2b489850ee6184c1db92fb0bed4c062db879f26013bb63118aa90b6e1e7c776892126031f1c3688ad29ddb1534310810f00d601a4419887911f606844c286130bee060c7768a4aa5ff04dc2be52fd91aa246a97dc18314954be62a385f4a45b107c5454327864e48b297bc77b0fc54bd60968578a5e7046c0d352f190ba0b42977c13313fd4bb62e88656a5d70cb41ff52e990ee20c2973c2a50df14b9648d833910ee0eda8fed1fd0f8d4b8e15283c2a5c30f5c1ea89c313fe4b7e15292dd86860f0a96dc339076d4b6638192d795d64b4c56952d580de01a496552d380de01b496152d180de01a403687d90c0618143008a6b130a2a2c385870313862bac56986670dd2240c42e82d1045a08e44ff92cf82720daa966c92311f94b2e28584b8a5932364963d2030c954b16037806d0e022b4c57592c38cce1ba2776c3cd13fe0f444c281810c26153403681770c4217d477687bd145e0cec1ed83b89ddb1e6c037806900da05dc03992c307721f941ed86e7145e2bac1a0878b06ce1bbc37a81b11dd94b0e3cd895300de01b43b883350dd21e2c57584170cf600b4960c367008e0d928f6c30f077e47b295fc071257b0374062423f802608fa95dc61f22be031403881b8a57318442fd52b78d3223c43ba52b5808a0262959c80d112948e60ed80e924714ac63cd8244a55f19cc37b52ad85ee4aae40e888707c94aa606684ab006a020a953c0cd095600d440550038c3206f2762cec5095e400a952c03901314a8e318854d0be94a860ee810303154a7e38584d4a53b02c4057921b0ce61cca94dc375027d4a662ef865ea52f04241a1818aa52b1534306862b0be9165e0aa859702e9496607e81d50356062a8eac24104860d141b350e9819e00d425780828217062c08585f4800320348ea8000a1a319ec92c46ad8d5a137c27490ce8d5b43a426e90d08d531aa4356878aa52718743f152918c2e1332947c34106c94a3627e8454a51721941b0528980b2078c0625287805e12bc0308081a4160202942c7030df94a0e185875106654a0623d816ea48f0164923527f8cca1a2293ec0c9005e018293dc2ff103149e630d87e2a4ef008c121527587d60312408c367048901fe408807ea4770c240f3923aa4e700e418480e323ae0b84199809b24e31c1c88f482583ce2092937c7350e6649b633986fca4d716fc2a2919ca4d3100c21e52678e420312932c0fb02a9498e3fe8774a4b7078c02c925aa273140490d4825862e44e208fc07f023e209440752618e021bf292fc3772381497619c83b0a49b12bc04047558eaa1f8a173c2e70fc5487643b891aa40f19042c481f1240e050290dc3170e6944ce01380132265483618b83f2a3a344f41235133820a0d9c11f5129880610fa883c4f108a924fe29887629277149c3b149398e061f8a49bd1410d11000603f8001053124d60e088119022210c0f744118e0a0bb2207c411081e1e2a499c5530bf524be498892d91be19221c8c8ab12610e261c4878307212136426888507c9202e034880a9257032c8e84925809244ca48ec12f22512466037921c921f01a4906490583864932457c069115d1f4e3cb87d28d0f1e4434346898f221a22041c06901050a66036829882f301ac0bc444180aa110221fc055087d01fe034807e891b01bc246443d80aa10f2222c0550889110e02a844284a3014c128414780a2051a0a0c0510281050e0288142828b01440a2413f80a204fa245c06f091502060348080810b01a404248ff8a16441a1b0c79506c115ae3c9856a8adf1e4c2b7456d8f2615b22b4c7930ad1123e037848e8acf1e4c2b3468b8f221a2a341c7910d051a163c886848f971e5c3e548f9924a246207cc92501f123d649288f4918f2494463486d924a21b2474c92511d12386499892e914b24cc452485592662152419c9331065232e48e88ca904b2474412488b9256486a3f8c92b0fe12206445888090d3222c434485d9116217241dc88b1075237e47088de9193238446448c191c22302455c8e1115520e6470883891ef243c47f48f1921e23da454c90f115123ae48788ea8ff324fc3fc48d5927e23e2466c93f11e1222644488cc916f222445b487591aa21d2439c90510e5210e48288428fe724b43f9488f925a223a3edc93b0fb524c649c87da925f24c43ed491b925e1f6a48ac9370fb5208649a87da8eeb246c3ba47f9922a1dd207cc82101f100363fc800c8feb1fd400647f38fe600323f8c7f10019470607a8051238147fe02d91fea3371ecc8cd47cf8f6a1f3a8b0c07522c1) (ReplayFast.packedGroup 6 0x1ac03481a7021e046c9a489ff15e71e0c1b34835906a15a2569c3d923dd12d625a85e315e52b0e91685d314d62b4c4984a6b92a64b5a2e9c3b5130a12d457986090c1618145458a6b1586174c7ec4ad38f222b4a4a9c3b5130a254c03383d707aa0f444e189ff14960d0c152836706ca0f24023823b01fa00b433c849f0df948b61da898525b22b4c535879125a6182c57589310e0a0f5c4e143b5896a2bcc3cb8613076a1f8a7ecc547233924ce47b8ef6876b2b4c9168aed0c2612d4579806b00de01b449987050e162bac5358ef70e26240c480888111564bec3ec92d10c0e2b0c54583b50ba6151c5258577030610ac7ec85f70c5a128297dc4b515e601bc03492d509762b0c20d841f15161774962c5470aed24ce97d861312a6019c4e192c507a60f3c4ff8a4b024e04d40c18343228e0f2410d914b0dda24cc01652c593861e4497d810f0c2612d457992c525b229ac98c885d0fb64b443038ac31516174c2a381390aee27fc20d9340a633270c97d806b00d201b416882cf045a08e418d89ff06ca0ffc1fc9147068a06cc0d5915b1d614b163c8806900da240c47b885d122a0b3c968831b23a62b0a916d2fb0c2612d4579879700d201b491687e30fb21c24962870713862b4c4818a6b10ba181c168933b15154bee25a8af325f64c6456186011516175c9945319a5f6184c25a8af3267a2a2c3038a6b0bba14948b752fb8c2612d4579879725f62bb43f18709258a270c56988f726321e4448a52fb8c2612d457987970fc64cbc97d8ac325aa2b4c535879126614bee99784b515e601bc034933d15161e4c9988a6b25f612ea99ec5dd26514cbe037806d114622a446a8ef715d62b4c3828791265e270a7eccfaf1fb20c44397522d896a2bcc3cb806f00d21f8c38492c50e0e270c5698903120229ac41d885d11564cf491684baa69b1c043f1534b81c214e29a4c4b522f22bca9a3c6610cb60ffc91d83faa68b1a0c9a1c8e911f94d06034806d04720b4442b916711d24cfe1b087710d114cf6087806b00d201b499e81a705a2261499dc23926754cf61eb83d3130a4cee09c89fea6733b9c25d5337922a1ff43a3533581c2026a999c8c112614cc638592d9138623dc997d31912294cb63da9178a65722a425d53298c1e151c2bc5327841e1982992c49925294c8e1a183c8a64322ec47386830ede159a98fc41f09754c762a3857ca6370d0c1b4531987a60f3c4ff8a4b262f0d0c1b353159236235437353138f7a16b2988c341106d4c3e3de838c896b12d41cd839913fe464451753038c421f9a6fac8bd0acd2aa648a88f70dd119662a285788ad7235442944b595a62aa429d8659096a37d4545860714d61804561810f2606248445d88fb0ad64b4c20d8aeb261b14948ab53039552196425a8df5151618244c2860714d61e7c3e386cd15da1c1c8904aa98cb212d46fa8a8b0c1226143038a6b0c022b0c2ff87d90f3e2b4c554930192424bbe36887c6955321e447d83b525a6292c5758183093217ea32cc4b51bea2a2c30489850c0e29ac3008ac30bfe16bc2d98aa90a4a18ac10186589beb12d409689850c0a2b0c2a385ff1bea4b862e885769beb12d409689850c1610bc53548378f7a054c1c644b58f1e01bc03484b525c22bb496287070e122b4c48088f714d6270c4559303122912d697784b51586183408793010fc64c34525860d12a6019c03580690f3627fc1ea83d3130a270c41b81831bea17dc6e083eb07d218b404480c4a61b18341e689ff26171e6c3f15305854a0f22980c78f126220e4306878f00d601a448d81a710ee26141da8a4b106e060c8ee86210bed4b86087878f00d601bc034806d25c2246c48a893111aa22a441c8ef7034e2bac4c2870314d62b4c25d841f025a2a2a970d2ef096a2b0c306879f00de01b498088ab260a2bac3898ef711fa23dc47d8923128a24243f3862125c21d043e385050b5e195a982c06f00d21c0c3828a6b15a6270c981c4bb07ae0f4c20f898513fe04e454553018c1a1e7c4a9806700de01b449489011dee2bac3828ad313861b341e783d707a61f1c525898513fe16bc0c18209068619842fb83c524760ffa977c4b515861834087879f0a761dec2a3854d15162aa42d98569117e230447b89290f8e1f8c9628aed25c31b345694ef78e261b9a41bc3d90c1a060c1e2877d0fc50ed6035806d076a0f64418c20907f512d625a8a8b0b6e043c77b88d9117615a429e8aa90ade106c3b788fb114a20c441b878f12a6019c037806900da238425c86e914d62bac308849922ae1c0c2fa92b92546135407081e101fa06c4062818b130a0fa49704ef7821e20c425a8a8b0b6e20dc037806900da19243108ef71242229445d88fb0ad21dbc25c86e914d62bac7fcc611093217d27e3c61310653bde25a930115153b9e46a88a291c71ef40a985cd0b4d20de29d854d0ad22aa445d8623106d12d62a384b4906f236432444b59062043c035806f00d204b44c2813313fe0f540d38837107622a447184b50c920e5c3108623145e2aa43de81530b86169a419c1830bed12d62d7860f233a15dc535841b096920c6087878f00d601a44198a8b106216d43238aa9227e04cc4c289ff03420f54754c83b0fb520c64198a8b0f32254c033806900da4c1441886210c46190c5548fc70c1e151c2fb85f50092))) (q (ReplayFast.packedGroup 6 0x275e3db922c8faf2f3c3eb810f0f6e1ed46168b2107ae2e8c4eb8c2b263230bc916c20f07f60ffc18483f303ce078c3e9820f0f9248b298cc7d90c4633d4588920387b2480a4ebc7d7179e1ed461689db13ae0ed43ce87770bb644b496486bf185e188c98c87e30e121c2c61b92d718514c663da8c2d185e188c35f879d0c3630a496b86db186d4b5e38a9318979f1f5c1da87b70f6a0f441e683cf179e04b42ed8b0712c62c9c58f895f225a0f6c35f92c9165247bc4a088e70c1e4b5a98cc50b22a94b5e3bb87810fc615dc382841b165e2cac3368682a593083c30a9346a31748ec3304bcf8fae0f341e8810f0f6e1ed43ec8bcf164e2c7c59283db19ea2ca42f09183841e4b5c8964bcf876a1f5c1e783cd021e1edc3da87d90f3a08041fd83ff07b20c2418d83f30182079c5359183065a462c5e78c1919ea306a5e7c7d90f6a0f341e783d9179e460e5d58ba919ea2e9a5e7c31b06120f643db87b50f661e74196921b04c22f3c8c18c60979f1e748c59319179d462e63591838e2a1b2467bc90d0fd12f3e6268c550c464cea588c7d90b62462a3ebc78306ca04cc1da810f0f6a1f643ce8b1107ae0f443eb918319ee2f3c92cccf50b62188c8da83d911764b22909c1e90c9533de3ce87b5076a04cc3c1836516220f5c1e887d7230618dc116810f0f6e1ecc3ec823b04be484c1ff83f903f649640b283d9225a0fcc35f80b50176030c48e863519ea1ed43ce878119e64d3c472910f0fd21c6c67b849f0bf9484e087831b065a4d4498c8cf30d8a484c9a75351821e0f641fd815702ca44b435f9213269e322467985b1049e3d461ba8f50a69f199434252138fb223b447388c1121246d467c87150e8546d629e85b10ad1460e1168ce3179a188c67386c50cca1a14472910f23de1f9c1ec871507f20cb467647d796220f441eb878306ca08b409983b50f6e1e7490987d719ce33943628665041e1a141fd83ff11ca0f64196910f230633b23ebc79d0f6e0ed43c18365045a2c441e883d7242646d43d987b50eee1f5c6789349841e4d061ff933d85c64b6630687e2a36b321c644820f0d8a19941fd83ff0d0a0f6419688e5191e443c8c1c7150fd11f5e29e823b04be08b408791b52306083c67e86c506de1f5a909cbd10bc2083c89683fb07fe0c241f980ad03ce484c32f51b58a7a08b43ec823b04be460c1078cfd049e1b14332868511ca23b488788cd11821fac34d85870ad1460e11683fb07fe0c2419683f30182079c0f1921b236a33f468186c9049e1c543eb83711ead2c463c18365045a04cc57983b5021e1edc3da87b30fb21e748c183fb07fe0f6418483f30182079c0f191b525b20f3c588933d16da2cf4589853d06760cb45c28b8b0d921f5a99ec3cf07b24c6459c8b0f0c460cb48d38b7524364cee127871520f12c461168b3b16220cb45bd8b810d92093c998c6650e2a1a1434c932f919a239298cc7d919e94b665a68b4b19ea2d3a8dac5e1245a44b267ac53d19e9460e099878315e60ed408787b50fb207a4107925902ca44b435f91b5169a2d2c5a7853d0b62188c8c18568a36b1e0c1b2822d02662bcc3db87b5236a2dac59c8b6d07b647bc5b789410cca498e4738684a36b0f3c3c18365045a2bcc3db87b50f3a1e048da897512ee2cec588891d07b62dec332868511ca443c3f587e90c421c6c2fe849f16fd46d629e822d236a2cf45178b3f07421f5a8dac53d045a0f6c19d8a2f170a1f5e3eb8b998cca46d2517c7d917310ed63db87b50f661f643ce8783145e0f441e792d915e604cc1b28b41162e2df45b883db067614f41da81e9041e2e1c5ccc5b10c4647bc4c3c64b1307237c4a343b5971e260c4c387d707f60ffc18d8309065a0b8c1f98b9901821b3c90d83b5172e1c4c33392630e854b661e683d1021e1f6462e8b2d1842080409683db07f60ffc62883090a7a0fcc0f38a6b18ce33d62d891ef0ad22d4e45e894294d7178430c865a945f1ecc5358c3307aa28bc5a94a6b8f664b640998ce8945f28bc3d987b519ea043c3ec879d040204b41fd8ce907b214f42b488b9221e29ac3f54a2f8f6628ba525d31919d2176c52553198f6e4b6461983d516a64bee10083fb07fe0c241f981e325eb178c0b752d98f060d9c51787b519ea14f43db8c8b0fb2043c2b488b91176443c46c8a6b230e0f641fd87d903d2083c3258cfe94d71ed467a87810c42188c67f860d0bee49642ee865a945f28bc68587b70b5e44b45358cff041e4b5e1fd83ff06120fcc0f381e3245b4a6423c8172945f28bc67485b319ea1ef41cc8c8a95e704ac1b34a2f8b5e28ba576c61d25e92bae3c189c294d71e0c5358d0b0b6e16d46748cf5227e2d4c1ea89c3186529ae2d787b519ea16c46748a2f949604cc0968a2e94971e042bc8af30c3a28be61983d516a527fe215802c938704cc1b349858c2a1f8a4a9c6150aed174e2a685f6896b03f40c543b585aa247433c86f8834301a403583b5130a174c535890311ee20ec4a284b507ae0f541e889c313fe292c1a1914706ce043c0d081e907f60ffc1ec83e705c60cb4517895315da1eac5758ac38e261fa225aca6b096a2402535cac3076a26141eb8a6b13861c1496b4ac3896a2b0a545c60d246d12d625a883900d601a41da89850ba6069c087922d26522a2a968c6110fc548b62e983b5130a) (q (ReplayFast.packedGroup 6 0x1e4c3008931118245ec5108291236a188408785f90bfa184c3c4896906ce046c4ea4291879e18043c989311182253c03b807100ce01cc2d8853d26be07a42b38569006e043c0da89690236044c0cb818f1e2a3adc1ce8291080a21d43fa535fa6be192a9edd33323694ede347929514794e0e2ee9178a603171c9965295816e02d4059807700e6183494a85f90bf60fcc3c0917927060fea347c07700e61e3c9db83cf26024eb41cc8969144a371c50e86090c1a4a542fc85fb1442188429d87810f0a1e8c2d993db12362384464910f124216443f387c708721a3c38786bf0d6628c29d8c61727614ffe107816ea7fb083c1ff53fb86764fe61ed938aa7ef149433053f5a21e1fa29ecc07700e21c0c9ec507f87b641fa9f9c76f27e30dac087856ca74f23042b35301a76e4c049d353eb8c3e134a9d3c3990c6e0f3c3c7896927d64e9c50e86011262237c038807327e207a49d553f18c02192c31093ef8c264fb603b80730bf14fae03880730c3a4fa610081b8a6034c041cc8dc714394f9e31091dca7cb1bf437f87010e694f8e2ec8578a76b1c3c3f45301a76e18142db93db118200449da93010ed615a408791d506d54c062db8605079e1e3c1cc8a2b11c24c029f0c8e127bf24849eec79f0f8d4f6e1e7878f12614ec638393b0a7b3149426953d791d6219a9eac07100ea0cb49e153d38a1628fa9cbc07100e64e5a9e8c10f03754f3e3dc92429baf046c6eb53cd8c2a16f432c4e939e3a064474953cb8d961b4456a53c98fb620ec0d353bf8f4a1e8451853bd846208cc4fd53b180ee01c429584d29e3f199c3424f1580ea3c549d8819103263c7a9d8cf1500e201d474b818f1d7d4e5e30c8df3841206e26eec6cf0d09371e03b80730c1e151c2fd45cf816a02cc9cb93ad2762173c1f98021016605548bd8999004202cc6e383d1147a055403b80730a9a482c2fe85ff0c421eac8ef469f8d3e1e2a6e3c07100e61e4c3ca8dc71be62a745098193026637722e7d3b1272e00840598155277e173c9de53bfa72e02cc010815527624efa9e3c9150ffa1d029e2d2b105dd4f0e38482eca78323dc43e4f918d7e3e429dfd32d277b0f6c51e53bb922a23ac3414f918a0a121278ac07100ea01cc7588f91032e3c529d9c8f70dc94ec69d693b327614ee68ed87e8a7170f3c9c553b3a7664e5c05980b507e617fc3f093b507a21e3c03b807507f6055c1b3836b0f0e08b437e891511d64ef49dd866727714ef61cc8a2aa7771b4434253b9873228d29dbc39913494ed61cc839b13a94ece0598021241605529d8c39912d14ebe0ab83faa41701dc0399252915f00bc030920b115d4eb6038807304024eae30981b8a75308041fd53a7943a16dc51253a5947a0e5450947ff8ffe15a29d1c07100e608040da53a1816a02a4199539f8ffa24529ced30910414e6e9998566a733296c1cc8a16a3fb1e3c8fe5397942e02cc010815522f60e6452d5395861a088412e5393860e4e1a9c8c04501354e3e0a985450aee116c2d4538d8e3623844a09376a7170a5448d887707614e2611382290f154e1e10c825ca70b18d40568538a46348c424753838ca618d29c0c0eb0a714dfe30885d2a6fb08f4097836aa6f7037c16b809aa6f3077c1df818aa6ef1e9c3f4537583b203129b9c0e726e3076c062536f860a0b5410d82ae9ceb4dbc73a827120a94dbe142826d0506399a49ec93d123d4d8e02c9362a6db1534419536b8cce1a229b4d35d018a01cc1e453678e864d963fe8926a6c701742d253618dc212329afc8df12614d7603a830f01894d6e38186f88997132c04d87090a71217e028885ea6b3012c016421384260b0c14b53578cea1eec3c5535586561c2c04682ec83bb07740818154a6a71b949a8c3d9051a0f0a99dc2e525f7037c04d507f852a1c4c83f52d787ce0d241e1522d8c3e02540de4bcf8bbe196a525ca4b0da61b3c63a4a4b99021b4463943b58f061edc1da836714960f441e68bcf26a24bec5944bcf8f6e0ed43c1836714961ed43d98781079e0f341e88bcf25ae2c1a5e7c3d1079a1f6497d8b2d164e2c7c31183db23de25144a387fd11be2f3c1ff83f903d207ec1058a2f0c960fcc59285af061e15ec2bc87e10c364cea5e7c31b065a48b45984a4b979e1edc1da93510f060d9c5258c2ea6a31784107816f07f60ffc0f1934786120fca8c5d18b07fd4b5e10083fb07fe0c241f980ad03be078c0db81b502d6187c01c809a9497292c5e7c3d5076a1edc97d83951669292e3d983b514961e0c1b387b70f6a1e743c08c2d0c462f3c3f0861316420f5c5d1934707f20cb496b8c37120e1c54535534796420f5c5d186230fb20f648f78945128e1ff446f92d707fe07a40fd820b0c9628bc1f985af18560c3c2bd919d26770bb42198098a5af0c6c1968c37245b1c5467bc6c90e852f3e3c183b506ce1ed461686230f66292c3db879d0eee1f8c5e78ba307ae2c8410083fb07fe48440db4bcf8e121c2c61b8c2918621b0496b4b4d8fb246d431188b914d7443c3f343b5876a1f5e2f1912c876b1f5c10083fb0f6e0ffc18483f303ce29ac18d83d9025a2f3c1da810f0f6a1e7435f86db169a1c5467b4b4d99f233b498c8d028faf2f3c1da810f0f6a1f5c1ea8b4d13ae2d3c98c8b4b0bb644b435f87b5169a188c3ce8781233a1b6c5a492d716ad) (ReplayFast.packedGroup 6 0x140a054518f0a1dfc2d4544f8f36447a495c2f900d624aaa26c6650d051aee35d877f0d6d512e3cf87e6a893126437b54478e16025426b5445817a007ca1f5443880e122aa20c2390d1550fe3838701094150f646f91b50c96043c0f4816aa877184498554398a7a159aa19c0bd0172017402c94330c6950de02e80590a8a16a2a1aca1f049e2a9a83cca23049e2b02746c5e300ba016c02c8057286a169483c8e8d1c66399474083770b16463c50f50798bc645e42f19435225a1ecc02c805d0b4a02f405d805b0db61cd4138907320ce3d4c83c858b154e1c545595435817a02e402e80590c6a1ed4a19c54d0b5150c63db87cca85f184c3f1542d80b601641a0838ea857016ca15828304fa408aa15c05b00ae396413b8e46a853230c46b46f58de61bd43595427856e0d241e254258c2606f2a11c61d0aed109626d84a509161094448889ea84319cc37f541f8e5219cc359541d816202bc39b51bb838a46eaa0dc2f9019a2062a0cc22504b5051e0e480f5028d0bee06e81ad012d094617d82508ae7012421b85730909505e0d884b4a82b184424892a284230844296865c8ddf13ec377841709414f9e24485f8a7a7245447b86e2a77f1e843e353998f7a1e2a883c483220e121a9a2c5d723394a563338682a4db186432e525f83b24d72925c6e3235e1f9a830c6850ede15a22aec76f0aba1a2267ac60119e929361eb8a4ca0b31f847a7c1b9036e010404d4acb89321352555c8ab11d9293603e8915115212f2522c7bd0b45290e3898667268a1b8a520c603072223fa51ac7110cda1b8a50cc70b012a0bb24eac013249522fe2ea9328905f011404f473180ee01d493643a7821e0daa0bcc291142e05e43988a3114560e9c332807100ea4d3c341822d046a0bbc4ea870b06ca28643c1841f22f2175c50e43a7852222fc50b8179105e1cc451883a711ce242405a80b307e6275e1fc896986361d0a398c73102f202d4011825b117e173c05b80b322f62aac43a89d714891cc6127817912d221d414893d5016e02d439888bf142e05e4417802304b6173c05980250f6a11541f98a350f920f6c7a7906120b2416c388858b156128d603a8073209a3e9c1d6905e92d33bd443a482fa7aa01dc03a8a3715de0cec12787af15be1e4441786650e0a3bd437d91790e1e172c2eb92b7156a14f454a482fa7aa2b7c577807100ea2bec336882f11ca4d3c341822d046a0bbc506870b06ca29cc3c1841f22f2175c54a482f95de2bec33687af049e23341d7c71b0d3105e614893d50dba0a449ea8a43252a05e41cc8a3082f34efc50b80b5117e0a449ea85cf016e0e645658179105e1cc20bcc399074e01d40398fe921360ebc0bc8a2a905f0e9c03880750e0a28ac17682ef063608b43a1934f0eeb23a448543a780ee01d43878711148228d20bcc17907a20f344b48a4d13a905e6332878f00ea371c1d38a1d1eb2072407a826724be4d3c41388eb105e24543048178874f1e3c1d683a727321dd447582670d094e6603b80730a7617ec2fe85ff27cd2b2e05a802304b6285c45f80b300ea01cc5655295942e02d4011825b117e02cc03a807315ea28f41278acba09a3e9c1d683f320bd293609593a294831c1437d4a1785224f5435f8a1714821f3452686d3158b1b2457a4a4d95de1b2c5824a41942e1afc05a802304b622fc14893d50b9e02dc0598a4d146e2bbc3658b050f6a1f4c55a83f3159618d45204a4d8da6285c05a802304b61afc45f85cf016e02d405986c915ea28c43e587d3155629161f98635158a2906311905c942f0a449ea8a410f66290c3698a1694831afc14893d50f9a2904521cb05073228da520c6d30d7e1f3450bc6cf15cd25b6017880a917f285c45f839513b522fe14893d514a625b450b9399021e04cc5208a4907321b3c52d929522f6291452191b5117e23ac3fe93d3045a4d3c52693e58f661b643e653d380e201d417482ef06361c2c9e98746a7330d9c3c19398a76f176c8bc5399942e0e6443a8a5a92db5054522939712da18249f2429185224edc9cc54158c024f966e38a40a76f0a4450b93b7252a1fd43e686db0db24f9452650578dc2415a9f2ca4914a626a405a80a90022008c1998243063e08cc1279022a7b30dd481247f58f6a1fd283fc0732755253e46185928d1f083c1fd4291929e1a3c1484ef5816e02d403b80750efe1ecc9f2468f80ee01cc30685fb0f024e0a148c94f272e0a4434780b7016a02cc03a89d113323bd49d88617160a4f641f9873320fe2c02a07c61727b13bd653c807d15ce29e405a80b300e200940088dc7153a10dc1f9841f07b63bd24a7cdc7129d3d2611c82ca929f1a3c4a789d1079e2b44148833b153a1e4c3008f49281e5054a068b00a82b01dc03a87030dfa198c339911d0f5e2bd2a09c52728231844269540f80ee01cc29d92b8a81b18043c993fa9e93173c3478291129e4edc53c8a9d13a20094008802315ce10dc121841f04663d241bb9026a81708cc345494fa2f6253aa04c6db0f99501e33287912239501619983f89d43501475384a51d41501625484ab1ed1500e3d987cca0bb0f6c7b0cf6106ee4172a00c407237d4ede05a8a218046096a4d2c50b125d253e3fa88758bc645e23fac0b7016601dc03987810c6a17f2148c68f00ee01cc51e89a5079e4edc5128dc7143a)))) (q (q (ReplayFast.packedGroup 6 0x269ca6588a31152443c46e8183136626bc2a385fb0dda4b5c1e389a307b2461a4d9c967258a171425194ab29aa2b1c28586490b6216dc4d9932d139d53563f082090cc206e40709058a997259c96287050b8a01bc03484bb2996107c4d754d1896e1e541c894d0a9a71b3440054d18fc212dc2e2806900de259c96a8ac709721414a67c20f2479532e03780690b8a12ec20d896725aa52bc56354c59152532aa5fc4b712ce1714a5f8ac725aa228c454910f298a532c3f0818326da17dc2fc8789078a0f241ec86ed23de2abaa65d4cd29961c1452754cd8f2a0f3448a54cba98e53261e683d3134d531e3ca8914a98b259c3ca94c31229291e034806d148e52b44d354c387aa0f4c4c5870512b553061ea83d312b552fe3f094bd8bbe52e6107865aa95b08e416852c5a58a26f2a55c5af0b8a1e540378069083e12ec45388a911d222f42b785670aba0d7c48a52c58e0a2b5a563c5c50fc201bc034806d158e1c144dc8abf07a608e4168885b115612ec20d841f150229c62a385d90aed259e2e287e100de01a4a5583d5295a23f4480892311564b5425d84b9083614144b394b9083e52fc54092c50b5e29c4a5e8acea97f1f8432e8657041216bc2ee8997297b1b349ee4967a95a1714a5583d500de01a447e890111ee23a4455894525aa12ec25c85050e26259c55f94bb8cce27924b3c6210fc21f9ca2587ab0f5252ec538918f0cc208244b354bb8c562aeaa5cc97f157e52de104926ca96b060ca3e54ab80de01b477b8ddd8f2a4bf2538c5dd157e107c2eb8a8093e34bf477b45c58b8a1e54533870b0e0e1c0c4de8add15ae0f4c97e94ac8b8b01a403685c513e226ac383870315f2271c536d2d304720f4c505d2f1120526ae4f8806900da29c44d5870104720f4c53682d10ad64b4a4f8c7090e1629c22e2c9f10b8a1c143858a6d25a6199c47e88e913c927c63ca806900da08e41e989dfa22a0b422e2c79513561c0c4e292d30cce23f447b88e913be273c36685c493d70d241c549df93be1f5a4f2c2351bb9277e35f82350d09244e2a393448e7f0c6c1ff45c5922a0d6434244b78b8a12dc5058913063e267c382870b13f2281c4ef86cf25a6199c303860311fa27944f888e90ba2151c341841b12a5171625b8a0b122627e43c885c513be1c2c381899f140e4b4c33388fd11aa52ac4748685058e246a2e2c5c513f212dc505891300de01a425c88a311aa4b4c503870513d517164fc84b7141601bc034873f13be142c4f885c5115212ec20d841f295e279239fc913096e282c39e873f0f2201bc036870b0e06267c50392d30cce4c5447e82c711d21a122e2c945124e244c25b8a0b0e7a1cfc28287e10b8927ae18f899e8b8b52d432b85af0bba171450889eb0f461f1aa5ac6210c5627ac3d487e699ef16fc2bb44b78fc21c0450389f925a62404455806f00d21c1c4ef84b7097633dc4f88709133e01b4481885d296a1a0416883d712c20f3c4ec841f13ca106c46f89130636151c0c185770bee16bc31091990c9512dea5a86bf0e02281c4fc92d3120222ac481885d0e0e277c384899f12260c6c037806900da1f6430586070c060b444b089e513e21a0425b85050ec2151c38387010e121f84035806f00d2174491b86570aee4ca40d58501085646ac2508eb6a96b1c0450389f925a623f447486670e0e277c341841b083e2794a5a860313e252be2e894aea96b1c244cf89f90e02281c96988fd11d2199c3428913058e2354a58c7911235244e034806d1226282c3848701133e281c4fc94a9a5a6240c42e94a8a9571afc36086cd0342500c5084cf78836107c4f285d12589244e4898a1119ee281c38287032956267c4fc89df10ae08cc36788e9269e1a2ca5881a099ef52b447d89091226284467b81a10f661c4c3a194b38d7e1f3267bd4ad11f624243888cf6a963107c8cd89e4a95b01bc0368ef6a95701a403694aa922752b4369806f00d201b43cf8ef7140e1c14381899f13f2277c11982cd10ae217449188e912261f1ca0587470b5e106c20f850b13ca27c4a57c54712a552b6369806900da240c47d885d12121d0c3898a0729571c144cf89f9295308cc16654a78b9a1692a52c6c504664d3aa51c30704c1528601380130489527e10c825ea93b0e2451c549b8f0e1ae2a4cc789071d525e1a183c48883100c2205495a4ca05d2128c0e10139085610a8250a927011c09d5491883e4daaa47c3d507ae2ed2a46c6150af1522e9a786850cce34e2a44c3c905aa452aa43cd63083e34f2a42c68b29071dd43a1525781ea06440659256a54b036c9525481961a2c5420f8b0ea8ff086c121547d8a8e17daa3dc1e1096951e63c5840f28ef19dc01648018f3e20043f354758c0216dc8fe5473880a1294245547187920fca8acc22122b1495e0e19257253551be3818679092e1bda397c72f160e08d458a472f846208cc59543878d761acc1c387b902a91cb639680c30e5d51b615282eaa8d70c1c12e5469808a025aa33d46714fe16d453d54678b6e16cc54f54658c3e06f2a31c61b0af951863bd87770b591d2605e80bb0e921ccaa2fc1ad0131517638f86baa8b7065c03fc0cb00fd3b66034806f1db151663de8392a8af448430f857ca8ab1c5434b54538f0616b29c7c7bd271d3a1638487e29c533a142558e28800b226444b882b1032) (q (ReplayFast.packedGroup 6 0x241630091b48d23184c9b6468180a22412265c3cd15f112de3789160895b0c3488d42fb84de1f6425b87e100d601a403687090e021c1c265860b0d22256c17d8eb1095a128427782410be226e476744ad85f61c243808707096e09bc3ec84cb0c161a444ad86030fc21f74034806d0056005c20682471dbe3b3c2568ee50eaa3bac3408531157d0bee38487010e0e12dc13787d90996182c348895b00d601b417d84f9094217c400b840d1f564cd42568fb092b71f8450582df135e13e425085f10056105c2098aae8d2301a4036898b12b6268c4bf44cb8e0e1ce44d58a6685f71c24380870705be09bc25b87e100d601b44de82fb016213bc9c8809d0136010c56b8fa5207640e40d6863b0cba264217dc7e1096e09bc38487010e0e26f416f806d0942154c0158017081a1a442fb84cb266a0bec81a90390cba12b431d8a629323298c3038a808d2301b40358fb5002e103499a82fb2106425432e8ffb095a191453142e58e121c0438382df05ca02c4738809c85cb1c24380870705be12847388017013d0b7e4e28a0b013509be137870105ca2b7425b8705138e08e416f44cb8086091a16fc06900da271c1e982d110ba1e543ed426f85ca12dc3ca826f09961a4416f806900da01bc77182dd15ba08d47694967840a0ff2348c26f099601a40378709096e1a441208ed28d231c244de44cb896e0b943ca896709960b7a2e2c4a10a8e10342be44cb896e0b94348896704de171425187e100d201b426589af152613bc4c889b980d201b4772806b1d623ba41ae8e9703563afc32e8643137208e455f4a9384de01b403487e1096e1714251869105ca259c26589af094200ac00b8ddc935f01ac03491591066030c27d84f705620acc11481830bee3abc75d8eb50f022a4a419c4a10056105441982b4899712dc17289672982132c137806900da12dc1728967048226ba6eec247135f26f4767499184823b3a265c4b705ca259c26585c509461f843ee806f00d201b48ac89af0a0a1d2c3aa84ef0972128445184131321282e00a801713670ac406184a0935f12dc172896722b2132c2e284a31366030c18884a1082626ba4d9d1590b8a128c158802b094213ec27b89af936601bc03687570d7626ba4d9c06f00da1d8436b89af8342377435b49918d7623540d086b78cda1ba2137c4b705ca1a444c8826e85bf271c1e989b284df09bc07087e101ba197406f84cb05be01bc034806d0d6e423c8468ff70c8626e45368abe93474b4c11c8a0a8d6f02bc8ac82b104361ada137c2df0b8a128c04d804300de01b413789bd206d09be251809b008600e400a915905620c144de806f207e3934137902885cf060c2fc42df8fc21f74037806d0e120b9c16f8add046a40da4c8c4b705ca1a4426585c509461f8476c80b101c212840158017081a10542fb8991138a027c0d8857d096e1714251809f1ce2532412389a293231e54384808913220f544d74ed98b8a128c3f089672722027404d8015002e010c56b84a1018613bc1588e712992268a738c7e11c77060c523c5f70f120f224d1c5c50fc201ac03689a3137a3e9481d9039035a19747f68643157e107c54049bd846a08c44de49a380d601bc034806d09763eac45188ad030621dc42e8af9148d259e2658795134626ba265c5c50fc201bc034806d09960f4c4b34af980d601b496d4ad780824c72538c7e125d9271605780b1056200ac250469185ca12dc2e287e100de01a403689a30d22132c4b3cad704720b4442d88ab0976106c20f8a71151d1a4625b82e513461714251879500de01a403689af15f21a4477189c5045a010c04f87db25e2259a4e2c06d00de40dc0348ee30f2a17144d784a31c76027c02089c49c7701bc036806b1f5e01a477181b1138b0d74793469195f212dc17289c50f2a268c4d7806f00d2456434880af0562086c35b875701be3c0476c826b1da51ade03780691de2036c71d4691896e1e5417289a3135e456457c89c51ce21a4412092c48d2301ac034806f1d6e07848ac8ed90eae1d341828f011e060ac4348801d0452068491784fd0d6d4b16034806f1de33b4c76c82651de13ea62808311018939c68ac85c50946026c00a803900860ac41828e3b80de38ec7388e4d04de40fa738c26504d239c271dd02920a209e472f4af9896e0b943ca85c5134626bc251806b00d201b427c84a10056005c20b84130be2091c5578eb11f4a026c99d80db1f5209e471d4ac78cda2aa2557c06b00d2456415a82b1015e0c3c188809b078a3aec75a8eaf0f062a4e34a86bd034127163ca89a3135e271c4d9c91500d201b442c823105a126be3848add25fa4b4a4d1c3d507a6132c4b389910e12256a4b3c5c50fc201bc0348967137a4b4c48088ab0976106c20f86ed135d259e2e287e100de01a43848add25a6240445584bb0836107c54986ed8a8e04b42be44cb95f21c244e242e5896e17143f0806b00de01b44b394bf0c421bb44d188a31152443c46e89b307a6530ca6289c503060b94563850b0c9a07a40dc82df0112023c7d78fb109f2132a172c6210fc218ac1048aaf03721ea417287eb07b247c24d9c9a31152531a4d3c50b0c91268e4b3806b00de17143ca87e100d24b5425c8ac70a0a177c33081e90412530c4c587db10760692376d4bf096e5344382862112ce1f841e683d32986) (ReplayFast.packedGroup 6 0x372e3ca83d50236372c55488210b6e1dbc98454d38cca1b049dd54d1866a0f12a65c8fb299324243a054c78f4e1c543f354c592b61d0c1328698a97f52fc6b254c387e20e32a60c7b30d6552fe38a8d5ea96b07ec1fd54ab8e261c6c6c954958e261c6c6b05473a8e60312793c7131e4d51ce1f583f8a8db15443c5545587323072a29c39919454bf633392fd0d05511e14e80c524be075ca2983c4a71f19743f1925f271d205606c8814a8370e6458f53c998464f161cc8c7ea71f1df41e2439385360e4a99ac5b70add4cc6a4a817285374cd4248849500ee080414d52db879a4b6a8dacd0312b633fa14dd1b5012a1844916829b037146d600e80bb056d0a6e0c0817d271e0a6c182933123694e3e15b80c504364e1619582f0a6db1e5c3f153358c22060c89185f6a663011c17852fda6861ba2978c61125cb060c68052e195d21ada966c71329a52bde7758af726290e4e1c98dbea49b230449493dca447488c35e51b5856e02ec0165161918604f42c950958a4a420e2ee86569ff716bc8bc4fed88de135a781c015056d37ae38991109b973bac4f88da49b93012c26b4dbf8c22340697b85f699d725148f74af78e2631ca4c7d1ef18bd24ce77b8713101723dc4a287e88fcb31a45978c5318be33d40cc8a2e8727202c1b7c36f1266372c6df861109120a340bb92a11bce124468080771b923fb476c87e30efa1ddc1c987e492eb2e7c08d8d688fcb1e5c3f283cd07aa3c0a3f2c79512ea3bac8da87e502363fea4bac79522c21f9408d92e519d51f966f48ddf0fca37aa197c0ab011a0cbc0164933877e18443f1877707820dbc2f98491051a01dc24482112072003c02c805b00ba36fc1c985ad1f5e3b643cb87951f5624cc1ea898912fa263c4ca897512ca199c77b879f0a7a0cdc574c8f911f924ce02d87790eee017435e87951266425457b8ae902361c546f54faf8a560cb46d74ded8f1e1e4c62b4dd58e2a4dda680cdc90a5619740ea818b004e006c15b922f06221d7a3c6c1d501890dbe03b84910f1a37247f685f30c220a3424487e30efa0dbc6ea83f8925b0cb43af478d8be618442488495051a01dc244818907820efc15087e306de40e4016852d011a197426b80e712590dbe3bb87970f1a016402d805d13ee281450789e3072616b4333879f13a627a4374853d11fa23e41b8836f1bd90cbe297832f12db135c496c04b05e1202e496880b09120a340bb8faf169e25b43ca92e51a012d3e1e683d5169d40de1cb8cb69fef36641cb8cba92db1e5477592e519f9202e4968611051a12243f1878d101631346a68b6d21063542405c3bf125a124403b84a3057225b425f924d02ee003c026805700b601744f78979206e36fc08d880a92db0a841df8189125a3fdc308849500ee128c15c84d712da10c4016496d82ee003c026805700b627bc4bc90371b7e046c4b646938d26200276fc5b51dbd4b161e683d516a94a6e59883d1186d4a1e96693be95b74d0c34249339dd624544998adaa49b14a481c520992421f1a903c11b173946d69728b50a2c34b945aa511b848a0bc2519cafd072e28ca84ac97d1dd62622847cc4f18a642363c88eeaa1070f547754de1872e3572496c92d1bc140fe1cb8b3ea0770c443ae4ebf865a0fe26f0c077092237247f68de09bcf088418682b69bc337241fc8305056e00746ead22f03aa0fea6e7c4610d7a1b726e5c01500260adc05f818a9b9302bc05682b7004e062a6e1c397194d36fe07e813a9b6b0e5c5a14db387b633d26d8c3890f7d36be75f893a9b5b2ddc1cb8b38925b3fdc2f98611092212541468077057206241e083bf05421f8c4969039005a14a421884d6925b1ddc3cb84890946003c02c805b00ba04ec1c985ad1b5a141425f892d1b66017402d8057009a1e5c6d8880b023626541cb8964901737a46ef8de11bb2378c6d781d3006a0c0427480c9101536c602d80591b9236f46df8dc302360dec4b2492d93c627dc6ee8a0513d2199c3748623125a24026d6c05d00b6016402b804d0f2e128c26b841b207636b44b68db1023636ce54c8397143536c602d805900ae243c4b28db51b660dec6d8496d9bd2379c6ef8dd91b5e137c06781d3060225b26d6cdc91b5a36f46e58dcf1baa36fc6e181d301a613a4078858f0602217a81dc79713c627dc6ee8a0513d2199c374853d1beb37d447e4ff7892202347fb4faf985e31945948faf18d140e614e8187018940de4f789791dd229fa7fbc2d71fed40d61ed91e9205348243f44ffb8f2a246c97288d51dee33b27fbc07707f23fb6187937903be006c0624faf8f22199c1e88aa89f572a344b889e307aa1e547758a849e4f1c6c63c4f0396b20e5c59a4ef1879a4b92775c66715513ba63c983d502364f2276fc7150c46200276cc3110e653b4e3b18ebf8ebe3abe18886d70e6d3a5e61883d1165539363338c749bbb16dc2d88c62969b0e646114af9986a0f445974a4d8c1629322cbc1e50b2d2b5e0e3920695971b049984abf8fba4f12557c7a728a91096202842491c715344714a9380d2506a540c7a91699299e279938494c7170c9c749c78e0a51b24e2c611159526f6067924c9373073c94d493b8e0e24ea4d7c0cf250d24662738918921f00bc48749ab8c2a4b82173c61305cd268e30794b49323136ca39497f8c3e511a4adc6c1269d))) (q (ReplayFast.packedGroup 6 0x2db2a93c6050c16344a5afc6070c0218245af551daa4e5472a95c0430131549e14d85ff00ee0a8419687e313161dec25085f7003e005c1df903907fa037495882f0aa4b2ddc3058d1caa4734643058b72aa434f5c1b0551b91da23bc43488c12a360d8235bc6c3277d0a6e14d86b72a3b0cb44c582eb05da1284021802b0489546e3b9856ca8e705dc77453359262230499a544781c20262a13c5050d7e1d6a9efc68322324f72970c8c10add4716a48911b955612ea7d5c6d70d753c8e99093de9e3731046218e9d8e360dba6dacf1b1e46064474e498b89de13ec3af47e58aaa06242fb46b7865a36d4244828d053625b44c58fab0d6e1f94196911b1ace27746e1511b8f2a0cb414e828d151e25b403b84891dd64b0c1ea88f716ee25143cf951f16e21b5c49f87630eba2db427785350e1e128406290390fce10541f5862307fa511c5b5498b865a262c6dad1750db6546a4c5c6b70fca0cb4146829b12da122488d898b173a27746da4b7f8b5e16cca938b7e93171adc14d896d065a1f942448a8f051a446c8e2841f0f2a0f5408d89dd10ca262c668833712620d84455952093171e5420f83d502360e5ca928931199223042b7856d0b5e262c29d94eea38b34fc4ee83971935446e3ca8eeb25860f5447e890111d222aca918ffb96d227746f0c397166d1ade3f2832d0d6e27741ca8cc293ef1ed47fd46b78fca1e54196828d05362a3c4b684890d6e2dbc1ea89dd15524c545638ca30cc61c3c6ab94c11bc11ade3f28795065a0a8414e828d053625b424489f726da17aca1391750d6e446c1ea8b3f171e0cdc970853d22f62dea35bcc971a661eac35b49f78fca0cb4150828d053625b44fb911b07aa2e544ee903ea2371e54196848912624c54455870f125a141427784b9094201e400b911a93ef34dc4ee8397192d27761f383f88d6f0a3438d86b711ee2514a3947e5865a0a8414e828d053612248e289f70fca314c96188f7128a277462b936d0bd6509ca8e870f0e361d7436a8c50aa3b30643d59473aa3a1fa24eec489051a314c96188f7128a278c196829d151e01dc3cf951f18a21b5c49f87630eba313427785350e1e128406290390fce10541f5862307fa511c62547e585362a3c4b689dd165e3114a398c7f26da183419683f907b245ec3f2552989de1282a39c41f140a12243cf952518ee51cc2d785b318be549e2a694eea8e70cb42448ed3124251cc3e34ed3914a22ec7695525865a1994361868311ca23b41fc910f11560f6425993770a0a1c3c49649dd865a0a3424492c311fa240447488ab13ba548e20f94912a4312ec116807905e12776244828d258623dc4a2832d053a2774624951f22ea310a4eec489258623dc4a2890111be547c62189dd00ee1b5c49f8763187e141427785350b6e031432783eb2431547e38d951e93ef0cb414e89f72a4151ce35f876325d60fe427780e924bd27de4fb80770dae1d8c277853528e55486638828d091231bc38d86b711ee2514a8fd3772a3b0f641fc551b8ec61d74277923ea38b0cb48478793238a4234622841f126222ac25984bb0a0a01e43b182f10d7e08b48a151c58f260cb46389519262a1c3c8e2551998e22b1c63755179a7e16dc69655158b5e16d4a868d50a9831b54a6055138b5e544636d912caa1f36242d88d74931716bc4c5950d8c1a14c432b54d9a66615ba9e9cd8f0b6235ea6e5cdcb0d7e4f826facb2316562c9c20f92c30a7a16cc6fa52fd96462cac20f92fca5d31e4c77593151552238462d870f0e361da449085b318de53643e34ed38ade067c25d4dcba62a2aa4775870f0cc619b46378dbf8f721aca6b7c34926ad2bde3688c7095bb188c9af4a8f882613dc2504a4f8bee27663c483c4931716dc2d98d6f1dd635aa01fc47d007e12124b6c61325c925ae2d98b7892c31e7c3d38da092af16cc6b7429b85360e4a4a8c6d1129b199c4a5d1410d090e4e308849100ee1f8c19693550ef61df417582ed0bee0f0c049818707d2031400e824486df199c9e9429b853618441c9836f129a0a3424489510a4e252a4a6c06b00d22be4503898b151e293c97992e90995252e308836f07260a34244894b129a25464ab936d12a1255e3ca89571dd627c456e495787aa0f344b5495192c22bdc1e889d8929b01ac0348a0713163ba4547494b89220cb4769436f92960dbc6df494b9b7e0e4c4a686110fc61e5c1df8491051a01dc244950d129640e407480eb07f925366df81890c22124424a82a107260a3403b848926da543c4a5802d2072024c195896c9297255c4a689511f56372c4a5550f9b7e54361df8ebeaa171ee435e5509930619228a7c64b229e1f1a97fc61b086a4bfaa83c8fd11d24a5257bcaf7211a1e3c63a55058f1e1e4463a4ab39592188c55955038f1e1e5450755018bb24672a7fc2090a4a49b2a7ec6d90d7553ee00b8244a9f3153c01654f78ade159c1ae855c870f36242d785b31ad61ee42d185a50dae1e142a88151070d53d60a994a6a9e7043c91654f191aa241a962c46f0cad2be69628af8a9df1ee42d154ed8f6a168a970c66d0f4e4b82a75c2670d3153a62b694e7918223b2a72c5510059538e36393bea9c31afc9ee54df8e2a1b1c88854dd8ee615a2a6dc6cd0e85509e1f39426a9b31afc35954d787b21fa2a6ac5af0b454c2645e835b0ad1) (q (ReplayFast.packedGroup 6 0x1b546f4d4c10eb62aa620b952893eb1e4c1ea8931118222ac3ed88691076046c2448397155218342f583c707920f641a489f5158e325c65b91dd00fa12e432181a893eb1e4c4fa4aa98f260f543ed886902360e5c49888c109122aa456392d7192e372e523807d28e52ba62d985b71ad52b1e3c98239129a0d843b987c50ad12aa63c983d5072e4b5c4facbc11772107620f8aa8823319b438d86e282270654547829b0912044c4fa85eb078e0f241ec87830f0e0d243c98ac70cce046420f8aa907ae523c5d087ab083a1c3c38d94c1175d2b1e63a8bad183e0f5c9c687ab11c231bc4a093b529812aa6333893110420dbc45588e90e1e12cca13868293eb044c14d82930f26122449888ab26da31d46248bb5083e01f425d4293a6da523a147c6d50f99044e0ca8a8f05361224089860d0bd60f1c1e483d90f061e1c14986670232107c41983d717561e7c14785b709663b4c9ef850512820e1e35f93b50eb50a4e3c98bad18ca1e7c1eb85b711c24e349f0894118de1afc3f4870f0d65044e0ca8a8f053612241c387e3148e1df40bb83c307b20a4c089493f8a621d6a149c66707b21de43bb8119083e20cc1eb879f051e12cc2828293083b46c43f442938e1e1c6c3ad86d7175d0a3e25888a682331e4c5d283d71e360dbc387921e822701b43c98c41175a27d43cf83d7051e0a4c03e91df0fb624c4470883b115625040d281a7097612e43f481c701ae0464089841d09c246fa419c41f0cce1e4c41084b191d21b4434143878fc64bc43bd87770ef20f5c3c992e929aa372a0cac29b09120a340ca85ff070e24fc41989b309622dca4d9c2df155112c63ec8b0f16b62dbc11c92c311fa240c474885d26d612c4168493f8fb2063430595272a462f6461d8d150cce4b0c11c88fd120623a442e868505961afc18d893e870f06542ff936d0c0e18244d9838725ca2d924d9d2e516d10e1e244828d05360b7c0ca85ff0c0e180430489b32586240c42e83870fb21f044b68ffb161a0c6c7a449b396c237cc6944387964637cc61f419585360b7c0ca8387106626cc5b986131553060c9f449b3851a12244b68b0f16de0f4c84648338536282c16f8a8f164a184c41981830372126c27781bb086e058c0b2847e870f065414d828d15521e541ea89b30f2a45641468a8f09120e1a554c48905360a340ca830093672fb468c89b31ab10e1e1ea908d158e4c546ab870f1f550c065d383d7211d065614d9159051a2a3c2448793032a25b41808387173a2cbc58c8b6517220f4c11c841f126224548a188c111d61afca7b85af22590e1e4b6838715d21e4c55492c3211a23f41e988e9161a378e397949095532c541e98aa9262a2b1c331870f29822e3a574cb69172a2ba458e4a4f91d252421c3c79316462c1c595841f258623f448088e91156524425d82c91f5d0c064b681950f260a6c8ac828d151e12241808b2f16322d945c883d30472107c3ed89312286217445586bf059612cc18d85050ec50c06146848906020e1c2f586131bbe40fc84683d312e30e5c58443878f261f8c3bd87770ef217dc0c18387211a4b0c1e988fd290223a494a86bf0d861ae458b4387962a0f4c563931523f62e3a180c28d0602184c6fa8b2b25fa1afc3618b2d0d761ee425b86b886031f8c3bd87770ef217dc0c18b2b25fa1afc36186b91659065614d897114160b7c8ac828d151e063409d8301032a0e1c08d83d50f2612245278e9b26da17ac6ef8dd9083e24c446095130add37665f08c9b047236f619b928a870f0a34244811b07aa1e4c775893115524c5446086630ede19b438785690b5e0e1c3068dbd29824cb4a874dbd9f5636821c3d36d0fc6303469b807d1b79065624483930f262a3c244838709120f5ca478bad174a4db4961841f0c1a17ac47e8901175622f445584bb096606540cf8f190c7e15ba1c3d31515523bac38786632a32530463a4301a2b20a34547848920720e1c08d83d50f260b7c8ac8a8f09123a6c180860d0bd6376420f83971bbe4cd465d4ddf86920f9c1e24dd98f821e4ca8b93e1072e1b0c64d8d3907ce1eec4f5430187aa0e7c3f1877b1bc637646f48dbd0bee1f6c02a84e900d205dc1df883b0346377c1cb81c701960c049554e9b981634d403e87db12623a6c6de883b11561f8c0d484b90c1a190c6c5438782360f5414687931dd624c4554931511821dbc336870f0ad216bc2db950d070d40e681c839397620f5c1c95039a5e20f5c81c538f80fa107c99c92c2a5e32eb45d2841f258623f447486d1252940e63c9931515523bac38786632a32542c35d8c5b0d7e16cc9f04df3830637ca7d7d31515523bac38786631656546430981830d7a1e042fb4ae98cce107c961823926861a22527cc111a7e368c4d9c23900fa277a1c9c793072525c6013802913650e4e5d88c71188a107c03e832f926222ac25d429baa3a0e4ca8e8491092a0a6c2ff87e500ee0a7415092f1065e54b4574860512e2031481c83eb149d2ba6a96951d00ee0a6c2ff87e5092a0a8419784910faa4e3c7d78ae8a71f4db454c8d55207214ac9c74ae9853a0a342488077091229fc6268d510f3e031481c8a4f0bee0fc429d8ca1066e35343338ae9258554b6a8e8077053617fc3f2849505420cbc24892f10c0218243f1877b0bee40e47d7897896bf2d7ca938b5b0c06) (ReplayFast.packedGroup 6 0x25b45955185a5ae0f9c8bf508f8cce4dac342841b0d7e135c3ad876300f21c3c18d86e30ad60b4a6dec6670527239447588d5124e1b8c38794e10eb50a3e0898491053601dc147829302360f5430487930c22423c8c291fb243e08e49b68dbd19a1487e9b68c10a3f74db46d1508f8c2246143f1877b0efa17dc519c1870f8228cc8b283ff07f2082c769c3e926d12b8ea6e8360933b1ef40a985a684231f8c108877d03fe4594062875f07d22672149c29b02260a3c1ea86090f2612241498ed315c60f5430487930912245447b8395198e04648ba8cc0a10714ac32e4ae389122b8c1ea87930c123b4e48a88f706de1c3c769823921062532769d08f083a3b4a571c11b07aa18243c98611092201dc3ed883b1bbe0f9c9b68177030e2b8c0d1916524310a4e14d8113051e046c1ea86090f26124403b8489052647ec1b78821122a1c3c8b388bd11ee0e5c5638119083a2f0a8fdc11b07aa18243c986110fc61dec2fb8177030e1f6c41d83970346289c0f48dafa2ca0ffa149c29b230a044a147c49100ee0a4c5d883d7051e308c3d586090f2623844a08a050c22149c3f1877b0efa17dc0c391650ebe36bc38794d707850a3e63886090f260f5c41088e9124647ec63f87b7294a0a3c63b51fb940a47ec36b893b1bbe061c8b251fb98ee1adc2d988e318bd0a4e8c28293243d267618883c2852718243c986110912267414991fb06dd267633386090c22124403b848925160f5c3f1899d0ef617dc0c3916525561b8c47b89452a3e2ebc36b893aa5571c3c20e91c2a5171e4c308848906de20843878923083a4a2c2d785b71bd214ac32b528b8d6e49061cc8c20a43f122430487930c222eb460f83d70f561f8c3be88e1122a250447b811918de107438786e726a21fa28fdc70f083a1c3c847871b18f546fe3dc91b188a2168a8c2c61122e5446e96b83e7223545fe8ac89eaa2e74b5c1f387e3223745643bb89ea883b149c20e508f8a4e4612841c6bf0a4e1d6a81cc54d0b4537a638d8c669b5b12ec5558688865f01f41974aa98a0a0656387875a822706545e28de902262aa459285ff25ae4db46d64de982260654554860b187617fc6f4936d1a3937a696b8f4895532f14303860916462f1430486070bfe2aa49b68b689553182430392d71bc1044e0ca8bc50536044c5548b25161e2dbc2448b730f2a0f4c48a88f702322dc441088e9151e199c11c836f0d0a1c3c35f86d11bd22dda554c29b02262aa45f68d1900fa314c0ca84891ab208e43ca83d30fb624c442e88ab05a612e418d85052072359c36d8762a0734b5c6e14ffb974e31446f68e3b87ae27d2554c113032a0a6c5544be191d252cc3424aa989122a3c5f08e3b0f2a0f543ed891510ba23dc08c8aa925ae3fec11c836f129a1c3c35f875b0eba13bc18d84a105a600ac03e91ff0d76345a7fdcd5d1e3345d46ab4dd989720b4c2828dd895532a3c2448be917e22fac1b787b30daa1c3c3ad8aa90d6538ee5d38c3b189e315c1eb807d0f220dbc498870f0e3622ac62884b90daa45fa5f0c78f17c20f543ed893110ba22ac78c92d71e9201f425c85051c763ebe1cb8ca29e930e5c6494e3b84720dbc4a682d30e1e38ea78cd2d71d370e5c5dd4e3b8d7e376618d876097c31e3c5d38c3b189e0f5c03e836f12621c3c38d88ab18a212e4282841d8dae1d6a089c195178a2a3c14d8113083a2f845b28b1917220f4c11c8b7f883e2dfc5ce87931262208446088e90d121dbc3328567172e16bc8b94b7f8f2624c44109143118223a43618689172e1dbc5bf856697f304645b14be1853606545e28113083a12245fc841d0f262a3c2448be107a6245447b92d71bb20b0c5ca811922ea2e3a6ecc79307a620844748b611d362cdc33382390aba0cdc9204be1961a2c5458e936d0bd64b5c5f083c9078e2c244a0878707b21eac3f4870f0e36530458b4bf9978a2fe41e992d71bc20b0c81f4bf9978a4b5c4b84be191ce378a20ecb07165e2c8c2448b2b083a12245978bf916662f849b686bf0bd60f243c187cc97f32c8c59582c30da22f865918b2b083e199c97e8683058a446a161c41f0f2624c44108eeb115623a425d82c329212f163098e3a82270a6c0ca81131e322a3c2448dd902360f543c98a8f091215bc5e2807d065e368c49888ab118212ec25c841b0a0a1b6c3e5847d1aee16bc29e8568865f1e4c20f832e8adf1e4c5f08c0b1822107c49888c10ade15b42d7853b0a7a53b45fc4dd982360f543c98a45178a01f449888ab072e12ec20f92d719852f1669a92d71bb1291608d83d50f262f84605841f12620e5c4608bc50ade15b42d785b30a7629145fc4f1989120e4a769c119181d37ce69e89f5922a23dc08c41138226065414d89f49b9714c484148ad82360f5425d88a7115a22f441d856d25e614ec0bb85f693eb046c1ea879309121f6c49888e1107622ac4a089f51be6372c30685eb1d360f1c1e4807d083a0f643c18349097206a4a048cc71b1e190c8c34dcb9be60f5408d8dcb1d371e4c48a88f7126223043ed8869151e122408c8df504720dbc4a683610e1e1afc3b983370eb615a427785af094244b420b8d3d193a1eec3594df59a6e45d46994df387aa1e4c48a88f7091237cc20e8c0d023245d4604441d8f2610726f9c91511ee2a3c2448bdd17c60dbc08c870f17be))))) (q (q (q (ReplayFast.packedGroup 6 0x20844a6828d107223048b386bf148e2b1c1b081770ee60cd43b681a30ad20f0c0f485af07b244b432d91df0c8234c217dc60907a61e4c3f28489122a23dc08c8df5072e34cc3738c96845f046c304951b26d5084e18081130e121c1c4198213045e044c38482fb22ea2c72258d2e111d90bee08987090fba511438387e10fca1b9c4b8422f845e0bec18083d50c0e1e4c48a88eb046a524217dc1130e121c1c4198301042651143f087dd0fca1b9c5dc839722ea2f8a117c1130e121c1c419830104261f84a2287dd0fca1b9c5e0839722ea3032109c2fb0e12122425889f504262c5c08c88fd11d2378a109c41f0c0e1c243f0839f0912046c1ea88ad00f6107c303879306de245477589310e3a1c6c47588c1138252442b6822f042614fc2a0920093eb1e4c383870917be2c3438d860907aa0dba258c7930e0e1c245ee8b151812181c1ea89f48603044c38487071066122418084b114662a145bc8607083e0b0c16492c3058a0b048e242c9883e181c47e890111d222aca4882c909752de62448a330e0e2c8c30483d716f245d46244b798f2625461198950950b0e648ba8c7494672a145bc8a33165a04645e2c8fd11d252925bcc7930e0e2c8c30483d71e352a163c98707188231bc59586071c7512c618081130e121c1c419848909622a1460b8c1f163e28ce3038a32950b044c38487070fc21f94a2287dd0dcd28ce1eb82c28dcf1eec03b8ddf25ae17cc50593891ade00b2258c30102261c24383883309121b9c60b8c1f18422c7c303841f14660462180c1130e121c1c2448bad174a0c0420f87ab135a1b5c2589403176912c6089870909121c1c5d68ba50cce0db420f8a850e1e1b8c25888fc950b1c245d687070cce1b5c54794450fc21aec8ac8a470be6061c542876109de128420b86b30f060f0c29a8ed2950b1c245d68707174a107c3ee832928321ee43688ba90b664f7a4d6c709175a199c8e18baf0dc623f447b88e9128a1a0c35f86c3176a26b43e58bab175226ce31187e690671f844d98e708dcf044c383870909120d245428ddf25ae0f9c0c1828d22b21b9c47e88e916f22f14a528c43165a31ec30383d710652f163db838a96f31e4c3838c411656181c1eb9518951b181c48a4a858e0e377c96b8183051a1c6c6218c6f165a181c9c74a3380fa4ce24d6c7e11b951bbe30382c286031c1c38487dd09122eb45d28ba1083e0d2418087bb0dae1b5427d86ef094210543c546d58e0e2a3c38486bb22b24b5a180c709175a199c8e18baf0dc623f447486c50d050a6e3008b3c851f1e8461042118b6e319a089c211051e044c308829b09120c04295865725ca16bc5878b73164a2dbc1e982390cce423c47288eb11aa249c08c86e316e21c3c3ad86bf0daa4f745bb4301822618449b6848902261844147821106021844972839b16ed0c066298b25189e31340c18691178a17dc625828d0f124b0c1e288f707b233aa108c28f02261844248829b0602425429586570b5e197403b8a3307aa26b4542823916f22a341084b798a5601dc2448667211e239447588d5124e1b8c387875b0ebe1afc9ee8a9925152a16295865d150a08424d6c52b0cba26b41084a338a5619744f182108603044c308936d060126765f48e9d17d50c0614d81130c220a3c18083d5133a18146aa87e30eee46141cb8ca0933b1e54308849100ee12246de8fed133a2de46b3499d8b5e18442488077091245cca8a87e31a8e1dec3be85d3133a28ca8b9c795122a23dc08c917304721f144a651738b5e355c6a687e30b6a1dec3bb91b11a853fb63ca8fed1ab225f46b34fed8f2a1844248807709120e6c5bccd5d153208e4775836f129a0a343878b79148d36f65f48bf11b7a25f2180c4890536044c1478611092201dc5d389e318a6313c6268ded07ae1f8c30283010ef61df41b7828d0bee0f0c387818707d245948bb80c49b7b16bc5f48bed17e22f9c1b785b50e362f945f5854d237d2626907876292bf188c8ef46b78f760e3a149c5f30f150a3e14781130c220a6c1498dbd0a56195c97286b712be26241e9823922e614ac2448667211e239447788d510ba1b8c387875b0ebe0c6c16980791fd947ee3c9939a9b7b0a4c14781130c220a6c6de92e522e74db45ce4dbd8c224b9430886b70922257c4c483d304724db43c98077091226545c687e30c021dec1b7894d0bee1c3c5bcc6bf030e45943ae4989a6da2c724afd36d16651ade972936d17290a4e14781130c22124414d807712be0a4c35b852b0cba4b944c482108d6f184435b92e50f262e2458c86010b6e0f4c4bec6d127c11ade4b68b908527257c14781130c22124414d80770d6e14ac32b92e50b5e25f45bc86670a5612248b9897104720a4c847497d8a5619744be82108d6f257c14781130c220a6c97286111b7a1adc5bcc3d30fc61ddc8c289708d6f184435b85af0b6616dc5bc854d133a446a35bc48922e61adc300911b872e2cf235bc793122a20841b788eb12461c3c35b91fb0472446a8fdc41d162d446e293908e9b7b4b943f1911b207d257e14781130c22257c9728b2e92bf0a3c089861109220a6c90f852b0cae19742d7896d23f601dc244895f1b7a4a2e0ff9164a43f184497291fb0c22124403b848912be2ca43f185b70ef617dc0c391650a4e36f63338dbd0ec61afc3978684a3f7) (q (ReplayFast.packedGroup 6 0xf5c6fa44b38f32183c3f18709134612cc1ea83d3163112ce3ca860f0a8e17dc3cc87e30e1205dc4d18489073634fc5ce8c1119d637d20d1c931107222ac0d1864709650bee08982fb0baf175ca884dcba2ce34d63b8836093eb0f4c58e49ada2fe0f0a4a8c7bb0cee1e2a3f2c72f0f061af44fa915906260f1a397c3c9078a0c3c15846e787aa0f4c58a46d58f321c1c93c45418f0e0f0a17dc1130f3212242a3860f134617dc0bb87e30e121c1c2a082fb2a0a2ccc6248bb5291e182c6fa42fb8a82044c2a3860f0f321f8c3838709134612243ca82fb163a2e541e982390cce1b546758821211a1a24146833725ae2d1a36ac7990c1e0e4e78c87e285f71e542a081130a8e183c3cc87e30e1212241ea86d50e5e199c17d8821211a0a3496b8bc9066e08d434442fb8226150430787e50f321f8c38487070e5e1b541ea8795288a122411c83930cce1e5430785470f3212244108df30d121b9c17d4689a2ce23a41b08dd90d111cbe36a83d50f2a151c30787990fc61c1c3848489181a34dc03e85d90aee245420d932a8dab1e6430787e30e0e268c78c8cea8a83044c2a3860f0f321f8c3838a8f0e12268c244878f1bc20e6c4a88b2b160e15045968f1916521cbc36886d48e5f16bc2da94ef164d1506397854092a30e6c4a881130f32183c3f187090e0e12242a385f702ee37846e589ad288a1f943738aa987322e824d6c79f0e1226b45d7841b1a6a2aa24a8c4890226151c30785f702ee1e643f187090e0e37846e5878f07ae25426e5c78f175a372c62083d71bc50e4e1ea89150cce084c03e82390d7e0e4a6f1c9150fb622a441d8de29bc3044c30787990fc61c1c4d18de11e322f126f0c1130c1e1e643f18f191d3a044c30787990fc61c1ca2287090fca268c2448bf91da61b9c6f0860322353b4e78d860316263b4c5c34f1b96c62c34769c2390a813a76089860f0f321f8c38394450e121f944d18e9d0a8e3b4a78cc53114e13b4e4d5840d094213bc5384e9d97f218143058bdb04721e6424485411a561b9c1cb8c948a831b0c2a081189d3718144ca4e95822639c62a395009c771ee43c54df5926201f441c88ab1bc712ec0d38dd98836043c2be4dcb988201f45d64dbd98da18145994d358b5e15da675cceb16d2180c5c64ceb8c1618146984c0b823236525fccbf90c0618145b04bf99a52182c5c24bdd91fa23d434c4bc5978a30fc3058b28978b180c3028b229773183c2a3804b008e15f25bfc3eb07851b5636a93e0925b1c244964b79a2a24f721e5c34907952aa608c86c3250d2a1608c91af12e1291694a8a33a74e23b2505c201037927d612d86bc93831f9c5548648933b107c8fd49718e361e9c3f348ad872e2efa419c41f26411c766ef90368dab199c9ee892111ce23ec34282c1258515be1cc8c1e84270f4c109453f86ae44721b7c0d723750cbe1e986ee860316dc65b4213847225320d2c4fb0eb5044e10981130e0e1c243f0883306020cbc68c952316e62fb403e8d5904720f4c3ca89151262216441c82d105a60a3418d8a4702ee46640d2432f8602044c38487071066084c1978b6f0e122c3c11c83d30e0e2d6c244839b16ee0dbc301853f16d90dbe333879510420dbc5f0871b0f662dc21c9c859115223dc16984b90dc60c6c282870f0ec10cbe197830107aa1e540898707042612241c9856f04721b5411c83d50e0e347438e853f2a4d1c76333879510420dbc5f0871b0f66345a2b7c3d50f2a1c1c384848917b22fc4305917513390e4e1ea87951a2a3574305891b11aa046478c432f8602084c08983d50f2a1f843f28707288a1c243ee8489065e0e4c11c856f0dab182c03e891506de253442c88a90e1e1afc6ec456f8fca0cbc11c8f4909124b5c373828d1a2e4b0c361854191fa23a49a743938fba1c24a2287070fc21f9419783d50f2a12245ec860b06de267438786d70daa3a6a197c3d50f2a122468a860b1236235408c8d570dce3eba180c1130e121c1c4198213151e12245d38c3b18a62c9462783d70c160c0462b8c4f0f22314c244836f0e3645d462843018f222e9c61d807d0c160f5c3e0879f1ff6238448a8921115212ec25c841b0a0a1b5c23e85af25dd0bee19b8c9c85cb14c494c421382261c1c5478709091220cc10982e517222cbc58c8b6504720f4c3038b7e85cb1c1c38487e10c121e4c17282fb02360f541808239065e2454498882111d623048b383610ee21dcc34285690d7e16bc3e2912d1a7d0cbe1ea8609065d0c061ea811b0c1229142b742fb8c120e4a172c6090f2634d46388c0b00fa046c1ea8ee9122a24c40bb88a9107223042e984b9035235dc28281e9120a19746c5421389120c0410983d305f6181c16182e48a7f1f842f094b885cb044c384870710660b9417d86070602084c1e98793288a1f843ee8489122a23dc08c8b8f0a7e45d45ca453f89120f4c3c9891511ee04645c787e50dce40fa172c2fb0602084c08987090e0e20cc17287e100fa046c30383d30f261f9448a8ee910b205dc523828d22b2282c16782d10276099474a42fb84260c0408987090e0e20cc17d87070fc21f9424485410a7e45d45b4453f89121f7438494450e0e14fc2a0c70716c22d8c5e28bf88a7f1b9c6f042fb8602084c08987090e0e51143f087dd09120bec11c811b0c120f4c3c98eeb1262) (ReplayFast.packedGroup 6 0x23dc310898f27ce4b0a88ec41b0afd3bae775876da6a6060c8a5872f079245643b64eeb85823a762a395428cb316fc32c495fa29606ac1b346ef8dae556a160d5530582363c6068d5d0c021e4c37787890efa1e1c1a1834f069231d41e988e11282331c3d58da30306184c7e385fb0c4225c4a7687e71b423694387894da4e22a3c3f246ef8582554c6c78d5d0f2630343008ae7030654546ef83c50792452c3978c75198e0f648ac876d07a61eac4af8d7a8583554cab09515058236646038c6d0dde1e245688acd0306184c2fd8489065e54fc69846efaaa60b04a8a8c6d2ac2554c603823907a62b446cc87910306377c1e283c922961cbc65f83d922b20cdc3d5894d0eda15946b942c1aaa655843c886010582304433386ef0f121df43c1878706922f24aa98c110cce27440c186132a863f1c2fd8621206e18c42448a85181e3a748b583c706220a348ac82c90d7a304c9388a8e9d3b27444e683d907d2461c062894122be08144528be30372107c03c84ba91f31eac47c46efaaa6274430081830c26377c1e283c922961cbc5e483d922b21db4aa18bfd0dde14ec311911c8edb060c1e4822900560f141f586130d22153431885fb054e457c25046efaa462ff416fc10f1d3a28ba160d5612a2a0b7c1a4877d066a1e2430082c104720f4c3c887db10d20d8408781830c2608040db42c18c02554c613955318fe199c0c186132a863f1c2fd8621206e18c4244876d1892107c16086ee8edb283c509915f24e2031464083e923920b2216fd5612a2a554c16f441d8e0e107216fc6010f22060c6ef83c507b20b7c63f8cd10472253216fc18307920a341e283d90c2618043c8866705be0f4c470954d1dd625043b6848929aa1faa16fc183079245641e283d90e5e452c30993532ad64bc4087820119ea06e463182df24a555ae0c18ddf184e0f24114828d078a0fac309915f054e12442fd82e70ef6188493882c91901465e3de9196aad31c1c26b55678a9e19d471d55658e261b3c15d55638a9e4d5aab0d5532a2a315c1ca8cab1e33060c6ef4a47928647ba4a6c61303061eac19b83d31e32477c1468621148d0b2638994ed235e1b92162c6cd05750af6419892085771e4415e88e11236253448488d50e860aecaa242c185921ba416082c4857b0af448488e711f63c7c1609544aa0f541caa2555f8da25572527c791149d55763e391191e3d259e4b380c4a7eb539ca484dada7ea241a162c2c51b59556e22886ba8acb199c3c8853d0ff22394430936b0aca0d82aacc09128c954fe3098183092a54fc90f54d191d2256a88ec8e112821eac8c3911d07b25342aa3c61d2a8d555e36d87d6aaab1b643e55553a2f6550c3c08874930f261c3f555518e261b3c3f3954fa3b23c7aaa3d3b70f02552a8b8c6bf28053b4e30f954695b7317c6298a2f1da633d2163c7b50b9645c215ec6670e860af41638adb2a89553611c8f18aa9704b42ed8578aa93199c88e480b90165512aa3c70726d9551633386e4aa87184c0c18fc70bf640dc8805141a2824a52aa0c85d11dd54fe09480910375131e26381b8aa7b1dd43a353b3922a199c9d955138306544aa9dc66d0f5e1c44a9cc24f0d3154de21786eca44314649104a4f949e2082a9ac8c3123554ce3c8894caa63539c345552f883e2912a96c3152831549e0588634aa2b060ca8a552399ea2ff2a84d5090c91547e4858742aa3b0d0c57949c191b225044e0551b863e1d0aa8cc54f0f15543e45e950eaa2f122420d84ccaa1f543c2b455158686544e8a59146aa1f043c1b3550d840205ba4e0c7a90c462702a85c623298d542646f8910aa03181c69754f784321ae2a77c6030c0230eaa76c7130f561f9aa71c71329c323844a087e6a9bb180449754d789f21282a6ac62105cd530681f936529c552ce49388f10d31520628286210c9151e61cc8c16a8e714843ad53e98f724fa2a2cc31504b5223610d92008fe31fc44468426a84f11446df54098c42512a9f4c4510d714f860a99458a7bf0c7c16553d1872a32aa892c157224940de0599036a74f13cc24884cca20313e431a50f7a1ee40643219100a737487c1e142a7803a08ac15380c4a71f016402b8170a6a701cc011872ea50f27cc4f79286a67319b438886e4a66b1e943d18c1aa65704e41b3531587b20fda97ec39918494bc639781b703760054102809aa5d30c1406f8332a5cb07740b552e18e262002955c3c5078e01d490f528b80e601d41e35287a43e00b40bf872ea43f0d3c1a8802ca41f01cc03881baa4030c1415851c9851a0f1a8e2c3c3096e1e2a4d2c6031349470e20684a0a3631c4ca25517f8a8a33da8b9c05123914546a8487e6a23719b438d935326ed425631185b52a12512a376c61d0dd9282e0968a0aa11f1c548aa49eb87ce27aa81fc7150d8e1d0281bc0bf03ce45aa7fdc6230b6a20024d6c34913593fb638986e31e931da43f44f1b87ce4b5c3de917e9e331e54410891522ce21641b082d100f24f42769c10f1d3b07a40db4e958db244d26fac70f0e8537ce285807d0971378e8e784809bc300b41a794789bb308e48a14a6b87ce0fea4d1c16507f512ce302860316c90e4e48d82fb8f4e1c543118a6a8227044c3cc860f0726044c2eb81130c1e151c2fb817713460bec3cc84891d2a1f8c38484b3165e31145e28bb12a0a))) (q (ReplayFast.packedGroup 6 0x1cc03a83c8ab07560c6aa86031a39560e30086071a6155d603b9574ab03079c1e25253a4a617e40ddc4f30c69049e0938181037555fe18282b2a73315349cc557da4aa17e2abdc30506161be2abcc305055d26f601a89bcaaef086c15a423f804e08faabac40d005955ce1e983cd17a155c619682f08d5b1394356525d879a4972ab7c30f056d5376a6e8bb4aadb1e7c8fe556b8f120d9a8afc7eb230e457a6f6c7951bd91db63d4876caac3054c8cb930f2abf0c4c12e555ba20217eaaa9c3170e6d553624a84ccaa87184c2aa81812a86535c2fd55438c263bac2fb84a103024512a9fc17d0bed54563dd93530f15544e682862319f5537661c829518fd53563de946ca9931bf439182aea8ef049c01653f7868a0d1c016535386964d4a9b4c1e502e54d9e2a68eeaa6a70d340165309862a097284bd09721720eb47f241ad835a06c40ba52e18c423baa0fbc17d03ee06da966c09527d54a7e0a98388a50f04ac1b552758f120e2a778c7951de146262db8c84a2bf1e9c66650378f7e1e2a7fbc61302fa17ea73ace7505120a141398e589f5f03fc080878a8ac31e7c2b041db83b618d278dc61f253d3bae30985f49d3b1b2c5604de9945a1b2c51c4dd9811206e26e1c3e924e933de0bd83c6981716ac90d83f695b71c14554c6190fc5291e044832b05d9257e4af836493ff003c00f805700ba10dc23f49b78e2645524a6c3d31bb11ba614686e8915b060c2fd47e58f0246723b6c7a71b011ba624486e88a6f1e0c8bc45238a4614dc9b4473f8cce1b8a1c3c79f124225041c387c68e5f0fc49b446918f761ad2263c71326ce4f72103c1370c32081c3c4877d098e1a443f1471d8bbe48da348c619030617eca2286908583043c1604691a72e08247e3862f0c5a36ba263c2070efa04dc30c84c70e1a1f8a263c77d0f1204dc30c82090fc6060c26385fa8d13239ca644207840e060c09b82090c321cbc1e481b9002a4dec1ff45c58f5247d43f345618f521eac65a452d8e7e1d0a28dc7b30bba1b643e8434f8bba4fda103c183078a0fa41f59353026e060c3978207003a0314248862d05cd0cbe292923c854f14b428d80c484270e5c6324137826e554c1098d8f0306545438e8c64842704dc109832f054e3c6c66142a7aaa604dc1098da32a2a0a9a197cf19042604dc66195531b46550c3c49513054f0e5c63842138b8a44fc15383490686084c09b8561026e084c15383490686171434886210f12184c0c185fb0c6240dc905878f069e08041cc8a27065e54fc6d794dd192e142c66245c58b8a0a9e74e82a6865f2f041e98c1e85bf086c8c442a7a6a6084c09b82df0c02180c68a81830eda550c8a583c50e5e0f248af832f1a861dec3c0878507d64564153862324e212446ad82e725c21b1c28084fd0d7e1acc6ab45618b6e0d3a2afc399098b0e6c60f434f9f5e313a16fc76d026e084c19781830c26550c1e28ddf0a760f64a8a82df069e0f4c5f48bf52612291a1a7d1dd072e188c65742df8f3e1e3c6278c5b0c4633d416f91de865f2ba4164c5b51a850b0603c81bc84273bac3c48dc3058104deaa982c906860d2455481371fee31a209bcaa905920d441a783350f12084c30e832f0b5e15e42bb810f026e106c2628cf7136e26ec4ff44c584260b243c4861d065e16bc2bc81370aee2aa41a1834f08564a1a197c55f065e084c30e8aa905920d2419a878903063f1caa185fb0c621314456810f15b5157e4a6832faaa62aa41648349197e1e2419a8667042618741a18c6d180e1eac1e982390d12250c47e8acd15a2060c7e395430bf618843188489098a492ca768c0b0e1e1f946cd42139bd20cbc1608aa905920d2419a92cd04260e5c650855f0ac233da966c2c91bd20b045548349115937a61608aa905920d241a19454865f37a41608aa905920d243be87890306184c7e385fb0c421224456839719420cbc9668c9524e232f26f4c2c1129b2aa41648343069230743d28667069e1e1c3be87890306184c7e385fb0c421224966924b18d61c3c4a68de8a7c704b49f14aa985922aa43c48dc3a27e550a554caa905920d241a182c128ee16dc6e18c52a8ef0b041cd82c906862aa462986010582281450487890306184c2fd953f15ee311415ec2bd27b933de11c83d32a424daa554d477227e2aa256dc23907a60d8443388eb26d6106c67b4aa9a9aa0e6c16494d506920d0c55482c929aa0d241a18adb0b6e548e1cc8c1895b72b6ca6a47e58c3a1df43f1834906a20d3c3c38783026e00b422987e50d660ef40d5875707f95356a3b913f058151de16485c58f12550a262c61d0afa06ec26285c485933a7416453e78f721e2c995c67528ed493e383842f249d0b26160839b05923a763b68e9ca5df254401642c985924bbc5798c68a5df4bbc1648af3189a4cac2d9876d18b14cae1648bab15b64bba978c18307894bbe164955325de31b28fad1f50b254bbe99582c084271e44109511d821e4472162c71305892b6e3cf898f8466557a109c7c504250b263b68e9d1dd6544c0c183c507920e6c0c18ddf0c26550c3bd828d07b21e7caa982c9131e2b6c97892ef0b6a377462542c98c0253bc60c8c4b18a649c4311866705923152978c921123e23ec88792c3232a122431085f8a39316d42db8be4a2d7253c48f498f8f22238448a91dd1282) (q (ReplayFast.packedGroup 6 0x2766112825e93a7086412d47b780ea0c3406246f389c6101c21e42b385660abc11486f68d271bcc76c41a38c1e51f20b6c69302da068c2d780bd017218d402689790736188c3db89d3153e3a723dbc05b00b21eda4e9c62300ba016c49e86bf0d721b2c4fe469382da0e6c4f445718ce64b9a0b6c16d0d262ae20b6c1a3017a02e431a804d12f2016c02c89d3021e276474689ef14720e241c783d90f1233d454c816d0ae217da4f7c10f13de176454c49ef8a1a33d24ecc1a312f2178c51349d3834616bc05e80b90c6a25e402d805900ae05ac0f48693144e08044ca86050c96235c88791ef07b21434a4e46938bc6068e02c8057034605c22c6c899105605020f7c18313b1068e00d800f034604ec02c80571591068e4bc80bd017218d402e805b00b2151c30785f713de3a3434987a90346283c2da90df20e63e1c2c681ef02da274a0d1ce8d0a8e183c2fa84890bee3bb41cd81a315da26520d1ce8d2a0605dc20d8979021e18141ea8a2d233a068c53a4a2d9d1a016c02c90731f0e0ddc0b68a388d273a3455c854713d2183c34985f693df151c05e80b90c6a183c2fb8979009a188c4f493b70d262ae24f1c60311c1269e07885430b251a4e0b6869292b31bcc250416d8172016402b801b11960f9c0b648cb80b601641c448038c06269a34ace85026d05b60c58201025a17640b643e18c3a4f8a026c3e107360132349c397143d0f864bc83e113d202f405c86350c46232c4bc83e113d2188c05e80b90c6a01342da805b00b21a4c8398f530d2a24f43dbc3d90a1a0e244e9469593d216342da87c10d7e27a431185d913de278a349c79d00b21a4c4fe87bb13a607bc29e858d13c617647c346938d2a1a4a0f7c50d232a0ddc8fa404d87c225e40268a0f13d2188c746404d92f228b43db83e1144e02f405c863515322ae4ae3805d00b6016402690731f0e437c566879d0fd61f9c1bd869514721eec578404d92f228b43db83e1144e02f405c863515722a6429e95c712b21e7402c8057009a006c00789ef08de2b343f587e703de236445d8905021e046c4ca820102d507be18186010c92192c27080d7038a029c4458843100607bc0c6811b027638b490a8f2a959b180402c80571282251c45d943c93df180402e805713de25044a388bb11be159cae4864893df1e7402e805b00b21fac3f383d90e1e1aec6d847b787c2178c3db80b900b2015c00d800f13de4cc2516c3e10f2a1e044bc80bd0172016c02c8635145a3a3455c839514720e241ec83e723de295c4a08339079a21e41d98177159a29d430d85f6959b1e7430191de945b289c3db83950b71289e3118ab89197017402d80571d0209c483345b98c46287a286c05b00b2141e1ba83731ea50f863ce897900b2015c3da87bd2a062b345138a0f1472170c89f8173132a07a41ea913f132a18142e193630c4225642ab8581009a49ac53a935f2302477c2dc850d0a0e0f8c1f088cb1031289e56687b52a061ee43de8e9d12f20e5c51685c3227e259430283d51dda106c51386650d864eea74ec39913a52b362e6938f00b2015c00d800f02762b26100817293df27bc0b84ac18b7e50da54fc05b00b21e1c3bf838e94ff0ce43fc469ba65e1a6a511c60f0be927be100813a92f325e45669557159125e600e906b15823a743d0839b073227bc51183412326270c1b3956112f229fc0878a9f28ce182429e87ff8ffe1f1aae7c8e711f64d3ca7ed545045a0a3417553138e120cb43ae5079917650e2835c39b073241ac4f74ac9959227bc1cd8395159a288c741c5e3231d2b267418ac928062b341cc906b94463d5e3dd942c95932b2474186a3285a288c1cc86d915993a0e56480bd01761cd271bc31b07f12b26564805b00b238dc566839b073227bc511834113860e248cb942d28ce0f643dd94df158138dea7e8e8d00ba016c02c8ac10e2a38dc7ab906b0b1e45ec54f4e379d1a188402e805b00b2015c83c82710f6e0e3c71b8e830f12163c9898a9ea98b19944a08943128a239c47a87fd298957361328742a9fb017402d94fcab974b9c1528540a5cf1c1497355c98836141424055c78b02519c54c85b1159957163589308ab8746441224acb8f4e2b2a2e3c7b50b8d1ab631086ac824f184c09355878e02561a78dc0951e350d3e30b834e915b184c456554b8c3a552a927c61b249d271638189c4a5ab180c96a45d38c1a174aa82c7952a094ab63db93828fef01443fb44d1838a4ab2002c0510009133e26887e1099d57065548136ab7f19244c187eaab7b11442e68484ab771e4447055b986560c940624c8d87a232322e3c5c70fa156de22894a6ab6b03a48f355b38baa52329b9c30b26e552e62ea94b8931326243ad493d927a4f72ad8c2f105de0c9415b538581124e12ad7c0bf01821ccaad6c6f9095a1af2ad5c07100ee1352ad4c07300ee17eaa6ad35329a9569e04584d2ab4b036c04d55a3aaea17ea775c6131dd54b9697281b4ab431ef42d4559f8f0e1dfc1c6476d8f3e1db2acec6af0f153bae77585fb25460784062559b8f761ae2accc15102e5565e38f8727056d5656016817f2555205e0a6810c8003000440b55938692465aa8cc7bd2a315646a0e875e925f188c497558fa7163612ac6c219232d562e1a09356ab130a5416545d38c56174aac3c71f0df151b63dc946cab0b) (ReplayFast.packedGroup 6 0x2af43c486210a621ea4ac28a5b052a3b9477184a522da16bc9934ecf8c0e3b3ab28d3d52ca5526e3828730a8431c2c88f5401aca22bd27c7c07700ea508278ec7830f0e1aca789c07d09793af6038807527853a4e7498f12958b3af47c781931e391fd6271940087971afc9ea87d7158a2c12148d323052100661e587f515ce1b1457a80b7016a02cc00c80a900ea01cc35f8a210d9e2c14b2a93bd8f06526a3fac6bf0bc61f4403b80730f021fd47d2c60d0bf50f2e35f943107953b3e6e38a9c87972b9c0088075004601cc36286cf15ea2c14ac38b0107960f646ef93d514b6090c4e8928f04660a54509925d050a21f442c958887972c0403980750796296c008807100464f5412189d1251e4ef41e78a1306720fe418d82952b123e94767885722ce0d84087819327462662b2dc07525ad5956a389654acb3395c3708e6883e306440f85657912e10fab2ad28b2c3d594eb298ae6a64701d40399322aca71b3c58256518d8a2b9ab27c623157a59362a685fcac971c249b65649824a05342e18170ac8f182c47056458052154c95c9233a46617d2b21cb770c022e32b20c6050c022dbab1fc4d709a6106c2448a42ac7b0804096922cac7758e4150939aac7300b40c492aaac6f124431685f4ac6b1c2c19295b9054e124489b5633854a271cb18c2ef01be0262b17d147262e011cafc562d87ae1814470562b883e4a52b14c643038e07cab13c4fb243558961008b94ac2f585c62b56238c422002b10c4930ded587e9ea8290a23344644ad4dd1921e3742b0ec39918c5586e1cc8c1aac3311942d65617883e3122b0ac39b18414f463cb87990f3658549e88c56ac2b0e6c3cc879b2a4551561cd9454957f1df40118075002201c4ac28abf0521584e22685a8ac230a741e151e598ca08cc5d54aab846a08c45ff4967897a2aac34541f580c247940fa4893ab72259a379c8930de5583e104865aac1b0a9496b560b872e313ab04c3d516ed48560699214ac0f56940ba5467a8ce2ae2b02c395199956d639395b4ac071c9c3ae560198ea0e5466355ff86720a541db55fd8f560f6c1e893b8aa9f553c56155fb8e0a19cc37c55f9854a0ab412155f78c361feaa9cc7af2a7157d618d8a2ca5271e6494955f38626469caf8c25b04460d92af7c2331e3d57b67d7802ca8f74ae4a3d85f4abd70f641d85589879e5622af4d3212411579e3c586bd044a0c4c1bf825aabcb010404f55e3868a0d92a6ad4d500594dce2809372aa7b54f434542e789320b9aaf0c50109f24abaac0c1e12b0107360e481c1039a3cfaaefc7e1037157762a287bd02a616a2aedc7990c1e1f8a8fac7a923ea1faaaecc53d0f5247bc31185b123e9575e3f082ecab4b00e4ad255d5809215da8b6d4390a7a45b2ae9c3db06760ec2149c29307915746442839907c9572638282a5078e0f0c3c385f10df956362809436ab0f19ccac3558b8c3a15f2abac6c10e2a1e9c8aa52918a564a42a90c71f255d540e24a8418a4eb1e0493a4fb780da01ac7db438384320e0ca7ec31304b53fb618882b68ecb1d9447b86e31fda1d9c8ed4765928a24543b287e8a0834104142827f04e6408a820d04104ce09dc82a5041a08209b481854cb8c3615fa7cbc7930c122382759ceb30326063c7604eb39d66065c7cb5441a8fa5102a59c231046631d2a4ed49d183e08c45e0549d846a08cc5d0547d8d961b443698d9ea88350f46d286c91b4150f636286cf1b51288651080c4a86f0c5c39953e381ea05029dbc1df077e042a8add38922b53cbe0e28f2ea767101c271843ea4330f6490c534b820e0552926c4ef238548d619d83b2a46707840c54eb180da01ac75851b189c213ac77c50df838648cc09f5073aa4251027a2c3731e8941ae01e824484430884186825aa0cf13dc20984549f0f09049228f538682011c1b344ed89da13843244f2b8e120baa76cc4992571189638b86250fcd3a7618a82609d030c6c3a34e2d8f72114435e4db182a605ca566c4db0a29091e0258246959318149af49d7a7ee00b4091836691a714f42d9924d0ad123461a0958d2ac1233e3c891fd0ed2252a443c1330bb215ea441c7a10e361f9a426c79b2b151fee381936c8d331c4c3448f1e852f1c549a7829711ce1a5e1ec890913ad18e667e83db196d160e2c18ac28c530fb41fc458387b238da272c71512b61dd4a6d44a78ce61ad2245c70f2221102e4c587210ded0ea606283a383f60fbc1fb42fd861e0fca14bcdd523b2256a125c20107ed085e1e888e083a719b4389879f0f1e0e643fd8ac9158646c40e982170e86242448588fb11ea28d437286970d320bf42c3824b052e0a541f283a911050a5e17e81d3081623841d182968817161c27286390c5223441d4c8970de5085e3cf87130cda1fec56191b103a62b241cc878f063e0c74136869911e623d447d890b146a1b9481f84e50c7e085c95b8583081618a446788d3110e22741f2848b0746129c47042178752085c14bc84d052d2b2633687130f3e131c3e3826d296528b633388eb11ee53f4342452d8e261e7c1fd83d9158625143fe852c941f0cb41fe49fda9961b8a4f7c04b2ae927a6261934a8e7723644a086490e761f9a48cc79127650aae155829d026d07560ea818a90a3036491a400381b21b8417f84db00d6000c45089188007214440f80030531)))) (q (q (ReplayFast.packedGroup 6 0xb409195c2acbb0d048cb565786824a3c8c8838b008e4912b2ac6150cc1594e1069298aca3304c603850b17c54dc603b84f926e1593e3c087890719590e194825c97bb04643368bdcac531b0433287410eea1a0aaffc33907aa08e4aff8295295a064c1b049df87ae01f430589dea99710bca65559d8e0a1bdaa9fc41b09123c6aa9ac29506760f6c1e783b0a89716cc2b349698e0a57ec175870f12d144061e78c2e8acf14f420f86070acd3f1e7e388ad2b024402a04c1e70c69500638282a50df94fbe24c92849d373a6c4bc53dbac8618243028d54a757038404b53758c3a024421a84d4a59b1c2c96653618f0e1dfc1c5535f862e4dd204dc0df0086026c88f91d6a6b310149b053338e164c3e30884d6a4af1cb439a84fb0df949363dd838ca46f1c0c9574847908e085278ac3051e29489e112825ca433101cb2b485f81c6489a003c4dd0386162c90c800710bd48660e1858b000944a626e9128a41f0c6c90c443d81d610f28f3c4a10c2217da8b8c6ab2b3910f618591e680c303440304005800a10f28a4c58b10bd437e32390de9fbf4e2415b4f9b905a226c2214f61a292051279fc58f08853c5e9c983f69e2b0b541994f09a34a0fda754c1e302a9034e06996289d33101c21f48158e7a205228bc4df0a2d38ee3b18db58fc248da577c05701c60312576c1c505ee222a444c40f26b116ee44485ba897f12fc926469f8d461a7a566c08903792a862bc8aed09692a0e2cd859f044929f679d863f1e7d29869a9930e94bb184ca9f49558c3e1332000c06705fe1b842738955000129263cd8a1784320912506c1c30b160512078c0f10fed276e0258436915f032445748b1808204ea246c4a513b61b84458889d091927b6024813a93b7129456649bba2da0bba4dac6d11b0126c60c39496894f1c7c253485f90be0014005843c935326a481882891c8d26a613e827f1ccd141e2838f6084eb07f432f426b84d609d472a49a19dca0312084c109031525ee380957b0e461d724bbcfdf216e3e0c80a92571e1125ce304860b1a2d258e37087e8906b151471d46c7841e0fda2e9c61904061c721e5c1390795171e4d489db079e26821e5c61d241d006600c80110046285c2e38f9a803301c4010801100e600641e58dc7275604ea22ac6c713cd0f2e1008019004200440cacdc70275006600c878f00ee01cc1e581e91b8e292422a820f27aa4e8c78b895d106a15342fe86210ba606544f389f30b6e29720cac07700e615342fe862124161f846e380190f1e1afc4b989630b6e26c4b169181128214140ca944a92e7371c00c878f1506299450689ba92c7371c57745d39b8e174c577897a92bb258c1ea895c92c7258c1eb89a0906b00640f48dc71492083c22a93d527463c5c56a883512e626d44f649739b8e3c5c4bb8973136a29f24b9c78f023625cc9ed8a6092ef371c4bb89b58c462bba4b9c11b2666241450689b4906b27cc5418aa114ca25ec4dd853d023620d44b94aef8f1e29769af86030c02297256cc07700ea498256acad50b6616dc5504ad594fa16d45414ac78c46164222ac45500312926308820f1dc9283675489729393142c327497387a601f408d81a88d8f16cc4f645d39b8e25cc03985b30b6e25dc2e9897a879701c403981b500320f2c36889808797371c00c83cb0d8e046c50646c78d8e00621e5c01907961b1e36889fa87971b1c4e483cb00ea2bbc56c49c99d323c540388073036a371c78b80190dc22724506c6d1150d27261ea878f00ee01cc7cb893110422504460916713921534a0485fc939326fc5528ac727aa26d24dfc53d0b6615a2363cdc700e201cc0da8019016e02d436389bf141a1b344fd898113922b62506c07100e606d405b80b5141a2bec4c989c99e2a3a6408d86e10e6636d24dfc019152a1b3454346c79b8e1b1c00c878f00ee01cc398949b1f1e1f8438189bf0e1e17e42fd91710c421e24a259585128229241e788e10c16181c4b946c78032272456f86c715a927264e480189f37090c9474aefab0e2bba78bcf170c12182c3028a5d27622a0a78bc9730c0e18044b793b112f53a6603b807100e63a6478b8f9b032e3ada9e5c5d1246d3c5e03b807100e63a6478b495d87a625728b8c01914e61b3453449a9879a0f4c4d4516d8022008c1224aefa7960062524c01914921b3452949c98d861b3457749bf8032272436689be8b8f171c00c4a17a646285a2e3d3d508ab0f2c3698ade87971b4400c43a5850a562200ccdc70b8e11545688a9d0c021e4c05b80b300ee01d40398019074a188492a87e10c261cc437e86fb13322bd43c3870f0f4e56143f38a5b042e25021d2c07700ea01cc77285fd0fc21e1437e401988aa171c568807700e60064310964e8033115458080190b8e3b94309899915a22a743c983a50a7a2af42288af512e22504b1683cb13a13b9605b80b300ee01ccabe43a595a22a743008793087202dc0598ee50c6a114457a87a70cda1c6c4b8894111f6245c47086e5066a0e94ac28a5a9dcb18043c9807700e617f49f787890a9a2664ac28abd14b616c43d483d12a6a164222ac019016e009435f91710f9611522e3c019016e009435f8ee50b8e146c22a4ee5aca659444e880752802561c5808019276229e49cb899900fa3b3c21c807700e201d40398dc70c1a174cad485f9153a) (q (ReplayFast.packedGroup 6 0xb4a7f9c31f20653d263398677056d1a263898689252937d637e86f706221cd26d6cdad0e812f9630d8576909701b442546578cae449432d4bbd8d9254ea1b0c339079a0d821c7c38d071e0c4c91345378a6e0d924fbd5a502d50c860cc864a863b0c741908be50b6227dc8bd8bf493ef27dc6fa85b10d7e1b645fb86650e2a1d0c484890b11ce23d44ad9539045a4a3c5de4df58b6216bc8c7932d17520e545de4d358e06447a4e8c605161d241e1f38349106d0c8619085b727690c865f886010d7e0c845da8907181a274411a8793122a20848a188eb22ce158c69a89e493a316c45fe87b9176a0f345eb83951792054c1f3964f2485241e1908bb5120e0c845da8bf10d7e3fca483c39517910c8639c86dd17e216c45fe9399179218043c98321120e1cacb4b490786420c745f886010b622ff49cc87b908a227445e487932d1a19cc35e830707f10c8618e8bf10c0216c45fe93990f7211446068bc90f261afc6fa822d06425a3433989d30d790c865f8870f0e8652144848907083e239c8878be30d0a3c7c3b48c1106421f9a6fac79b228e0d949438bd70f121e1c58e8217283237d435e49d18f362fc43c986bf13a2451c1b2928717ae1e243c38b1d042e579c6fac9091be927461ec8c0d13a227342d786bf0e7208b4a4191a720724cac35e870f0e86242448388e7221e3d243425039808e018c025966106ce05d423f87870416496c6e7431d97ca16dc2d89693139a27445fe831d179240e43cd9311251e4644b2e83411ea60fb409193870432558c016503997ca5a4c2db8bb50b622ff418e8bc902a61ef435f969b1fe716dc2d88bfd181e40e4ac98ff2a07316dc607939525ae3fce5eb83cd2d21111611086f8863b0c745f243218c425a3a18ec5b72d2616c45fe85af2d32303c3dc8451063a188481c431d8f2618042db85b117fa5a34607867308a21ee43d5836d06360c7438786bd07f20ffc1ec820123be57cca478b1c863b16dc60687ab063a0c842d887930d7e1ce431b91550fce141428486472ca225044a188e710da111434289e50d0608b45da8559228e5a545eb4445981a1afc22282650d16106c8ab4445981e3034334877117fa27444e6969d088a1c0c33984510f721534a248611282a12649218ff90d4a1cac26981e5257a3fcab4ec7b90f56272c4e7889710320f8c1be813d2d37153492156998e721a3436e568d8d7e30443899697181e19b4a9c88f111ea2514485968cad2f27444e686bf181a5a5c5eb96990f360d0c1b38123025e15349f35699872a2ed2b4bcc110e261eac1ed95fd2a9e2c741168235250e2ed2b4ac33b122d5a4638a86010f265a42b49c6d90b6216bc8bd8bf717ea463c8bc8bbd0f06093c565822d046a0d945d4569191c24f1c4a0968aad1f15347fc568d8e825a2e31f94c697cb16bc35f968b0db22fa45f5918f17761ebc8bd8be52a161c54a62568b97e24ed69da91c8ad134a7c8cf9308acef234494753b587360e645d38bbb27334a3c7c3965ca5b7082c1ff48638472239c4318d350d094a763318769276a1be2930d3ef0f0a3b6291ed3610d6944ae14a92daa0ff16c42b34cf98c3a06f2430d16507f91fb612082450e1244aa351d0d124c10ece28081e70c2606e403986a31b5e1a8c18b81e70c2606e4039850107665024889923c87670ecc3be87dd0d460c5c0f38613037201cc28085f124de060c8f683ff2b7212b48cb43b3862e079c30981b92d1a1a8c83f81e70c2606e40de80fd021e05dc03983d90a021c3c31083e70bde1fb4a04968b0fc61eecb44878b066a0dfc1a08daf07fe038c07595b90cc216bc94e86bf2732146c8888c13190208c41e9836110c2443c43b87ef07661ea467c539986360f6435f8748a53b0904729d6771ca5478630391de8e931d243a147ed83ce184c0dc86a320fe01cc28087ed1b5e44e494e939906fe11449de47ed8c26458c3de8613037217bc89c869f0702490a3a4c907221e1fb2351c61303725a3c35191390ea20ffa351c31703ce184c0dc968f00b6016435187490efa060c8f047498c2606e4b4780ab0fc61d24382928307fd5a3e02e805b003a079c18b85010be2060c1f983ff153e566c89c9553065a1d34a64568d83060fcab45c50122724d34aa95689a6564a7401d874b0e9a03b283fd07f10495a1e3a687e2a8f7151c24c947b0af953661eb83d117ad4d663c994d89cfb139c9ac4e7b9cfa12a473d4f679d423d9a04ec0dd01395a16a7691d925295a0e3899544ad030f9c1fd815d07111fd603787f4a6730a5499c54f9820253e29e0c20f25d51b9637293c1076148fe91f9553078559fe382936ca5df0d0442692ee844b11243de85450f3210cc22e93532c92465c112802ca88f1c24aed500f8082511a763d00f09563b1ab3ec0dd2cf7010404c56798f364fdc3c552438b9a490ab3bc2731351394e4d4827104ce394ab3ac62f14b9512638194488eef1ddc897567380560abc15a831128dd59c633d93eea907009c0098242a0671b3c38a9483294939a638282a505dd09ae285874084d309ac83d904904d23a42135c26b1cd20a04819566f9c8a190c74754c3829e0d24a61566d8e3e15c2b35c709065a1d8a933c72324cd59a69fb8368accf107c3415463886a518a7a9cf53251d5996b30965eacc719d422986b2acc3011c01e8170acbf) (ReplayFast.packedGroup 6 0x12c4b3355e98f061e1c35a546989a651a426655e7893248da343c6c50d0d57762ec94caaa9b1e4410b51418f2245022a8c50b0e8d03fe2e6815302de5534013855101fe490cab055d18e3e1072ac9c45123e955c62368db0aaab00a400b813aa9931ef4a64554d82a605bc6d8803b0275550e1469586aa431cac95745bb8b7620b284bd4410dba425aa64c5a9297b593c1898a62a36702d49a991b2a9733efc39e8fe6a3671ef48d98a60800306440e080cb000152b62a28952a93318045945377a21e4ddaa42c7130e91517e2958762a8870534a28543d9a3a046c5b4529b8f061df43c48fde96af4a6c1e683d516ad30b61ea83d11859500e0828ea8a7c71e1c3c187892712379c7f686b4969f2d3c9f18b28a46748cc2fd53e3969e0f4461753c987b647ba9e2c3db230d04c60928131005907c60e081f0897f183c25f539981d24e621d7c7a7075d0b1e69a82c6a4871ee49214f3f89d23cfa003c0d7000d26ce3d489b2906b1e6441a53bd892a59129d3c6d128792146270885088171c042054c71804e31c29cec3d3295931a63048c68a5f3138ca2151518bb2454297ac5332ca51dde30b8776a4d3137493452f38e1650ea974c2d725d14b2e3dc966285bf0b6c16f52c9807a4912948c60d2c6d483e38392909e570cb479551f58b8657724f4c4ef13d11a4e27d86928f6f016c3db51958e1255c28c6c60f25f106ce0d9967ca2bf1c04a904eb180d23ac22b2c7d90ac93ba68ca915e9be71c04a644c7f8c0a37ca63ec6091dd131de2ea92c889a303542684c718026550a4afc34312bd08be1ea822e98d30f549794c5f8c225532197c617065d07de30981f698a7180c9654c458c224e9a4a8c34b12a1288e2a28a2298470374a2f4bb1808e46320f8c0cb03e12d360e493e281370b8404d4b2f83f60fda57bc6170cc1207602881cf1039298e3c09498941311e4239897e940f0c4c1304a058c06107c2db95e894071b446ac484b90960eda4e4c60313911a56309869492fb188cadf45c18f6a17043e847f18e124a4a163d421026d029e8fa8c69058e317c31187a9014d19c633286710fe1238e35f93bc858f25f48bd8c7f058e238a4bed17b27912376311888587b6477a288c709065a1fb4ab843e58e2a36b2163c6210f3e029e16391f518d225f463e80a70b5e16d463f8a052259029e4be8c7d058e47d463480a718fe0f9462286030a161924adf88dd11ae0f643fe910f2a1631dca0186bf1c6e1d1a1f2cc7d23ea31a44898c530c0214f49f28c772a161c544a089470b8a22ec46f813d120a192c08781e925e9029e4be8c7d23ea0b1c6348a091242247c494910f11be47bc4d986250e3247d463480a70c0218146298509165d029e63e91f518d2280c503864b0c9252e40e28511014e22141cc91bb07a20f92504d4bd0f8d25f68fa82c718d225f42da955718fd25f68fa82c714c631a44be88d911ae443c8f783d91d7e2ec4a5c497da3ea298c634864b03d24bac5d8955718fe31c4a82897c940b3a5435f959318ed14262a383e0858f317c16385090f7a308c3e593c48a13317c16387cb18fe2d3462f82c70f9631fc57b85090b5e47d463485b718a615148a88799140a2824aee844926a6054c921838ea2a304c4219857a95ef47d463486010c0a314c89f8b2e8a130b1c2848c5f23ea31a48bd8c7f22a22ec457b91fca2a34c4cb35870f0a0a4542531d1f518d2180c3008c450daa314a400d39507850b1e62f85090dae20041638c7e90031afc8fa8c6910020f6449e83990b6e308c629860f14c520065a683f9233e590c94f450998e231f462f85090d7e1b343e58c7e8a13317c63e938318ee142462991f518d249ac62286030a16200446c8909128219343a3920f0fd54c5618d9314900347d4634926b188a180c3c888e1227e20026f0c2570455200622887b90a8a16fc2d48a0514122be43cc93291dda03ec219842b1bc114268fa8c6918fa4e742858c450a12144428286010f22280c50394852aaa31fc8fe893d10024f745d88719124224a499088df0836192c4bf81c5165e029c10b95d0a90b47d4a428c68a73b47d46348601273a52162db93e518fd4e768fa8c6916f2555463f53838d824e728fad1f518fe52149c154b9ab7631c2a42c65318fa521431091f518fe1ecc63b879d2972564e9ce8c70a97347d463f86bf0fa54e7638a94c5298d4d2e3c9939ca4cb4d2c9328578a3eb177ca4291f50c56317a8c5c619231620c28fad59318a61e7ca4286210ca631f429e85b3041e47d409e816f021e1b4c9ee893d0ffe24841ec87d9106252e28fac5b30a7a521431091f723e9568e2158576ab2717545028a09259145ae8b587c6a2df18648b748338c0e20ca8a9c7e922a61d12ab1c4510f7215142d1553b8c32583aa5ec6cd18e152e67cb8b2e9d033a041ff44bf9dda12fc97c54858c1a52f29ebc6652a714ed61eb8820a73313d49af46578cae254a329c5df0a62194c107865ea623191c0d452bd8c2a52e2841c6172105194e298860d264e194c38e525b986a36d630a87990fc530d610785df1b692ec65d883cf07ae30d409b8b2ea44f1e241a4834b0316568a892c68527ae0d8288fd11f1b521c6c6d5511f8e261c546d351159ea6275a1d7c66d075d40e60e381c512793bae775849d018a29763198a5ca0670f5c03e860b222a))) (q (ReplayFast.packedGroup 6 0x2bde1a08af715a23a6257bc34115aa3a6253ec62115ee190453e4af79df63dfa04dcea5043200f412286a706821a845248057013601c474c409b843200f49228ea52b86058c04d82e307fd026e7528219007a091423c800300ae026c2678a6980ee213488a409b843200f452480030d7e11e4234847b0d4e1b5c36c86a10d4a4914122830d1d4a0964ae1810f02c604cc04d834100ae29a403b8e9894d33a941868479000625dc409492b9bce0bb2409c6a5255e086401e82452326570c0998b5f0d4e0d041c686a10d7e2924116805707ce24ac74c409b86820e341ec919300ca00f411680572532079c3c585ef10260c6c16a82e301360f24afd91310fc617b42ff897712562bb451f896f16ba234c5ad4a3f9a82521469f496f92de33742968cde92df0f448ee492b92de29a45378a3f116b0f44a9948138572204c03a80712bae1982409c63723261a3402b9115018a100442684d915ee4a944bb88131e763e147ad8f711ed23cc47538055006a24aa409c813019e035c74f48139026144c45988b5112e210c21f81f11eca3a8c9548f6e9e73058c1fb4efb8c863cf2752d1a7234a0fe2750d10b110d3a663c58ab58aaa2ad2576d2430a9e5392186c219007a0c3208fc033023d213620a884c92ef3a847b389771d492ad62a9802c92ef12bc7bc4813901e204c44b88b7087e144c7b986471e7120f609e81c3039a07447cf400388e6000c2368219107a51aca4f93090ec250c4a204085810a04fa0f8d0a11ffa3eec777864703e120f602b803d08e611740018019107a24d435587bb1492086412295c306c6590a49ac7bb04321acc1228675222920f622e84730432096c18a8f1d1f4200f40b182f688e3137427084db21a90e0e00390a6861b05741c181592b863c2217bc2191021050e89a9431293d000e0018143062a29944e94143800600f410c95c300060864a4f845d1e3a00f4408410189d63e6a042c58b1f35000e001803d04320bda001c057043227bc080900b06da050c238845d08da00f45248003156a01cc05a93870d1a021486d90eb09c624d2042c83d00e2019c039810120160db40a1847108ba035c964830d0572021241ec0b5270e1a3403880730202402c1b6814308e2117423680a5126a436c41e82b9259124d649a8899105628348e08fe4926b110c74c858b21dd20f605080859df6434c7e984a9032224d40424323832225ba186c1c309ba001c3fb80f51fc9000e805803d2862015c10c89ef028604040e1813d00a20db40b1847108ba11b43c187bb070a49349ca825d261202d405f82f30ec200b49228245080210a415c96a302564a9425a89771d620c340018fb709ba001c84b84d08007439484490d300063f4a186cfe921490406805814308e211740808159061a07141ec846d007a292410c80571f063ddcb488f5d09ba035c9c9868d0f76567c7d789ef03e63df490c8840861b11b401e8a490432015c0ac8f831eee3d8cb488f5d09ba557c1c2837f24e61a3475582f713de22247be80731d323ccc44c884303e10bde09182448203402c0a1845d08da00f4524821900ae035417b81591f063ddc7b184dd00aa557c1c2837f0d1a0c3407e81011e6645c403581c1248a3e3415c82f906450c3602a80d513de22247be807300ea3a647998f59112e0704b1b42f782b211747bb846d1f06050c17b81c501aa402c238803d1492086402b805509ba0c3441e87bb270d20f60e283d901aa5a44acf8faf156a07cc0338aed10790c3618681591eb25a4403691b8a017058c7d04fe9a156001c8584fb7a16e001c85c414382c6050c7d0d1a51e1f469c1fb414388e2058c80c845d201605647a0858b08da405426e803d1492086402b81431c4351ac0a3d55f07ed050e1b6868d0f76110c44c882b028e050c7d080ef00e62ad644483630489299610c803d2b85036e18989d3043200f4ae1831313a60f9c1f7836d07063e3402b8e2102c640840e18a6500e2036c939941705b6031485a8fe91f6e426c26c80d501ea0bd43fb4a6582c60c4c4e9943126264e1c3dd83831f1a086401e80571c420ffc17182d50fc6059cafd910514ca4394359858b0cea5144122966515622ad42968abc94cb059c8828f0f02c6408410c805708c6117422590ff219a4ccc83591150c8e12bc3068a64a49b4e4c0ac924cad47086401e92dd04895a86a908df4ad3f500427d92e6ad3b31b41b08d04ad372504a634f9587a20f34599420d841a03b27a1cd711b36361c2d88d689e6f36343118d789e5f1c1433d82a30df13cb60038fbe8397072c0e481c3039e3e520e5cf2d0382072c79b4f2d9e5e3cb279ad69b1e86070479a569b8392070c7d15699854a1042b4bd4ab1b2d256627d8958a4d349a4959d2b321d13ea603a8fa8969b16245a643bd83be0ef4084569587f20ffc105935e8d0f199411a8686ad2719e433d81308dc712943715481a2ae52047fc52798f3249e29ecc37727b15a467c486471f055a36b4690150c7e43daaf6c3771ec500ee02b803b2bd95a3632090f696170f3458541b5824206d2b3ec54d0b4d5496a9286090c0e2da2b31c679093e1bfab29c03d23a920561eb8bcc857f138440a41938066033415f811f81e6064c08f56458852317ab21c78b06ce0404444563780da0bd440c560f8c2e14ac3b184d301be51a2258c607083e) (q (ReplayFast.packedGroup 6 0xf402b8035027e073c0e58147000b0864352824521f2437480b90ad219229a42c581c301aa100c87684e30009073e18a81631e1d072e01a813f01b611a418a8b5b02c6000409e8051000600f410c805706da10149ca825d2abe4c2405a80bf018652f4a64838301b2072c85d901b21c242640e784dd00da1fdc26891bb01de03d41cf818d03163f9a0e5c0d906da110c0e585f1203e001c87141cb81b204f40e58471091a13747ea900d01ea437a246c0510fee206407a88291faa28347d1447180da01ac7dc4443827a567c1b68057083211c401680ef01fa072c7d287f70c6a2632202c36d027a292410c868d0d4e1a84352824506c629a422084711e6a0e0c06c840521e24354003901087070e0c859440580de014440f87f7113603d49d98fd487e31bdc495413f81b611e435f831500ca058c000813d000600f4524821900ae0c6c9c991a5060e4f9436b86a50666091478a82e105c64b5c0958cdd2bf60f6453487e3099e17fc51f896f0e922d9a01ac0db08d211e418a8b5b02c60004001803d1492086402b870f061a1a9c36b86a1248a09141b1813f006a57ec1f882e105c63a649878a730e2629ba1f8c3631492086415f825b016a3a6215fc4e10d1a0db4534844107e20afc22193b32252162c86142bf857e3f2c7e1840509c2050c7d68fcb1f861cf406c848c857f1384028806b039203d415f87f709b3035c7fe403589c20c5410c803d01b609140958123248a0ae435086d70d4e1a34234847900ca2d6c0b18001027a01440018a4900ae01d478a822105ba0b7c01d836d19ba29a4267840126f2204c31b83f1087e00d403581c901ea0afc3fb80cf1ddd00d60a18fcb1f863ad406c803487e3226444b882b116647044288142827f0c5410c803d01b60c3412283630256048c92282b90d421b5c353868d0e1e11a423c806516b6058c000813d0006292402b813f00ea3c5411082dd05be00ec1b68cdd14d21bdc20093791bce0fc43db84d90b1a10fc44c882b23823f6c5068f9c8b1b223c85f44e79f8a3ef475c92a71fad04fe3468219027e11060398e98827f110427381c9027d139e7ed8fb11f9a3f142c584eb0f16110c2f688950b1a3f5a09fc05100d603d441e9085217e40243c585ed219e139c73e889f114220a440f813f01aa0db48d2909e907b13ac0a0858b218a424c3c584030bda10fc87388950b1b227473e41419f360502220d0d921ea431c7ee883d0b16110407a858c931b01b40358fb4861b0864aaf830d0629050e7dd8f2d1f25036e18a81630432388418a8163007a4914975803d248a0c5410c800320d604ac091813316b6050c032810f000204f4116805716ba1eec12c8cdd07b20f9c1f78dbf016e0064a4d943701b626344c98adf14a62a5457d86091169264e00c871316022a44528878f0f3e18241e888d323be2ac431095b6931b263438989929b7f00b46df80c50896507a74fcd8f1af633d46ae4dbfa65600b4225847d0d6613d4a1b4b5da0160c523b2c7130ec92d6e0b38314911f014484f8ef9219e402417c84e703864a9a23bc7bd0b5251443c48476884f209c447842695ef0e6c05340838f221e4c6ae4035806a136c2548513240a020a53ec06d00d201bc7714a65819e035c76449358ba218542bf46b188060c8a23bd51929a90e0e1c19000862b00f410c95c31d4907360e6858b1e86162485190d90e7a438a0e6c051062a163c87a8fe3220607348574315a1ae3f3c87090a1039b01ac15f409b8b1649a2000c219007a015c04d800102b207348358367262e04141a0825b0b9e275c05f8315259605520e6c1590399000610c800128d6557c79c8001039b2994a4f40018136086401e805720d607340008cdd04b602d423b816306ce3c7422593f688ef0864835800107533374784432380aa13ac8e54001839a0864001809b20d600f402b91a706fe0d9c8c981630002118c22589d700e601c403b8019099e25dc7558f4106463cca000c935248a01cc03a807100ee00647c782b91f1a3aac7a08f7d1eb2000479941cd95ee0864001809b20d611dc032803d00ae0c544e9834106ce058c3578a7d0d6211f427a8315043249140e68f1505c629a493741cd88fa13d41d482b900e601d403880770032526c7998f6d1eba3aac7bb8f7d1eb256340e6805509c60bd49534af78432026c835846702ce0d9c1a08b5c88ef026c10c803d15ee11dc233816716b641ac1b395c316bb516478e4b5b843251ac984876095ef026c10c803d00ae2bdc2318b5b28a241ac9228b5d11a2527a5aecaed1b7e1d4c75e4b5b80ca026c57b84630a4214c42938219007a015c5ad906b248a2d7418991a7070a0dfca04919115e6403c74f8753126a1acc53480730f0a17f274fc70904323af41768935018a530cacb4b5d84322d6c8358cdd234a096c18a8b5c99bb1eec53e4b5d96b62bdc231809b1e3a00f49228709043241ac29380571d7a24d411082ed15e64a925adcaf70a4e086401e946b293e4e548359193254a4f0c9224af78136000c10c803d08fa5714496924494fb0d041c6409b8432026ca4f803d2b86086404d955f061b51ac79c409b88f611a423c8003007a292410c80570d1a1a9c36c86a1048a0c3475295c302c604cc04d8621294e4a6453e8af71efe3dcc7b584df14d244a47bd8897094a22cc28980d71e79) (ReplayFast.packedGroup 6 0x9c481744e38c6a138c8a3836503161e242fb472fa6160ffc17182428953571ca33438580ba0164a538385091b016c02c8a6309510e162ee84e30172153435680bb00360e141f992330e5e1e321c2c79b0bba153431086ad12f2016c02c8057228e1734921848d286607a43ce87b714723a6c578824f0e7a141432688d7221e461c1ba8385051238c239ec05d00ae003c00e848504863a1436e4385a28e02ac02d805900ae0f641ba838525ba38c41418f4d0e7a1d5c78a480d80b601647a889868f6f0e644b28a1b1bd218142db914e8f1b177439ed30b09c51cbe05d80ab288a5014373c0bd003e1c1438584a08d5b080435646e399ea2ae2356c5dd08e212340b646a58e0a1be2350c707261519c62ee84e28cdf0074007824488031004138942a8bbb177c2c744038506100a238c05900ae080423845cb8bc2163a1d3c22d074d163e02c8057041e05ca2c6c6c528990ebe1d78afc8af7183c98e45178f1215f2287c41b1dd913ae29c89fe89cf025438582f089c7013402e805902da1734a1994a689bb178c2e68ab885eb182417a44d98bb204cc9c744ab8cca4eea254c05d00b21734ad0448d80b2015c2e6817288e304ac0b5444386864bc2220c1392ad6562a202c5cb0bba05b2201c26d1cc1100602b942b04ce0fc61368e4887531c24985438580b601641c1c37506e63d521bfc61525d90c56af6905e861b51243c28ff885ff19bc33842f58b6650e2179c6650d821a0a16fc61527950afe1028dd883e31e44a6941d18dce2eb41eb8b2a839f2c6c1ea8bb2839b1e8c3d28a1e83870f3c1e88b1c828f188c8a74145a09a09c473641438f0e1e0c3c486b92a5a3c7206dc5d901b3270c3c387830f1204cc8c8917d0f3215ec9c780d9016a173ca0c817902e211cc22e86b881b3270c3c480d901b50506187929a827f07744fb4101976e0f5c59a40dba2a2275c2158ea081b30d144e140d58a3a14bc4d040cf8dc61d02052d1c917e616cc5f340a38b6e2e9a050c82526e21bda04dd3430e7d021655591e4800f001c749403b8fba1d6a005c0730f19001e5628197031e3ab2002c85d2b11000e80e864721f5000601e8a490432015c0018001062a2d6c03280db08f211a400282f3014602949c389d30d1a1a9c36b86a10d4a0db4922824502560d8c0058441000e01c417082db254a24742518401109a00ec042858b1ec210fa042c085214e0bfc83e408585ea0be4845403b814a028401d80cf21420bd4843403b9132225c41588b3238252e428a400780ae00f410c8a49062a036c234800505e64e1c4e986a70d421a941228363000211045ad806508f21b5c005924505720db434680a50146058c00180070076021487090cb1e1a4acc0674085813603d48e08085104e430477e880d21d1026e7ea8fc901363aea01dc0a501460bfc17c80d501b204042c5803a82033eec78a8fac81b303d48e08085104e20a4406884103e23c5477090e92101035606a91c1105a20a444d8841019e07c478a908681ab3efc78a8fb2819f44a49d990c2807704040a2400b86da1a3405280a31492086422080cf05fe0be401d8f15213e42a40058fbc819f3f8487c800b21b900ee8498fb1210a002e07a8084800f0014179938713a6086401e824500ae29a2002c219007a015c06a91a72abe09145348001000e03548d3836d0432557c346803b062a00f406d82450246036400292d702560fbc0c5924505c60b8423c81630c424a640e88469027a000c35684cf102600d400580cf01ae3b0a01dc1d10b1e3d8479f40359df2433c25590be800b036418a8219007a036c06a955f048a04ac09992450d4a1a8436b93e50d1a469c1b6837f070a11e40b180070c424a642348001027a529c0e88b5b0006292402b803b088204fc48e840102824a9425181cd028a209c416889d11363cfc01a90cf000a42fc73e90848283086412281330d4a1a8436b93e50d1a0db43109299027a529c0e88a4914fa05042028035057e0c8c2878f4314c90506356924505721a340e88051000a139c2c680f50b1e050209fc0712bae17e206cc315043200f406d80d52abe491435286a10dae469c1bf83850626001c310846908f20194524805705be3c5416e803b07e2140c39740d5862a058c000813d007a086406a83a90489035618a81631e2d00d601a80d909b100d626f81d100a2072c7ea81431f323eb439e806d0a2d001e18a81630432388406d8315007a292410c80570d4e1a841228363088200d42518007007a29240018001062a058c5ad80db08f211a434686a70d420864122812b06c64a9406a84e1027e070c0a380d700160db47d0400b80a2072c0e7881f0fee226c005843f1f9612a475a41cf80d201bc75b41cb80d645ca0a3c315043200f406d824506c61a843538a49007504fe09f8ec5007701dc3c58415007504fe25484a51d81035606a900520261e2c2f68ec681ab070c06a8ef923623c1c782858b02821e2c07a85ef1d7103560e180690196035486290bf09d6452206ac06909561ac486c90cf0bda1e2a003c0350946036c234847916b60c540b18001000600f45248219061a1a9c35086a5048a04ac1b192a5000e43f48648f0b0f1612ac2f690ec800f035409f8007219612bc786413fa18212bc77e40d5a00e12bc765403581b611a423c831516b6058c00080030432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x202a57ec3db221e21dc8c38621246a05dc0d14afb831e47a2578c2952d052bb638984e295bf246c43b91e8958b185c3564a4984124e5c524953a8e571ca439580c495831ca4a0f84f7255d2ae60218244956b1e449dd4ab3866245da558c28d27dd2ab64738f1e95570a54053484d909a0ba2553c8e511aa55122bec5451441152ea31802c803b15f400e854b0a9208f411d802c954718742bf81bd008a4cea54fc17b12dd007e00f8e29094a12bc7134a9983c616b254ac04b23a9028609c956a801f003c0504a89801e3ea2005c00f001511de007847681ab003c06a4a7d801e3a6253dc00f156929a60078a6894eb003c5764a73801e5a52537c00f2d2529960078bb08263003c0984a61801e46ca52fc00f244d295e0078eea94a7003c9cc4a49801e462a351c00f0d4508960078224948b003cb344a3f801e597a51cc00f26e128ce00794f8944f003c9954a21801e4f9a50fc00f2cf1286e00792ee90c3003c4304a15801e499a506c00f238d2226007888893df003c4f7443d801e10f24ffc00f26bd27de0078a6093af003cb1a4893801e224a4e6c00f2c75270e00795149343003cb1c4995801e26824c9c00f2b692636007939a92f3003c510496f801e56e24b2c00f13ad24e600793729257003caca491d801e370a471c00f27ed0a9e00782a68a47003c29148d7801e4d4a465c00f244122ce0078dae9143003c90f4899801e4aaa44bc00f24bd223e007922e910b003c9ae4851801e31da193c00f064d213600792be9083003c95d483d801e48e2412c00f104920b6007923a9057003c9244829801e459240cc00f2275204e007891c818b003c062480d801e444a016c00f00591ede007910a8f1b003c886472f91e654e2373c8fb11e51b8e0f481a88d5b1c2c9854691870a4b9a338c53d0b66543a337d12f1a6a081a085c10b0bf1193e18d94da857b1b343ec82bc8bbb141474045cb850639722dcc70b26d9163e303841f140a1da43b58a330d05150641992088a2f19ccad6450d8c3e1fea002c0051e3d13ae385809505dd138e3fe95f50e85001600288ee89bb14f452244d983d24602258c00f1db206247fc84990e020efc35186fb104a14bc043c087282112a615285412801027e04f882f008215f20f7c1ef1159123e23883bf1db11236280925488e31c0c24c93ef0df619cc89c44019ff20b9c3c28400880b043c98b44018c2212649f793b70bf10ebe3c58385801e434214bc5c326510736308893882db599ca73856681b316d48a740bd9142123a05dc00f026a51da026c2570d21007e73d8e24801f1774007801f009a10148bc401f801e007c2f1853681731b0414b401f801e172c8bd816d001e178c00785cb1d1a25e4311800f1d2a45ec55380d914f64e3c087912d0d7e45e43c085cb1d1a188405c822d154619942588a5f0c22007c14b8ab2817308b400785af231e02e44bc8e8d0c424d8c8bc912d0f66188c55386db286a2acc5658aa2817316bc2c740aba7b23d147a3405d8a7a4d2a02dc70300b3185c985401f817a007c2fa943f2615015e25284af1e01006e23a875e801f19c400787e10bba25e426c801b0b5e173402b919111964a3c54f8f57021e05941ec83e707fe02ac9b780590c4633d449e86cb1511016655386cb22221c3c38d86f91559015e00d85cd0ce213642ee89790172015c98b810f02ca0fec1ec8059073233d450d40578172015c1cc8a1480af006c2e680b90bba25e402c85b900ad01661cc8a1e80af006c05c85af0ce21364238800f0bfe015c08783991436259429e83d12695015e00d85cd017207342d7867109b211c400785ff0bba25e402e805b00b2015c0b5836703d2453c47187b68173006c2e6867109b2177426e8a3912f202f405d80b900b6016431a8623070a043c98b83f320ba295a1c2c6230a1a02aa00dc67109b211c400785ff0bba017402d805900ae05cc00d84a9294e1234a2886210bce0e1451c8a99132a1e4ca1987830f3a1ee430885e506ca2bc453a822d049e1004a4b83c907b20fd41468ee91cea277c4a186bf139a23d4a0083ae880328e452b83d111090e162ee867109b2006c254848d12f216dc1cc8a1a803719c49c7810f00ae01640b981e909b2003c2ff85dd12f2016c00d848d119650b41ec83f50f3a39d435f861101561f1c49488df0c9e14144ff40ab8dc62a6200dc671271e043c02b805902e607a426c800f0bfe17744bc801b153202ac55c89051176236432785050c2227fa055c67109b2006c54c8a39271e043c02b805902e607a400785ff0bba25e402e94a70c42192c46c88bb0ad214ec3b5924315e2093c406401b8ce24e3c087805700b205cc0f484d908e2003c2ff85dd12f2017400d94a70c42192c46c88bb0732286c2b4853b0ed6490c3db401b83d2017402b83991436287c48288c1117624a446c801b1f22193a007c5dd001e02ac0268ac102d902ae26c800e803b145c1b4401b839a1f1a007c5dd09c602ac35680bd0036003c00e8385256219bc3f1824307521c2c373853913fe059498b83670f1248ca1c2c5dd070a138c05580bd00b6015c2008e530e5e0cb43c6836b2616059438584ea8f1b17741c2816c8e5f02ec05583330eae4c2c0b644e38bba0e14356816d0e5e138a2dcc5b90732289a397c00f003a1cba271c0bd0172006c271473d84fa) (q (ReplayFast.packedGroup 6 0x1afc9f0968107f20fec93a838906520cc40fd815f248e3be424284fd09fe419c3ad87e10be90e1e3058d1480772e4c22f803b0a620fbc1f6820f1e6a4a64280838688bf1a3c01d4387972600ec35f8c35127d0b0e107871c807f35d46c489051aad00ee16183ef07da00fc01d8b931e6a14041c342c3972600ec35f803f05860fe43a68331003252d44148819070f13ec8c642c38ea60fe201fc03b056a2e4c00c82c31ea64a3c8c88341025659dc01f83d907da0fbc7848f3501621c8427f84fb0d7e59ac3cf822d0e1e090c368802b0fd225044a1885508be0e1c383874d086e0ffc0b18480870f1afc3b189c1063619c41c3445f8d9635d21c3ca0319ce56245f4403f9d7e00fa161c03b056a2e4c00c874b07b20fb41f78f091e6a02c427f850109f653d435f966b0586117c10083ff0e9a3b8c3c7838711c217fc23bd2f70be9117e35f966b08be1c1c3a683ff03d211da3a5c03b17260ad400c8ebf2752293cb4494b50e960fe419888290e9a13ec22fc6d108be27062ff946917f11d2e3a5852716be117e771878f0d7e1b44470845f13821b0a4d6c4b50f8b068c27c8f1c80772e4c35f931300760f641f78019056a3c243ad876107ea0cc441487c51ea64a3c121802b2322043c7c387070fc204ac06d88d11e0a12d421b86d1135a1b2c6ba8d57263236224d6c79f0f1e1afc8ef86210bf217dc27b8a6302b212023e2c31b17261c1c38087e1056a1f1482c8177181226b42ec812d154526b63cf82c30f1e1b444d68ec51c523b2e3038d4c9d8b246c48a887710b2477c7628623010a33f45ff95891b153b166bb8bf519e644ac62d4c098b9a1ef40a9844d29ea17bc2d447c5856a0b0c78287c5056a1e3c07f879f08be23844a091ef0fd21b446c4871b1b1526b63658d3280774ea401d42c38da21b2c63783d3181100fe94791911d8a0fea01dc2b517261afc161875b0e0e1d8498983290fc200ec1fd81e903f63cd401f89ad251e4644762cf8714bb055c1c449ad949e11dc3e2c5d90a8e4ca45508ac109f2068a23bcb5f0f8900fe00c86bf0b9a11340a9919f007e11da3e2c78f0f8a117c56e86d10d870e6c632445f88be1ace1cd8c5a88bf1f0436189b483f307e4309817d1e9d0c662a68a5c85872e4c00c83f9065252d477c42b385661bea15acb93056a1eec1f394c31d7e0c644d642b585862e4c22f875307460ad222fcb93058600647848b9305861afc77d82590f76006477c81fb029e117a161cb930d7e3c3c1f683ef1e6a1c943ad87610fc20fd438e8f0f17261afc1f683ef1e6a1c943b083f50eb61c1c3f080b11d960f64785966b0f7600642278eb51d8a1acc7c3928f05863bf49c895a509010b0e5278b5f0585293e36881d085874774310850309120b0c31180850736029c6268c65149e30fa161c39b014e316c6258c3d05862ea279cc5d5041e5952787cb931e7200641fc882903f63c3a79cc6bf17261c941fd87bb089e1accacf815d24553b2e76583ef29693cce2ec816e9d971afc5c987bb1e660fb47658f35803220a496d80c49e671eec00c8b930d7e0fe44148ecb8e4a1d6c3f080190d7e17642278ecb0d653cb60fc83fa9e3b151c3078ac1a46603f42fd42b58a4214d415a870915813c5e19887629583006435f88292c06031218cc0190d7e1c04560871f10521d7215ac0191e121afc3dd8319056a3c5a18cd5870e3e129c98984ac856b006478485210f761afc77c88291326096418c86b50cee0ad278bc52100322182787c01907f60fbc4594f0d815a549a785c7010e3e1d6a784c3ef07da3be2782c6d117f13c063cc85470f15117eacf845f0d653bf633a81bd18e204a45134efb8f7648f277cc5210a6a0312777d07912813b8e77186d105930b246a6445f88c6117a775c30f1e913ba60a783889dc71b4457446518e0e583a2a4c7e10ca21d6a21ac61b085b10d42bc8577085a04c221ac61b0a921edc09884350afd3b2e33b8eca9dc318d40f085fa9d971e1433a81310af12ae61758ab905d93b26aea85789d8f1f843ae4ec58e4a113c35d4ec3a51205ca760c48923193af639292889c93151c7244eb98c12526275bc70115813ad60a98ead8a9a490a5c9c6d1172533e60968cf897271f04a208b93041e1afc7468019041e3a8e2ef8ea18c1a198432d8e9b8c5e2032746c3ed04b23a341fb4e998f0a1ad2749c42b02613a363dd8309061648f273ec407064539ee2ef8a48893718b42fa9291296e126c24e952897272e4c8c986d31cbb0e6c6394e498f322ee48e84e258c461e3c7124e298c06180468a4b938da62e4c00c947d073631cc94791910f36011c3dd83491bbe4b5c07e821b1c4f289c53e4e2591c21cea5c9c6d31726006435f947d0f760e6c63983411ea646440918a271c4a0e2c35a959b07da113c3994e258032289c1a0879b0f76095c53e4e21829600b25c9c6d31c421f146838b9307a218141cd8c730f360d048c8810f28fa1eec339878b0a76036c9a58d5a9c431b4c6c64de9ac8218245c24dd9868246446e1c81306c9153e2a78a209b7f127ca004daf8e2609aa69ac91d131931de383945e8caf151430a86568b7b16f4a564657a79a16f432b4bf3840204ac1b592eb2ca605d25d8c20102560dac975965302d52d9e1e795ba96bb127c37b40a182720284a464b5b812a187c0dc4b1b852a) (ReplayFast.packedGroup 6 0x8b420d86e895671c1c5594a7f8f2a29fa2c7c5b70b1d19be30f866ea0231df49f1486387a6218a7b4c7a727053c761e78f688e3b371c38e404d8cee0132638c61127790eee0148c7081071e3c0414141877605021c0c381280528fe51f824494bf1e44410434d869a297a3fac0550fe92f7638d8bdc94371e6c50d4bd58d9e531252bc54d14ad2dce308947a9543151c55049a1a51626825b5c7052c652d561a0956083a71b2c0e94b4b8c0e54ba4e6d28b13992636945898c8dd313ac3748f1a92d725ac2db85b516d520565a583d110292d2e5a583cf161d2c6658c83d7079e2d52584c3d116112c665ea83d116312d962628b650a822dca229c7b90f0e114c47149ad9e3a128406089aca01f103c024c049086d403665e86011951114e22986bca017482c804c54d1441401e6a8860516e540166518601196d3e4e5ff860117d1160e38989091282160c3a144b389663e4c3058d2ca00331541e68cec9ffb0f3c1e98c369fd33c143994fe7825a18740db4fe58e262a025e9c7b707c12e2e2858b8a962b2c545a883d717a52c561e783d1162920be30e882e9fc71c4c4d94213ac16180410941f98cea112c21485532a0502b605681f89fc3319c3008c50828704ac3cd86bf15e608041b581431f76114401e804325c902862e880a09fb7079c9a34fd585c24bea7e9c5bf2ac53f3e9988fcb83c605ca7ddc79b00321afc7e544c58da613141cc8fba9f97050c22588e29f93188494c4ec7841e0cba590cec7160e0f3c59044cd8c221c2c26b84cd01260234248891d13993e7e29d85cd237d32b67cf8cad19413e7e2db85b5193d307665e85b719512e1e60e85b7183127064e086010c122e1a4e0cd4f0c0a2dc24b9cf9f12e627027e2cfc5164a181c5914fc58c12182c61d4fc3965a0f5c5d74f7f9efe2e827dfc5b70b6631627dec39b25f93eee01d86d119892dbe5b789bf16f52e2e389909496eb2e2c5ba86051aa52e2e300860917153ee60ba80fb02e53edeb0880c48e6713d439945798bb215e42ec95a302613e9663285b7189d351e2db85b51a8d32b62d98cac9f471244a084f17830e3c5c2fc87892b013c5e0c385fa986b1c2461a8f2a83fb07f494c4ecb822617e2714c23d025e4c6a6e1c3431b864c5a262cc09098914d63be814281db14d4105833100ca03b2574c5351e2d0e1e7d183868f4b111c28142c995d20b22147c7a5051d20be09c8658898b13144174d299c523b2c6944387870e2dba7cfc97316e1378e383852724d6186c217924f09ae419c6f14211842231425d8ccb90b6e3292417cbb1073220bc7d28f9e97632ec435f87070a4e24ec4c4875b066213ec30894689f6b0e6401d86cb2c293ece1de81df1f6312d41b34faf886610ac4714bb7976e0f3c1e68ba0976f2edc1e98c149f5b53bc6268607187d3df67be8c950c0e32827d4ccbb0c02329a7bec6030c02324a74cc6bb151e3a6209ac36506d604d44714f6783ce078c2d24e998bea1e0474c4bf39ece30c41e78bac97633df4262cbb10989081605780ad016208141f98860976300ec579820117622fcc1fd85cd280502ee47180bb06cd3e667cc86050c16325214dc29b1942181459c4fa38c12181c5b04f7d898a036c7be84c500763e6c7d0c3991f093df67be83991f3f00ec3688b3e9f3b53dc3c64f7d8732131406d84c51f3a20bc7d08f7d07ae1e3c49888c11f3e08b47d14fa58f1e3e8413f8fa3850a40ca7d0c03b0da2325a7cfc79b00761afc1b58365021e050c4df84510da232ba7cec4c51f371c1ca1d4ec787ae0f445d14a539d8e0fe452987629f332cdc3018b3c9f2712cc5c44f918bb23bb2563c53d158d3e3e7c28f8f1f220e5c5924f918c160e5c61d4f8f8c12181c1cb8b229f0b3e14649860b16713e163048607166d37a6b208de91a993e0e2e88fd8905f00ec3688bc0898b0e6401d84c484a3094441744c58da213127bfc3d307ae2c7a7bec03b0da2328a32bc62b0cad3dee61a82ea9ee703741764ec18c423b027b7cf1d265106f63859278827f187489f812d040206f409f81b68afb1e642be4f6d81c254aa7abd5af07e51d2e304874a839f073c7ab83d716613dae7b28f628537182414d418594f6061495c4f6987ae0f4c5904f67879a0f4c5e94f6587d6247410588b29ec70fe41fd81fb10513cb69ca8f2c9ec302342694f5b8086011c0de4eb99d722c943028c4c9eb31e1c1c74e258c0a38927abc35507a6073a7a7c60323b626ca7a6d10f13651d363a68d2b0c0e353a68dcf4d1aa6180c68d4f4d8c0254027a3c3fb0cb620b43304f458bbe3cfe10781749e7b05645314389a75e0e2279dc0bf1e6b02b41994f2d84ba0c1c1754f0f873631e2782c0af018614e20ffc1ff0c1a3c12784c1312b653c16317865c94a7294c1ff4efd8c1e45fa68fc5b70b66347a77dc61326993ba62e696129dc702bc04c4ec587de3ba2749c3ef1e592db667185b519c91c9e3dd872704b21ad24b5c96b16d930d6a9582ec98134bac00c86bf17274c4cb358a531d7d2a8e6228634949f14bc28e80c494075924016482f905e569424349c18c0e2d8a40cc41f26b1200600084828e9b18043018d168e970f5408d934a8e3b17649948e931dd919c6786946888bf127c53d85fc856b0d2440093e0802f00ac00b824280770ad45c9803b25ae4e541a483e70032))) (q (ReplayFast.packedGroup 6 0x29ec50d44d79196135a735c7051cd547963678b9ea3c7149c23f4c5f939a10a462f47a59df21e928edd53322fd475e24980c4a3a3048c097802c954f2a9c78f51cb80ca0312522d66123a90f2e6828cef0b6233ea00ec3cb02720074219842b148a00b226ed5831aaa363c6cc8d73229213725ecc6030c022f628e4c3991ef910262048322a2e335743678d689fab45c46d14d07825608041b583ff284a010c7ea4ced8732324a66fc5270ebd1a6e3d7824f0d8a1a6ca524b099a06337c683858f19d9040608083cf1611338e68786cf1a11335e67182bd19ad471e1cc8f98a383520c91951bd8466252a64dccb7167e0f44a3a4a35898a330c6538cbb0b1e326a373ca350dce2ef2397c6c50e5d46e612f949f2bc51cbe33395cf0e5d46ce4068660a2ef45dc69851b1a7a635728c5cca32a9a2ce2255c41f095546261e88b369f5f0f4459c48879f5e221a8c3cef9125935466a88cb50f5a33326a8c7af0f6236024abc9571aa134b61cc8d2ca2ff36146cc85b11acd32b61cc8caca2ef16c46935173971a2ddc2d88b82a0b7520c82d51718d8a369a8b2c31f000945266aa841f1a6144ee153913698bf1c2c99192dd139a26c414e88cb18bd44d658e8605180d44c65bb8b83120a2e32897d4d1104144ae5cd860b1a7924de3c88936a25335ec6ae89051b1d42ae8558d40a1bb43746d151159b02358c2d88d94a2272dac0208e68a21b121c2268538a21704cc8c845678f8e248445d88e72aba4d3c6be8d390ace357a882ca150df1434653d90d0a15f0e14857802ca1f743ec56c5103805a127c3514b5da0a601d41c28b5d00591e863d187a11ae943fe2808df4a1fb14148ab501f8a0a407a87dc7852b5143e68c48c8696db2db42d985b719e143d63008cfca1e3340c3008cec99cb181c67250ef8e3e19cca1350ed8c3e1264ad38a56a1d70a340bb9260a1d3505424c8df4a1cf1884387830ca1cb107ca749666933b181c4ce50e3acea0312870c46b0cc11bae33d86eaa1bf4da499850dd9a120a546064671837619c2375c3850dd601d482950db8306184c2a9849f0bf543663a6871b1721435e6c891ef1af92af686a86012d2e52ac55e50799ace41e467750d5a92a52fa869c7810efe106283ec78920f9157648a935923f623ac2ae50aface642ba858c0af01621cd2375c72d070a1bc437580b52161434624f8418a19f104c2238df4a19b58c417550bfa17e359a865c703250a0abc37b50c999f6563c5fe41a58bee17f43f084c1034a479a863cd691b3633d46c350c58cca252a861cd950c4636024a5c791129537ce3808df30ded4306014860f093e48ca85dcd990c46361240ccb5f1e8635a46d28d412176206285fc41f1a7d42e685c90bb98260f5c5cf50b99b5654cc6d250b798e21844772802c957b1c546c84a9d95aa2a7456885b1157942ce27b86fea0972ff46038bc90f6225f254cc7830f12079c54c43e58f4e0f92548c8bb209615a454850b18cf2414c8a28734a15f125c9424801aab617da207c44b081e200435c50ad893a4a8a855c41f1ad1169e3c187890b4d426e3c1878923f1169eb0c85a69fbf0ba417887051fbd02ee09a823b047a02ea842c705210939ae398909a8387070ca6c8b589cbf39ac72f4b19963247f2854d0a904fa09c481550a7a14e16b2854ce4f04ce3982853c15b0b4542963dc8a270d79428e1839418a143030c058833281e703cc411509f80fa0b4a84dc673212d42663808762a12f51b484ac54f0059137e27484df1cfd424e33988348a2f1cac28b4b199632557458a481f846640ca05ec0bd103d2e4e5c992eaa117468c9c983f8a113475c8f55087a64605e2842c3f907fe06cc0a082e89d1f3a3c1389076a0b751fc8294e6584ce3992188d2570df10abe18882aea0af414c2d592570cf24512829c6f90df601dc1c24b93a7aa2e4a743cea9275d39ce06591b89cd709b41388e6a9cbf397c1418e8689831304a944e639cc609b41388e729cc7398c14190529ebf415c1bb83731ebd415e7a8905a9cdb0fd47e7488d9f9e0fea416c82d0cb51b8616a888c828b051473682731cbd05161448271028a41ec370906ca0a309c483d5023850609f413890229eaf0c5c7ab409b81363c7a825c8e711763c7c2b48a869cd7494473b86e11cd53a1e825905720a1397eb2c8e5e9cdb3a1c73686e11d213e763c287811f3942063898daca0fb1e1c20c4733ab1a1ccc32f5079852a2fc2835d5af0a0218d282ec0c323c540bea84874681d303a429c50218a7a4c649a54f3587fe0fec9a383091e69407e47388fb252a545c39f4eff9a8618245bd49c3a6ae289c4e14971823225c424492e0895f1e8c2da91fc894b12942578efea03b16cc8fe5007977618045df46e98dd24a52696cc85190e32242c78c8286030c046514b89a00e18043048b8897232e4430386011a5937561ed8dd494bf248c52f501b91ce22ec4e4c6830ede15b217cc50b04d62724401874709da0be40e391bc9f6301d403882ee9a274a5c7d8466d8cda1c6ca9c49bb8e1201d403889ba9a23344c2da8d1097b7181c5ed5019974e18045d54cd58c0633527dfcfbf189616d46265017985618046174a458476291280ac28d2ba5404e47183649d3b528c74e875e9a33469c11092dc88834b3c09c8a9508812e4668c86031aa12d965b28b908dd3) (q (ReplayFast.packedGroup 6 0x30541e88b1e917f2c942c78b22903f2e141ea8c648f4731cc637850b207d1e3611c88ce88ab00ec3cf89dd0f190d365af878f1242297c90f4039841e00e4535845504a74af42ea86150a8e371c45f8eed081a18bc8608f091d920d3453791b304a60aa411545bd8baa55c42de445580724a3c1cd89ad041e29ac01d8fc5051e30c462d8b2b189e1e7c1e8901c851f26b41078a6b00760a3c585922127fa1e8c19285df0f1a1154750478d9f8a1e3c3e38921243e20cc5d3428f9f8a26b4107803b051e11541fd820f07b20fb41f791dd101a3f222c3c31f103d11b6a638587155d0a3e7e2956c80731f043298039051e4a2ca20428f8072194c2af82758d9a3ef201cc653051e083c01c861501b6175479c92bd1f7a09d486f846d0aee118c23c878d0046214213ac20f01b609d4296c39b0a5909d630a8f390b7a115c107909321c214d201cc20f051e00e44ae879b06ca451c9fe868f0bbe1e243c18787268e3f3c85181e704ea118c23c86b892bb157c2a0c39b2a4651e499a85410b66586a01cc28f00720d948a393fd0d1e114454c934680730e6c1078b6b07f6194c2e4828f08a23d9c4ae820f07f64ff43298fbd0a5a00e49a3495da7fa083c1fd830912ba42844068aef1e7e3ee44f6847e96d7194c7de8fa10f3e47d4ab64b5197520f5c593484d912e213232bcb511d2d0a3e1479147110e05e410793fd0bbe0c94750428f851e194c1cd820f1f7a14b629680a68bbb01f476b428f841e0a3c2b7cf39257a175432b8eed08da437a147c39b178a4ff4192832b041e0fec7c786531f7a1e3c2b7828f0b5e00e410793471d02079c48485dd04e900e68898b6b1cd200e479f4e8182f2487c5d3905d2512107c9ff810f20350a3e3298fbd041e0a3c3e389270ffa3a042828bc507f64a640f393fd064a083c1fd8f4507e52f16329820f0f824ff41fd8309178947d62d7820f0f1e1834993865b0a0a18848ef9315266d221e3e08291228e221a54aca95048114ce0a88532a20355cc880469b8cca1a6a877c6c527ad43062a390c09f770d047dd4dc3a646370a0c2c0130309378633b8de09ecb1b5c8774e258f52389246ec7a911b9089611291f48a9f00942a74143a326050a54ac3631529035629580d4986b0cb461a418581660612258d3231ec9123e25881cb891e10020e4c1c9039525f63d4897ca58b1884b464bdd8f4e2f7295fc075123a092295dc20b07ed48fe382949b2bc225ba5e2ca070dba2f148d09040978b1b7491f4a5f8f1e2f144908ba70b1e2f145a78a5ea5674a446234ba79646085c6144ba597562e942c78ba6a5630c7c8194a9f8e0a271c734938500e2023c54f891d2d3e1e1c1c2817f2609438e9cb86190936438a022c045222615ea955c3e71d7d2d461ea83cd16a13d165b591131cd200e47a241b3a32a0dac0d992ea930b1e644c252a98d7e4a3c9458b932881338667095b0953f0a9425483c72b9613ec54f52a7a72a1b7482052978cca40fcb33850b18992dfe38282a525ce2dfc3958310a52b58ac9488daf18994a46635858f18a9033e38980cea5170dac1b2812f1f7542b638290ac930b1c144c252798bb2495a1c7c7990a8a1ef40a991f522a20e3c22488d6a4d30c7c2a84a05940a107c042868aa47f281c72940a3810a08cc11a80a28c671c0419880ad285e20a450a8779247d14ce31994a6841b14cc032820c99c30104670526784020ffa7acc7851eb1497e94f919f28d52a869d08ea0935b083c07f440d9ede4ca4776840d1359187630e83a3025a080455081b6a4af04b41009607141504262a3860f02123c0278ed1f5151e3dba505c61d14152c86ab68b0b96423c741ea8b0a9bc30d2c6f0525587362f12928c635037614043af524d87ce55ba924c39b1f59491e1008db0a47f127437b50e188de438291ec603266d48be9178c16a47711ac96250ad86324e1430990ad14ae25bc14f82eaa4732e941e78c28a20344045d5523587363062917d4550f3e1f1c9b28dae859f0b3c168522b841e0b92854c46b08e642a2913c47308de05d47dc89eca44330b4593521f964a085c6154b3587aa0f3459a521988f2437a905c3d924b948269048b28961f482c1ea83d3161d482e5d383d7164948169028b22a4130f5c1ea8baaa40b0f5c1ea8ba482130424400515ba712456cabc83f6a3f71264a248611280237d428080c1021501165b580451cd144c630584ba82e305d40b881d702a9429e24c94491bea42c427a94688ec348fc193876099c34334b3d80af056d221e443904b01b60e647c28ce10da255b42d78df386ca0d143c1878906d6474422490a70b5218840ab91f723b933861cc836b2bca514c6448b3f1782325c3cf91eb0b9a01f464d830104fe3b52167c277059d221e1b2888701b6020ca9281c3068a0cd43ed893111022304670836b021e47ac8e89129226237ccafe83db2ba61c3c146966320f24324482853d229215b26f9ccb5193a32ac83f8cbe99c354946848cef19f6338420f853d27e1221e1b283450f0e1e7c443836b23a204bc41691eb195a412c8fe84c51f7651f424f8df2a3d7083c9fe868f23d63f6c172482d8bfe2d7ca67820f27fa1a3c2ef882ca3f31c0438f86d7127d221e1b28789110d47ae1078f34a0970e640804c05aca2412a5f7cc050c022fba8b5c7a322d5476e8ed91b09437) (ReplayFast.packedGroup 6 0xd4c849456d8c42188c7e9961a8a83136401c822d0d1a4d3c47588e7124e24249ee824128aa29bc2da8fbd2c360cb4975854504164544a9587ec89b3548c2c794548817319c2c78c50859f0e645c3425180720b3c128803908164904339949b29421504752949327fa17249ff832b02a21cac716440b848200e2167c039045a02e415ac03904824f047de4251930a09020d9cb390b1e2cf206cc39b2835033e38794e08133107c2b640858f32151c4a8871c808b08cc16840418e2a43ba01cc03900822fe4022928f010a074440f86570b5258341f38349106e0e6c6208c73014e2e2c62d408580820114947803b00722fe41cd8c651656021406780991861033e947839b1882319401d878f042e12bc4848c5b2ada1e8cac98fa4810b00e4022928f00820e6c632803b17f216a4042809987ce0d2441b84af18b502161cd8c4116562eb403e8c6500762fe43c78c310fb612bc42e8c5b059e0a3414a80a72b0e55b42d78b6b1f49011602080390f82157c8a388872552036ca29879f0732326c644404180720214020928f0076011404c86cd073648145918c4707a230a41f383492c1a20dc0538c3d0e263fea04cc045008200ec947808500720e6c06c81b3019e4b5cb06828d0542029c04c803b0e3a4a42067c041007600e40428045251e0e6c06c81b30b1e2d5c285825108160f443cf80cf18660ad448589230f8e16d4ac98c2c88170214020928f073600ec01c804501b206cc2c7825116ae142c3cf80cf165a0ad448589230f8e16d4ac99220856b2d5c2858daf04d6154457c870f063609dc1418705255e0bc44f492a51c9d033e3cf903f0e2a033a128cb2507a230aa0d9c39b00764a3c5a78c6b25ae583414680a72d061c4c47d8aa7121209dca6d40d980761f6458581cf24120f9c1a4850b106e2d4431185b516f10266b4194f11b5d0116020803b251e02143ec80390b522c2c1f3834914d607a41cd879f106e2d44904862301b1010604286d1008214448a383992312320a020c099010a00e40229147110e0e640bc858f068e010448480db0fb2462c6424179967a0f4464340458132021401c94551f7a163c285839b0732548c58f83d107ae30545d08045014e48bc34485af0a1d033e54c890a8133033c36880990a21033e0d988868133021401c94550b1e0e6c1cc9523163e0f5ca238ba0810b00e40bc82b5251e00ec92a839b010a1b342578c3d2ada16dcac98c3a810b00e415a928f24aa1e3c1cd809902f22384484803b010a12bc067959318c2154413b914308363e42067c03b095e163c3c792b31896142c22880ff09b253d2042c03902f20ad4947925507360264042878f123623544708909104223a401d8c6b2ada094420580cf014d102e4b482a30e3909462d7928f13e631ac01d8c4d252a16ccb3380a718b2198c382896902a6114407f829f279e53d4105840a810b1e3c042803b0f1e2384257890904a2564c5d4926918c109469599269174902165948c6b010a4ac45d54099873600e415a928f24aa00ec0bc80992ada09443e186cd28ea12bc61d95931879094615a803b00724a3c92a839b02f22894257956d0b5e1b5c12888bf2b262ea459382330bb922fe1cd82b500764a3c01c88bf174a028c2ee4a2587360ad4947803902f200ec92a878f16522e140428bab2a66277caa180a68817003cb2740cf8cce033c8a04099865a4f54795919525d63afc10581d907da0f9c06280991dd6102c78146cd873630fa15ac6d1056a1b341cc8039110e06cc8e3878f0f3e2384a3a8909068e010406d8c92868f036c654404186ca0d1c1a2914706d609ac2a8870f063642141788ce100822d72366c039056a471c06d8399144a55b42d78df319590ad601c817928aa144415a8fbd0d9a163c5e28ba689b3188426c4bc58a2200e4a2a850b238e1e3cab684af278e16bc38787130736548cb0d80a70a8a4f3c84980451e5e05341a94ba78a22471c7de94550d9a1e3c470890907360e649348ba0856b05e415a8b858dae2e4a15ac6d10a2200e48e381792ada16bc36b825107360e64a4e8b1f0bba2e820bcc039056a05e494785a9155f495401d8aaf073600ec257878f11c255b45d38b850422089462e4ba78076311c948822518c12e164a089092d1640fa557d2550f1e0e6c6358c670f3e1c544108a998cca23a447a94eb269d16a69ea8f2b232a4bac75f830f255607ec1058ef9110a026449680150e423fb2288c39b28f105e601c91c7056a1f04288836b237206cca2086dd228e05e41b283450f061e243cf91fd0b5e036c8e88cad089216a40ac8e528a230e6ca2a8fb5238e1e3ca3c858f11c212bca9189092c36151453791511f7a1444975820b01310ad601c82b5155e4a3c92a839b251e1f04a208a992ada16d42db878f104223844748909170a08949598211252e30ea112cefd1b8e089212ed29f233e0972557c2b500721e3c8e3888728aa3ef44708909073629bea3c850b207e490215ac03914de4a3c1cd925500761e3cab68a990b6a20844748b85155e0f9c15a4aaf807655b42da803b2ada16bc3c7882111d22abc5c28b6b96d63c725c2cba9294a31725b5c7990f7a054c1c78f5915b12abe10894a517492a6604290c518cd29be01c888728aa471c7da956d0b6e16bc1cd8fb52a4629bc053850f228129be38095da94bf)))) (q (q (ReplayFast.packedGroup 6 0x432c37b82a909ea1cac39a492b8e06457456c892b07d624d405888b2926b0fac56c8703123a2854b10492b8c3e4d343be83f9078a0cc40bd870322ba2b6450a962110c122fe104861f012a06e40f0870b272e275c2f88a1923e20c3c89d48a58c3e0254385915d041206e48919397080a3fe40f0888713ae47c2443c1e707e60c3c18b935a8fdb00aca7d46d1948e247232ecf2f16b9185e3c88d1b1612153e1e688e085f324a446f89270ffa248445292d505f10af611690ac81b32e947d68b672b7603645d292b324722d9c15e8c2a8a5b185c49544e598b23134a258c3e898f0d441e240938da2024a254c4c52ba23ed2247d119277d0a6e24c8f6e83ff175409994ca82f30e5c2db945481b330bc2db8c2a8127036473880d902f207fc2478ec70732024c8a39317008e043c116932306861e6c14d84a9195a30742a6812314422ec4272826d159512a63cf93dd2aba248465388e711764182247cfbd072e0b3ca2a85b715ee1e7caae8277098d0b3e107852c83ff05e404980d903fe4c8c1679147262e58bc00b967123a107fe0bc809301b207fca2a848f0b6e0e5e91a83972a45123e1cc80d9012605e40ff84c90f3e0a6c8fe839b1efd07fe381820f25b20fec3bd81ca82f3024c06c86110e0e3e6c3f193d1157e05e40ff9455073216dc9ee89270f3e036457b955d045a12a4a4e41ffa78207fa0bcc6110e0e1f8c3bc877b091e3fe4a2485011ec50406598860918a9024e1cc88bf01b622fc06c8611110e3b9432e80930a9e04040bc870b0fda24d4576892727ba43e42db8fae926b32345a147ed991e0f445a2454f85361e7c8fe85af195a37cc11695330fd9024e45f80d90c22221c772865d18e2126449a854f012608ec4718a7b15820d9a49ac887053622fc06c86111dca1e7c82591fd0b5e32b46f9854d238122fe443879f01b2515420094751ce248d22b7c20f0add221e76380d8903f1e7c9ee91fd124e2bb45ab47ed997651d4653465d81b21c1c3088f9b2c3e19741968ebf25d61f8c82e81d904161dec44289ff1e560bb449694a1098648ca32ec0d91f3607fc1cc945516161974302839b163d1976a2a879f28ea03648fe85af1fb248d20ffc6110a5607fc10793270e1e19742d796228f474444873893c885b186c2ec842c8eab3f642e883468d9b1e4411c9116856b0ad4328d3b10399185e156898c8bdb19cc38186110992024c24c8c712a4248dc9f782a3005a061439588cb1ec115b624c86110e06149c84c833128d10d161b2836b068a47422a7c611059e3b940498c7120250dfe2928617085e0dfc2e889ab126a19842f691ab099d13263088ee508a510163858617281e1f8c3be8779080907363858611093207343bd87790bea4ae4a2481e10e4628545278f6089531c2c9ea832d1e564654516829d011a1c3c49693130a3a13243aa891d0efa283c00583c488e34c8c385847126460d0c28c8529123a26c47db4471ac8a13320ffc52b03fe4ec430b870715661d7ca3484911051024e04984311389114e24c940109521e142474405854a4b8cb4f93551239100659a8a5e868f1264381854724d610bc8c68ed903c22a8a167c2a525be11c420042b58a56185c38184992822455c328946901ba438208cc70f051a4d6a06cc6d101b200e411681190a9e1e448e3856d056a036c3cf8ced0b6e1f1c49088e711761a1410b876f1a5a10142b442b587323252148c29117960f5c5a44291879e0f4458641b385221c7c36b958722be1c043ae849d1ed64dba08cc6d101b2036c0d980d90a9e471c01c822d059e04641eb82b5047608f422984450732163c51a83470bbb142c34c445381b200e42a791c7059e04640d983d7056a08f411d879b045a1114366834326464c5c09183990f3e28d465e81d32aba32e484a8cac888b3afc975870927aa0cb40ec820b12ca3dec014956f053a22149bc8ef9131624b42a985010bf90ad6222858f07320ad2222c399177d046601c822d07320462167c0d900720b3c11e844506864c8c982931701fa204c1c28dbe888b1e8c06c854f059e00e411d823d0bba06cc8e3822d088a0f4469644458b1e1e7c3c7891523fa252c3fe8cad0cc619941cc87050f3628741a38ca504d639ac387844508a51e8e06c854f059e00e48e3822d0f461b346e186798cf236fa3d1d143083e1b8e1cc8ca08d9b0e640bc45dd8e0a3afc97593d503b216ce4b2820b005228545ae42cf8366153c8e38039045a1e3c2d985dd0b1e0e6415a82ce8bbb471c01c822d0f1e0e6416783d7177d06ce2a78399036516ce06c803929060a442a791c70f3608b49a685b3209655b44a58cad0cca3d941cc8bb08b670d0c98b962f008e1a8c2f583c88b531c942278faa8a9f03643cd803927fa4cf42a7456d87322cda2a7c5df041e1a3c14891eb07d23a822a0d03312620c6c41c86e307fd136618d903286a700a42a742cfa286107c6548bbb25622ce215acbbb07ae2ce2128d34f26ee239208cd5332286107c06d8ca681b31444368839b007208b406c80a71e3e2394473910f11aa242412882b50232490412094551b5e2e147de42b58f3e00e411682cf2ab9094601c822d1e3e239c3cf85830569046608c8ec1110503661cd879f01b2182c01c825109b2150412094a128aa49045c28fbd0a1615b45bc91550b6a1c3cb0d85711e5e) (q (ReplayFast.packedGroup 6 0x45b410c85d908220d2e12583e70c3908662ec861b085e10d48838219069510463cf87ed0bb2053c5c98aaf0822441c73a8433142d1046116803b00c64a94122821b25ae104457c83f907b2553a266c79f09990c8645d8791138220843ff8320899b00ec3e3892113821e8c3db434b97ca3cf42bf432f906e4a7c1a58f2c860b03144b78628856f3ba4062414f829e0adc3cd9349251d00069e086dd0f761a3c1f785df041e0cbc9fe83252322048c099812f251e0d043cd8dd9144e25bc406844b2532403c2808a1d00021af215bc14f27fa083c7638e7b0bbe00e48b6860d1e8d053e0a793d5056e37648c8814f060a149c214832d25d63afc1d183ed041624b40b18165018a122e27f847e860b0adc8c8919306820d9411d8047029e1c2419692eb088a0e8c2d942b7829e0c1415b86d727aa054c2e6852707423cac19692eb0746082c4968a89272a169c8cb43a182a61fb4b3089f711ae468c8cb4305860a0adc49e814f0076149c75f892d07b2122a15bc14f27aa0cb495592eb1d7e0e8c1f6820b24ce00e417c821b056e28548c34305829e1b5c2ec814f060a57742178527249e419c23f816325d50c160a787f10072053c3f8814f1772091410d82f9a5d6082c61a414f8f821b7475a84d5251e1f0426a82f91ce21c2c36e814b012a139c275897f14123ec4182820102e6053c4658a0f12dd052e38587bb0742596c1a494c325ae0f9c14e82a1071a232c0a59645005a10c426643a194a224f4385803b1f6217b440f956c85f313543e086dd00721bb410082f903ee0bbe039807500e2577c17742f989aa3c6401c41f78072464c924803b040224f40c68791025207dc32e93dd2ada248448f879f05f222ec8878833264213946148c3d0cfe47bc29e83a1122d19761ac956c83ef492401c8201127a0634467879f03ee5574087835b014e1c149c281b683ef24f49ee892111ce1a143b788bb119e15a417c41b78c261c140fb81b70e56060432e42f9927a4f7449088bb20020e6c61d89e105f21392376c5d90dd913563e086dd136213548c9823d0476464409188b5264642da45ad19103f2204a2f9cb6d12d622d416744d593621c2c3e086dd0f760ae4a5087ed22da279c49e82f7031a187c04a820112fe282491681b913d229942f992cd08d6135217bd16d29421c2c11687bb0076524c4ae92d7069227aca61829d05b60bdc46586111b912576528893d0e1617b44ae4a5187363ae24f3d16d0fda1b743dd85d92bba10bc8ce81310f12086c12b93551d8a1adc1c5815907da03144658a1c93631f0436e89b113ce08048c9893d13e7464c8b687ed045a1eec01d8129048a235c12b838b07b21e7c888955d0e1e3cbc57b4129811e04a4a1249e7936208b43e086dd00762d7c1a689e72646526c56a88cf0f3e55745b283d114a1279e4d8834d2322048c3e0823b047a0d043cd86dd0f76389a22ac79b047608f43dd83412322048c713434d80760d3496b960d0dc224f41cd8454869b24f41cd834d27b91bb650582010dda11cc0d68fe693631f0404286dc92bb233c40fc81f15f1255e05f80c10e6d152e3cc854718e22544098854a925754cc05348a593e616dc4f3444994c21124a6446179f7e4acca6f840b8816310a2a7c79f0f8e247c88789210c2e239c3c891fd0a9e0d6466b91ef236911b6479894108d91ffe1ac87a28643319c62e8c51165a188c19089048f6f00ec3e3892111ce4d3cadd955d165a0f44053960d18651e8e45d88e7269e1a14add876f07aa0d6c2b48b708def553c05345798f6e15e2327c703226e1bdc942808b151118ce87f86f6891b24d43c2848c8a2304842888d07012514460908179012512a6383842f28ad0e5e104879b26810b3e6a3895684eb1af423286b482f304ac1009287135648b48ea4121812604840bc84a90d7e2e4c2628019040218cc1ff417984ea0486049812102f208249cb8a4925d63ef442885c912ba22941674179812608040bc817f825a44fc3278fe682f31444090809304024bac30f80952c7a48b40dc810f1f7a51541cb860102fe106c78d817911a617c43cf87a309261ffcb0d8f9f24811e8e3cf93dd23fa1ffc49083590ede498a090c0931cf6024c090813f0a21163e4108dcb12951446a2a83970b1e1442327c1dd1e6514b63898ac32102407c4a04121824254dc04941219d8e024c100812089274f7449388f11242239c3cf8665269e1c54a7541218242106c0bf42aba7ba249c3fe87a328920f64387864f07ed05fea2a839702f21804791417b88e62232090c093154604844eb892b07f629bc44387348243024c551861f0e0656ac4d58a5f024251940db808b02fe05ec1c282ab1362124c605412194be024c4d58aa30c3e1c0cad58121070a26c42498abf0a5a125c26a81b1078a289483e4abf8126187cad583e907d6031404584d689271c0c24984f512a92a8e049813714bf51541cb879f14be51d2537d1b707f5297e1cc8bb6945b1c0c8744a258896433a50ec6dd089e11fa507c61f0922134a4bfc46f08ea25fa4f4cdd11b6d275e383915c936351bc9ad82ad00590aae39582aa935704a4aac498d8a521caa49ec39b1f7d14a624c8703011614a4a084935893222b2155c70326b61bdc15591d6891b187c24c944905ce060c78b848c8e6b187c24c817d0bf10aa638189e9250a) (ReplayFast.packedGroup 6 0x1c8c0be8f0d1329028e3818ff9093218ca007c0a30022008c00782430332003c05180110046090c039803b1bbe4a3c153836f14a2171c197956c86df4eb4051432f87362292153cdc7014506669cb819885231e445cc40d98472253488e834a814b579c05340a38146083c34785df07da3a82051c0a32326003c9478f871d8a3d4ca3f92d71a26597400b8a3f045a036c8c8803b014a3e6c3089671100249d41ec80d90f8635c4aa782ce81b31e7caae8b8916310296116810f01b61e4441680d9014a25ac1eb893110720a4403e903303520c6c8cc42919a3e344206cd3dd2ada248440a88330521028e00780d90146084612081999d8e00e20a3c49922ae27148658015275504b6b5082a6814703640968a51001e090401c803b0f22051c49e87bd120e2c2c48a88eb073603fc05181fb041654cc9a780a704221c0c2288516828f03640968a51001e00ec0a389071641051e06c812d14a2003c01d832f0f3e55b4587839b17522c1c5d588d30332051a197c0d9025a2944007803b0f3e4f74ab6832f1242247c58783d716a2482447388c32816234c3118b79229e10844d380d72072208a1a6c239069504b600780d9048204b2162c60113a104b6738803881b339ec00780d90b5e04b4162893c84af054c9218a7504ae298a1a5c7910b1d0b1610085af02a6491c3de83192cfa18c416283ed23950b161fb885f253d0ade18c854d056d04b609694cb24ad036601d82c5040206340078f19069655b4880839b01b22e945d1899f133626ac1a68ba902a6505418c85cd0892472c0b9434da7ba24a446f891f221e1e7c8f7862313660f748a7864909da0dba06cd56d07364f7449088e70f3e0f3c4c794a501b230cc61580a70e3e19cc502944924710d2e78c803b27ba2484473879f058a003c924839b203208cc4c794a50d0a029c7f0866327de51244c684ad1d890b1600782abaa6e49e206cd56d27ba24847fe832f16ce0b1424980d91866029c33982aa865f0f4c3c64321a4d644fc88587bd1c9200e20ddc7030932455c28c8df50f0a3b647fc81e103750bde293915685df1e642a3854b05de35bc4a8813085df1e642a3854b28c60d244e142d78e564d6a10ccf27014d07de38091048297414c37e84fb13fd003e007814b0f36464c9fe81f725b1053e3dd840e801f052c947823b045a464402391930266048c16b800f0e161c1416e92d704320bba007c14f02964a3c16b8b932322048c0999193045a011c007807500ee02cc05a80b724de414c31a82190c224fb216bceb511a108665af80b7016601dc039810f00762b5431a85fd0a764f745488920801f052c0a78b932322048c0999193251e08ec11680470432003c19282d525ae0b5c85b82efa32600ec41685f314361e7c2b342d7870a415c53486fc801f052c8c8928f047637640919193008e003c2148471216d003e0a5800f23264a3c11d83ff07f2082c9268f7a801f052c8c9919107464a3c11d8dd92c1a344c007428f94ba0fda007c123251e011c1c283ff07f2082c1f6800f08bd0866091804706821e6c4688a33144107de38582e30071056e03a807105d9052e0a5815b03ee39ec01c41f79d8e052a0adc14b27fa0c94195916d05c62144763815b0c321f8c3bd90e282b70e6c147414b84323ad417b814b0432023c49e82d706560804177814f1d1a1eec01d81f70e16187c2758095135648b4190815b065e0bd41c6844b085241f41a486f520210cbe1f7888511963e8a190ce1d0fc507de0a7808f04020bbc5c98a6b03ed0b5e0a7821902960bdc047820105de2e4c12584e707ce07da047c20105de282c047832105ae37845e943218bb20d2a17bc2191d6a08640a5825d127a08044f9425d8f32282c096808f2b86151c4a8414b84323ad410c814f1726097417b814b00710bde12e8219029e2e4c17b834c85eb1eec46b838b071a095c710425d810a086610c814f05ea1ef40a985cd06420cbc100924702de018c224825d07de499c1778aef1dd2448c2e681530f7a113477494f50ef61e24279900f08f90cbe0a987bd01fe00e40fd820b0e160cbc1f683f5109a0bac774939514c50c868b683a085eb08640a78b93007624f420882f50f3e1f1c49088e706420c942058f0f0cca123c385861f09d602547d893951d8a135c20d8682891f0e6c959440b86420c6c01d879f043224f43e389270ffa1d1c282840b0e1613ac9668fb1272a3b14248896e881700ec3cf893d0f8e249c3fe94db0e2a00ec1cd840a8643086449e814f172600ec12584e707b20f9c924854f0c2d0bd62088219127a053c5c9803b14a200e43cf87c71242247c49488bb221e237c247831b06423c3c1cd8c6b18aa318459886230c920bd444185050836455c053432180761e7c49e87c7124e1ff4a6d87150f3e24f43e3892911be24844918320891f104401c870b029e2e4c3e092a705d5104610c893d029e2e4c01d822d29421fb48b6879f2aba10441009267064a0b8c9c982d51d8a25bc0949145043e0c4457b441180761e7c10c893d0f8e2484473814f172608b4208934f1e1d10d687e8648882300ec24784cc8433089410c81bd0a1200e210cc14f172608b43f6916d0f3e086420882d505c24b5c5059255155e2d3c1cd87b70b6a4882208c14f0fda45b410c85d917260d2c557841113ba2d5a208c14f0fda))) (q (ReplayFast.packedGroup 6 0x8d408493db036e4b5c1f3828d07f20c6c36687fe836f4f6c4058235058206da1aec53b08361564a4042c1aa660d2c4a5866502223d9412ecb9d0236359a0dbd3db101608d41a5894b0582199408886d7094d04466b1811b1735042630d85d9101608d41a580d9821e4ca2047ce83001e044406c8c8118da191463d8109011e315c10081b70252095c63187a90c460d74aa880a70f46184c3398095245a07e49f7825d03710d76300864518f608b413b902f0a0a142c3098c490e160254b1f84eb245a07e40dc80a704bb0a8c07e802c836f37740948256811f09740474109801e3a0c0888c8118da03641b6839d10e22274084890725ae5834631828d014e1ea431186670e2626dc92589912a0d0426741800f02222ccc6de8c8101b2191463d8c3909aa55344848109036e09dca999143014e17b4b0b41b798da1d0c2a88713189217b40534109801e04447418dbd19022ccc6368c392a9a242426a80d90c8a31ec3dd81b7063609dc1d1894b0a1e198c2e18108836f1d0c2a8870f0e2631240538f2f085904460888f1901b2044428482011d06003c0db9583012a48b411a810f087e1804682969d224a219c33388eb06ba366221fccef0ace4494433866711d6359c1aec68b083627120dbc0d9022214240078e83040206dc6878235079a450c1a594f3215506de0078e83040206dc1ad83cd099a34143228d0b06ba188c75a8cfa86bb3a0c0078a5514b234140c6836d0252095c67d83cb15022c4467a87170e3213448dd80d7205d06de0078e83040208d48a1834b129654cc0878665245a521c0948613159a06dc85f4215883e359a088c215001e3a0c06c8111120e583411a82c107aa0d6c26b8b8d173e2e0c7f28b9c85834f6c4a595330ede2e748bf874b1acd0446741800f042a4f6c26a811112ea045e11a834a82233a0c007821527b603643c884d5122a23ac0068b77297619141ae8b9d1736107c2f68b68801b3a0c00793db0f22135448a88eb11c2250411a89e506964d3c3b4876f0cd219ac08d81170222355454b8a9b1ac600343f986251136209c1608eb51a950b064a088c50c4647bc4dc843f0b2908560078e8301b2186c741800f046a1edc1ea84d5173e4b5cb06828d0dea2e7206cce83001e03641608c81042a0634741800f18da315c3008bb506da19143c682330f2256ec48a914310b20a2a10ace83001e0b046408e83001e0db41ce886f10e61914422880704290b0606c8e83001e1fb40c682c10afe124a160c00f1d06080411a836d08be1d1c78c82c11007366c3008d68858317fc18f88030e86242442a886305820b4a401d5830e1e1c4c401880f9ace18046cc48038e06512424c87850ef21dfc8ad86fa8e8f56eca99818d0f220d2c48a894b2286043c42c86630cca0a2c6d590ab28ca01e4558939c85172424424831f27be1d1c16989bd135e203c423828a88bf3a0c0078235180e273c60989cb17e2180432295bb0696252c8a18c0f118a250401b81150ac61da4334866b083e18943f98be3112a117c21f8257158e2ff23f6c0d9001e3a0c40593db0fda4b5c14688029017523c4fa4803846a1ffc3c8834b122a25d442c93de8fff1ffc1a547eda7b608d43c88493069654cc48a894b10b2198c3ff897527be1fb490390788fdb4f6c48a87fd10b24f7c18f87ed051a1d0c387935b28791ffe5f8811b163903660078e8301b232041b6839d10de21cc3228845100e0aac10a47f1a14218d210acbb5046631b418f87911b7a2ccca47962d22864cdc88b8849242a085414540d9801e3a0c11a824101b21fc48c287bb0dba1cb488f90488fe34b5c156871c86930d243dd86731e010366155800f1d06021406c47ed863e49a48198b8c81b3124c3f682350bb2036430dce7119d503664a595bb01b21994484861b1b2a36a49348d3c8fdb08d489a87b786961edc8a147c3976a124c61c84a71556445a3e0ca150a4224b2253c7bb2b0e12b425347b7821e106c2bd434d87a60d323d1cc4910662364401450f8a1e450a3c6cf1909251d96a248c488d131a24a9f89fc8deb1c4c55346ed883e0d7233fc63d06b64082322c6cf0c891976a1485928c8b1e9c38a80b9153209dca8f463d8c461ea456e920323bd18ee635860118a90b161628be70c122c4a314c70321d9187630e863d0c763fba30ecff10c8a411a30bc73d1ca117ce339872b018a42cc35e45c79fd609c472043f18b66408c1f88e468b6709dc133827d1cb1169e146880a84a31c6c1289351154d163ea47849307ce20c44fa8b328aff003c1e98f191639159e62b836119dd157683c8d692d06359a2a7c2ed05e2086c926453f8eda1faa28cc7030a7e1464197454b886202444e244979b2a180c69e44198e06289424b84188a7f1c0c51685199db206043754517a7ea0262255c7910c0e12aa27dc791072513ce636860118ad139e244876486bb1e448a1882106ba23a445e89c889cb08e419c87910aca4e2a26bd60918ad13567ca8c3907aa2d62266cc57079a33ba249c493176a0f3c61c449387a60f345eb448f82360d8222fc2011355108677789b2882314f429f805c881f4764179440b9e9a22e21eec79126b20d742ae43a198da377462b438d97b22f6c5f342a78c1e0a9a1b7d38921990cbe7fc944927de3b6478681e115110a9e2a388008333512476c8ff90e42) (q (ReplayFast.packedGroup 6 0x5940b18a150e6e3fb427f8f7b0852478a084c0072326003c741928f1ea6464406d810f0211003600391911ea64a3c741800f01b6048c047800d0d7e51048b88a27032a1eec8c980db27b646440878f53251e0d043cd879104864914a3f82e52cae01344f5959b1a26070c22786a9104250dc29d88bd2696498404c9176811f3d4c12b9676801b003c1b6800706aa0e74437919102463a0c7a9928f001a023c0cac23b1435023e3dd919301b64f6c947822d23223d4c3c8924528fe0b94b2b89eb1a260f641f681c3129654cc8a18769011e42ec8ef408fa7b61e4448d910f0f76043c2f980c724c22064af291490fd2477c758862523de1c643138ab71115003674180072326003c06d93db2322048c087928f045a3d4c084823b011e065453d800d25ae0f9c9ca86e1051d06560038dd92322048c8c9960d0aa60032047c791011d04269ed822d0f2251fc96b81c3011f252c410876f0cca22f46b191150ad100367418007251e08b47a983410f36003c00683d1171a2e7c5c186450c461ea45cd95510f760ebc5ce400d9d06001c947822d1ea60d043cd800f1a0a343c67d87a90c8a188c68595510f760ebc68640079d06003c0478073002200840388a1322da08d40069397041e26640ca8006801b3a0c047800f001a284c0398ddf14b60f3411a8019016e02d40598071036e0422006c00f1d06023c50980731bbe296c1e68235001a006405b80b5016601c403981b7a746080467c810f1082560c1a5400d9d06023c0078ad1160a284c0398ddf14b60f3411a8019133218143db800c82134f5450980731bbe006408481b6817f57940ba408f811e177c1078a8b1d06003c129808f041e177c640864518f61eec3068ea1299e02bc05f80c307da3a3412c83050d8e4a0c9b08dce84a7023c73d808f041e094c1fd83ef07b24ff4192885125d63a0c0078a6b0f221354763880d2a4a4a643ed862110d208d41458ce323ca123c8b8428baa4a1e444a5876923bd094e0478e7b011e3a0c007825305161afc160428b846a163c92d82c3058217fc36b834b129619940884253811e083c74182530d7e510474685df15424ff2129ce83001e08d4047858f0482083c535879106da177c76382532a4a1f6c470834b1296450c3ff885d021e25d4332816f02ea4a848e780070515094e763820f14d6094a172cf3b07450b0610785df0a620b0c1728e3b0a920fec1988824856726b42de8f38811f3a0c159800f011e0a1413f86c518f61eec52586bf0f22302416087c307ce461475b8f62858331b46de860104ba315a159c2b31e320acc741808f05821ef40a983a524ce0ca419882b685830acc100800f1d06023c35f82c11726338c2849171079a1b3c6cd8d871e86180429e899d1a8248b4087805c8583003c741808f0566080435f824109261b3c36282c104ba499c9d48e9306520cc441483d9001e3a0c11a8349180e34146b98d551b2a1ea427284a71b310d263c88ef905960d2430095830c3a358c280841c869323844a091ef19f60ce486442cb8e0228543ad42c1801e3a0c3c88d9b1b0e0aac3d491711e8618041ee867d08210ace0478e83001e1e44159890725ae0b0495582a123ca1c741ea93db22e21f6c410811b046a1b3c43488bd1e862b8a160c2b325ae023c35f8e83001e090440582c122b25a0472942c187ce1afc160800f1d0608d496b828d0f2251041a493db0fb61b3c142885d0596304a160cf630e021c84a3942b3811e3a0c15983a51812003c741808f05660e9426a8791071e10b49ed87db10ba21a444086c51d6a3f541608c0f2bfe342a216ce83074a1afc2e195931bc62daa1c7c6bf0e02129c1c780ff03f6082c50a875d07ea497a1d2ceb528810ace0078e8309aa023c35f82b3172610fc8f294410f2218143ed882110d222f40429171046a117a159c2b3001e3a0c26a808f085a08d43c893db0fb6208442e8869110222f42668b1d16b20e945ce44cd88be33bc5f895ff1acd117e08d8ae306c20f2a216ce710bb21032159c08f0d7e3a0c00782b3172610b421fc6cf1b3510b6741808f001e1afc1598b9319c6479426a87910c0a10b48b8811b0fb621a413f8360885b1afc5c9808528810ace26a86bf05661b3c3628d9b094e3652159c2350d7e1e4415984a7058210b4302843f104222f436289b51ac641fc69e443f8d7e15b2216c7910bb2186c3ed882110d223a477693290836043c99f42c18d8a2e6a159c2350f22510467191e50c0a1f6c4348361023602148b841ad8f22278a0d4c94923dd023e0478e83001e1e440d48c6d035a0cb497592ab1d7e0e8c933820b187213541ec83ed060a1f046de8b33014e54cc10b822d12823cac8f7929b1bce465c63141ad98da2ed411981ad0402499c749825d14d60ca4198882918ae124c1598601125506b65da87911b7a2ccca4795331296029c331866518f6561c38f828d13be1d920d4c08f1d06003c0d4820124ce3a4c9758a6b06360ca41988829048208d4249825d05660b04ac1870722421474248942f257225549f58e0308de11cc0d642c18f2254cc3ed834b1822217408782d300f25092159c701142a1274159425d84024bac15541a9811e3a0c00782c1065a4bac95587091d7e0e8c0f4820b09aa0c143e0854f00f2511c9ed82352a6634345ce825d06c245a40d442c19016) (ReplayFast.packedGroup 6 0x4003800c807f00ec8c8810f01b63a0c8c980010046001c5aa800d80322a945438ae7001a234a01dc001000e27ec1cd8e8315cd00364c086091b8e2a1a000c001011e0032000c03f0f7600341a0928f1ea646448c98123144e000436b8b8500990006003800d007e4f948c8810f01b6000404f82c9232637a47a9928f08aa00eca3f92d7162a55b204fcd7b1aba1ea429e8d8f1d3e44a4190862307b222e48b08cdc80034f94000820c807f00348c98257001a036c7419191021e3d4c947800705fe027c11d8813007e06549758ebf1d8a082c0b2816307da0acc3e08ef9088e1114214847e807f020ca2080bf0f420b243e38921123e22ec887803f11762dbc08589bf1af2074c08a960d1aed045610b8cf2821735346a1950b1ab502fe6c78da1225235ec6d282fb1171027e0038e8305fe464406d810f251e3d4c7c3947f25ae2c541c483d91d3e00ec3d082c923f90036006809f041e0fec1ec8a6b02164ab44288ded0556001c18287a90bbe3b1c73d851f0cae0e1c32f862123bd003605f800d0f7a027c10081530b9a36c4094806508920ada006c115017e027c003850927ca2e140068259044a180418283210f52188c1088397049600ec525873b117623841ad91288497001c18282590c02092c1b643979cba3692125c6230a1625f4125902e86db34dc1cd8c40860b1acc6bd4211840248b408781d199ea0f649d44115817e027c00385091d0608049759441044a084408a8da50946074208ad441042235ec6d08da50c460454b4d42e5821e0b2e940816a82170fec1ff83ef12dd03fe7b98f7a817f02fc04f810b288e153407f410b817e027c75f83e707de0fb419692eb0e12494410580c50f82262c2a7810b0c220be4952952b1bce0fc2112c6c31b1d02fe05f809f0a9a089407fc1530f7a03fc77482b383f6082c18242598596357205fc00706da02fc01d86c30d6616d410882ff010a0e6c12c421187360b9205fce832a0a001c6bd8d8f1b4a31d45ca83d50c460acc1908d5d0422269408d8d37225202fc20542b39d06001c6d280851ce25104159436f9ce21c742a38015227a0dba1c7c6110b710d2629d80a286430b242d88d5c856707446c7411591761eb4a828c7515ca2b846ae91290c0216c429e81148423363c63a8b951aba368408d950b16a624120e8c9611a6e35ec6d0850b0c46423a04fc1d1013e39ec108420d9cf63b1c2ef809d041e08349fe833307da0fea106c5df015e2a8410642ab841e172452482b283a3027c00381d10a36541463a8c0d046239ec7638b951a6e4ac46d2825d8dae0b020e8c09f0482001c9568c75181a08c473d8ec70bbe2e5404e8d3700fa194c36e94411dad02fe38787132bce368a04fc0bf0556027c30081d0813f097404f800705950aae04f80070d85074605f825d013e001c16585b703a10976190809e84b34f7449488df123e230c88782cb13f2316c3cf8ffb0c46234c29e91ef09da2de48a789a722d60c0c06b90390fed02fe04f80070d8602fc30082ff05560b2a05fc09f017e24f40e8c007007655b40e88f1917e502fe00386c300760aac0e884af0d65027e04f83a3017e096474185cd120e124c0a980072a0a31d460694b31a12357412e886506c10976087811b2c4a05ba12cc5cd120e49ac12e959316d502fe04f8e83000e541463a8c0d1b1e52cc6d28259063e241c1d28d09071e533488b93370ffa0a3428587431a6e1c3c38a935b0ce6368204ed1cf013a02fa04fce83000e0e741a48e83000e0904a828c75181a363ca598d7b07a6027c6ae85b10cfd027e0038d8f04ba155c1cb85d9000e303449888391156183c73885471f224ca469b841b021e01f4789809f26223b521eec61b27b50d261a483a39d06001c1cecd8f0c0a18041cbc007172a0aac6ae438f981a52cc86e911686933a0c00383491b1d0d5e100942486933a0c003950518ea3034a598da51af60c7c1e987a90c46477c1c98931222e53841ec8da111560a3438787131b4619cc37f935b091234dc9d48c7f17290bfe5fc8e711bd10b966398c5b1dbe31ba165c39b189d0a3e30884992465092e1ec831b04950a2e09e950c84b3241c249415b8d921c5408ed39f2a35045608a811d06ae50e417f8916829f19244c194c68023171c133827d1c85003e30b873d1cc900363c98795189d001e0078e83000e00340118011251e090c12c949b1602053c568822d00324c8c52d839713320f44a9985ff1d9e1ab453c414f801e3a0c003800d251e08b400c80230022090c12c949b16023c7c4738909029e00643898daf0e8629e418d870b02b5096600680231d06003c57a800700224a3c1218645029f4f5458240019bb219d494783410f3600042ef814e801b003412bc20f04a74ff434785df036f0c2475041098eae1b72076c72d223e42d2006c007011e001c947800d032a46447a983411d06003c08483890d7e30241ec83e707da0fbc1218ef9043e06dc07686b72b36055c22788b281db1e4407641b7a326001a076c76d18121afc84481c301b603b49ed82cb1faa477c9dc871b218506567c38b8521150426006800723223d4c94783412326048c08487bb0dae2e14513804dacae090c92290890e4e013435b80ed1d7904260039193001a4644947908b1d8a0e241f68ef902120f9c6ec92eb065a1c2411d892d0416))))) (q (q (q (ReplayFast.packedGroup 6 0x161a0a9c39518f504e609c8b9b055a36543028c0f07ae358c3c981531b5224543fe82df1a7a36a418f83d71b42510411995651296369c331811885bf51049344153855a36541038c7b1ac61e4c09c8b9b0c0a303c1eb8001199a054c7cd8d3d05be0db41198da085bf1eac3c983d7021e158c98b8a4d1a1618fc1ed825682a7081c63d8f9b040e31ec00091b9055a36546b1879302722e6c3028c0f07ae34f403e81530c7a21646c085cd013a3b6c136826705a50ab61568da10272303c10782de827339ec09c82ad98f6081e0009604827336546078001199a04e46d381371a1650341ed95351ac622044178949218614fa09cc139092e365460782072a3a342a103c001199a1e6c1e78da10f2208cc46e89151b0223ac41782070c264d34a2041399b2a303c0008ccd055a04e42468d0b079e0d743c88da086bb1eac46e83db23be3604310849926cd04e61568d95181e00046668da7026e342c09c940d1ac504e61bf8c7b027212a41ae8da086ff1e5400093fb19990ab66ca86011ac61b541bf82ac870704e4aee437f8a8e4bfc28c42ad9b2a18046b186d5181e00046668da7026e342c88f87ab05590db603e854085bf2e6c15c82df06da34f216fc23307ae1e4457a84a300fa4ac46d482df27fa0b0418d86bf05a65504103436d9736303c02d837f1b4e358c30495651f3636a21aec2331b5251048b2412d825a561a0fac0d103e90d6e398872a868f2d1c08d8caa806700bc0198e2e86830e6c60d4321872a587218ac06d24f50c161c1831480e3209403883b285ff0bdc48a42fb85f652cc11a8bb485f752cc60642f79016523c59942e787b61b9215bc701054a0cb4795969915725284021914d0bd61a8a15ac6cf2a350ab6a9a83db20510aae624839519390aa64b59172851f09cc1448e5a848f1b3c38990bc83a7112c29a408b8cca022a096c2410f36074c77d812c840f4d3ca43868a83a709043cd947f0086011c30c9003269a257cabb412d826e55da085c2952b1215acaa240bf9956180465f409f8c3e28f40858cab017e334c3839121013e180465f8059093659d4104852b2106081c4148861040a20943af40bf80b202fa085c0590daa02fc669409f979208cc3c8809f19220f3c48a885900b2334408595332b12334c35f831b127504a648e83c4817f2f24103810b1921027e02c820681231994119808b8d8a252a02cccc701162d1c0488bc907ae016466981d30932457c6668665046624dc20d82f6812301646698a3d0399022e02c8cd30e0628f4a278c27039a2f2404592931955022e0458cbf0c02123464883cd0672126402c8cd322be333466386650f4e08cc5b39407126e23641ae408b89320164669915f199a1c0c9928651241e0ad465a8d51289e2f2420d809f022a309c6558c910a7a331c094866514fe239202cc73900b22d1c04584990e0628f455494ff0ef218bc316812d0c9d022e0458cbf012218042178caa81231ce402c8b47091a32440488bc9079e331c11980bf197e022c20d82ab16ce24dc7fc89410ed24c0a048c0bf197e022c20d873900b22d1c66384990e0628f496685052c523334a908347195618041558ff71195022e39c8059168e4c3424c8f1b091a32fc4e2808b0122455c51e8347017e32ac30082ab1fee146433982a880b3334c6638059197e12640e9818d017e0aac17d8ed91ff20adc310841b05ce0bcc14691ed199a19cc91b832f0f720a3c15282ad078206248e28bc9106a1e6c1198cab13da309c1238dd6851f3b640bb8a3d192231c41478ef10026287c61342fb8f22074c51e88eb11d224549da83d11792114c64842e7a50a331c3398ccd0593103ca6342b79db23fe40f0862109321c0c51e8c4522ae2714663850501c20314a90957519990aae2a3854d195632d431185b1136610844a3841b11be10d202cc2ab0932457c02c8cd28557063415a82b30f0a0aac7fc42b38c221c0c8fd90a68557063415a84990e0618cc3bc92d880b3074c1558cc70f221c0c0c6898500b232ac2028c2702363244200882122ce08d41b042ab97920c7c381867300b2309c3ca8231023209663678cc682330f5c0ca8119222d095e3c991e0822b184c3818499126a0b9c78b877b0f0a449c327410b879e33443898295021632746638af10466246447e860311d2045465f410b99a20a5438983cf021632fc12c8cab0c02095a12cc10b197e33449358cc7196a2bc48d78fe28217334414a8713079e042c655809f198e2d1c0e989188217334414a8713079e042c12bc919198d042e38982b90c0e182464e8b47021653fa125c709065a0bb4795892d0df6130c7b642258cce107cb3394910d7e08b4b3593131e564654282870f051a01e4aa28ee7097908463ba95ee841b1e541ea8914803b0eec00e41d38c1218146558f83197d06561eb811c806f14f43d386010c4616c44d984210b8a25044a189471176231c46f89050b22192c01b86810876109a0a9c793151904a611c927e822b52449b58cab083652ba085c6df1792042c4a08115040e324208ac8fb052a5514663410b8c4218ac2b087e6817f1c3c389871519a2579c666409f8a4a17448b7408f872a32fa026c62b0c1a196a01fc59d0b4244f201dc59f0b3644f2006c6730df24dbc16a962f0481001e280881a800300fc75a803b2322043c06d8e832326) (q (ReplayFast.packedGroup 6 0x42c4078249052a0992085c9d7093225ec1978ff7149e18a206ac5ff040e4db4ac191212b52275c085819912f60c6406a8628821717fc103936d2b0650bc05d82b905be0dfc407829502161d74abf826584823802085c20701760ae4ac182df06fe203c3878e370215091e10385ff0fba091c35f829f286209947be83370d9e346c9a6869505b20f6c5c88667017608e43ec829524ba1b9443d8be10f664362132c0bb04720ae410387d905be1c0c3838383067209943338295058e0f6492e86e5056a21ea163c7070e0638dc16342658d9e09921c1c6cf21e10b1e05d82390cce042cac48857056b2f843d98abc853f091cac187070705091e05d82390572081c123958305be1c0c1bf829f101d091e12382070a1a00041ca8f7c848f02ec11c82b9040e04dc1238b9105b20a7e78f8295000a239418d887724160fe2123c20701760ae409b870700020a7c1ca900d017608e41ca831f000a091a14fc3951f5109966b286011b2d091e6428601190d084618f82330d9e001205dc0010176091c38582070bfe084424c848d259a3b940e6813909ea50843bd87791ff23fdcb5088871125084e3c3877f0cf61bc444484ea827302544e2818109321c2ca248f2f0df61e143c387790efe0a7c76c813911123f7a108c24704221f641098511017e1eac40782c706fe0f6c15a86bf04ca05dc8f4888112921fa4561870f2626200a1aec6011b350b1e103818304c90ad610380bb048e0ad41088511017e1f648f4817704c90ad6333887b10fa23a447b86e91e3d099610380bb048e08045ad421384264012125d0f519cd084e108820701760e1c0bc8212848f08441ae80010a223e4a11bd0af043659c2108c38927ca099405d8797040e3e4c15a8bef058e0844286824b048e1c4436086670faa0cec37387af049e2ef495b88f311ea239c4858f1f0d061d0411b855b08490e261c780bb871a00047be85ff040e0e24694964b1a3659fc5c88ee50f561c4c36783951f5a02ec2c193e50aa623ec3a68bd512e10e26ac1800123910e1e6ae86011b1d0e0e8b88601087d0dfe67786011a090d765f88601180d06060c085551db10b7e246813685b30b646728cd885b3180466a42c59ab618046c642b5840e49c41c64265980218045f5424b980618045f642478002401a108cbcd0c022f42103cb5f040e2dd438380011bd2024c9ed85ff26d9081e103870f16be1c5438989c12bce2e22103c0011bd2024c9ed8b5f0bfe081c5c485b9058a4db43838b75056a1b3c108422f8f560f6c58d4207800237a404993db0bfe1fec5af41538f561f641ed87e9128221e4ae990eb23d104e630f92cd105617d2088c6f9094100760008ccd003a054a076d0b10b563dea00ec139045e1c246d0801d07b2081a00ec139045e1c2436e8da1274e1c14396911f003a342c00092dd0222442416c907b04ca03b2117c01d1a1654746d0801d1a160d0c09c8001199a08bc97192dd1b4e442475f8da9274e1b74088911f0e5a091c116907b04d24c6c1bd81591f1908be09c879b003a342c3f18da106862bd41f483eb045e0cb477c966b0ebe1afc387824b045a08f411d835d05b60b7c18683c886bb007468581392bae5a641468aa71b4d0c360c4910285bf04e400e8d0b04960b6c117832d15ea0fac1f48ef90ebe50747cd8f7a849708bc09c832d15ea007468583eb07d23be43af870f07b236840008ccd0f56271c17585a71b4d08be1ec8da1040f4e9c6d48001199a1eac00e8d0b068604e41b28dc3045a19e4aa78da6824f19e44094111a74e0074685834302724b8c96e8da7223e0a34553401d827200746d08791000233340888d63130a36540938b9b07a20b7a093cda1027204446b19447003a1c142a389850f22000466680db18f60f3457e891b092e12649ba8518822304e400e87051b4200046668af50aae081c63d879b25b236543d583db0c0208bc6d4944102222e6c943822d047a049c11d8a7b0a31049e3828d3d290e142c6d6870f1e5e259c5ae8079024d044630083db0f561e441e88f972bfa245408891df12821c3c47588810c42574c186828d1a7a4a74b33422f840e31ec09c801d0e0a1e6c96c8d950c0236843c88001199a50bc5cd83d12bfa246c3878877202a092a088c9490fb61fa43f586070e1e18841868d3c803b000400e8da91b42369c66694410dba447c39687ab07b62b0c85e954f128a281c3fe95cd20f500761ae801d1ac6369c6d081390e120dfc43d8943022231ec3cd822f07a250bc5cd422f800233341ed87ab12c6574a088cda11b4e00741ae8489046a04e41968d630cce08bc20d94871e3624ec08886bf224908be09c832d045d0d7600e8d631b42369c09c835d1b520cb4384837f114e23f4961873f051a1c3c176892d00f20e0a117c22f07fe08045cd43838a4e14c469e9487092e12ea1bfc1390e1223a41038c7b0f3650eca178d3d225608921aecda71b421ce41ae86670f220004666833b11f200743b58da10e72369c09c8001199a23a41bf870b28820f6c308852c86ff1ce46b18da11a7a5104b15435d9b4e23f488f873e803b36841ae8da70cce1e440008ccd067604e488f87ab07b61fa44a0887911f6245c39f853b0912183c2fd817723d247cc1e88c7b17360e0c00e435da88e04e216fc60515fa246a09cc139040e036c63d42ad8f22) (ReplayFast.packedGroup 6 0x555c68242038bc6463c8bc8c870f060d9c0d5c395185d05f60be81ab14dd05b61b080011921044e1ea839281bb107c33286c105e605b4473846c811b1e4ca704087868e309a03bc6110e0e4c2c046808700ee044c2f880dc80ef149c03b4187923a0f0a03bc7070c22134c0468077010e08a4a3480df0ec61b5c10140878e0e184424c90fb24c259c437d830d030e1c8c50a8a4f010d080e38384d3040651a2114c183015a5702101c0df2b2103763f180ad8efa0f22046c6110e0e023424c80dd0fc6340424880ad0efa56041e288851d5e2aca06ec5f10fc61e6c08940ad8e0e023424c8495092201d430880dd015a18bc4148c76815b01dc04684990c221c1c24a80dd015a08a400a91590922149c4c493e92812226206ed2f7034902b615892012075023638392d10e0e504c3bd92b9077e01d4046851d1ec502363bd88ad257201dc1df86110e0e51a406f80dd07f901de383861104ba01dc78b92f313760cb405682f105d6023414e8a89149e1d7a056c0770e0e18443f192f313763c5c12e8203053a0b6c0564203865a1df44dd870705da0f0c046882519bd01de12e87070c2217c424880770fc61df41969581078a0f24442808d0a5e080a03bc25d092a12442f880770e0e009c0098351134256041e48885064e023417892f32941097630893ed04ba1844383847684bb114c979811284071c1c17682f12ad20a844f740bb8e26187c38580ba83ff0f5c03e909f034e20e442d40798002331c0008c2700f22f240008c2703fe324498b8343025a370c33c8cd1168e45f46558609021e451c1168e290f36080c64e842908e1080ea48851711ca14f488788d5196a0d4c88d801c83ff00040968b47073e0f4406d8cab0c1207fc64e841f0406334c36782ae840700049758ebf05f207ec105905d110907fe1cf80010e163b1c0ff8cd3065a4bac75f85270ebe07ec90641ff80021c2c5a3860907a21e4451e86450d9e007448a8aed0bda3342096c1791a0d01e600082b9025a01e466986452aca1b3c00e8cd10ce607fc5a3812b08824c5c6558c91079e0b7a0ffd56519a21b3c18f82330f220ab408c8c9c825b00042ff812d03fe2d1c095928704063d6c8ea41ff8002182c3048c9d03fe32aa096c001197e00143028441168d01e6000812d0d8a0a1400e807902862d1a03cc00104660ae43c883d72066245488b8c9d11d62164146852705a6561c03c8cd1052a4dac648841b0686451c8a595690bd6133a096c001025a2d1c12e80db195509761eb800104660b9c65f825d218a007212ec001147a0972173c001046628ec02e9533129632d466886651eca0072096c00104660ae40959287262e32441e7953312963344332812d00390b7e18f82330f2204748a191170e1e107c146935b1939084619d83cf04224fe216cc7931f2e1a5c9dc42cf8e2a0072108c76704210b1e27380a6858b11443dc85ad28c2426c3c29096856b0bb40dc82a102410716395857081af1e4c3ca8c1880bb1ea4311853d0b621e4c56e805d125e24c4a7091df038a035c46484e1060603c42c942af8f22450c4988ab5045a23049f9429f800247fca7e83f88503191466340cd819603347ff427b89c20c5213cc29d07d20f1a132c0011f79092e754816e84930b3c8bf42479a9a092412387d70db608da124d3e5048f00043718d54846f354c3228d4e844f058c1f84211852a0cec1734207840e0844748827920910846143827b1ca9081e85a8e770502410a0ccc3ff07f60c24199408f811e31b2001d2c5000643da0a9c4ff09ea11f2014c0290042009c4b241358a02554a090c3bf2add018602791ad00c100c602780d1235a00c40304081a4fa032404041119f7e0e82085c4ef0a4e50fc3a9811081ab1bcc93e40bf8c8e489403040bb8cce0254b1f85050d1102b65279410800b001400083990a22401204fc0010242157a002c5ff015a00142798ee52b063e6c401809f073e02ec15c8207017e00740fc8387026a0844a41880f0a9608da05fc0bb1fe60e1a056c005015a3eb46838206815b081c0bc82071da6143404f80050176029c31d80bf0c0202b205fc21118c902b61088c4e813f001410380bb0572027c16f8179202d027e10380bb057202b416c8fad000204dc0c1844306860fa4b179470800b081c05d82b9000a34a41c382df04960ce410380bb057234a416f824b0a1a027c14a8ed3058a02fc1ed8001200902fe38987d907621b94440876912922b0a04fcd8b0c023562002c20701760ae42ff824726da560c16f8005013e0dfc05d880f052a1f6406a89031102574c05f40d5901e0dfc05d82b915e20d742ae40bf800202fa04fc005040e17fc123936d2b0614a404f8019040e17fc9b6958301760ae40c082df0a960e14a24870f06fe054c0008058813f081c2ff936d2b06060406a8075013e51242a5838481ab06049f792610f0a1e1c3bc877f00e6152c1d7409f8e1e081c2ff936d2b06126405d82b905be0dfc19c84ad096e0abc11380d51fee1cd43c081e70716054c04f40d5ab0602ec11c835b003a0d243d38290800b17fc103824726da02ec15c958305be0dfc11c83550fb2275c89095a901aa1afc002880f28920cbc391874f0c51001619c82391e3e0a5400288e5063621dcaf583f881ab17fc103936d2b064484ad4942f01760ae416f837f01aa))) (q (ReplayFast.packedGroup 6 0x45e43c183671d2a44b4996918f1832306c58f8c210a7a292414a86230b621b6c612871505161712077cc1f02362cfa074d18f04960fea072c5b10c0245e43c18367021e241445d88d9017b192c0f483fb07b233d2046c20f27fa1a3c1848aa0810b2e043048d48800f02dc513800680f74dbcb1786e080c301847378271209d018613685ca80a300041ca8c98806b00d465f8cb700a232f406d93e5052a32e402ac2350171014601a85d7197d00d606d822880632f042888bc880130f4430286230f52160431b8739010a128c285808d02261c5438b871900aa26948ef8217123624c446e918107be231443b8839115607b496a8035001205dc1d58191039203a4629853b091217f2004c6230c0a021428586370b021ea41e884a3011a044c38b871900aa26948ef88dd23020f7c48d8877126222ac0f692d50e721c5441c803500a2085c462818d073e002462984bd034e122401886b101e21654077853b254217f2004c6230c0a021428586370b021ea41e884a3011a044c38b871900aa26948ef88dd23020f7c48d8877126222ac0f692d50e721c5441c803500a2085c4628821031a0e7c03d807d28b6018400480bd01ca03a42c280ef254238f42318fd081df3dd42318e3281d3165420487f881cb188c38c87150f521dcc19e85950d621fd452040bd8a860cfc07c405187a206341cf805100fa06447ee92a11f02002640e87f7109e002407b8299076d014625184bd1e0e00c49528e88806b128c0c6839f0b02299c78680510c6a13e427e80bd032212f420d80310d6200d49528e7e817b02f407292a11fae39f47e640e59ef239f47b840bd8b161fdc7e680ef0315014625183d103c2079405e8f3100a203c43fb81a7001203dc03e884a817b06340c7819103923c44b3d8ea680ab0f4404284a30a16044c38c87170c6e16043d486230c0a023439c80e514ce03a40f681eb00aa502431a8e0b03c207941ed8df9039237ba02ac4f909fa3854707806f00aa101c05e40e98b0218dc072808509461ce453383d10a16044c38b87150f52188c302808d1bf6076c27c84fd1c2a051c70740e587a20214251850b02261c6438b87150c6e16043d486230c0a023439c8e1901ca37f407484f109de384470b8147880e48c49d940e58c6e07b40f580e509e213bc7088e17080e01bc19140e58a724e0407280e11c1236e46e9804f24fa201454941138e72181431187a90b0218dc4d994e122aa25144a387fd11be1d1432681131c3e386427a853901ca0a1c6dc4113831a299c7868e1b0a0218d40f08df9031e06446f2967b1b99023639c86df0e2653840468a6720d6386a046ce1f1fd23862042c08d028e02141e882f30c0a06341cf86230f5218dc3088c711dca044c3c891df29c223741ec8713030a466c66882ef00260bd20c2c60507a2044c3c886230f52538438988dd028e0bcc0c28aff00ba359a0c2d3e50119044e046814707a20bcc30286230f52044c9f28da30106538a089ce7101090236046811307a20bcc00e89130109023608981a1028e0f4430286230f5206146ab808d1b39061639c83d10c0a188c3d4879129c2237402e90d4828f02140c6829b028e1c0c39c85810c6e184424c81bb056610c43c282051ff206141c78670828f0a6c36c87b3010a1c0c3988673031a0e7c31b85ed27de12b40a386b908b21f4214dc08502260f44179801d0c0a188c3d495e70eaa1c3c04194e0822702141e882f30e7218140c6839f0d1a1c54a8584fb1282251c43c88bb11be0d4c089830d1aba176414d430d831a0acc3bf88748227542c4a088bb10f218141e884fb0e2a251c46f835311f61a3404282f30e7206341cf86230b021cb40899339150a0e4c70f861118e24a34709843b25f2227c44884231c1a10bc6ae85b917d1044e6ac89131b450236389808c810b02141e886050c46044c1ad830d27890d6e9f28e8319310c364a095bb27ca34ca042c3d105e629dc3028d370f2213ec46e801d193a01740428d1c85e7181418684ae82270f44302950b09f6250c49182f31a6e1c5430283d109f6542c4a088791176251c46f8353031a0e7ca8589450ffa250c38a86371a2a176430780db068e044c364951b2cfe2eb21a9c3d10c0a188c2d8853d006e15a457d864a85e71ea42da830d0f8d044e2a388e92a96176c776841b05e61e545b08bf902250d4617091d4868300041a08cb4869307ecacc43478a8e46742064081805e02020c3d585030d07369ea81cc8133181c04c41f795b207da19cc0fb1d0d072e03b81ca822b04542464185804e0612132c2651901009601287a4864f3d1c1ff431580d239ca186c5b51c490c0e01590d085e31f8452942ed862e1cca175c60721c9081633986ea815302a410242e7a6020b7e3e985e1255a198490c865a85a7083c79c921925790a3e1478e7904e2417a158c50b24790a760fd8992852b0a54635829d18ce1914632429d84524f9463642958452555c636425d8d8a5294997866c84530004a2a41b18a8e15ec4e28b7303623b62101c79507a624c20d5c001072a334a020c001008208a4682404199fa4f9467f917b19e219943628e830356091c002853d0406010408790e519b108a61cc8c868357321c06d81aa808308a46818c87073234142f187d70db233fc43a8781076a46740028041119a52c2114cc870732) (q (ReplayFast.packedGroup 6 0x3c7caa888e51996443c5698ebe8137026cb3f40f9879a0d8443388eb1e3e3324b3f85ff069503061ca80d681370adcb4f92e724364b8a028d5110136026406b8037225a1afc74a918f01f2106c0608051072a2f0a028c3d30f2a0c7c1ca8cc1069a0ac4002842f00a1030665c8d8918020cdc1e9823920e5026e06b8355225a11cc04d80c101fa0e3c02440fda65a463caaa82011119030604d912d08e64cb48c7838f13aa05c204dc09b0c1e59fa04dc09b22f206f48e180990f024cb43078ee10be9026e8bc81bd225a11cc8c78e9501de106c04c80d70f2a1afc3bf8783265a1e5c0609511085610cc3079329054e4c1c93280fd228a049c25a8119139a0efc24483d9045608b404d8d891a662e3c6cf83d51481026e34588e5221e435c04d8395242d049e0c1817c82331cb425a89cd077e05cc11583f5045a397c6ce8b9709660f548a140998132045e896932d231e0b4a04cc09901ae3a54896918f0db603e61ca8cca81bb083c1a740998e72292406b879506aa00dc8bc879d0efe3a54996918f01ba23b447588c101f2049c04c891512e6182408c877716822df45cb91cd066e159204cc3d507a62df458b853d0eee02645b140dd8e72037407cc0d71d2a463c1ca8ca481bb292406b8355006e44b435f91790efe3a54996812701f2046406e40f9949203e45be853d022e0f4c58b877716c60d64074412781ae3a548c78123872a330208cc2b312e503e61ea811681bb25cc3048777239a3c7c5cb40d7a25a1afc74a80d701ba03e429b822d0232355c0938f1f0245049e08c8e9501f2037406b912d0db6358435f91790f3a239c2c1812381ee357a08cc0db01f3037452480d7225a1afc8bc87811d2a463c6108c51165a254c30a841b18de1b6c9a2923b18f2310c31082ad2d0a2ebc4c280a681bb3a5407c8c6f1d2a03e408c8c43052a037431180d718a244b435f91790f3a1dfcaa38b2d0db631e4156850b00122ebc8aa8c330e1e4b9c10c411981f23a5406b8c510fca45e207cc0dd01ae45e43ce877f0f023a5489685370db608b407c919d048e35846ab86232aa2028c6af40f9a2f21e0c1b380d71d2a03e40998d1681f345e43c1836701ae03e4099824681f303743118537045a44b436d80d70d7e45e43ce877f0f063a5407c8d611aae55442858d5f22aa1c3c5798b7100120ab467492e717d503e6575917881bb035c74a932d18ba036c6a240d7a25a1afc8bc879d0efe1e0474a932d01ae317429b86db045a35fc6ba80dd1a46028c6be8aad0b0503769968e95225a1b6c6bf8d750a6e08b401b86bf22f21e743bf8607083e406c34589090b0623b46be88ab01ee35b4934826b11fe2fdc38784892b39035e01b912d0d7e3a5429e80d70a6e1b6c11680bd01ba364c6cf8ec701d234ea06ece95006e02f48c7908701ba3624078c68f27fa083c0db40dd9d2a44b435f80370a6e08b48bc80bd231e421c29e879d0f0603740748d2b149203c4a4580f78a6e45e43c18367008e44b436d918f1d2a421c34793fd0246023406c91390d223f6a078c55712e62d8c1b3879311d6239c47489150b064ed41e88d3917be049c66d40e9883e54c404c40dd9d2a44b435f80370db614dc1169179017a4cb476380dd0d163c7c20d81bb1b2103763ce877f0f02239c2c180a31b2102f648288bb11b218042d886230179035e01b8e9501ae2cb430480dd24b20a5206ed32d041e183416f40d9841e44b4996918f0cbe11e444640d7806e29240e88294806f043ca8880e901e245e43c1810f06ce3a5406c80d718a203e4896932d231e2cb401b85b10ac60a54763820f27fe3cfc952922703ba3aca01bd1790f06043c1b380f11d2a035c8968c6f01b2314459686092a2231e407c853d006e1afc08c80a704322d2c15d80dd188603dc5d7411998f22cb4304853d0f261dfc0b78fc3175e2674119831f0232310a0b7c79314021dfc3c1870502de0cac192831116fe0a3461983b5243a574a0b7c79307fe0fe49fe81e907b20a545178adc81f303c40878e95265a03e49948d4481f345e43c1810f06ce4cb474a80f118ba046c07c8b7c81e345e43c1810f06ce00dc07880d9225a0e5436d8c550c8a313a077ca0701dd03c6078814f841e183417340f1a25a1b6c99680f101ae45e43c1810f06ce31840a3c64518b503e6a8880e881e300dc1ca8557000a45e43c1810f06ce0a5431185b10a7a00dc8bc810f0f3a3a548c780f12bb2164c1ec88c711b64b1a078c13d02de07a44c383d906f63d44077d4a307f1037631189b30b8a251c09e88df242605ba06bc395006f4cb48c7951101ae036407880f9028e046c59d8b4501ba001401b8b3c81bb54448c780f901ae051c08d8b45265a2cec07891790f06043c1b3820f01de03741a78b36828f03e407880d901ae5444996918f193e32a459c83d50226083c6518147069e3e120a3c795046a44ba089c005048e13ec65140f9aa22043c07440f181b2035ca88810f1d2a463c652811b01d22d0206bc10f2652463c74a91790f06043c1b38c212a22309438a932d183644b435f879d01ae30640788609183e2f540ca80dd13662e8460b80f78eee0a52074d1790f064cb48c793a904023f3c1ff816f01d20c2407181dd03c6004c0da833316b64deca3840378c4616c4a638715029e250428588e7006e256c1af84fa81e3) (ReplayFast.packedGroup 6 0x5144503822a807f15148a8913f24d6000432c87e11f6243348f68141061e0fcc1508817005900ee2a2879900761ee489e871c80770a5c092803b085615143cc8dc714ca1ed4a2386dc80770a5c2df80231ece10ac9358575026645b401d816300ca05642d294d7107e4a8c062403b826616fc011916d24d6121401d85a502e604d441e865526263c1201dc1330a8a454412285bf0f3200fc25f40238b7e117401181d91f95008e028845d24d615148a88a8f085600043cc8023010a00ec51140858a8a45445014023804602d41f993230489014622e845b08a200040288023016a098c7294051800249ac89f844d00a201542289553085615148a888a1010a15e4098802d0fc20534086812121990216226845124d615148a8845708b610ac4508761227e00e422e8a8f0f32288c2e08a83223e09a202ad1a9268e4ad444282e880a311742df8348809739843238e428083012c01e847e806f418c252906e806b44b436d803500aa021401a8537045a014402080b90e2a44b48bc878306ce3a548c790870d7e1e743bf8781265a00dc6b58af301b62dec77f8d430f2606545fa88130132250c4a288f50ffa2ef41358d770146348204cc7150fd237541ec809919e500de01a8537045a014402080b90e2a45e43ce8783231e00dc4d987e907b218e41fc807b078500de04280350a6e08b4028804101721c5489691790f060d9c74a918f210e00dc35f879d0efe1e044a08943128a22ec43688f50ffa036c04d80bd04d634545de951b1ab22fa440980a38852106204dc0050e2a0d9c123824f2a722ef4a8d853d0ad21a743b88d8b17fe162c1be88130cf218e2042c0350a6e08b4028804101721c5489680370d7e45e43c0932d231e32bc0428cb72a1602f44a28ca30ffa46741358c96810b015401ac035231e021460f80410c8a0142042d12d006a010402886bf22f21e743bf87831d2a4cb48c78715028e0214a6389411286251443c886d11ea1ff407780d713f6028c1278bbd2a721a74053877101361c141da8c3107b60ec41be828d027a162c37e86f92c4e3d7a06bc051010a3da2051d51b1759021601a86210c46036414a4041810a014401b912d0d7e45e402080dd0a6e036c02a80a3045a001407280db017a035c6b240e581ba14dc11680a300aa0104028912d0d7e463c6cb8cbd0cda4cbc78f40dd8082021401a8051225a1afc8bc879d1d2a463c61280a7043219b4478894513660a5406c868f0c420f643f74041806a010463980a3810a00dc06d80f1017a356a020c041010a014401b912d0d7e45e43bf87830f023a5433280dd0a6e036c02a962f045a0f0c05183d90d0a239488791ef046e14f41758d2e81bb01040428035006e037414a80f701ca311a07bd5f70a1a040492c8c5481cb00d414a80510cca45e477a912d0d7e1dfc3c187811d2a4cb4301809b176646f47e381ce81bb01443328085006a00dc89686bf022e037462a8c470a7a0baa020c085006a45e43bf87811d2a463c1da80410a6e309461b8c7323060a549e48941035a028c6234041806a010407b80e518e603c602a8d8c81cb021401a8037265a463c31b80f11ab63cdc07240f7806a036c6394041a2f20ed40428035231e1e4402080db2a8e045c6128b31186e0a5430288dc80830144332822d22f20ed489686bf01ee01443328085006a00dc89686bf0082315414a853d01ba0bac623404180a208b48bc8085225a1afc3ce8e95231e015465e8237008214f419d829081ef18dc002894a81e3309461b8db318a9021601a8051225a1afc8bc877f0f063a549968c610a6e08b46bc866515e6036c0428d4901ae360c07883b5095646f469292f317f503c65c08d7906ce011cafc83c327de0fa4692831109561c141eb8bfa81af1e0ca998251076901568bc87830a6e4cb48c780d9041e1a3c9fe80f705be079c9a385e7291100d61ca80352a22463c51b80f100a90306306832680ab030401a918f2a2232a49968cb300aa00dc8bc878101f2496465e40c19dda015689686db072a015401a918f1989015601a835500a200dc89686bf22f21e0c74a932d231e19941ca951100aa2f1c11c9125191e11cc077824107e23cec850888d1cda082c44783c280ab00d41ca918f2a2228dc9968cb308360d54028803722f21dfc3c18e950d0e08d447288ef221e21a41b08c8f0136333c38d89b301ae32f201ac0c101fa035c1ca841b00a24cb48c78055006a044c1ea8645167d044e0029179225a014438a86bf0f3a463c0f8811305b22cfa01ac71508361e5421780350c460b2459f8c9707aa3d3a07ed12d265a463c100817a81af44b4996918f01b2083c23990de80ab015465740c1872a0144996918f0182191465740c181ae463c8bc8781006e01441ca879501820f541ac80b9167e2924a118cb72632328a060c0510e2a44b435f91790f3a03f42ff80c081fb014438a912d0d7e45e43ce8781231e15dc2dc80c101f229247c240d7a31e45e43c0912d0d7e01441ca87150f2a0d54996949d01722f041e9811d0bfe03e410782de81834ee4470869681330fe416a83c280a345e43c0809900a203e406b80371d2a44b48c780c10d7e0d3409140f98bfe15dc00240c18132035c1aa8037225a1afc8bc879d0efe1e0c74a932d231e03045188cb1198232e45e18623046a03e4645809b1992)))) (q (q (ReplayFast.packedGroup 6 0x3b407b800500ee0114000839501da32ac0518cd307a60ae451e83550402174c1ff83fb011e0014184833100ba025418c8a57026e0fca03bc001072a03b40518cd304620d540438001168e0f4c3ca80fd02da01dc1b68c9c81fb0f4c3ca8864814703dc05180f981da0012051c355000203dc047839504b21e5418f83d30462445c14688e1121220844748355023a49a43878c9d01464d6c33189e5198d028e0518cd081ef0e54000820f147a094a078c5db006903b61ca80010ade1e5473885d90a123e447cc8cc726522d1c20d8235021e0f5449b8dcb10410396033809d04820bec76840e18f620a54adf864906ea197206ec2011fcd00a6009802881b3261caec8cf503d204f417240d78f0a488a062c413082e1af203ac30f00ea225c76140bd85ba51fa05cc395176a31d4a5286c5052223941b8894e815b0cc495d40a3aa665802050c00119220e5461c409b80020aaa04cc1ab04c90256190834080e31eac81a406f973e1c4c5ce406d854a19cc0e2808919ed01ae1e882ae80d30f5c048406798922ccc03e8bb4808b0004022851114520e64022405b910206a2022c095029e2b94022805b15fe0254969890100d636d454d404580b62bfc0338997008a284413786090c162a6c53b81bd01ae273a022cae500b62bfc0338997012a01bc03492d311fa240c48088f711d221744558945008a273c385870914ee2c0c30591310d9e12e420f8f1f0a0a2a6c1168a71251e1884a768a3a808b01a403683d70089016e0338997012a01c44e7809b1422016c53b80990e022c0c1568ae48137019c4cb8355013209bc381860b14ed026603889cf01324b6404a409980d201b43cd87dd0f32284454d8ae500d6216c9ce407180ce265c04a806900da26143828a9b00d621fc0388a59054a4b643cd80ad1b8a28440c488b10236376a038c095099601c2035c067132e02540358069107231a4038ca110f364b62033c09500ce01ac03680bd01460264508807115fe2b6c3bc80a101360226b4f80888143028c04a807115fe2b6c3bd89851536181c53b88bf1ff1022638282a50da101c604c8a11014602f41ec80950c320824037806d0dbe2b9496989031102132c52c83eb07ce0fa451d87ab12662c0c7428709065a1df415a8523011249b4038875e8133028c04a861900de01a43cd80a1158a4c1c54d8a7715fe026430388a30976107c57240a3939e031457f80b916060c7c0518ae4817302540628aff139e035c50880a1153602644728ae50466524405c409991aa026206bcae500d201b453640c5812a474c04a8ae5139e08cc034806d06360b3442b88e9294a06848fc806d00d2273c119831b059a214c43b885711d202f418483d9012a1864104806b16060ccc36780df0d0a06e43b883b90306296205ec8310129028e034806d2951025604280a3142202f457f809514b2132c43e88f701334b4c5724095817a2bfc0518099132e184c567806b00de04dc0c18f1904f20afc51d87ab012a2c0c7428ecb0efa37dcac084f9132902560c1806b00de01a403687390e2603144998a7707b202540f783c70d263aea05ec0a3142202644cb8acf00ce02f486d8183022a29dc301826f01ae2c0c96a88ab0406273c1528a9f260a3ac402188a081af060c309806700d601bc034806d0fc625b43be8df11bee370427c812912b2037c070875e817b2b940518a110132265c037806900da296426583cd10fa21dc42c88a9273a273c05e8b03039a511c53b8a9b000a4c7a05ecacf00ce52c496a800514ee1e642a380230362060409c8213065d028e5728acf014629dc03780690132265c309879b017a4d345818c531156244445388bd0a16180c03386cf24d2273c06d8a9b083e41fc4b382bd157502f656780a314ee180c3cd8099132e184c037806d15fe0314581930b15ca1c2434a908d017a273a062c06f00d201b46298ee71ded02f61e78a58814702640bc899681332b3c033806f00da063430280991422028c4e780bd1f362c0c57286cf018a2bfc24c85ed03421b74159871521221bc487940c59f362c0c57286cf00de01b48468a4307a2106c2388a58817b028c4e78a77017a2c0c572806f00da01a462988a311aa3bdc57f88ab122222a430287910d9e245413583d10e1e1c5452c8571034102f605189cf0c0a01bc034944715362b94041841f2262229c45488e9122a08942c683d115fe0684b368a5881733e6c53b40a387ae1814035806900da036c54d87930fb620ec42e81a7074e0b4204ccacf0c0a1e541ea80a3139e1f6c42e809881470f543ca8acf0c0a02e454d8391014502e6035806918f9028e3ca8acf00de01a403694471606314c53b80a313e22bfa051c06b00da132404dcef114b10266034806d273a2b92042c5e30069015619687090ebe2a2461a4051a71a34fa01fc7ab210100ee886848280473e4401187990c1e4d3401187050a8a454432c8125040a1c740118705227e49ac3cc82a31e5e1bf424e836f0f7203b2011d13f0b7e0d1c011842b0a8a45444e64023a27e16fc935800100463d9c01d803f20ba015201fc42b0b7e008c7b3803b007e04cc89f926b0072000402880352749014609285750b7e3d9c215854522a244fc935800102622284150857d219a01440ab81590f9e0fa41ff8085065604249518a0d0ae502164b783fe80a3) (q (ReplayFast.packedGroup 6 0x4b402a806707f63f6c82e8fb3261601e4a1f84150bed01e6011812d00aa0004001806707f63f6c7d985f880cf008c3cd87e30002008c02a832900da0cb43ab8067002e00c2036c9d32be1019e02a87570e0e0004001961f0652008c0fd8ef9105200a409681d501b600c44ed805d09ee13f42fc405d890205a423e40558046000c000961f025a194c1fc83ff20ba46a47d981fb13fe225caf980390092005c02a875f287e55f202cc37105210156011812d07fe0fe400081fb2be600e400191a92c3e41744ff88970092005c7d9879b269a194c293952924a50126384892d0a4e03fa01cc22706d5000e011865301b61e6c0009317228e34640978059096200e4290930b0d420ea49a680bd002e012400183ff02ca058c731848708fe1b5c8b1844d20ce397c12440038046451c98b812f00b200e41d48243043e1e6c9a6834322964c2c25880011a321d5cb4380030c6213f42f786bb206d000e01180250732016401c879b2d0e0fd49858757228e4c5c09783a90486087c35080db002e01249a680bd096214841ec810f000234641a186531d32007400185cd02ce015474f8481052610e40a2869b1821000e23e8439089a3a7c362869b0006301a02cc05b07f100e68a393172646036c096879b000212c4058852100724bac4968b851b8605940ab8163104a13fc23f94a70f7e249201cc4b10a421f8498b812f228e0d0c06d879b0002005c121914d043e17a42f385eb1f361e2c024805500720ffc3af8163091500e61fa803880ab14842e681670f7e1b5c22784808073148400080550a0600e4226888c80ab1d440a940398eb611a428140238072009402283990db61b5c5098c75003a1ebc0118c5700b20bec02a85af0bbe173414a80950c4614f405c40599d7e4bac19681fb0402082c02c892d0a42149c44b82f880b31c243878a150e5e029a02ac023004a00e436b83990db60074127804518ea5414000824105f62ed4a52825d11d6029c38080551d8e149c0028e9d122a37fc17b866f0925015601c86d7004a0e6436d801d008a31d45da94a511d60bec120802318ae541404d96170c0e015414a85d3041e489c0724055804a0e6400e824f0002245417b80ef0402409c8168feb0c8e42a2011c0250732011401c86db18ea1b5c00e86650d7e496c02a8023227e0bec1ee82f71295015601285d9008a00e436d87990dae0e6400e824f00021efca238e710a8e392428482fb00ce02744ec8ecc807300e402a8b930482394c02e803100b20fea02ecf0b08c6517202cc025008a00e48ba839914260b0402e8b9304820154820833106360beca828059257e026c392841c80bb011401c9587014e45d401283991726090402a8e5300c64104198831b176a31d4509800100ba57a429a870f0e4a112c1178d35187101560008221007245d402280250732284c14f822300aa2ba4036805d06361d8c1ff829d0eb901b6574868f2456209449f405d807245d40128399008a561c0538b93176a0bec63a950500b2026c20e870f0e4a08bc0c38c3880b3011414a80a7004a0e645da8001094640cc5998137027e0284a068c5680ab00e48ba80010442561c012839917260bec120804518ea54143f087070586026c14a860300aa0a140128399007245d4383809b008a2e4c5da82fb2a0a00048198b33040204dc054905907fe48441fd4055814e40f478f94dd11d604dc17f4039804a01141cc80010fae31d400e8b930d8a093c12082fb01de40c2018ce53208200941fa815d060a09fc055402580ba01647cd8001008a021403c851100b201740968b3f0f1e00e464b822d00aa00949e093fd09b200c202ac05900ba01140428079000214440968039098a1b2c60481b3198100960008511196e036c180812d00722cfc0148a2b0f1e4f74490962d00623afc975832d0e120be411e823b07b20c3c0fd820b112e00b48888ef900aa262c387802480bb0114042807900b2000402e8511025a2cfa02ec05901b6017400280850002011403c818d01261e3c1808cc50da64f744908923276a00c40368087198637ac10b83d9191238a462f4087923e443c0008045010a01e40498cb7145617b466094c72a161884b478cae80db0634049830127ba249c3fe8921196e00143c78c970a1609ac6d7821729821c3c51a8c890ae2330202ec045010a01e4000818d01264ff43478309041e177c5158ea080b7451c03d92dc80b300040228085013e309a022c39b010a0d5402e809900020e5402c8cd1008a2f2407b808f00b61c2c6638c9d046a1b3c2ee405b86aa017404c80f701f20004047839500b2334438980451792331c11a86cf09c61a64106850b168e02ec64e405986aa000402c80f7011d01661aa839500ba026400080a300b6331c1ca8001008a2f2438286cf00da0164523808680b70d5402e8099072a00040228bc90112028c339828d04420a949f48c91068200245a3820123ee016c92e40a386aa017404c839500020a0400e408980ba0e540008cc70d7e0e540008045179228f436e867300da082c19583f723520164044808787aa2d1a036c395000201145e48059000228f41aa83d5079a2d1c03680a080b303dc07c8395000203b402c8cab0dda327203bc72b038a0bf4afd405d872a00040228bc925d630245c2820f040200745a383dd198e0f5411a90c4808b) (ReplayFast.packedGroup 6 0xcac17182e105aa1f8c76e812d005e22bc487927d007200b40c8819b100e0d8c5378fa71086061c6e185e70bd6111c83b906d20d2591c0e380d5128247bc0f9401f802e0a2402f8e7507ea3fd41ec89a90506000c0128399008a00041328a130f56007c15c832b05c200c476e802f005a01dc0538ac300831c4c486402d837e077c03f81911f4d007e00b805f048226a200bc0171cce00941cc8001003e01047fa802d06d60d948a39287208205640b383051eaa41d41de8fdb1f4e41dc2c486410b762d32016c02d0083007c00b8e67004a0e6404280650006011400081fb0402058c0ae8367262e3c9418287830f0e0ef41fa905d07e622147d39055062e41340c986b520f63b7488f86a5239d00b600f80171cce00941cc808500c601940148e07000601140008ff507f60ffc1848f1524e60ccc76e82b904760b8c09680cb261600e41b1815902ce3d5483a804100e6077c30685e7005a25bc83b84470b1219042d28d728083032c7d3947101ea06440f38ad720ed00e61b38f25077a047c7d3401f810a007c018403787a20ac2018c02507320074001804504ca191463a401f80060114012808504ca0e6450980171cce018c03287ab18ea00ac00f9031048a090410e821b00620f64aa780a72bf61cac394870f13fe20946d68ff520ee141432181fd052900c6012839920be0f0c1ed80a0805717349f484512886289a00fc017004a02141cc82fb045a00c4820827707f601140428095064a000c13283d900320a54311874920ee1c4c0f3923f014d00660128045010a0e645098ea2802f000c0228017010a0064525401b812a00941cc8045052a188c62b81110a7a038200cc0850006510400d802507320214031802901b600640018fbb144e0d9c9f4810f02b2058c0b3801f1e863d44863401f8032030200dc0250732021403180650052036c00c800300021b3c364801d2516050c7dd8a2706ce4fa4087815902c6059c00f881322e22e54041844b0c121aec387801b27fa1a3c19282ed2bfa2dfc671401f81b6023400dd1b11ea23a7a00bc085004a005c14783751c6239d44d480190006006c00f81512882008eade8451087a1aea00fc02506ea38c4001839900020774a4b8e3926de395c1d68ce28037000c0228a4a802f000c0228085149639d40008025073226a404283f51c860f6400c800301b6005c79a8fdb268e08ec11e82e103c6077c0969441058a388c0b581731c72043c2ef819123ca3a7a00bc001004a0e6473a80850052036c1ec801900064c5c087812f2882289c9f48e6d0bbe431c3678e9e8007555c0118001000646e414f825500d9000e00080032c3e00941cc801b1ec616a400e8023004a0e6400d8ebf0002000cb0f8f630a42007c09681c307f20fec32983dd049e00dc00b803900562e540488b1c8073148406d875109fe01747cd89da806f008c012836b0156058c13e8e5b06ea38c2015c0550fc2008c00080032c3e00941cc801b1ec614843ad86bf049e3afc00f812d03860fec0fd81e90ca60f7406d822d005604bc4d1905b1ebe476c2268631294d00ae1fc807b0a421d6c35f8ebf015a036c1b391d50f121e0c3c38a952cc23ba40fb85af08ca00ac2838503217612245ee402b810618846228ac909b9007e1fd81fb005200049d7815502be0dac8ea844d0081006e02a87e1004a0e6401180030002587c01480db025a0f6482e91a90092070c00d813d1d52078c94485cd268e22cc442831705e200e40ab815d0ebe1bbc00b83670a4e118400e8789066a1e0c3c385a3049e1ebc0fb94d706fa397c4358d671f2e2e7200dc023004a0e6409680030002587c82e91a90092070c7d983d900aa194c1ee80db00560d1400d896528fe475410f810f00c23f6c1fa806700a21c3c00f80372b0e00743d783d9025a0f7406d8083277100de7cd84a0803f008c7cd83d9004600941cc812d0002000cb0f905d23520124015834500aa006c8ea810f01b6194c4b2821f00c23f6c1fa83dd1f66070c03380510ea24d1ca3f80290d46255c9f48e9f0ac2025c0418437034a14ec7ce801f08ce015c4bb837706e200dcaa4824880af349c68e8cf51a61007e0128399004604b432983dd01b6000444685af003e349c68e90211a61007e0128977003e0ddc144907100ae4192028c003004600048d4812d2c3e41740248055068a006c04b87e120b61d6c02c930f0942014202cc46f08e605ca028c0250732008c02a87e10eb61b5c00e87af0d7e04b400080032c3e41748d48049068a006c82d91d5021e025c11681c31f660f6432983dd01b6020c21b80510bfa59344bb853b00b23a7a033d47f045a1f843ac87530216416c0d2964d0f02035c74f808b00390186011802507320004001961f00560d1402a905d2352006c4b2821f025a01248ea947f03860f643f0865307ba036c041802905e20ffc53986d702c6052c3af801d0a4e130423580511cbe018410a8da280371f8409780632cc205ac1fa89ff00360bc2015c023025a0004001961f20ba46a40248fb30056005c1b2878900723f6c2fe403980720ffa024d2eb065a27fc44b80488057000c0118025073201543298413082e122401583d9025a0f7406d8f9b0bca127ca53956f05f2005c1b58365021e1e0c74f9229003a019c60880691739019e12786c517b9015600080030046))) (q (q (ReplayFast.packedGroup 6 0xb4311802b1b1d00b66c38b831ae600dc693401987b6020c8638e9f00321c3c38990bb0ce6512402b802b0c460ac41e88b82805700145c68247229201aa00cc3db000a57f49dc8b77171a2a045c140078636036c34780290d7e1884786801926fa0c9436e808300b600ac1fd81fb03b628e491f80b709fa001c009878321a60d9c237810f1ebe0f2c00283db218e477c3a483d100dd00ae095928704020d44a12401f810a0094008800b008a025434782950c46141c9d480250732011404a82950c46000c13286bf1666002461c801f07f10086285809a803f099418d80192b92029c02094ec803300643f8401180220fec0af803480274df4809823b12c900460058017275e007c00883670f0e000498b85cf06d6008411e88e308961af43c4801307f600042e781d702be05548df893907f1008601287ab00220d9c3c3878907324c5c1b580db01061a3c002801300024754021835703860fec0eb815f02aa46fc7168621019d007e0088783275e0d9a00bc0030db90046009800b0006004400b801f0f721b7200fc001003d004600980010022007e0aa81d707f500460128045010a00441cc85cd02a2284c00f896f07f1007e2a6844d0c62168a008c025008a002c35f80030732007c008917b00422ed4132831b0d1e541414a802305ee36f4158811d02b6026c3878713014a0072011c025073205dc0c1913f0142124c0028ade8023007c2e6801f22f600840a88003214200941cc824105f6004413883731c9605740718198802300941cc8045000640b481283e307b630e41e3868f111e4ba414a80c701c6039c0758ecd00960044815802f017d00861fb815d04820fc200fc013000600040aa80199e762cba009c0fb003204141b48045029a004c00f83fb041e08040af829516164ca401a80051bda044431e8094803f040c2634013804a011407d810500320da40a68103027a002c0018399078a004c00b809504ca02841ed868f052a0024aec8b3301ba315a009c103020a0f1400c814d0292041c0098021004e002c001868f100218443f087df0c2629f4866801f0ce63d2477195b0803f21d436e401981f6041400980271021005e3e480348017000c01283990002002c139826d04ce093c1b980170032007c182828f213a00f40ac80e31e764e84199808506160074af4802b06ce00c200fc003001609cc133802506e6005c00c837704da007c73a8f5d02b244cc005827304da00941bb801f1eba000c1338373002e006473a803d049e0e640008ea90f96007493b802a803f000c0058273004a005c1bb824f04e20e6400083091e7642849d083f506662bbc06380df01d638d4715801f001609c41398e45008a38bc0198197004638fc0e080f28047002c13982711d16391401283771c6a0934029800103ba040c2cb81751d1e59bc2cc81c709be0c5200cd0411ca6411418491a0802f0094005837706e6093c133837904e6000c1cc80450002005c8208e53208a3d2c0ac80e303c60dac0b0803504ca007450980770dee31d200bc2b9004a002c1bb837304da09cc0228001002e0b5416d8e75213a3d74779815d02b20334794811f23da3f0200bc02500160dcc12782730732000400b823d04760064182828f25ba056404285cf06ce00740e9896480330064016801903c60094005824f073200049a393172646056400fc3390f96008c00e4019847608f4012800b06ee09b413980011eba0b841958eab003202cc991934680330094005824f073209cc13883771c6a021400e826d1eba0fd47a0824d00a600044b2844b1eee14d435d8367104a059c7c58f89038e13a43208314802f0094005837706e6093c138826d04e60e640228017003e3d7471a82e3064a0fd401e8085003a284c015809500320a54aec95db18ad007e00f802d9cea05741ff401f802e078c000801f0f9a1f2c9a3878303ba0f2200fc01703c600041fa82e105c60094022800b049e09c413980030732099400e8a13003e36ec7158e450fc600b42ff8a0b0c32508414a809b0a16008c00d402d94262ccc0c881971c7e38bc1de81dd0206011c2be813a803f078c000803d005607741c083c9268d005e012800b06e609cc182828f02ba0fea005c003004a0e640228001002e017c1448283135239d47028e07003e0c1401c8ff501ce055c78a8f25005a0ae419282e305c21f8c76e80c9023e3e9c0ee8103035e0754005860d0f964b74a0a829504ca2ccc04d819f056100b600b805f1352090400b828900be39d400180391fea039c199830b20a226a4012801f060a00040ab81d707320d9c3c181052bd200b43e68155223e1c0c347815f152a00ea01cc1e9003e0fea018c23f02a900b618587830f0e57a43e6957b223d007e3eb80170512017c73a83f51fea034418483d9000600941cc8001003e036c0168f350666547406f80eb1dba41c493e88071012210c45b80d320ee00c401c8b9f032201f47d385150be2136c8364039804a0e64001801707b20a2402f8e7507ea3fd400f80db005a000479a951d06120ccc06f8edd01d641c493e88071086034c0188809116e20140688e0504fa0a0c0278039005e07d42858080807306740cd807d032a445c270827b03d6144a018cb1d17e222bc3d5819b04ad00b600f80170512017c73a83f51fea03441ec8e071c0a26a402280010572) (ReplayFast.packedGroup 6 0x140128045000e0e64509820f1e724af40098e9a800b00940228007073202145098005041e177c0098ea0800b002c022802507320214509800d000a07ec105872b001d0016006800b004a0e6402280850f56000c1328001000e088400989d3000a0f64007870f0fd2251452587fd12d2546c5da400f801600343398045052a000c012808504ca0004003822107324d6cafd8a4b18ea026cb0b8bb505f6142c18f953c800b01140128399010a002c00080070026274c12d8223004e00540068673142608841fb83c306360014387935b0df200642a687dd144100160128399008a021405083db000a0a543d580031bda099400080070442454cafe93b90a162ccc0088492801b001c006800f00270c4c18383f6801f00340018045004a02141328399014e1c4c00282950f5637b400080070442274c12d8223001e0fdc1e1831b01420f6cafe821122a62ccc5da850b002313ac04d400f801a000c0228025010a099405387130f560f643f489450ffa0ffc18d8a4b0e8500360018045004a02141328399014e1c4c00287ab1bda0004003822103f6080459995fd187200341ec91a729fa0c4c1fa93b9002a088c17b94711e42308c174400d8002001c11083c30f121df43c190a307f1002e0128399008a02140018ded04ca000400382212946281c130825f003a0fdc05780c304461c541078201030e001459995fd0141001e012800d0732011400780f10f56000c132800707b2002c35f80010ade0a5400980110036026c28583e5007e36b400e80a70e1e15c45da813f063e0bdca829336803739c40074013808a00340128001001e15bc2a380f107320f846de4011801a0094022800f01e20e64050801115fa52c463a4011801e009400680f10732000426a820102fd003e022800d00360a540018025002645ec132800707b2002c35f83990f56003c04d850b007e0f946d680a7003a1c3c3398e2c801f004c2a68025001a0e64022917b0f56000c1328611001e17ec9bf8ed90912188405387131c9a492a007c013282a1534012800d073201148bd87ab0006006c0028ded1426099400383d9000247b4007891d0396060c9aa80a705ee0042007c007000247b400f800d002645ec005800f003637b49a380211432008a010c4b525420b2a00fc013282a15340068025073201148bd8003003600145098265000e0f64100820b123a028426a801f02ee4a840389243059d007e30885fb1db20b1a00dc013041e17240264013800e002c0008013041e177c7e784790c1a533a00cc005008a0a54001802507320994010801a80270014022800d052a009400383d900160e640008085012a04442b08c570c460362006c00d0016000c04286dc801f17340f181d91ece11a40b9400d800e000400f802f0ce600342e684511c5a3d9c906400d805e19cc0038001003e46a4014800b1d520034165836706d607643c183f3016a0c5c03b8275148900360038001003e4174005802507324f940189409000600a4754802d0ac200bc8d480db07b21afc08790c7002611ec015831b06120ccc00c8705001e1d24387800c8057004c0b283fe802700941cc80030016001c9f2801f0062036c1ec810f218e3a7c00080291d5200b4017867320ba46a404186bf002600cc73180751f9e16cc1548a9d0796076403b82d700ae00ac958831c8067004c0b183fe8027000c0058007003e04bc000802f0ce646a41848e6d08e60ccc234949b0606004a018c00127fa083c2ef8e6d1fb611e432f402f803e000c00080071eae00a40188e2d005e1e1c96040318002000c003802507324f9400f80331eae417406d802900160f6435f85611d5250240168fb3006e0d9c1b2810f045a00c201bc7890f0617f406291e680674ff4107860d1fb62f3a018c037218d00be2288533214a02d41f9401f80521e6c8a3931726460d0c0239009004a0e649f2951d0016007c00380330f36000c00086bf07b20d0c8a3822d262e043c02380390e1a4b6406d95250ac200c4017403981b600a43cd8ec70c220f7480590b90ac200de74f954f1b0a366467a8d6680674c8c00981f900024f9401283990f360d0c99180132ace158400f9317021e451c116951d000e0fa41f580db00160f640019525006200bc107860d236500be000802507321584116800707b2002c35f8003218e3a7c02b802f2a9e0922017c025073200042b0822d000e0f6400586bf09ba142c017831b04da398c23c906e80631afc2d7847b0bbe11d426e90c71d3e015c2858403005f40bcaa790ba803f4c8c00f86790025007e012839927ca001c9918029228e4c5c0238a27001658bca8e801700ca082c00193ef01b654941a183c902ee043c116879b07b21afc000801f0d3e14ec2f7854d25ea3f3c1ff8e9f00ae16bc18d80e9180a07fc5bb401f804a0e649f28007264600a48a39317008e289cb17951d002e0194105800327de036ca928343079205dc087822d01060f6400086ff1c5a0ffc2f88fcf06364bd42d78057180a07fc5bb8b8d17064c6431e401787d62474395849d0dfd004638993b8800f001c042801100163ab400b40078022002c00f802d000e0fe2016c12b04020b2a003c02500220e64001800b010a00042b0801f0d1e001c283831b0dba016c00cc0db010600a435f95130032043c1b382cb0f1207ec0ea88010c22)) (q (ReplayFast.packedGroup 3 0x34001800f053e1abc35582231e01000e000800723fe009c183800d004a0e640228085000609940058295000a0044050801307f607ec100820b03aa2ccc4bc800906421f1414b4013801a00440038307000a00041f98fdb03be068a008c007000247fc1118677063600941cc8045010a000c132800b052a001411083c3106a0f6404a91ef128a1ff4738809b14961542007c00d004a0e6402280850f56284c001826500160a540028001000e088414f8ea507fe0fe433b822304aa07a40fd820104160f6441a83f31b7a025400b8f010c46029c35389870e26081c2d781632651003600080ef000d002e00285d5006a) (ReplayFast.packedGroup 1 0x1c000800506260fe2000c003000e000403640058006001c00091a52bc647fa001c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43135 : (runProg 6 (evenMask 217) (s43135,get4 s43135 0) p43135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h76 h84 h94 h96 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s43135 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3341,Z7443,(R u1 Z6 1)⟩,⟨(R u96 (R u76 Z796 76) 96),Z4296,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1659,Z5293,Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z6354,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨Z269,Z3596,Z7660,Z269⟩,⟨(R u20 Z986 20),Z4563,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u100 Z1867 100),Z5415,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2576,Z6866,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z422 65),Z3808,Z7849,(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),Z4716,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z5568,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2800 126),Z7025,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4100 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1379,Z5026,Z1379,Z1379⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨(R u121 Z2956 121),Z7284,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3405,Z7488,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),Z4336,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1732,Z5322,Z1732,Z1732⟩,⟨Z2401,Z6710,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z305 7),Z3670,Z7714,(R u7 Z305 7)⟩,⟨Z1054,Z4596,Z1054,Z1054⟩,⟨Z1920,Z5466,Z1920,Z1920⟩,⟨Z2643,Z6909,Z2643,Z2643⟩⟩,⟨⟨(R u76 Z467 76),Z3859,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u20 Z1201 20),Z4938,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u100 Z2062 100),(R Z5719 u114 114),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2854,Z7076,Z2854,Z2854⟩⟩,⟨⟨Z674,Z4192,Z674,Z674⟩,⟨Z1448,Z5193,Z1448,Z1448⟩,⟨Z2234,(R Z5855 u114 114),Z2234,Z2234⟩,⟨(R u57 Z3020 57),Z7305,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3471,Z7520,(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u114 114),Z4384,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R Z1789 u36 36),(R Z5367 u114 114),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2461,Z6779,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z331 71),Z3713,Z7802,(R u71 Z331 71)⟩,⟨Z1081,Z4654,Z1081,Z1081⟩,⟨Z1952,(R Z5494 u114 114),Z1952,Z1952⟩,⟨Z2667,Z6938,Z2667,Z2667⟩⟩,⟨⟨(R Z515 u12 12),Z3882,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1265 121),Z4961,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2093 57),Z5750,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7200,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4233,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,(R Z5216 u114 114),Z1490,Z1490⟩,⟨Z2271,Z6038,Z2271,Z2271⟩,⟨Z3071,Z7351,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3563,Z7604,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z968 u84 84),Z4520,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1850 100),Z5387,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2506 u128 128),Z6813,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z3763,Z7829,(R u71 Z364 71)⟩,⟨Z1114,(R Z4685 u114 114),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z5540,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,Z6975,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z581 76),Z4059,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1313,(R Z5006 u114 114),Z1313,Z1313⟩,⟨Z2149,Z5780,Z2149,Z2149⟩,⟨(R Z2929 u128 128),Z7262,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4273,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1571 63),Z5264,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u76 Z2287 76),Z6138,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3207 126),Z7391,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z7469,(R u1 Z15 1)⟩,⟨(R u96 Z800 96),Z4300,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u1 Z1675 1),(R Z5298 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2367 62),Z6521,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨Z287,Z3613,Z7671,Z287⟩,⟨(R u28 (R u20 Z990 20) 28),Z4570,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1871,(R Z5425 u114 114),Z1871,Z1871⟩,⟨(R Z2585 u54 54),Z6875,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u65 Z430 65),Z3827,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z4922,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z5575 u114 114),Z2038,Z2038⟩,⟨(R u126 Z2813 126),Z7029,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u109 Z644 109),Z4106,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1388 u92 92),Z5038,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2196,(R Z5838 u114 114),Z2196,Z2196⟩,⟨(R u121 Z2963 121),Z7288,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,Z7495,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R Z4347 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1739 100),Z5329,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2423 u45 45),Z6726,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u71 Z318 71),Z3675,Z7723,(R u71 Z318 71)⟩,⟨Z1062,Z4603,Z1062,Z1062⟩,⟨Z1928,Z5470,Z1928,Z1928⟩,⟨Z2651,Z6913,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z477 76),Z3863,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u96 Z1217 96),Z4945,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 Z2069 100),(R Z5732 u114 114),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2863,Z7126,Z2863,Z2863⟩⟩,⟨⟨Z678,Z4200,Z678,Z678⟩,⟨Z1458,Z5199,Z1458,Z1458⟩,⟨Z2239,Z5866,Z2239,Z2239⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7332,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3509,Z7566,(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z4400 u114 114),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u100 Z1793 100),Z5371,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R Z2475 u64 64),Z6795,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3722,Z7811,(R u7 Z335 7)⟩,⟨Z1093,Z4662,Z1093,Z1093⟩,⟨Z1965,Z5499,Z1965,Z1965⟩,⟨(R u20 Z2673 20),Z6942,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u76 Z520 76),Z3886,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1274 121),Z4968,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z5758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2905,Z7207,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z716 7),Z4244,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5220,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u76 Z2275 76),Z6066,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3105,Z7376,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3570,Z7616,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z973 20),(R Z4532 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u100 Z1854 100),Z5399,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2515 57),Z6817,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z369 71),Z3778,Z7834,(R u71 Z369 71)⟩,⟨(R Z1123 u94 94),Z4694,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),Z5546,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6979,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z590 76),Z4064,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1339 u94 94),Z5010,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2159,Z5786,Z2159,Z2159⟩,⟨(R u57 Z2939 57),Z7267,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z758,Z4278,Z758,Z758⟩,⟨(R u96 Z1581 96),(R Z5271 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2328 109),Z6158,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7397,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z7478,(R u65 Z20 65)⟩,⟨(R u96 Z804 96),Z4307,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1695 65),Z5308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6641,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨Z291,Z3635,Z7676,Z291⟩,⟨Z1028,Z4576,Z1028,Z1028⟩,⟨(R u109 Z1899 109),Z5429,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2620,Z6883,Z2620,Z2620⟩⟩,⟨⟨Z446,Z3831,Z446,Z446⟩,⟨(R u71 Z1171 71),Z4928,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2050,Z5708,Z2050,Z2050⟩,⟨Z2826,Z7048,Z2826,Z2826⟩⟩,⟨⟨Z654,Z4111,Z654,Z654⟩,⟨(R Z1392 u92 92),(R Z5043 u114 114),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2210,Z5843,Z2210,Z2210⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7295,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z7499,(R u1 Z39 1)⟩,⟨(R u20 Z875 20),Z4352,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1751 100),(R Z5334 u114 114),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u109 Z2438 109),Z6751,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u71 Z322 71),Z3690,Z7728,(R u71 Z322 71)⟩,⟨Z1072,Z4608,Z1072,Z1072⟩,⟨Z1942,Z5476,Z1942,Z1942⟩,⟨Z2658,Z6920,Z2658,Z2658⟩⟩,⟨⟨(R u76 Z481 76),Z3874,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 Z1228 96),Z4949,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2073 100),Z5736,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2874,Z7183,Z2874,Z2874⟩⟩,⟨⟨Z683,Z4216,Z683,Z683⟩,⟨(R Z1469 u61 61),Z5204,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R u57 Z3034 57),Z7338,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3525,Z7582,(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z4408,Z943,Z943⟩,⟨(R u100 Z1799 100),Z5377,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2482,Z6803,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z339 7),Z3753,Z7820,(R u7 Z339 7)⟩,⟨(R Z1101 u54 54),Z4668,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1973,Z5504,Z1973,Z1973⟩,⟨(R u20 Z2681 20),Z6951,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u76 Z526 76),Z3947,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1280 121),(R Z4973 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z5770,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z7223,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z723 7),Z4248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1510 62),Z5228,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2279 100),Z6086,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R Z3121 u92 92),Z7380,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3582,Z7625,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4543,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u100 Z1859 100),(R Z5404 u114 114),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2522 57),Z6833,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3784,Z7839,(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z4702,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2010 71),Z5552,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2758,Z6986,Z2758,Z2758⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4082,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1344 28),Z5016,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2175,Z5799,Z2175,Z2175⟩,⟨(R u57 Z2946 57),Z7273,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4287,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1591,Z5275,Z1591,Z1591⟩,⟨(R u109 Z2336 109),Z6246,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3317,Z7408,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z7484,(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z4328,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z5317,Z1706,Z1706⟩,⟨(R u126 Z2390 126),Z6677,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z295,Z3647,Z7684,Z295⟩,⟨Z1046,Z4582,Z1046,Z1046⟩,⟨(R u109 Z1905 109),Z5459,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2635,Z6895,Z2635,Z2635⟩⟩,⟨⟨Z458,Z3837,Z458,Z458⟩,⟨Z1177,Z4933,Z1177,Z1177⟩,⟨(R u100 Z2057 100),Z5713,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2834 63),Z7065,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z664,Z4116,Z664,Z664⟩,⟨(R u28 (R u20 Z1403 20) 28),Z5048,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2224,Z5848,Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7300,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,Z7507,(R u65 Z62 65)⟩,⟨Z882,Z4362,Z882,Z882⟩,⟨Z1765,Z5338,Z1765,Z1765⟩,⟨Z2455,Z6766,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z327 71),Z3707,Z7792,(R u71 Z327 71)⟩,⟨Z1076,Z4614,Z1076,Z1076⟩,⟨(R Z1948 u54 54),Z5489,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2663,Z6927,Z2663,Z2663⟩⟩,⟨⟨Z485,Z3878,Z485,Z485⟩,⟨(R u57 Z1242 57),Z4956,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2080,Z5743,Z2080,Z2080⟩,⟨Z2878,Z7195,Z2878,Z2878⟩⟩,⟨⟨(R Z702 u94 94),Z4227,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1473 u61 61),Z5211,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6017,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u121 Z3058 121),Z7342,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3531,Z7598,(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z4415,Z961,Z961⟩,⟨(R u100 Z1846 100),Z5383,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2502,Z6807,Z2502,Z2502⟩⟩,⟨⟨(R u7 Z344 7),Z3759,Z7824,(R u7 Z344 7)⟩,⟨Z1106,(R Z4680 u114 114),Z1106,Z1106⟩,⟨Z1977,Z5535,Z1977,Z1977⟩,⟨(R u100 Z2700 100),Z6965,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u76 Z574 76),Z3967,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1299 28),Z4977,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2138,(R Z5775 u114 114),Z2138,Z2138⟩,⟨Z2923,Z7236,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z739 71),Z4259,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z5258,Z1553,Z1553⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6118,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u62 Z3193 62),Z7387,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨Z247,Z3591,Z7631,Z247⟩,⟨(R u20 Z982 20),Z4548,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u100 Z1863 100),Z5409,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2550 121),Z6854,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z410,Z3801,Z7845,Z410⟩,⟨(R u7 Z1139 7),Z4711,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z5556,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2767 u125 125),Z7017,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z621 u45 45),Z4094,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1350 28),Z5022,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2185,(R Z5804 u114 114),Z2185,Z2185⟩,⟨(R u121 Z2951 121),Z7278,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u96 Z787 96),(R Z4291 u114 114),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5281,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6273,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3327,Z7430,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z7462,(R u1 Z10 1)⟩,⟨(R u76 Z797 76),Z4297,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1663 1),Z5294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2362 62),Z6394,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨Z270,Z3609,Z7664,Z270⟩,⟨(R u28 (R u20 Z987 20) 28),Z4564,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u100 Z1868 100),Z5420,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2581 u54 54),Z6868,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u65 Z424 65),Z3809,Z7850,(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z4723,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,Z5569,Z2024,Z2024⟩,⟨(R u126 Z2806 126),Z7026,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u109 Z635 109),Z4102,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1384,Z5027,Z1384,Z1384⟩,⟨Z2190,Z5811,Z2190,Z2190⟩,⟨(R u121 Z2957 121),Z7285,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7490,(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z4342,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1733 u36 36),Z5323,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u63 Z2407 63),Z6718,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u7 Z314 7),Z3671,Z7715,(R u7 Z314 7)⟩,⟨Z1056,(R Z4598 u114 114),Z1056,Z1056⟩,⟨Z1924,(R Z5467 u114 114),Z1924,Z1924⟩,⟨Z2644,Z6910,Z2644,Z2644⟩⟩,⟨⟨(R u76 Z469 76),Z3860,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1206 u32 32),Z4941,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2064,Z5720,Z2064,Z2064⟩,⟨Z2855,Z7081,Z2855,Z2855⟩⟩,⟨⟨Z675,Z4195,Z675,Z675⟩,⟨Z1449,Z5194,Z1449,Z1449⟩,⟨Z2236,(R Z5858 u114 114),Z2236,Z2236⟩,⟨(R u57 Z3021 57),Z7306,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3472,Z7521,(R u65 Z67 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4388,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1790 u36 36),Z5368,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2463,Z6780,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z332 71),Z3716,Z7804,(R u71 Z332 71)⟩,⟨Z1082,Z4655,Z1082,Z1082⟩,⟨Z1954,(R Z5495 u114 114),Z1954,Z1954⟩,⟨Z2668,Z6939,Z2668,Z2668⟩⟩,⟨⟨(R Z517 u12 12),Z3883,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1268 121),Z4962,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2099 57),(R Z5755 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7201,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4235,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5217,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u76 Z2272 76),Z6050,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u28 Z3081 28),Z7370,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3564,Z7608,(R u100 (R u76 Z182 76) 100)⟩,⟨Z969,Z4527,Z969,Z969⟩,⟨(R u100 Z1851 100),Z5388,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2507,Z6814,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z366 71),Z3764,Z7831,(R u71 Z366 71)⟩,⟨Z1115,(R Z4686 u114 114),Z1115,Z1115⟩,⟨(R u7 Z1990 7),Z5542,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6976,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z583 76),Z4060,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1322,Z5007,Z1322,Z1322⟩,⟨Z2151,Z5781,Z2151,Z2151⟩,⟨(R Z2930 u128 128),Z7263,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4274,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1572 63),Z5266,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6142,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7392,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z7472,(R u1 Z16 1)⟩,⟨(R u96 (R u76 Z801 76) 96),Z4303,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u1 Z1677 1),(R Z5299 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2368 62),Z6581,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨Z288,Z3620,Z7672,Z288⟩,⟨(R u20 Z993 20),Z4571,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1893 u45 45),Z5426,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2586 u54 54),Z6876,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u65 Z431 65),Z3828,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z4923,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,Z5579,Z2044,Z2044⟩,⟨(R u126 Z2818 126),Z7030,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z646,Z4107,Z646,Z646⟩,⟨(R Z1389 u92 92),Z5039,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2198,(R Z5839 u114 114),Z2198,Z2198⟩,⟨(R (R u121 Z2964 121) u125 125),Z7290,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,Z7496,(R u65 Z33 65)⟩,⟨Z859,(R Z4348 u114 114),Z859,Z859⟩,⟨(R u100 Z1740 100),Z5330,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u109 Z2428 109),Z6729,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u71 Z319 71),Z3677,Z7725,(R u71 Z319 71)⟩,⟨Z1064,Z4604,Z1064,Z1064⟩,⟨Z1931,Z5471,Z1931,Z1931⟩,⟨Z2652,Z6915,Z2652,Z2652⟩⟩,⟨⟨(R u76 Z478 76),Z3866,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 Z1222 96),(R Z4946 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2070,Z5733,Z2070,Z2070⟩,⟨Z2864,Z7149,Z2864,Z2864⟩⟩,⟨⟨Z679,Z4211,Z679,Z679⟩,⟨Z1459,Z5201,Z1459,Z1459⟩,⟨Z2240,Z5869,Z2240,Z2240⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7335,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,Z7567,(R u65 Z71 65)⟩,⟨(R u20 Z921 20),Z4403,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u100 Z1794 100),Z5373,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2477 u64 64),Z6797,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z3727,Z7814,(R u7 Z336 7)⟩,⟨(R Z1098 u54 54),Z4664,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1966,Z5500,Z1966,Z1966⟩,⟨(R u20 Z2675 20),Z6945,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u76 Z522 76),Z3899,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1276 121),Z4969,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z5759,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2907,Z7213,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z719 7),Z4245,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5224,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2276 100),Z6074,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3118 u128 128),Z7377,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3574,Z7617,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z974 20),Z4535,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u100 Z1856 100),Z5400,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2516 57),Z6818,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z370 71),Z3780,Z7835,(R u71 Z370 71)⟩,⟨(R Z1124 u94 94),Z4695,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1996 7),Z5547,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2746,Z6980,Z2746,Z2746⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4067,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5012,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2160,(R Z5796 u114 114),Z2160,Z2160⟩,⟨(R u57 Z2940 57),Z7268,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z762,Z4279,Z762,Z762⟩,⟨(R u96 Z1582 96),Z5272,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u109 Z2330 109),Z6166,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7398,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7480,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4308,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5310,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6649,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨Z292,Z3642,Z7678,Z292⟩,⟨Z1030,Z4579,Z1030,Z1030⟩,⟨Z1900,Z5454,Z1900,Z1900⟩,⟨Z2623,Z6887,Z2623,Z2623⟩⟩,⟨⟨Z447,Z3832,Z447,Z447⟩,⟨(R u71 Z1172 71),Z4930,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u36 36),Z5710,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z2827 63),Z7054,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z657,Z4112,Z657,Z657⟩,⟨Z1393,(R Z5044 u114 114),Z1393,Z1393⟩,⟨Z2212,Z5844,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7296,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z7500,(R u1 Z40 1)⟩,⟨(R u20 Z877 20),Z4354,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1753 100),Z5335,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u109 Z2440 109),Z6761,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u71 Z324 71),Z3691,Z7729,(R u71 Z324 71)⟩,⟨Z1073,Z4610,Z1073,Z1073⟩,⟨(R Z1945 u54 54),Z5478,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2660,Z6924,Z2660,Z2660⟩⟩,⟨⟨(R u76 Z482 76),Z3875,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1231 u84 84),Z4950,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2074 100),(R Z5738 u114 114),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2875 u127 127),Z7186,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z689,Z4219,Z689,Z689⟩,⟨(R Z1470 u61 61),Z5205,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2245,Z5978,Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z7339,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3527,Z7584,(R u7 (R u1 Z100 1) 7)⟩,⟨Z954,Z4412,Z954,Z954⟩,⟨Z1805,Z5378,Z1805,Z1805⟩,⟨Z2487,Z6804,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z341 7),Z3755,Z7821,(R u7 Z341 7)⟩,⟨(R Z1102 u54 54),(R Z4675 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1974,Z5506,Z1974,Z1974⟩,⟨(R u20 Z2684 20),Z6953,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u76 Z529 76),Z3955,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1282,Z4974,Z1282,Z1282⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5771,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2914,Z7224,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z725 7),Z4254,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1518 62),(R Z5229 u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2280,Z6089,Z2280,Z2280⟩,⟨(R (R Z3123 u92 92) u128 128),Z7381,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3585,Z7627,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4544,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u100 Z1860 100),(R Z5405 u114 114),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2544 121),Z6835,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3786,Z7842,(R u1 Z392 1)⟩,⟨Z1129,Z4703,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5553 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2761,Z6990,Z2761,Z2761⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4084,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u28 Z1346 28),Z5017,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2177,Z5800,Z2177,Z2177⟩,⟨(R u57 Z2947 57),Z7274,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z4288,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1605 u127 127),Z5278,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u109 Z2339 109),Z6257,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3386,Z7485,(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4330,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z5318,Z1712,Z1712⟩,⟨(R u126 Z2391 126),Z6685,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z296,Z3651,Z7687,Z296⟩,⟨Z1050,Z4583,Z1050,Z1050⟩,⟨(R u109 Z1908 109),Z5460,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2637,Z6898,Z2637,Z2637⟩⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,⟨Z1182,Z4934,Z1182,Z1182⟩,⟨Z2058,Z5714,Z2058,Z2058⟩,⟨(R u63 Z2836 63),Z7067,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z666,Z4189,Z666,Z666⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5049,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2226,Z5850,Z2226,Z2226⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7301,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z7509,(R u65 Z63 65)⟩,⟨Z895,Z4363,Z895,Z895⟩,⟨Z1779,Z5363,Z1779,Z1779⟩,⟨Z2456,Z6767,Z2456,Z2456⟩⟩,⟨⟨(R u71 Z328 71),Z3708,Z7793,(R u71 Z328 71)⟩,⟨Z1077,Z4615,Z1077,Z1077⟩,⟨(R Z1949 u54 54),Z5490,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2664,Z6931,Z2664,Z2664⟩⟩,⟨⟨Z491,Z3879,Z491,Z491⟩,⟨(R u57 Z1248 57),Z4957,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5744,Z2083,Z2083⟩,⟨Z2884,Z7197,Z2884,Z2884⟩⟩,⟨⟨(R Z703 u94 94),Z4228,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1484,Z5212,Z1484,Z1484⟩,⟨(R (R Z2267 u12 12) u36 36),Z6022,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3059 121),Z7346,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3533,Z7601,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z964 u84 84),Z4416,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1847 100),(R Z5384 u114 114),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2503 u128 128),Z6809,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z3760,Z7825,(R u71 Z361 71)⟩,⟨Z1108,(R Z4682 u114 114),Z1108,Z1108⟩,⟨(R u7 Z1981 7),Z5537,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u100 Z2709 100),Z6967,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u76 Z576 76),Z4055,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1300 28),Z5002,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2141,(R Z5776 u114 114),Z2141,Z2141⟩,⟨(R Z2925 u128 128),Z7243,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4260,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1566 63),Z5261,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u76 Z2284 76),Z6122,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7388,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z265,Z3593,Z7632,Z265⟩,⟨(R u20 Z983 20),Z4554,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u100 Z1864 100),Z5410,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2551 121),Z6857,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3803,Z7846,(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),Z4712,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),Z5557,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2769 u125 125),Z7020,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,⟨Z1358,(R Z5023 u114 114),Z1358,Z1358⟩,⟨Z2186,(R Z5805 u114 114),Z2186,Z2186⟩,⟨(R u121 Z2952 121),Z7279,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z4292 u114 114),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5282,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6329,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3333,Z7431,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z7463,(R u1 Z12 1)⟩,⟨(R u96 Z798 96),Z4298,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u1 Z1666 1),Z5295,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2364 62),Z6441,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨Z271,Z3610,Z7668,Z271⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z4566 u114 114),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u100 Z1869 100),Z5421,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2582 u54 54),Z6869,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u65 Z427 65),Z3823,Z7851,(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z4724,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5570,Z2030,Z2030⟩,⟨(R u126 Z2807 126),Z7027,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u109 Z638 109),Z4103,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1385,(R Z5036 u114 114),Z1385,Z1385⟩,⟨Z2191,Z5812,Z2191,Z2191⟩,⟨(R u121 Z2961 121),Z7286,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,Z7492,(R u65 Z30 65)⟩,⟨(R u65 Z853 65),Z4344,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u36 36),Z5324,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2409 63),Z6723,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u7 Z316 7),Z3672,Z7716,(R u7 Z316 7)⟩,⟨Z1058,(R Z4600 u114 114),Z1058,Z1058⟩,⟨Z1925,Z5468,Z1925,Z1925⟩,⟨Z2646,Z6911,Z2646,Z2646⟩⟩,⟨⟨(R u76 Z470 76),Z3861,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1210 96),Z4942,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u100 Z2067 100),Z5722,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2857,Z7105,Z2857,Z2857⟩⟩,⟨⟨Z676,Z4196,Z676,Z676⟩,⟨Z1452,Z5197,Z1452,Z1452⟩,⟨Z2237,(R Z5860 u114 114),Z2237,Z2237⟩,⟨(R u57 Z3022 57),Z7308,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,Z7537,(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z4396,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1791,Z5369,Z1791,Z1791⟩,⟨Z2469,Z6791,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z333 71),Z3718,Z7808,(R u71 Z333 71)⟩,⟨Z1084,Z4656,Z1084,Z1084⟩,⟨Z1957,(R Z5496 u114 114),Z1957,Z1957⟩,⟨(R u20 Z2670 20),Z6940,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R Z518 u12 12),Z3884,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1270 121),Z4963,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z5756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7202,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4239,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5218,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2273 100),Z6054,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u28 Z3091 28),Z7372,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3566,Z7610,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u20 Z971 20),Z4528,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u100 Z1852 100),(R Z5397 u114 114),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u57 Z2509 57),Z6815,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z367 71),Z3775,Z7832,(R u71 Z367 71)⟩,⟨Z1118,(R Z4687 u114 114),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z5544,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6977,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z585 76),Z4062,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5008,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2154,Z5783,Z2154,Z2154⟩,⟨(R u57 Z2933 57),Z7265,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1574 u32 32),Z5268,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u109 Z2323 109),Z6149,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 Z3231 63),Z7393,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7473,(R u1 Z18 1)⟩,⟨(R u76 Z802 76),Z4304,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1692 65),(R Z5301 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6625,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨Z289,Z3632,Z7673,Z289⟩,⟨Z1023,Z4574,Z1023,Z1023⟩,⟨Z1894,Z5427,Z1894,Z1894⟩,⟨Z2613,Z6878,Z2613,Z2613⟩⟩,⟨⟨Z436,Z3829,Z436,Z436⟩,⟨(R u71 Z1167 71),Z4926,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2045,Z5582,Z2045,Z2045⟩,⟨(R Z2821 u114 114),Z7033,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z652,Z4108,Z652,Z652⟩,⟨(R Z1390 u92 92),Z5040,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2204,(R Z5840 u114 114),Z2204,Z2204⟩,⟨Z2965,Z7292,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z7497,(R u65 Z34 65)⟩,⟨Z864,Z4350,Z864,Z864⟩,⟨Z1743,Z5331,Z1743,Z1743⟩,⟨(R u109 Z2429 109),Z6745,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u71 Z320 71),Z3679,Z7726,(R u71 Z320 71)⟩,⟨Z1067,Z4606,Z1067,Z1067⟩,⟨Z1935,Z5474,Z1935,Z1935⟩,⟨Z2656,Z6918,Z2656,Z2656⟩⟩,⟨⟨(R u76 Z479 76),Z3868,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 Z1223 96),Z4947,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2071,Z5734,Z2071,Z2071⟩,⟨(R Z2872 u127 127),Z7173,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z680,Z4214,Z680,Z680⟩,⟨Z1461,(R Z5202 u114 114),Z1461,Z1461⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨(R u57 Z3032 57),Z7336,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z88,Z3522,Z7576,Z88⟩,⟨(R u20 Z922 20),Z4404,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1796 100),Z5375,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2478 u64 64),Z6800,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3732,Z7817,(R u7 Z337 7)⟩,⟨(R Z1099 u54 54),Z4666,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1971,Z5501,Z1971,Z1971⟩,⟨Z2677,Z6946,Z2677,Z2677⟩⟩,⟨⟨(R u76 Z523 76),Z3911,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1277 121),Z4970,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5768 u114 114),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2908,Z7216,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z720 7),Z4246,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1507 62),Z5225,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6081,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7378,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3575,Z7621,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 (R u20 Z975 20) 28),Z4539,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u100 Z1857 100),Z5401,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2518 57),Z6827,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z386,Z3782,Z7836,Z386⟩,⟨(R Z1126 u94 94),Z4699,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),Z5548,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2755,Z6981,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z594 76),Z4068,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1341,Z5014,Z1341,Z1341⟩,⟨Z2161,Z5797,Z2161,Z2161⟩,⟨(R u57 Z2941 57),Z7270,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z773,Z4280,Z773,Z773⟩,⟨(R u96 Z1584 96),Z5273,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u109 Z2332 109),Z6198,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7399,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z7481,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4314,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5313,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z6653,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z293,Z3644,Z7679,Z293⟩,⟨Z1032,Z4580,Z1032,Z1032⟩,⟨(R u109 Z1902 109),Z5457,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2632,Z6888,Z2632,Z2632⟩⟩,⟨⟨Z450,Z3833,Z450,Z450⟩,⟨(R u71 Z1174 71),(R Z4931 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u36 36),(R Z5711 u114 114),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2830 63),Z7056,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z660,Z4114,Z660,Z660⟩,⟨(R u28 (R u20 Z1396 20) 28),(R Z5045 u114 114),(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2215,Z5845,Z2215,Z2215⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7298,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,Z7504,(R u1 Z42 1)⟩,⟨(R u20 Z879 20),Z4356,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1756,Z5336,Z1756,Z1756⟩,⟨(R Z2452 u127 127),Z6762,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3692,Z7732,(R u71 Z325 71)⟩,⟨Z1074,Z4612,Z1074,Z1074⟩,⟨Z1946,Z5479,Z1946,Z1946⟩,⟨Z2661,Z6925,Z2661,Z2661⟩⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,⟨Z1235,Z4952,Z1235,Z1235⟩,⟨(R u100 Z2075 100),(R Z5739 u114 114),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2876 u127 127),Z7187,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z699 u94 94),Z4220,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1471 u61 61),Z5206,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2248,Z5994,Z2248,Z2248⟩,⟨(R u121 Z3047 121),Z7340,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3528,Z7586,(R u7 (R u1 Z101 1) 7)⟩,⟨Z956,Z4413,Z956,Z956⟩,⟨Z1817,Z5379,Z1817,Z1817⟩,⟨Z2489,Z6805,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z342 7),Z3756,Z7822,(R u7 Z342 7)⟩,⟨Z1103,(R Z4676 u114 114),Z1103,Z1103⟩,⟨Z1975,Z5532,Z1975,Z1975⟩,⟨Z2697,Z6955,Z2697,Z2697⟩⟩,⟨⟨Z545,Z3958,Z545,Z545⟩,⟨Z1288,Z4975,Z1288,Z1288⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5772,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2916,Z7225,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z733 71),Z4256,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1519 62),Z5231,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u76 Z2281 76),Z6090,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3189 62),Z7382,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3586,Z7628,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z980 20),Z4546,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1861 100),(R Z5406 u114 114),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2547 121),Z6837,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3787,Z7843,(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),Z4704,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z5554,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2764,Z7001,Z2764,Z2764⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4086,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u28 Z1347 28),Z5018,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2180,(R Z5802 u114 114),Z2180,Z2180⟩,⟨(R (R u57 Z2948 57) u61 61),Z7275,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z4289 u114 114),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u96 Z1640 96),(R Z5279 u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6258,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3325,Z7421,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,Z7486,(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4332,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,Z5320,Z1717,Z1717⟩,⟨(R u126 Z2393 126),Z6694,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z297,Z3663,Z7703,Z297⟩,⟨Z1051,Z4584,Z1051,Z1051⟩,⟨(R u109 Z1911 109),Z5462,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2638,Z6900,Z2638,Z2638⟩⟩,⟨⟨Z460,Z3854,Z460,Z460⟩,⟨(R u20 Z1189 20),Z4935,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2059,Z5715,Z2059,Z2059⟩,⟨(R u63 Z2840 63),Z7068,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z667,Z4190,Z667,Z667⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z5052,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2228,(R Z5853 u114 114),Z2228,Z2228⟩,⟨Z3018,Z7302,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,Z7510,(R u65 Z64 65)⟩,⟨Z907,Z4364,Z907,Z907⟩,⟨(R Z1787 u36 36),Z5364,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2458,Z6776,Z2458,Z2458⟩⟩,⟨⟨(R u71 Z329 71),Z3710,Z7796,(R u71 Z329 71)⟩,⟨Z1078,Z4616,Z1078,Z1078⟩,⟨(R Z1950 u54 54),Z5491,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2665,Z6932,Z2665,Z2665⟩⟩,⟨⟨Z493,Z3880,Z493,Z493⟩,⟨(R u57 Z1253 57),Z4959,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),Z5745,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2888,Z7198,Z2888,Z2888⟩⟩,⟨⟨(R Z704 u94 94),(R Z4231 u114 114),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1485,Z5213,Z1485,Z1485⟩,⟨Z2269,Z6030,Z2269,Z2269⟩,⟨(R u121 Z3060 121),Z7348,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3534,Z7602,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z966 u84 84),Z4516,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1848 100),Z5385,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2504 u128 128),Z6810,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z3761,Z7826,(R u71 Z362 71)⟩,⟨Z1109,(R Z4683 u114 114),Z1109,Z1109⟩,⟨(R u7 Z1984 7),Z5538,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2714 u84 84) u114 114),Z6969,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨(R u76 Z577 76),Z4056,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1302 28),Z5003,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2145,(R Z5777 u114 114),Z2145,Z2145⟩,⟨(R Z2926 u128 128),Z7246,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4270,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1568 63),(R Z5262 u114 114),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u100 Z2285 100),Z6133,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3204 126),Z7389,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨Z267,Z3594,Z7636,Z267⟩,⟨(R u28 (R u20 Z984 20) 28),Z4556,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u100 Z1865 100),Z5412,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2563,Z6858,Z2563,Z2563⟩⟩,⟨⟨(R u65 Z418 65),Z3805,Z7847,(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),Z4714,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5566 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2770 u125 125),Z7021,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4098 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1367,Z5024,Z1367,Z1367⟩,⟨Z2187,Z5807,Z2187,Z2187⟩,⟨(R u121 Z2953 121),Z7281,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z791 76),Z4294,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5283,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6337,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3335,Z7437,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3355,Z7467,(R u1 Z14 1)⟩,⟨Z799,Z4299,Z799,Z799⟩,⟨(R u1 Z1672 1),Z5296,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),Z6442,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨Z286,Z3611,Z7669,Z286⟩,⟨(R u20 Z989 20),(R Z4568 u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z1870 100),Z5424,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2584,Z6872,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z428 65),Z3826,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z4921,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2032,(R Z5574 u114 114),Z2032,Z2032⟩,⟨(R u126 Z2812 126),Z7028,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u109 Z641 109),Z4104,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1387,Z5037,Z1387,Z1387⟩,⟨Z2194,Z5814,Z2194,Z2194⟩,⟨(R u121 Z2962 121),Z7287,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z7493,(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z4346 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u36 36),Z5325,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2411 63),Z6725,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u7 Z317 7),Z3674,Z7717,(R u7 Z317 7)⟩,⟨Z1060,Z4602,Z1060,Z1060⟩,⟨Z1926,Z5469,Z1926,Z1926⟩,⟨Z2648,Z6912,Z2648,Z2648⟩⟩,⟨⟨Z472,Z3862,Z472,Z472⟩,⟨Z1212,Z4943,Z1212,Z1212⟩,⟨(R u100 Z2068 100),Z5723,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2858,Z7112,Z2858,Z2858⟩⟩,⟨⟨Z677,Z4199,Z677,Z677⟩,⟨Z1455,Z5198,Z1455,Z1455⟩,⟨Z2238,Z5864,Z2238,Z2238⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7330,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,Z7558,(R u65 Z69 65)⟩,⟨(R Z915 u114 114),(R Z4399 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u100 Z1792 100),Z5370,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2472,Z6793,Z2472,Z2472⟩⟩,⟨⟨Z334,Z3719,Z7809,Z334⟩,⟨Z1087,Z4659,Z1087,Z1087⟩,⟨Z1960,(R Z5497 u114 114),Z1960,Z1960⟩,⟨Z2671,Z6941,Z2671,Z2671⟩⟩,⟨⟨Z519,Z3885,Z519,Z519⟩,⟨(R u121 Z1271 121),Z4964,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5757,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7206,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4243,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5219,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2274,Z6065,Z2274,Z2274⟩,⟨(R Z3092 u64 64),Z7373,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨Z194,Z3568,Z7615,Z194⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z4531 u114 114),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u100 Z1853 100),Z5398,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2512 57),Z6816,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z368 71),Z3776,Z7833,(R u71 Z368 71)⟩,⟨Z1121,(R Z4688 u114 114),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5545 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6978,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z587 76),Z4063,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5009,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2157,Z5784,Z2157,Z2157⟩,⟨(R u57 Z2935 57),Z7266,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4276,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1580 96),Z5270,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u109 Z2325 109),Z6150,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7394,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7474,(R u65 Z19 65)⟩,⟨(R u96 (R u76 Z803 76) 96),Z4306,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6633,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨Z290,Z3633,Z7675,Z290⟩,⟨Z1027,Z4575,Z1027,Z1027⟩,⟨(R Z1897 u45 45),Z5428,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2619,Z6881,Z2619,Z2619⟩⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,⟨(R u71 Z1169 71),Z4927,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2046,Z5584,Z2046,Z2046⟩,⟨Z2825,Z7036,Z2825,Z2825⟩⟩,⟨⟨Z653,Z4110,Z653,Z653⟩,⟨(R Z1391 u92 92),(R Z5042 u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2207,(R Z5841 u114 114),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7293,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3443,Z7498,(R u1 Z36 1)⟩,⟨Z873,Z4351,Z873,Z873⟩,⟨(R u100 Z1749 100),Z5333,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u109 Z2431 109),Z6746,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u71 Z321 71),Z3689,Z7727,(R u71 Z321 71)⟩,⟨Z1070,Z4607,Z1070,Z1070⟩,⟨Z1937,(R Z5475 u114 114),Z1937,Z1937⟩,⟨Z2657,Z6919,Z2657,Z2657⟩⟩,⟨⟨(R u76 Z480 76),Z3873,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1224,Z4948,Z1224,Z1224⟩,⟨Z2072,Z5735,Z2072,Z2072⟩,⟨(R Z2873 u127 127),Z7179,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z682,Z4215,Z682,Z682⟩,⟨Z1464,Z5203,Z1464,Z1464⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3524,Z7580,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z926 20),Z4407,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1797 100),(R Z5376 u114 114),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2480 u64 64),Z6801,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3752,Z7818,(R u7 Z338 7)⟩,⟨(R Z1100 u54 54),Z4667,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1972,Z5503,Z1972,Z1972⟩,⟨(R u20 Z2679 20),Z6947,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u76 Z525 76),Z3914,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1279 121),Z4972,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z5769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,Z7218,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z722 7),Z4247,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1509 62),Z5226,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u76 Z2278 76),Z6082,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7379,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3581,Z7623,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z976 20),Z4540,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z1858 100),(R Z5403 u114 114),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2521 57),Z6831,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z387,Z3783,Z7838,Z387⟩,⟨(R Z1127 u94 94),Z4700,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),Z5549,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2757,Z6985,Z2757,Z2757⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4080,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1342 28),(R Z5015 u114 114),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2162,Z5798,Z2162,Z2162⟩,⟨(R u57 Z2945 57),Z7272,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4286,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u96 Z1585 96),Z5274,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u109 Z2334 109),Z6213,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7406,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,Z7482,(R u65 Z23 65)⟩,⟨(R u1 Z828 1),Z4316,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),Z5316,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),Z6661,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z294,Z3645,Z7683,Z294⟩,⟨Z1044,Z4581,Z1044,Z1044⟩,⟨Z1903,(R Z5458 u114 114),Z1903,Z1903⟩,⟨Z2634,Z6889,Z2634,Z2634⟩⟩,⟨⟨Z457,Z3835,Z457,Z457⟩,⟨(R u71 Z1175 71),Z4932,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u36 36),Z5712,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2833 63),Z7062,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z663,Z4115,Z663,Z663⟩,⟨(R u28 Z1398 28),Z5047,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2222,Z5847,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7299,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z7506,(R u1 Z44 1)⟩,⟨(R u20 Z880 20),Z4360,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R Z1763 u114 114),Z5337,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2454,Z6763,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z326 71),Z3696,Z7789,(R u71 Z326 71)⟩,⟨Z1075,Z4613,Z1075,Z1075⟩,⟨(R Z1947 u54 54),(R Z5488 u114 114),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2662,Z6926,Z2662,Z2662⟩⟩,⟨⟨Z484,Z3877,Z484,Z484⟩,⟨(R u57 Z1239 57),Z4955,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,(R Z5741 u114 114),Z2076,Z2076⟩,⟨(R Z2877 u127 127),Z7193,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z701 u94 94),Z4226,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1472 u61 61),Z5208,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2254,Z6014,Z2254,Z2254⟩,⟨(R u121 Z3048 121),Z7341,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3530,Z7587,(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z4414,Z958,Z958⟩,⟨(R u100 Z1845 100),Z5380,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2501 u128 128),Z6806,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z3758,Z7823,(R u7 Z343 7)⟩,⟨Z1105,(R Z4679 u114 114),Z1105,Z1105⟩,⟨Z1976,Z5533,Z1976,Z1976⟩,⟨(R u100 Z2698 100),Z6957,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u76 Z573 76),Z3959,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1291 28),Z4976,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2136,(R Z5774 u114 114),Z2136,Z2136⟩,⟨Z2917,Z7226,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z736 71),Z4258,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1520 62),Z5233,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u100 Z2282 100),Z6114,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 Z3190 62),Z7383,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3589,Z7630,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 (R u20 Z981 20) 28),Z4547,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u100 Z1862 100),Z5408,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2548 121),Z6838,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z401 1),Z3789,Z7844,(R u1 Z401 1)⟩,⟨(R u7 Z1137 7),Z4710,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z5555,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2766 u125 125),Z7005,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,⟨(R u28 Z1349 28),Z5019,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2183,(R Z5803 u114 114),Z2183,Z2183⟩,⟨(R u121 Z2949 121),Z7276,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z785 76),(R Z4290 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5280,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6270,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3326,Z7428,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3390,Z7487,(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4334,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z5321 u114 114),Z1729,Z1729⟩,⟨(R u126 Z2394 126),Z6705,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z298,Z3665,Z7713,Z298⟩,⟨Z1053,Z4594,Z1053,Z1053⟩,⟨(R u109 Z1914 109),Z5464,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2640,Z6902,Z2640,Z2640⟩⟩,⟨⟨(R Z461 u12 12),Z3858,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u20 Z1195 20),Z4937,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u100 Z2061 100),Z5718,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2852,Z7070,Z2852,Z2852⟩⟩,⟨⟨Z669,Z4191,Z669,Z669⟩,⟨Z1447,Z5054,Z1447,Z1447⟩,⟨Z2232,(R Z5854 u114 114),Z2232,Z2232⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7304,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,Z7516,(R u65 Z65 65)⟩,⟨(R Z911 u84 84),Z4380,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1788 u36 36),Z5366,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2459,Z6777,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z330 71),Z3712,Z7798,(R u71 Z330 71)⟩,⟨Z1079,(R Z4651 u114 114),Z1079,Z1079⟩,⟨Z1951,Z5492,Z1951,Z1951⟩,⟨Z2666,Z6934,Z2666,Z2666⟩⟩,⟨⟨(R Z514 u12 12),Z3881,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1254 57),(R Z4960 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2091 57),Z5748,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,Z7199,Z2897,Z2897⟩⟩,⟨⟨Z705,(R Z4232 u114 114),Z705,Z705⟩,⟨Z1487,Z5215,Z1487,Z1487⟩,⟨(R u100 Z2270 100),Z6034,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3069 u127 127),Z7349,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3550,Z7603,Z141⟩,⟨(R Z967 u84 84),Z4518,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1849 100),Z5386,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2505 u128 128),Z6812,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z3762,Z7827,(R u71 Z363 71)⟩,⟨Z1112,(R Z4684 u114 114),Z1112,Z1112⟩,⟨(R u7 Z1986 7),Z5539,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2719,Z6974,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z579 76),Z4058,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1305,Z5005,Z1305,Z1305⟩,⟨Z2147,Z5779,Z2147,Z2147⟩,⟨(R Z2928 u128 128),Z7261,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4271,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1569 63),Z5263,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6134,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3205 126),Z7390,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z268,Z3595,Z7659,Z268⟩,⟨(R u28 (R u20 Z985 20) 28),Z4562,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u100 Z1866 100),Z5413,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2570,Z6864,Z2570,Z2570⟩⟩,⟨⟨(R u65 Z421 65),Z3806,Z7848,(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),Z4715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z5567,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2771 u125 125),Z7023,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z631,(R Z4099 u114 114),Z631,Z631⟩,⟨Z1378,Z5025,Z1378,Z1378⟩,⟨Z2188,Z5808,Z2188,Z2188⟩,⟨(R u121 Z2955 121),Z7283,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u96 Z794 96),Z4295,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R Z5292 u114 114),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨Z2348,Z6350,Z2348,Z2348⟩,⟨Z3337,Z7442,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43135 ok43135)
