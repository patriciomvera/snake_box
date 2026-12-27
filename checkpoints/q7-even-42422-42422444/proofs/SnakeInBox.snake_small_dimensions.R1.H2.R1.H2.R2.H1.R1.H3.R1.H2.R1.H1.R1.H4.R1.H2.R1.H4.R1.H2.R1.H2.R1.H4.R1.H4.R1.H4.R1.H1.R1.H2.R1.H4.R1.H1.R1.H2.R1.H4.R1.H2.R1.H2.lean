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
private def s21757 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 6641602571436743295004) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 128650914381924) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 8191291225207982391364) (lf 44535388921869) (lf 44535388921869)) (lf 8121032793)) (node (node (lf 81000834017453136398098442) (lf 810742497369554988) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 792728653582860428) (lf 7674737322161552801800) (lf 792728653582860428) (lf 792728653582860428)) (lf 102762974726248130400632900) (lf 3473723)) (node (node (lf 1220629) (lf 954862085102796852) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 7674728322658879438870) (lf 105015642841239) (lf 105015642841239)) (lf 14967038111) (lf 3359091)) (node (node (lf 18143888187405) (lf 954865383637680186) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 8560226086891635212320) (lf 14161633475) (lf 14161633475)) (lf 1630363545429098570) (lf 1053941277911760948))) (node (node (node (lf 1597579) (lf 8486313007608072929308) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652230) (lf 936853183950094398) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 8560262138778398425162) (lf 5436465227) (lf 5436465227)) (lf 3178761)) (node (node (lf 1187979) (lf 918828890037256236) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 8781343810401557757964) (lf 16040468655) (lf 16040468655)) (lf 52232641372183) (lf 3342667)) (node (node (lf 14295670933) (lf 8634112153373526245428) (lf 14295670933) (lf 14295670933)) (node (lf 34638576115755) (lf 8191075029336124031002) (lf 34638576115755) (lf 34638576115755)) (lf 7181492323) (lf 3441021)) (node (node (lf 4228112411) (lf 954875279242330188) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 8560054953404329705510) (lf 56630687883331) (lf 56630687883331)) (lf 7584210991) (lf 1053942377691824182))) (node (node (node (lf 13221601413) (lf 8633913981795782049820) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 7969669054559328321544) (lf 58827831877675) (lf 58827831877675)) (lf 16040714443) (lf 3211543)) (node (node (lf 2214731789) (lf 7527091336166825705524) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 7969930265536739541004) (lf 3959857203) (lf 3959857203)) (lf 1777753) (lf 3211615)) (node (node (lf 14429905047) (lf 8633995060882726027318) (lf 14429905047) (lf 14429905047)) (node (lf 4094074925) (lf 7674728324857902694426) (lf 4094074925) (lf 4094074925)) (lf 61029808136231) (lf 918820095219302428)) (node (node (lf 53328528793629) (lf 1035944469373648980) (lf 53328528793629) (lf 53328528793629)) (node (lf 15638143175) (lf 8560289140584953397286) (lf 15638143175) (lf 15638143175)) (lf 974947) (lf 112158239719435))) (node (node (node (lf 1187977) (lf 963856090218020892) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 8560027915313891016712) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 3326251)) (node (node (lf 14027202705) (lf 837768494254080052) (lf 14027202705) (lf 14027202705)) (node (lf 4094074917) (lf 8191075027137100775446) (lf 4094074917) (lf 4094074917)) (lf 14899888282) (lf 3408231)) (node (node (lf 118757994430600) (lf 100063611977782) (lf 118757994430600) (lf 118757994430600)) (node (lf 860289795624386718) (lf 6494001599448057430048) (lf 860289795624386718) (lf 860289795624386718)) (lf 9076870068535266164902) (lf 94567060668460)) (node (node (lf 15235063971) (lf 1053959967663226966) (lf 15235063971) (lf 15235063971)) (node (lf 1044953874766004360) (lf 8781541988576371720240) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 958549) (lf 117656804786262)))) (node (node (node (node (lf 286739) (lf 7822194192156302082076) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 128650914431082) (lf 1368103) (lf 1368103)) (node (lf 12249052440094493458444) (lf 8560199086184591867974) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 210014640652382)) (node (node (lf 95118293049477) (lf 810742498980167724) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634421388) (lf 8191291192222633558024) (lf 96768634421388) (lf 96768634421388)) (lf 118761551708356) (lf 3309887)) (node (node (lf 46732801187861) (lf 8634040095779488186420) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161190) (lf 8560181045397803286550) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690018337) (lf 3252619)) (node (node (lf 88521223397517) (lf 1035930175722487866) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 8781650066171335786528) (lf 55531042086981) (lf 55531042086981)) (lf 131407411765419) (lf 98965375615028))) (node (node (node (lf 7158066364012550996100) (lf 6863008536317934354460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401447) (lf 1071965570817966150) (lf 401447) (lf 401447)) (node (lf 5302214727) (lf 8781650092559614853200) (lf 5302214727) (lf 5302214727)) (lf 3195149)) (node (node (lf 1695889) (lf 954857687056285740) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8781370831999322030092) (lf 12819226791) (lf 12819226791)) (lf 122610110881943) (lf 3211601)) (node (node (lf 7822230220957683957892) (lf 1053941276905127988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11584834534455804051482) (lf 8560036932408750424090) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 15504007363) (lf 3359103)) (node (node (lf 6375858207) (lf 112157703012428) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504854511622) (lf 7969786164642314584102) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407344877774) (lf 100064887242806))) (node (node (node (lf 1105927) (lf 918820092333621276) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 8191047997842755108872) (lf 129204361732267) (lf 129204361732267)) (lf 53331750412365) (lf 3195163)) (node (node (lf 5435957257) (lf 819754094939258932) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 8560262104693537964044) (lf 12282405043) (lf 12282405043)) (lf 66526963769429) (lf 3375457)) (node (node (lf 14563860629) (lf 954863183272247350) (lf 14563860629) (lf 14563860629)) (node (lf 4228341815) (lf 8191246166121964421146) (lf 4228341815) (lf 4228341815)) (lf 135805726957799) (lf 1053928084040663068)) (node (node (lf 1297089471455674384) (lf 1035944469373681748) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14027366537) (lf 7674737340853250474026) (lf 14027366537) (lf 14027366537)) (lf 811059) (lf 116557561462868))) (node (node (node (lf 352267) (lf 85769960816668) (lf 352267) (lf 352267)) (node (lf 33538124898341) (lf 7231871349203642138632) (lf 33538124898341) (lf 33538124898341)) (lf 1761491) (lf 3309873)) (node (node (lf 1812127763) (lf 918833286473154612) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 7010501420816051503126) (lf 99517816152213) (lf 99517816152213)) (lf 6510321749) (lf 3391851)) (node (node (lf 10671595675) (lf 100063612010550) (lf 10671595675) (lf 10671595675)) (node (lf 1450145) (lf 8560081971703559094304) (lf 1450145) (lf 1450145)) (lf 66527500755045) (lf 819754097556504628)) (node (node (lf 12013887651) (lf 1035945570093285462) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 8560262124484747264048) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147495) (lf 126452897726560)))) (node (node (node (node (lf 1138821) (lf 774704905868115996) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 936830094205911060) (lf 6912663591) (lf 6912663591)) (node (lf 114912724082829) (lf 8781587036667273412678) (lf 114912724082829) (lf 114912724082829)) (lf 3162371)) (node (node (lf 6346382602072256233604) (lf 819749696892747820) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 7231799293808627335180) (lf 7449485359) (lf 7449485359)) (lf 118761551593620) (lf 3195205)) (node (node (lf 12147925139) (lf 1035926877187604532) (lf 12147925139) (lf 12147925139)) (node (lf 450613) (lf 8560226081394077073430) (lf 450613) (lf 450613)) (lf 12986944728738600517664) (lf 3449251)) (node (node (lf 87971467575436) (lf 102262635266106) (lf 87971467575436) (lf 87971467575436)) (node (lf 13758931139) (lf 7674593222366639472676) (lf 13758931139) (lf 13758931139)) (lf 130857655943338) (lf 963870384875814966))) (node (node (node (lf 2483134469) (lf 819740900799725596) (lf 2483134469) (lf 2483134469)) (node (lf 303113) (lf 1071971068376105040) (lf 303113) (lf 303113)) (lf 7449731143) (lf 3211535)) (node (node (lf 1302663) (lf 94564711661612) (lf 1302663) (lf 1302663)) (node (lf 7583703087) (lf 8560036924712169029644) (lf 7583703087) (lf 7583703087)) (lf 135804653068487) (lf 3424597)) (node (node (lf 10256777044238822162438) (lf 837769592691966006) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 102816351084699) (lf 8191120065332397817882) (lf 102816351084699) (lf 102816351084699)) (lf 57731139264581) (lf 3473791)) (node (node (lf 14966595743) (lf 1035940072535146572) (lf 14966595743) (lf 14966595743)) (node (lf 14430101703) (lf 8191210143922015158310) (lf 14430101703) (lf 14430101703)) (lf 62129856913489) (lf 102262634921991))) (node (node (node (lf 581639) (lf 7896161312436369653788) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 6493974564656153624584) (lf 102816082649251) (lf 102816082649251)) (lf 62128917192721) (lf 3244321)) (node (node (lf 9731940489) (lf 819754096281436212) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 8560081965106489327636) (lf 12550856883) (lf 12550856883)) (lf 14564384981) (lf 3514795)) (node (node (lf 10805747849) (lf 954863184614424630) (lf 10805747849) (lf 10805747849)) (node (lf 4228309023) (lf 7969930273233320935450) (lf 4228309023) (lf 4228309023)) (lf 131407143526567) (lf 810742494416699399)) (node (node (lf 1319069) (lf 1035944470581657684) (lf 1319069) (lf 1319069)) (node (lf 15638143185) (lf 7969930282029413957674) (lf 15638143185) (lf 15638143185)) (lf 2023635) (lf 116556286296071))) (node (node (node (lf 1400971) (lf 1035913684256079900) (lf 1400971) (lf 1400971)) (node (lf 33538124849165) (lf 8191102041038283653128) (lf 33538124849165) (lf 33538124849165)) (lf 1728659) (lf 3473717)) (node (node (lf 10403094675) (lf 918833287546896436) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 8191102048734865047574) (lf 12148048020) (lf 12148048020)) (lf 6241820701) (lf 3539307)) (node (node (lf 10671579283) (lf 7822338323837052616762) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 7674728328156437577760) (lf 5033730115) (lf 5033730115)) (lf 8121032807) (lf 954862086377865268)) (node (node (lf 3557138469) (lf 7517012064) (lf 3557138469) (lf 3557138469)) (node (lf 129206375243971) (lf 8560226103384309628990) (lf 129206375243971) (lf 129206375243971)) (lf 974903) (lf 8053882887)))) (node (node (node (node (lf 1204359) (lf 7822230220953321111580) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 999887086058979360) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362968260748) (lf 8781695123058330501190) (lf 114362968260748) (lf 114362968260748)) (lf 3449251)) (node (node (lf 385041) (lf 837764095133827116) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 6272586616372495335436) (lf 7449600047) (lf 7449600047)) (lf 52232775721031) (lf 3260743)) (node (node (lf 12147990677) (lf 1035926877187637300) (lf 12147990677) (lf 12147990677)) (node (lf 171531867439156) (lf 8781695096670051434518) (lf 171531867439156) (lf 171531867439156)) (lf 6913040483) (lf 3219847)) (node (node (lf 2214846487) (lf 7896161338824648720460) (lf 2214846487) (lf 2214846487)) (node (lf 13758931077) (lf 8560081973902582349860) (lf 13758931077) (lf 13758931077)) (lf 62129856929895) (lf 100064618643510))) (node (node (node (lf 10000343173) (lf 7527109337371195686940) (lf 10000343173) (lf 10000343173)) (node (lf 7046832137) (lf 5903633718300100444168) (lf 7046832137) (lf 7046832137)) (lf 14966989007) (lf 3326223)) (node (node (lf 1695919) (lf 1035922480349102124) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 8560145011103226118156) (lf 11879686289) (lf 11879686289)) (lf 9076798002144061571222) (lf 3424599)) (node (node (lf 12282159251) (lf 837769594302578742) (lf 12282159251) (lf 12282159251)) (node (lf 102816283967642) (lf 7674638252865355120666) (lf 102816283967642) (lf 102816283967642)) (lf 13134604253569890156580) (lf 128652189450247)) (node (node (lf 12819095703) (lf 8634040113371674230868) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489704943750) (lf 7969930279830390702118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657386792661942320) (lf 112159514984524))) (node (node (node (lf 1630343) (lf 8634031075386093895708) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 6493992579054663139336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 114912791199888) (lf 3408169)) (node (node (lf 11879456905) (lf 837768493180338228) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 7674539171474529533974) (lf 12550824083) (lf 12550824083)) (lf 14967005339) (lf 3457381)) (node (node (lf 972865490509791368) (lf 100062269800502) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819325087) (lf 8560262112390119358490) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266394310) (lf 837764098019508268)) (node (node (lf 3422904355) (lf 1053959967663194198) (lf 3422904355) (lf 3422904355)) (node (lf 972891882010476680) (lf 8560145030894435418160) (lf 972891882010476680) (lf 972891882010476680)) (lf 1728691) (lf 117656804655190))) (node (node (node (lf 42334217805837) (lf 6862999537914772619308) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 7969786148149640167432) (lf 97318390292645) (lf 97318390292645)) (lf 51133264076869) (lf 3211577)) (node (node (lf 12013723795) (lf 954862083760619572) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 7969849206241004863510) (lf 3691307031) (lf 3691307031)) (lf 6510338127) (lf 3441009)) (node (node (lf 1286173) (lf 918836586618650682) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 8781541979780278698016) (lf 13624713411) (lf 13624713411)) (lf 8121098345) (lf 98962757812235)) (node (node (lf 99517413499043) (lf 128650914381920) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634004080183119200394) (lf 7674737355146901635140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577781943) (lf 128652189499498))))) (node (node (node (node (node (lf 286727) (lf 6715389547731715719196) (lf 286727) (lf 286727)) (node (lf 98967120789636) (lf 8053981284) (lf 98967120789636) (lf 98967120789636)) (node (lf 42336231399437) (lf 8781587035567761784900) (lf 42336231399437) (lf 42336231399437)) (lf 13872496543863466164312)) (node (node (lf 95118293082253) (lf 810742497637990444) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634470564) (lf 7969885227341442498568) (lf 96768634470564) (lf 96768634470564)) (lf 102762974726248130400632852) (lf 3522875)) (node (node (lf 29139004465171) (lf 963869282746941492) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 8560172038198548529174) (lf 105015642742935) (lf 105015642742935)) (lf 122609909481630) (lf 3391859)) (node (node (lf 33537319477269) (lf 963872581281824826) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235375299) (lf 8781587015776552484896) (lf 15235375299) (lf 15235375299)) (lf 1630363545429098538) (lf 1053941275965161483))) (node (node (node (lf 1335443) (lf 8633886960198017777692) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1071964471306338372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8781623067663315697738) (lf 5436465223) (lf 5436465223)) (lf 3227913)) (node (node (lf 1187975) (lf 7896161321232462676012) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 7231844329804901122060) (lf 11745452199) (lf 11745452199)) (lf 103367511432038939215151174) (lf 3391821)) (node (node (lf 99516339626117) (lf 1035926877858742324) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115739) (lf 8560009910810986151962) (lf 34638576115739) (lf 34638576115739)) (lf 6913024067) (lf 3473789)) (node (node (lf 6375596059) (lf 963882476886474828) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 7010555472807673069606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7449960551) (lf 100064618741814))) (node (node (node (lf 11074183301) (lf 837755300114546716) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 8191029983444245594120) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14966972615) (lf 3227927)) (node (node (lf 3288473613) (lf 7822239241346715402292) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8191291194421656813580) (lf 3959873587) (lf 3959873587)) (lf 53332287348821) (lf 3244383)) (node (node (lf 7896026205551422750854) (lf 918834387595395126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 8781532969282489057306) (lf 4094074909) (lf 4094074909)) (lf 108203214782563847118798918) (lf 963856091224653852)) (node (node (lf 53328528777233) (lf 1053958868151566420) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564253833) (lf 8781695105466144456742) (lf 14564253833) (lf 14564253833)) (lf 974931) (lf 963886877550231636))) (node (node (node (lf 1138699) (lf 85768618639388) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 6272640657369000624136) (lf 26941055131685) (lf 26941055131685)) (lf 1745107) (lf 3391789)) (node (node (lf 1204243) (lf 837768494790950964) (lf 1204243) (lf 1204243)) (node (lf 4094074901) (lf 8560009908611962896406) (lf 4094074901) (lf 4094074901)) (lf 14899822746) (lf 3424615)) (node (node (lf 1269787) (lf 1035927976699265078) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 8191102054232423186464) (lf 12819243169) (lf 12819243169)) (lf 9076870067985174806694) (lf 94566053412875)) (node (node (lf 11476983971) (lf 117655261184086) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 7969930285327948841008) (lf 1663051) (lf 1663051)) (lf 958517) (lf 117655797940231)))) (node (node (node (node (lf 548883) (lf 774704904525938716) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 999873891919446024) (lf 6912532515) (lf 6912532515)) (node (lf 12249052438445024641036) (lf 8781560015069509140550) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 210014640652350)) (node (node (lf 112710479093893) (lf 6863008545114027376684) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 8560226073697495678984) (lf 1433647) (lf 1433647)) (lf 118761551708308) (lf 3350935)) (node (node (lf 46732801122309) (lf 963869283820683316) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974220161174) (lf 7674755344256643710998) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 53332689952801) (lf 3375481)) (node (node (lf 86322065875085) (lf 102262098362426) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 8781695102167609573408) (lf 55531042021381) (lf 55531042021381)) (lf 129207851638955) (lf 837769595577647158))) (node (node (node (lf 872488965) (lf 7527091322972686172188) (lf 872488965) (lf 872488965)) (node (lf 319497) (lf 936859781019861066) (lf 319497) (lf 319497)) (lf 6375989323) (lf 3244301)) (node (node (lf 1302667) (lf 963864884700430380) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 6125057699778824273932) (lf 16040452263) (lf 16040452263)) (lf 119311441649815) (lf 3244369)) (node (node (lf 1237015) (lf 98964100481076) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 7305676349792728727578) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15504007331) (lf 3383707)) (node (node (lf 10805829787) (lf 112158239883340) (lf 10805829787) (lf 10805829787)) (node (lf 13893165251) (lf 8191147093527231856678) (lf 13893165251) (lf 13893165251)) (lf 131407344877742) (lf 918836587893719098))) (node (node (node (lf 73735) (lf 918820092602056732) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 8559982879317617229832) (lf 102815948431523) (lf 102815948431523)) (lf 62128917192783) (lf 3490077)) (node (node (lf 3288604689) (lf 8486322028001467220020) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 8781623033578455236620) (lf 12550840499) (lf 12550840499)) (lf 1549304248486510676) (lf 3408225)) (node (node (lf 10805764233) (lf 8486457137089800208438) (lf 10805764233) (lf 10805764233)) (node (lf 4228341807) (lf 8560181047596826542106) (lf 4228341807) (lf 4228341807)) (lf 131407277777063) (lf 85771236016156)) (node (node (lf 10805829789) (lf 116555749556308) (lf 10805829789) (lf 10805829789)) (node (lf 15638143173) (lf 7969885246033140170794) (lf 15638143173) (lf 15638143173)) (lf 679987) (lf 116557561495636))) (node (node (node (lf 614411) (lf 1053928081826021404) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 7305658325498614562824) (lf 24741897609229) (lf 24741897609229)) (lf 14430134467) (lf 3375413)) (node (node (lf 3422740499) (lf 918833286741590068) (lf 3422740499) (lf 3422740499)) (node (lf 12148162724) (lf 8560027923010472411158) (lf 12148162724) (lf 12148162724)) (lf 6510321741) (lf 3441003)) (node (node (lf 102814874558611) (lf 1035927977907241014) (lf 102814874558611) (lf 102814874558611)) (node (lf 12752126112) (lf 8781442900588476366880) (lf 12752126112) (lf 12752126112)) (lf 7047274597) (lf 837768496066019380)) (node (node (lf 15235113123) (lf 1053959968602800214) (lf 15235113123) (lf 15235113123)) (node (lf 13893214411) (lf 8781623053369664536624) (lf 13893214411) (lf 13893214411)) (lf 8121147479) (lf 9060679776)))) (node (node (node (node (lf 1204357) (lf 6715425576528734748700) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 936831193717538838) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 8191327255104513048646) (lf 112713566560397) (lf 112713566560397)) (lf 3195139)) (node (node (lf 7526974222789667537028) (lf 819749698234925100) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 7453160222693544607756) (lf 3154468903) (lf 3154468903)) (lf 1761367) (lf 3227973)) (node (node (lf 14295408787) (lf 1053941275965521972) (lf 14295408787) (lf 14295408787)) (node (lf 8120623157) (lf 8191327228716233981974) (lf 8120623157) (lf 8120623157)) (lf 12986944728738600452128) (lf 3473785)) (node (node (lf 86321998758028) (lf 1035930176930496570) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295802051) (lf 7969741127546529169444) (lf 14295802051) (lf 14295802051)) (lf 129207784521898) (lf 100064618610742))) (node (node (node (lf 4630618117) (lf 8633895967397272535068) (lf 4630618117) (lf 4630618117)) (node (lf 860197) (lf 1071978764957499486) (lf 860197) (lf 860197)) (lf 7449862223) (lf 3244303)) (node (node (lf 1695879) (lf 1053936877919010860) (lf 1695879) (lf 1695879)) (node (lf 7583703085) (lf 7305676342096147333132) (lf 7583703085) (lf 7583703085)) (lf 135804653068439) (lf 3490133)) (node (node (lf 10256777044239291965446) (lf 837769592960401462) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104466155454634) (lf 8560054946807259938842) (lf 104466155454634) (lf 104466155454634)) (lf 55531981545509) (lf 3506559)) (node (node (lf 10671579287) (lf 1053954471044661324) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 8560145025396877279270) (lf 15503843527) (lf 15503843527)) (lf 62129856716849) (lf 102263642062906))) (node (node (node (lf 1122439) (lf 954848889352650780) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 8191075019440519381000) (lf 129204361715875) (lf 129204361715875)) (lf 12396716465226540220432) (lf 3277089)) (node (node (lf 10805715085) (lf 7527109350565335220276) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 8560145015501272629268) (lf 12282388643) (lf 12282388643)) (lf 1777879) (lf 3375461)) (node (node (lf 14563942549) (lf 963870382258569270) (lf 14563942549) (lf 14563942549)) (node (lf 11732412989545260630046) (lf 8191291202118238208026) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 135805726941383) (lf 810742494416699403)) (node (node (lf 10805813393) (lf 1053958869091172436) (lf 10805813393) (lf 10805813393)) (node (lf 15638077577) (lf 8560262121186212380714) (lf 15638077577) (lf 15638077577)) (lf 2023603) (lf 116557293224020))) (node (node (node (lf 1663115) (lf 1053928082765594652) (lf 1663115) (lf 1663115)) (node (lf 11068316686594672508964) (lf 8560036922513145774088) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1744981) (lf 3522869)) (node (node (lf 12013707411) (lf 918833288083767348) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8560036930209727168534) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3285391)) (node (node (lf 12550660251) (lf 7896125300132025040954) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 8781532972581023940640) (lf 5033746499) (lf 5033746499)) (lf 66528037642341) (lf 963869285364187188)) (node (node (lf 6778363941) (lf 8053882976) (lf 6778363941) (lf 6778363941)) (node (lf 15772262603) (lf 8560262132181328658494) (lf 15772262603) (lf 15772262603)) (lf 7986798679) (lf 8053882891)))) (node (node (node (node (lf 1335431) (lf 7896017197248293535772) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 936845487368699952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713499443340) (lf 7969930299621600002122) (lf 112713499443340) (lf 112713499443340)) (lf 3482023)) (node (node (lf 385055) (lf 837764095402262572) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 7305604284502109274124) (lf 11879702699) (lf 11879702699)) (lf 52232775720983) (lf 3342663)) (node (node (lf 14295474325) (lf 1053941275965554740) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 6493974574551758274586) (lf 1531963) (lf 1531963)) (lf 7181475939) (lf 3375485)) (node (node (lf 4228128799) (lf 954875277631717452) (lf 4228128799) (lf 4228128799)) (node (lf 14295801989) (lf 8560145024297365651492) (lf 14295801989) (lf 14295801989)) (lf 7584211051) (lf 100064887078966))) (node (node (node (lf 11074084997) (lf 7822257242551085383708) (lf 11074084997) (lf 11074084997)) (node (lf 860169) (lf 6124994647185017716744) (lf 860169) (lf 860169)) (lf 16040730831) (lf 3424531)) (node (node (lf 7600842271574581133446) (lf 1053936878858616876) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 7674737324360576057356) (lf 97318457409680) (lf 97318457409680)) (lf 9076770979996205891734) (lf 3490135)) (node (node (lf 14429642899) (lf 7822338321638029361206) (lf 14429642899) (lf 14429642899)) (node (lf 4094124085) (lf 7969786158045244817434) (lf 4094124085) (lf 4094124085)) (lf 13134604255219358924836) (lf 9060679691)) (node (node (lf 14966579351) (lf 963886876006727764) (lf 14966579351) (lf 14966579351)) (node (lf 15637995717) (lf 8560226090190170095654) (lf 15637995717) (lf 15637995717)) (lf 1657386792259289136) (lf 1053954472319729740))) (node (node (node (lf 1122313) (lf 954848890963263516) (lf 1122313) (lf 1122313)) (node (lf 8633859947400709554314) (lf 7010501413119470108680) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1728595) (lf 3195179)) (node (node (lf 14026940553) (lf 837768493448773684) (lf 14026940553) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 8559982887014198624278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14966939803) (lf 3506533)) (node (node (lf 118757994446996) (lf 1035927976699232310) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819292335) (lf 8781623041275036631066) (lf 12819292335) (lf 12819292335)) (lf 9076870068535266394278) (lf 94567060471852)) (node (node (lf 11208532131) (lf 117655261151318) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476048404616) (lf 7674737344151785357360) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 135255098540210) (lf 117657073090646))) (node (node (node (lf 80999653353768227677749252) (lf 7527082324569524437036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8191147077034557440008) (lf 97318390292621) (lf 97318390292621)) (lf 51133264076821) (lf 3277113)) (node (node (lf 14161207443) (lf 8486457135990288580660) (lf 14161207443) (lf 14161207443)) (node (lf 7986405415) (lf 8191210135125922136086) (lf 7986405415) (lf 7986405415)) (lf 6510338079) (lf 3457393)) (node (node (lf 18143888236565) (lf 7896161328929044070458) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 7674755349754201849888) (lf 14161584323) (lf 14161584323)) (lf 1908966) (lf 98965375451188)) (node (node (lf 99517413499013) (lf 8053981280) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 8781541999571487998020) (lf 1679437) (lf 1679437)) (lf 16577650871) (lf 128650914381835))))) (node (node (node (node (node (lf 155659) (lf 6862963500321660567580) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 1053968764695822438) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 8781623064364780814404) (lf 44535388872717) (lf 44535388872717)) (lf 761917)) (node (node (lf 112710479126669) (lf 8633886968994110799916) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768634470540) (lf 8191246156226359771144) (lf 96768634470540) (lf 96768634470540)) (lf 102762974726246480931749908) (lf 3244351)) (node (node (lf 46732801122323) (lf 963869283015376948) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802505322663) (lf 7674737329858134196246) (lf 135802505322663) (lf 135802505322663)) (lf 53332690051161) (lf 3424627)) (node (node (lf 85837127663781805736280084) (lf 963872581550260282) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8338874188302428700867) (lf 8560262115688654241824) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1630361895557480490) (lf 1053941278180196404))) (node (node (node (lf 1597587) (lf 810733702350274588) (lf 1597587) (lf 1597587)) (node (lf 3288653861) (lf 936857581996605510) (lf 3288653861) (lf 3288653861)) (node (lf 6376005711) (lf 8191327260602071187536) (lf 6376005711) (lf 6376005711)) (lf 3260681)) (node (node (lf 1302673) (lf 954857685445673004) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 7453205258689818394636) (lf 12819226795) (lf 12819226795)) (lf 103367511432038939215151126) (lf 3490125)) (node (node (lf 117108525670533) (lf 1035926878395613236) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 8781370839695903424538) (lf 34638576050203) (lf 34638576050203)) (lf 6913024035) (lf 3506557)) (node (node (lf 4228112407) (lf 963882478497087564) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 7231916401692590342182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407411994831) (lf 100064887177270))) (node (node (node (lf 13221666949) (lf 837755300651417628) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8559964864919107715080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16040845519) (lf 3277079)) (node (node (lf 5435957261) (lf 7896026217641687826484) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 8560226075896518934540) (lf 3959840803) (lf 3959840803)) (lf 66526426882133) (lf 3293535)) (node (node (lf 10805764245) (lf 7896161326730020814902) (lf 10805764245) (lf 10805764245)) (node (lf 4094009373) (lf 7453376403172240179226) (lf 4094009373) (lf 4094009373)) (lf 108203214782563847118798886) (lf 85770967449628)) (node (node (lf 1297054836638056464) (lf 116555749523540) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15637995657) (lf 7305703380186586021930) (lf 15637995657) (lf 15637995657)) (lf 974899) (lf 963886877818667092))) (node (node (node (lf 106507) (lf 1035913683048071196) (lf 106507) (lf 106507)) (node (lf 33538393350187) (lf 6494001586253917896712) (lf 33538393350187) (lf 33538393350187)) (lf 14295916739) (lf 3457325)) (node (node (lf 1543675923) (lf 7822338320538517733428) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 8781370837496880168982) (lf 3557072917) (lf 3557072917)) (lf 14094516378) (lf 3457383)) (node (node (lf 10404098780955983101962) (lf 1053942375477182518) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564849) (lf 8560036935707285307424) (lf 1564849) (lf 1564849)) (lf 1908841) (lf 94567329103916)) (node (node (lf 12013854883) (lf 117655798054998) (lf 12013854883) (lf 12013854883)) (node (lf 12175202411205714526218) (lf 8560226095687728234544) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2023543) (lf 117656804851798)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633850931400998748188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691372583) (lf 936825696159399948) (lf 3691372583) (lf 3691372583)) (node (lf 12249052440094493409292) (lf 8191291226307494019142) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 210014640521278)) (node (node (lf 112711552835717) (lf 7822239236948668891180) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 8191327221019652587528) (lf 3288719403) (lf 3288719403)) (lf 972894631594852500) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 963869284357554228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1107986125593821334) (lf 8560199059796312801302) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332287299617) (lf 3408249)) (node (node (lf 720662262378037388) (lf 102262635233338) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565911115702338) (lf 6494001601647080685604) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 130857656139978) (lf 918834388602028086))) (node (node (node (lf 4630585349) (lf 7822239228152575868956) (lf 4630585349) (lf 4630585349)) (node (lf 860199) (lf 999910175803162698) (lf 860199) (lf 860199)) (lf 7449731147) (lf 3260685)) (node (node (lf 1433739) (lf 963864884968865836) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 7969732107153134878732) (lf 16040583343) (lf 16040583343)) (lf 122609976631495) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 7527109351664846848054) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276699) (lf 7674611231267590848538) (lf 105015911276699) (lf 105015911276699)) (lf 15772442819) (lf 3408255)) (node (node (lf 10805829783) (lf 112158239916108) (lf 10805829783) (lf 10805829783)) (node (lf 14430036163) (lf 8560081975002093977638) (lf 14430036163) (lf 14430036163)) (lf 131407344681134) (lf 1053944576715079738))) (node (node (node (lf 188423) (lf 8633995046589074866204) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 6051252706886319079432) (lf 129204227498147) (lf 129204227498147)) (lf 62128917192781) (lf 3178785)) (node (node (lf 5436088337) (lf 8633895980591412068404) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 7674521155976508391444) (lf 12148170915) (lf 12148170915)) (lf 1549304248956297302) (lf 3440993)) (node (node (lf 14563942551) (lf 8634031089679745056822) (lf 14563942551) (lf 14563942551)) (node (lf 4228341791) (lf 8781541976481743814682) (lf 4228341791) (lf 4228341791)) (lf 135805324288167) (lf 85770967646236)) (node (node (lf 10805829789) (lf 116556286427220) (lf 10805829789) (lf 10805829789)) (node (lf 14564237449) (lf 8560181056392919564330) (lf 14564237449) (lf 14564237449)) (lf 13651122103079349665842) (lf 1053958870366240852))) (node (node (node (lf 1155211) (lf 85769423978524) (lf 1155211) (lf 1155211)) (node (lf 33538124898317) (lf 7674593206973476683784) (lf 33538124898317) (lf 33538124898317)) (lf 14430134419) (lf 3391797)) (node (node (lf 82814444134824463330082835) (lf 8486421107193269551156) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148162708) (lf 6494001593950499291158) (lf 12148162708) (lf 12148162708)) (lf 6510321693) (lf 3457387)) (node (node (lf 10537361555) (lf 1053942376416755766) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 8560145022098342395936) (lf 1597507) (lf 1597507)) (lf 66528037642343) (lf 954862082686615559)) (node (node (lf 8338730055520019054755) (lf 117655798153302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509478091) (lf 8560289146082511536176) (lf 129206509478091) (lf 129206509478091)) (lf 974951) (lf 9329115232)))) (node (node (node (node (lf 1335429) (lf 6862999529118679597084) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 936833392740794394) (lf 127005338427555) (lf 127005338427555)) (node (lf 114362968260804) (lf 8781623065464292442182) (lf 114362968260804) (lf 114362968260804)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 7527109346167288709164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 7674521151578461880332) (lf 4228243499) (lf 4228243499)) (lf 52232775721043) (lf 3211591)) (node (node (lf 99516339626131) (lf 98963563479092) (lf 99516339626131) (lf 99516339626131)) (node (lf 991287) (lf 8560262110191096102934) (lf 991287) (lf 991287)) (lf 12986944727638820388896) (lf 3506553)) (node (node (lf 87971467526284) (lf 1053944575440011322) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111747289283) (lf 8191102056431446442020) (lf 117111747289283) (lf 117111747289283)) (lf 1071985919098699946) (lf 100064887046198))) (node (node (node (lf 4630683653) (lf 819740901605031964) (lf 4630683653) (lf 4630683653)) (node (lf 401417) (lf 8559919828922833928200) (lf 401417) (lf 401417)) (lf 14027448523) (lf 3260687)) (node (node (lf 1433759) (lf 94566053838892) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 7305703363693911605260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9076798002144061571270) (lf 3359063)) (node (node (lf 84023517546408279781031942) (lf 8633913996089433210934) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454618) (lf 8781415875692177211418) (lf 104466155454618) (lf 104466155454618)) (lf 13134604255219359170628) (lf 3539327)) (node (node (lf 12819095707) (lf 112158240014412) (lf 12819095707) (lf 12819095707)) (node (lf 15503909063) (lf 8560172046994641551398) (lf 15503909063) (lf 15503909063)) (lf 1657386792662138960) (lf 102262634921995))) (node (node (node (lf 1237127) (lf 954848889621086236) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 8560009900915381501960) (lf 129205167055019) (lf 129205167055019)) (lf 14027448525) (lf 3162407)) (node (node (lf 11879456909) (lf 7822257255745224917044) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 5903651740395191353366) (lf 12282388627) (lf 12282388627)) (lf 1777877) (lf 3391845)) (node (node (lf 14563844233) (lf 963870382527004726) (lf 14563844233) (lf 14563844233)) (node (lf 12819325111) (lf 8560226083593100328986) (lf 12819325111) (lf 12819325111)) (lf 135805726941351) (lf 810742500255236140)) (node (node (lf 1319057) (lf 116556286525524) (lf 1319057) (lf 1319057)) (node (lf 15638143113) (lf 8781623050071129653290) (lf 15638143113) (lf 15638143113)) (lf 1859795) (lf 116556286296075))) (node (node (node (lf 1155085) (lf 85769960947740) (lf 1155085) (lf 1155085)) (node (lf 11068316684945203691532) (lf 8560054936911655288840) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 48933972369477) (lf 3424567)) (node (node (lf 14161191059) (lf 7896161325630509187124) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 8560054944608236683286) (lf 4228309031) (lf 4228309031)) (lf 1826911) (lf 3375473)) (node (node (lf 12550627475) (lf 918836585008037946) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 7674737335355692335136) (lf 6644359235) (lf 6644359235)) (lf 7584161893) (lf 98965106982964)) (node (node (lf 6778429477) (lf 1053968763756265568) (lf 6778429477) (lf 6778429477)) (node (lf 15772278987) (lf 8781623061066245931070) (lf 15772278987) (lf 15772278987)) (lf 7986798647) (lf 9329115236)))) (node (node (node (node (lf 1204363) (lf 810733701276532764) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 999895882152001584) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362968211596) (lf 8560226109981379395658) (lf 114362968211596) (lf 114362968211596)) (lf 3514795)) (node (node (lf 647215) (lf 8633913990591875072044) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 7453178237092054122508) (lf 11879702695) (lf 11879702695)) (lf 48934106488855) (lf 3195211)) (node (node (lf 12147925125) (lf 98963563511860) (lf 12147925125) (lf 12147925125)) (node (lf 34638710399027) (lf 7010483408616565243930) (lf 34638710399027) (lf 34638710399027)) (lf 6778806339) (lf 3391869)) (node (node (lf 6375612447) (lf 954875277900152908) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 8560262117887677497380) (lf 117111747289221) (lf 117111747289221)) (lf 7584211047) (lf 1035927978913873974))) (node (node (node (lf 10000375941) (lf 837755299040804892) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388130586632) (lf 6493929528659879837704) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 13893198023) (lf 3195157)) (node (node (lf 1187857) (lf 94566053969964) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8560181039900245147660) (lf 1466419) (lf 1466419)) (lf 9076798002144061472918) (lf 3227993)) (node (node (lf 12282224791) (lf 918834385984782390) (lf 12282224791) (lf 12282224791)) (node (lf 4094124077) (lf 8560081968405024210970) (lf 4094124077) (lf 4094124077)) (lf 1892455) (lf 819740903148535836)) (node (node (lf 14966841503) (lf 963886876543598676) (lf 14966841503) (lf 14966841503)) (node (lf 13356277897) (lf 8191327237512327004198) (lf 13356277897) (lf 13356277897)) (lf 974965) (lf 112159515082828))) (node (node (node (lf 1188959098322862084) (lf 963856088607408156) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8633913990596238000266) (lf 7674584199774221926408) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 5839167571) (lf 3260715)) (node (node (lf 11879587985) (lf 8486340042399976734772) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 8781343815899115896854) (lf 1482805) (lf 1482805)) (lf 14161633435) (lf 3539301)) (node (node (lf 118757323341960) (lf 1053942375477149750) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819292319) (lf 8781695098869074690074) (lf 12819292319) (lf 12819292319)) (lf 8781695141208057757862) (lf 94567328907308)) (node (node (lf 11476967587) (lf 117655798022230) (lf 11476967587) (lf 11476967587)) (node (lf 1044953874094915720) (lf 7969885249331675054128) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 991349) (lf 117657073123414))) (node (node (node (lf 81000833945388945089052676) (lf 7822230229749414133804) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8560081958509419560968) (lf 95119232770189) (lf 95119232770189)) (lf 48933972254741) (lf 3359035)) (node (node (lf 12013756563) (lf 8634031088580233429044) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 8560145016600784257046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 12913153249393488019486) (lf 3482023)) (node (node (lf 18143888236557) (lf 954865382027067450) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 8781559994178788212768) (lf 15235326147) (lf 15235326147)) (lf 1925227) (lf 1035926879402246196)) (node (node (lf 810742502000967812) (lf 126451354222692) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 7969903274725300846660) (lf 44535388921925) (lf 44535388921925)) (lf 135805122822326) (lf 128652189565034))))) (node (node (node (node (node (lf 548875) (lf 7527046286976412385308) (lf 548875) (lf 548875)) (node (lf 98967590576260) (lf 126451891175526) (lf 98967590576260) (lf 98967590576260)) (node (lf 12249052440094493458500) (lf 7674755370644922777670) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 208914994659388)) (node (node (lf 112711552868493) (lf 810742498443296812) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119165653132) (lf 8560181037701221892104) (lf 95119165653132) (lf 95119165653132)) (lf 102762974726248130400518164) (lf 3277119)) (node (node (lf 29139004465157) (lf 8486466143189543338036) (lf 29139004465157) (lf 29139004465157)) (node (lf 855784546461073558) (lf 8191246163922941165590) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332690018385) (lf 3473779)) (node (node (lf 85837127663780156267462668) (lf 963872582892437562) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 8781623044573571514400) (lf 1613893) (lf 1613893)) (lf 131407411962027) (lf 98965107179572))) (node (node (node (lf 1597603) (lf 810733702887145500) (lf 1597603) (lf 1597603)) (node (lf 319525) (lf 999907976779907142) (lf 319525) (lf 319525)) (node (lf 7449747535) (lf 8781623070961850581072) (lf 7449747535) (lf 7449747535)) (lf 3178765)) (node (node (lf 1433745) (lf 954857685714108460) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 7674566187574735667212) (lf 16040452267) (lf 16040452267)) (lf 103367511432038389123694614) (lf 3178833)) (node (node (lf 117110136348821) (lf 1053941276368257076) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455804051498) (lf 8191102050933888303130) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 15772475619) (lf 3539325)) (node (node (lf 6375596055) (lf 112156897706060) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504384708614) (lf 7674638259462424887334) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 131407411994799) (lf 100064618807350))) (node (node (node (lf 13221798021) (lf 7822338307344378200092) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 6125012661583527231496) (lf 102816082665643) (lf 102816082665643)) (lf 1712209) (lf 3326231)) (node (node (lf 2214731785) (lf 819754094670823476) (lf 2214731785) (lf 2214731785)) (node (lf 3959840787) (lf 8781587004781436207116) (lf 3959840787) (lf 3959840787)) (lf 66526963769431) (lf 3318163)) (node (node (lf 10134659209) (lf 954863183003811894) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 7674737332057157451802) (lf 1564735) (lf 1564735)) (lf 128108608643239) (lf 85771235917852)) (node (node (lf 10625756950164884652048) (lf 116556286394452) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15638077637) (lf 7305793452179133595690) (lf 15638077637) (lf 15638077637)) (lf 811091) (lf 116557293027412))) (node (node (node (lf 221195) (lf 1053928081825988636) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 7010510420318724866056) (lf 26941055131661) (lf 26941055131661)) (lf 14295916691) (lf 3522861)) (node (node (lf 1812111379) (lf 7896125296833490157620) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 6125057705276382412822) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 122059885199514) (lf 3359083)) (node (node (lf 102815008792731) (lf 100063075139638) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564833) (lf 7305703374689027883040) (lf 1564833) (lf 1564833)) (lf 62129454243941) (lf 819754097288069172)) (node (node (lf 15235080355) (lf 8634112172065223917654) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8781587024572645507120) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 991351) (lf 117657073287254)))) (node (node (node (node (lf 1106053) (lf 774704905331245084) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 999876090942701580) (lf 6912598055) (lf 6912598055)) (node (lf 114912724082885) (lf 8560226107782356140102) (lf 114912724082885) (lf 114912724082885)) (lf 210014103650366)) (node (node (lf 112711552966797) (lf 819749696624312364) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 8560289124092278980616) (lf 4228259887) (lf 4228259887)) (lf 117112082825364) (lf 3178821)) (node (node (lf 10537312403) (lf 98962758172724) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220062870) (lf 8191291199919214952470) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 12986944728738600517712) (lf 3424633)) (node (node (lf 87971467575444) (lf 102262098395194) (lf 87971467575444) (lf 87971467575444)) (node (lf 11953940561512599404548) (lf 7010510435711887654948) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 130857656139946) (lf 954863185889493046))) (node (node (node (lf 1409392645) (lf 819740900531290140) (lf 1409392645) (lf 1409392645)) (node (lf 401445) (lf 999913474338046032) (lf 401445) (lf 401445)) (lf 6375989319) (lf 3162383)) (node (node (lf 1695883) (lf 963864886311043116) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 8191102043237306908684) (lf 1450033) (lf 1450033)) (lf 122609976631447) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 7822257256844736544822) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911211163) (lf 7969759136447480545306) (lf 105015911211163) (lf 105015911211163)) (lf 15772442787) (lf 3441023)) (node (node (lf 12819112095) (lf 8634112166567665778764) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 7969849215037097885734) (lf 15503777987) (lf 15503777987)) (lf 131407076245678) (lf 102263910432826))) (node (node (node (lf 319495) (lf 918820093944234012) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 6125039683181291503624) (lf 129205167038635) (lf 129205167038635)) (lf 53331750395921) (lf 3211553)) (node (node (lf 5436219409) (lf 819754095744565300) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 8560036929110215540756) (lf 12148170899) (lf 12148170899)) (lf 14564384981) (lf 3490145)) (node (node (lf 14563860617) (lf 954863184077553718) (lf 14563860617) (lf 14563860617)) (node (lf 4228309039) (lf 7674755346455666966554) (lf 4228309039) (lf 4228309039)) (lf 131407143526599) (lf 85771236081692)) (node (node (lf 1319071) (lf 8634112170965712289876) (lf 1319071) (lf 1319071)) (node (lf 15637979273) (lf 8781541985277836836906) (lf 15637979273) (lf 15637979273)) (lf 2023651) (lf 116557561593940))) (node (node (node (lf 1269899) (lf 85769960849436) (lf 1269899) (lf 1269899)) (node (lf 33538393350181) (lf 7969741112153366380552) (lf 33538393350181) (lf 33538393350181)) (lf 1728707) (lf 3424565)) (node (node (lf 10134659219) (lf 8633995059783214399540) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 7969741119849947774998) (lf 99517749035156) (lf 99517749035156)) (lf 6241820749) (lf 3506539)) (node (node (lf 12550643867) (lf 100063612108854) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 7453367399271520305184) (lf 4765294659) (lf 4765294659)) (lf 7584161895) (lf 954862086109429812)) (node (node (lf 1351717) (lf 126450683117664) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 8781695110963702595632) (lf 13758980291) (lf 13758980291)) (lf 974935) (lf 9329049700)))) (node (node (node (node (lf 1597573) (lf 7527082315773431414812) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 936836691275677728) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 8781650087062056714310) (lf 936861435992506508) (lf 936861435992506508)) (lf 3326211)) (node (node (lf 7527046286980775231620) (lf 7822257251347178405932) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 8559964867118130970636) (lf 7449468971) (lf 7449468971)) (lf 48934106587207) (lf 3227975)) (node (node (lf 10537312389) (lf 98964100350004) (lf 10537312389) (lf 10537312389)) (node (lf 991285) (lf 8560289131788860375062) (lf 991285) (lf 991285)) (lf 1859683) (lf 3187075)) (node (node (lf 2214846491) (lf 102262635364410) (lf 2214846491) (lf 2214846491)) (node (lf 14295867589) (lf 8560036937906308562980) (lf 14295867589) (lf 14295867589)) (lf 1957999) (lf 100062269456391))) (node (node (node (lf 9463472261) (lf 819740902141902876) (lf 9463472261) (lf 9463472261)) (node (lf 860209) (lf 8559955857719852957704) (lf 860209) (lf 860209)) (lf 14027448519) (lf 3293455)) (node (node (lf 1695903) (lf 94566053871660) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 8560081960708442816524) (lf 11879702701) (lf 11879702701)) (lf 8191327264458147414166) (lf 3408215)) (node (node (lf 10671546515) (lf 837769593765707830) (lf 10671546515) (lf 10671546515)) (node (lf 104466155389082) (lf 7305703371390492999706) (lf 104466155389082) (lf 104466155389082)) (lf 13134604255219359170596) (lf 117656804573195)) (node (node (lf 14966579355) (lf 963886875201421396) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 8191246172719034187814) (lf 127008023044291) (lf 127008023044291)) (lf 1657386792662138928) (lf 102263910498362))) (node (node (node (lf 1368199) (lf 8486457122796149047324) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 6125057697579801018376) (lf 129205167022243) (lf 129205167022243)) (lf 14027432081) (lf 3227943)) (node (node (lf 14026940557) (lf 7896044232040197341236) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 7010456384819777716246) (lf 12550824099) (lf 12550824099)) (lf 14967005387) (lf 3424613)) (node (node (lf 87970997764232) (lf 963870383869182006) (lf 87970997764232) (lf 87970997764232)) (node (lf 12819325103) (lf 8781587012478017601562) (lf 12819325103) (lf 12819325103)) (lf 131407143297191) (lf 819749699509993516)) (node (node (lf 2886000675) (lf 117654455844950) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766020804) (lf 8781695107665167712298) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1859763) (lf 116557561659476))) (node (node (node (lf 42333143932933) (lf 6715425585324827770924) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068316686594672459788) (lf 7231916385199915925512) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 46734814781461) (lf 3178809)) (node (node (lf 10403111059) (lf 954862083492184116) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 8560081966206000955414) (lf 4228309015) (lf 4228309015)) (lf 6510338135) (lf 3408241)) (node (node (lf 6862900449933387776138) (lf 918836586081779770) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5570650179) (lf 8560181050895361425440) (lf 5570650179) (lf 5570650179)) (lf 8121032805) (lf 98965375418420)) (node (node (lf 55528894341157) (lf 126451891093600) (lf 55528894341157) (lf 55528894341157)) (node (lf 15772246211) (lf 8781695118660283990078) (lf 15772246211) (lf 15772246211)) (lf 16577781975) (lf 126453166309478)))) (node (node (node (node (lf 1335435) (lf 810733701544968220) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1071953476190060592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 8781587038866296668234) (lf 1695823) (lf 1695823)) (lf 3383707)) (node (node (lf 81605370723245044590002182) (lf 837764096744439852) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 7674539165976971395084) (lf 12819243183) (lf 12819243183)) (lf 47834326425623) (lf 3244363)) (node (node (lf 14295408773) (lf 98964100382772) (lf 14295408773) (lf 14295408773)) (node (lf 34638710399019) (lf 7674566195271317061658) (lf 34638710399019) (lf 34638710399019)) (lf 6778806307) (lf 3416479)) (node (node (lf 2080595991) (lf 954875278705459276) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 8781695104366632828964) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584211023) (lf 1035927979182309430))) (node (node (node (lf 11074117765) (lf 837755299309240348) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 7674521149379438624776) (lf 1400875) (lf 1400875)) (lf 14966972619) (lf 3227925)) (node (node (lf 1140957193) (lf 6863008549512073887796) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 8781541968785162420236) (lf 3691421747) (lf 3691421747)) (lf 9076798001593970114710) (lf 3342681)) (node (node (lf 14429708439) (lf 918834386253217846) (lf 14429708439) (lf 14429708439)) (node (lf 4094124061) (lf 7305793443383040573466) (lf 4094124061) (lf 4094124061)) (lf 57731273252903) (lf 819740903416971292)) (node (node (lf 1318945) (lf 116554944217172) (lf 1318945) (lf 1318945)) (node (lf 14027382921) (lf 8560262118987189125158) (lf 14027382921) (lf 14027382921)) (lf 958563) (lf 112159246712908))) (node (node (node (lf 1122437) (lf 963856088875843612) (lf 1122437) (lf 1122437)) (node (lf 8633913991695749628042) (lf 8191093033839028895752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 5839151123) (lf 3309867)) (node (node (lf 14027071633) (lf 8633913994989921583156) (lf 14027071633) (lf 14027071633)) (node (lf 3557187605) (lf 7010483406417541988374) (lf 3557187605) (lf 3557187605)) (lf 14899888330) (lf 3359079)) (node (node (lf 118757994446984) (lf 100063075106870) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015911309471) (lf 6125057710773940551712) (lf 105015911309471) (lf 105015911309471)) (lf 9076843046387410583718) (lf 94566053412871)) (node (node (lf 12013838499) (lf 1035945568885309526) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874766020744) (lf 8560181059691454447664) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 958565) (lf 1053959969877868630))) (node (node (node (lf 81000834017446539126980612) (lf 7896017206044386557996) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 8560145008904202862600) (lf 97318390243469) (lf 97318390243469)) (lf 51132995510293) (lf 3391803)) (node (node (lf 14161240211) (lf 954862084565925940) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 7453367393773962166294) (lf 105015642841255) (lf 105015642841255)) (lf 14967038159) (lf 3506545)) (node (node (lf 15944730714125) (lf 954865383100809274) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 8191291205416773091360) (lf 13624729795) (lf 13624729795)) (lf 61030076604459) (lf 1053941275965161479)) (node (node (lf 98967590576290) (lf 126451891093604) (lf 98967590576290) (lf 98967590576290)) (node (lf 51132727140427) (lf 7969930296323065118788) (lf 51132727140427) (lf 51132727140427)) (lf 8121147481) (lf 9329115248))))))
set_option maxRecDepth 524288 in
private def p21757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e405d407d8056101402e8cbf00f933ae15082ba99d30f540ad4cd980aa3362673c1c50ca2188c02e40bf817e00ac02e4ce5803e0802671c35901750df6176820280f70df403d4ce1853e036413f82ba99b706f431f4cc58b5e16b4661c5270b2530ee267846118ed30e61b783a2985703bc0a1472b888a1c8a31fc2ad1875043603d810d0c7e18aa393c2c1064d1c96202807c8e470ab42d7471f8046004c38f4721855a0d82102cc3d04091c7e07c82ed03f91c6e1b783a48e3310dc1dc4717987e14e2000c07b00020912316c19706fb18b432981c486f70df41bd85da8e231c74367850e861f1a9438e4307860e174c187465d8cba1a1c1a9462780ca189a384c11d18711c160358cc48dfb066466d45398bbe14e203fc06500fd0916034824482cb019c0b243a780a20e9a1d2c051074901ee032807a87cf01ac1f343a380a20e8a1d4c0510751084e0278212826b013409a412f809a04ba098c04d026104ce0268132825b013409643e580d60f9203ec06500f9020603280808de7113461542e78bc60b9a243c5e1090d12162f084848907178424143e980d60fa2240c5e1090114ee2ef853a8a6b177c29a45378bbe14da376c7110e0903b638880ec8dc71c4437146b98e221ae233ac7110ce91b5e38886d68da31c7c38d46a38e3e1a8a331c71f0cc51af638486bc8c7f1c2431f468d8e2e330a308c7170c211a0e34686828ce71a3433946678d1a199a367c6d10d9d1aee36886ba8d671b4435946a58da21a92325c6d10c951b9e37e86ec8dcb1bf437246d98dfa1b6230bc72b0c2d1b7e39586e68d7f1cac36f468b8d161afa33dc6f30cf5194e37986528c271c6430946918e321a42303c7270c0d1c7639286068e371c7430347078e36181a380c7230c0d18ee39086068b9b1c1c2e646178e021732076c63b01d9003630b800c8c27184c00646118c22003264ac0e9009a325265cc0571971316e0388c5a98ab01c462a4c5780e2315a04bc06d012d025603680948437015c10d43f980e60fe2111c0570445087e02b821e843b015c10e422180ae088212fc07104bd0966038825884b701c412d4c3580e230d212ec07104b9050e02a8142812701b4049409180da02420bbc06f02ed337e29680288ccb1bf43324cbb997607121dcc0590771337628186c788d21392344c6c70d111a8634586a099b703940964cd380de06dc6694cd9835a02ea66bc1db040133561da84ba8c6b110c2b1409f8c6a027a669c0e119a310e405d46278c4e01fa667c5b308a5333665d81c899971a5434ec7190d393326038829b017519a604f8669025d331e02b829d017532ae65581c88d4f115c05d462f813e18bc38b86a708a518e631c809e998b15fc1f44cc38c5e027a381c71f0e06173202ec04b00b93306025802d00b91a1e3798686991b027c64681c89927003404f8c930c25197e363865e8d271c24349469b8d161a6a313c627013d18c6318809e997f188c3154c8180ae3202121c069048532f6396867f8e3e19fa65dc6430ca1327e03680d504fe327a65cc29d043532de303870d0e3e1c7230ec61d0d65320614e8c808e1f1c4438746378c6e027a65ac6bb0da21cca357c71f0d5d32ce2f784f70c1932c60da8360995f0b0c1a483288e531cac3948c72995b10ec05d4c9b81a2326a32dc245013e324c32d46578e12195a655c6510c471c24311467d8e5619f2654c0b706c118a638c8628986f17343038c370e01329e651860c994b17746398ca38c0e30dc394461f8da6187c394860c9943276c3694c8b8a6e173464586d2993f00fc0484c9d8e32196a313c62f0e2e189a64dc06d006e0242319c633013d326604f83a50c661a5e3848696992f03a430a4c878cd2027a30ac615013d190e38486428cd3190c38486328c2b18d4322812c856b027c2d98637056a18543344621813e321c3104c95833e04b232ac7170ca9192638c864899271c643184c918196323e0e2809f191b321c326463d838a043432787190c79322e395870099130aa418646e98e5a081e38f86e883ff07fc00a8206990f1c5c3174c85814a029c1b04c8380ae0aa4640c1db043531fe02b82a903b6087237dc7310b6e186e30d86fa98fb179c3058c2d985a180a30cc7290e5e187c30c86f50dc616dc114854498f7036415d4c798bf60504169830a98ef0e5c24441e783ca079c2ed461d8c3a1c5263ac141061931ce2f3860c8cdb1c7c3364c71823231be16482ec98cf181c2898c670e3931b661e80288d9b14442f0845d0d9a1ac42414c6b807e0802634c5f10c19319e38f86ca98cb11842688c638236122a630c2cb18bf048417647058e0a1732358c7110d611ad639586b498bb0cd419b82d704b519be388866e98b707ac153825a98b3074c042819098af0a9412c4c558546096a629c3f30829314630485b5189f1ca439586f4989b143c625c70f0e221b32624c335067201c40ee82a504b5311e34c86458de61912622c2cb05d5310e05780b3005131062ef853b187f181c36b87110e4130f60ef81e10bb530ee22280ba987304440fc8028897b0a842d744b7897a174425b4c378e561c6a61ac1e304b130ce38686d58e3e1b52618c273185f181c33286fd0e4530b638589db8e561ca24ddc9bb138a13144ed49bb898e13244dd446788ca119c0144c2b89d6101a301c5dd0c05) (ReplayFast.packedGroup 6 0x12da716c56b03e63572715c29d044138a601180130405389e0ed821e9c4b0c1c3d34e238bb20c32710c2cb06690e9e1b783a6842730ac0b041d783ae084a70fc043025138761c48d7e9c370d0c1a288889c3327441c489b09c2f37642db463f80a6034431f4cbb81d205f40608cba99eb034467a4e1583ba0802709c46309c138460db8d469c1f176c1bd8e0d8a5600a2616c5e7185a1822705c4e9099232da704c37107fa0f92703c33906c131560f18c549977066465d8cee8b5714b41f8858c8b5316a405c85aa9c0b093c1414e03853a0872048c04101211f0e70187c7098e1f0a701c4c9098a1f626ccc2430cbe3662700c18100f7030403d40058d321a5c3228633000a04ba2b0c5d50b9e12ea2aec5610b9e15726ffc5e70c1137f61f9858c9bf7023c20e4df986e60f926fbc45d090137d602b8053151a08ac5de4df1816602c402c80551be2140a6f9c05900aa118425d4df188d212ea2c5c05700aa0b2418645898b12162c2ac4def8a4e16526f6c5a50a4e1562647c19b191d37ae14880c30c6537a60f3821a826b067c074813487070e0c2ed42138526084a6f3c18b1a8d37961f58cf29bc70f8c27147198bd2180a1f0c3dd0e320f826f0c51b0a69377e0d78d729bbb160437486089bb714dc2e3848288ef171c23b85389aa313a46a84dd78322063c01e80949a830fcc20d4cc38d4a1b6a379c59b0a3635042c0430f89d60c3c37945998b3214842c047a5811e0a123d0c07300e2330a3cfc2af0b6d1e2e2bd87a50f161e8418a879e8f43375c2fa83150f4201b4038879b050a0a1c15781ef0b6e35746ecc6d70df11e8603980710b2e16642c887a08f17375c056801f04361e2c055807100de1fdc3d4821117422ca419283611765375e6eb87a58ffe0c543d24dd78af215d43fa45f58bea1e2a6e9c2f7171d1cfe35a84a48beb36dc39f8765067a1fb46e982c30fae17842748dd70bea37443fe45f580e601c42c985170a4e30dc2fa87f69baf01cc037845b09c9374627485e11ba12c060f9853a95232c0454a83fd15212c06200840316012bee57d82f91761324e1b98c929bab11343884dd38e7e1ea26bacd750a211cfe39f83150f2937461618dcf869236726e6c9db0c15372e2e38dc985e2040424247578d66120239fc757062a36a439f4dc380e601bc27147578eae0c546db878e9a4f135424547698b2e182a3abc75709da13246e186b300221da469385c30906040464e82f09a4f1324276833d0bba0c543cd86d11a4d371e3868dc58bce180a6e1c33d0bba1c726e0c6d90ce136fe08081929b7b17dc66a4dbb8a3614da6dcc5750a6d36de039806f08c613926dac7010c3616d2340c6e70d0136ce38086d90a6936c637385829b5f328c3054d9d867a36723abc3150ead1da618a83170ed136b6055801d028636ae039806f0d8d36a6036806f03a206426d3c7a906221e2230ec61d09050636036806f03a20632376c6ed0e5d028605680a10575369630d87009a2f345c31d4da39a76120265bc5dd196d1e2e3c583150f6d368615181e30439367e14e8d969b3b0904383867d064d366e0f481eb0bb53666034828d0c6d365e0ed821c9b2b140c05284589997332c1f44d9381c211626c8c1fb023a0bc26c7c1b5065e05da6c6c5ed0c15362e0d780ba9b1303746c3c1b10175361614d82791b07077412c4a7d9b0629f41158bac9b0708dc114823514e51ca6394870a9af301546bc4d8188d2346a6bfc51b0a7135f62db8d7b8c361c4a6bcc059096d35de2bf83e69aeb1b3c38e4d7380e20a9405d4669809a19a26b8c047005135be29485f90bb535b615c8087050906ce0d980f70285321e0cc8c87026535ae2c18347047e0cca6b4c35505a20cca6b3c08f032935966b285790aea247a6b2c92b0aee24726b1c29f06c135863028d5b09ee1ab46afc9db0c111b3630284c30d992bbe17b8aee9abb146429b4d5b88ba130c24146bf8a32167429b85450d7e1b4a6a8c45d1aa1356636a8536991714646454d578c0a130c27b8cb31aab14446a9c6cf0e6535462618cb30906353e358872e9a9b04641764d4b872600a26a4c46909c1351e07881769a8b166c3054d4381ae11626a0c5351a7f1b5c3754d3d8e02186c2dd4d3b8d661c7269cc463091534de16583389a6b1abc36a85350b8e1202699c463091d0bbe16582ee9a630b2c1764d2f8bf60c2a696c4f50c1134ae38086e70b0934a6230848a9a4f1c34692c5770c05348e2fd81410615348612783389a3f0fcc26f4d1d8bf6050426984b89a3705bc2704d1988c6122268bc6b109053456092848e9a27118c26f4d11849e163a687c707058219f41954cb7996e180a686c24f0665342e1278d0985960cca683c06b00ca1022682c12705e1102622684089a07146c2c24d0185da010c1754cb1854a0cbc6584cff80da034c05d41fd802607f267ecc59017601b40c845cd8a8a1b942e64cfb8082024a67cc6290d2933460d880df19a133de293858c96df0a3c31b868906a5189e06184030066189a552caa5080a2dba67ac037012533ce27f846909bd33c60d980f702ed33be17b812c99bf03f416581768953050c2548160993b07fc10082cd05d901fe0628033080a01fa07fc17701fe137a000c629193a00022a9c52f19bd153e2a785530bb533b616482ea8773110c1dc4cbf80aa)) (q (ReplayFast.packedGroup 6 0x1c32131c5df04ca1b443838eb50dee1b7c2db82631ecd09a6138858504d209b2132c2650dee1b541038dbb04d23d9a757ceaf1ecd36661468d989d9715dc74ec603186636ea6e6ce9d1c3919ae6e686f484db09b4765447f8a36177c22e86170da619ac6bf847f05cd3c5e04581949d1f05bc1f78f631e2d30de368872d0be231a461b83471d1d35566aa860c9e0f166c2ba86091a7f32846dd426f921223f46ab8f071aa1099628d85b704ca09bc69f8f669ed307dc13a4f678a36160a7b2c16f1a36139462e8f30987f30fc6f04f63822e022c0c94db18e02146c6d84f4d82de3d327b0c3971c811a9e22a86a69ebf177c75a4f5d87121d5a7adc2ab1bd13d6605485029e9f05bc7a74f5785662eb27aacd51115d1bfe37f850e9ea70b2c6a64f51856616da7a7c2cb1e9b31246224f4b89ee3a2237fc6cf0dfd26a627789a89e9313ac27488e49e8f166c2f886089e8b166c7a1c6d10e5a18227a0c4e90e213cfe21f83f89e7b13d47244e999e1235ec74c4f3b8e261b942a24f39862a230279bc5f71e6d1a3e155821a84b7077412d46118c221a3c1c74f37876a157a79ac2b304e531760558c5c9e6710e41f584149e6310fc2814f2f80a601540af4f2d9e2e0cca128c01b03da094405d4f2b80aa014c0ae4f2980de007c77d4f198eee1dd478c4f27824e0bb2467c315119d3c9677d818f032600540e980949e4706bc0c74f218536035415d4f1f8b3630b278ec335066e01c478b4f1b80de01c419b4f199e2e00a40b58efa9e2f0b5c16c802884b70a6c12d4f15847e0cda789c33318b6176a6eac4eb1ba93c461bc83f89e1f166c6ff4d8d88c238ca64bc04d192d35ae29085a31ad63632758c4f7098e3ac46ff4f0d82363bb2785c59d18a138d61aa8e349e1316742b685b498bb02d40de8c5c9d9b13dc2638c2c9b7f166c2c085c10c1519be1aa8d690bf63b3213ac5e30c761c04337866505ce09d403a8dbe9e0f0404782c1bf031d383e01482d71c1d3c0e0fb8c409abf1c1c203c5ed0b3a13dc6af41858e3a192c35281850a1a101a780c66f0b9317241734eff8682204277ec5f90a56176a77dc339066a0a9412d4ef986860d044054ef38bae0cca29cc66f0dae0b9c77985389def0c5443b4ea988c63aa277ac5f70bb53bce1c38101091d3bc648b84ed104d269e4d3884f09d621a24d3c4f309da26aa425c9a709d613b442549a7934e13cc4314eef9dde23a4279881c9ddf13ac27688169dd3118c0238043091d31366268dc49d8f3b1c3748ee88eaf378436dc7570db53bb60e881949dd70e246d14ee98b4617b43044ee78626223a772c3891a6939ae4248e6a8dd70d043754ee385be30da770c0cd191d3b7e1a0826a8ddf13244ac46eb83ee3ad2138c38909de1bac37786d70d4a3874138840a9dbb13dc304426b89de09aa76dc4e9105d3b6626489109daf13dc6534ed58bf20c32769c4dd0bb5368e2f08da29da335a41aa8ecc9d2b3a5417348cb862a232a767c5f7076a12d2766cc551c693b2e2058cc30a713b26189894884d70e242f0871d0c7634ac35286d7081609ac70e438387020e0a4ebc4c50992275a763c5210b461602424c2d106aa0cd2423c8491d8e211c27588529d8f13b4279899a909313bc27484f110913b1601f80929d87216c27989a09b8f37041734d3b9a6a371a243cd3b090d3b064f984c313c93afe1688d6e9d7b15dc48d4ebb89ee35d275cc37f087a0fe242ec4c510b93ade2f385ed13fd276626289d89d6b146c759cc3f0a6d3ac66a9850e9897144462586029a2b0e7468a4eaf8dd61b5c6f04ead8bba177c48f4eab8bba178c3c34ea989aa31da753c01704053a9623580289d4705047174ea18202359a733c6df0de937ae7338dea9d3f089c2a24e9d8d661b6a74dc46d00513a662b687189d2f16742b68c7c9d2b172c2414e938ae616da748c6b105c6120a747c2bd06693a361038e8b8dee16d2744c5ed0b3a1822743ce4b0b6e08942a24e8586be0c2a741c46d0bb5231e18a88c69d030c544a4462f819e18ba73fc3151025233646683151251084e109815e9313262c72589889cfb0ae41444e3d8b3638f273dc6b30e2a371273cc6b51cef04ac2524e758b3631f2739c047083939c665989089cdf21d408489d49cdb17742f08900907b0cec1a1883c9cd70c4c4ac4e6993f20c4c4ae4c87809a321a29fc53f185939562638e549ccf0cec1a188409ccb209419f88e09a7f34fc29b4e638e1a180a730c10910e5397e0df836a9cbb078c151825e9cb7158c2bd4e59862625322fec3070bf9395e1a48caf197b32f43054d0f8676343a695c51b1a5539562ce84f71859394e46d833f103d394628d891e9c9f1324261890c9bd7237c19f8822895306ec25446bf8ace1afa68ec4691a3936560328dea9ac317bc6b047258872365231fc06d0c7d0316062872499df0694677407d818a01f2382c42d0e0938262108e089c97159c6ae4d5b89d2356a37ec04d0df9316e2c38c5a986b0a8c61a4e459c8a392c04a4e4d87f2118c1bc848e9c97005400b825b01720fe2724c16f09c5391e27085d90671391605380a904b6009c1fc4e43888a0a9c05d4e4188c6046c2474e3f889a143a71ec573185938ee2f1833b0e0138e60fb82749c6f146c6dc4e3585a20c226dcc1f51b7138ce26784889c63177c3834e2f89a6) (q (ReplayFast.packedGroup 6 0x8726bfcf3109c935f61f784149aaf05a42704d4b8bf20b542ed4d2b931a13dc4c34d2991c609044944d25822a00a268dc2cd059e00a216ac2d305a9343e0dd815e85ab0b540144ce3948a12845434cb5855608725e9cbd317e60c945ac41898312062c0b04c6b82da13920e5c1690396063a62ec08f083131660a0830698ab04641784c498bb20c2261bc5e31a1d29f6264892e943705a4272499d94fa08ec11b822d14c9232607980f50bb507ae2f381ea836306c428148ad8ae21fa23aeca1b1a791d6e23884e08e470d5c67146eb82ce0cda337c4bd0e460daa2c2c08305720a122b6c59b18a114e61a08f0288f717dc2ad447982de1392209c11b02b50b5e2fc855a857f166c6be8dc484df040413742758daa3a2a135c5ef0ec218220f5c5ef0be2255a0e9c313121d049609281d313e605bc7a78e6b121d074e09281d304d607ac337896483d704940e98a011e9e07aa135ce4703a604944b28a011eca17647a681eb8626246a0e9c27518ca07ac16882cb03a60494209812503a607ac16882cb04ea360427a85d902de13946d585dd05ae0c543cc826b1d1e3d0449f844d12cd09d661b81eb84ea07aa135c89106822322128c1dd18d507ae79481d3024a09ac27484eb133a05bc0f58f6518920cd477d833918b20afc4db85d10baa0d6462a825109ee0fac4e58e491e3e15b422284430aca15644e4441389920b5a16cc315062e232216bcec911f109ae0f5812503a60afc0b78f65066a212422d83471e9e09ac16b8341114e22b4748858485af329418984f712a909ae2f385dd11f2241427b8d5104d6329a15fc9d704e3131c4db426f80ea06520e9c2bf0bb234940e9412584de0b2c16886eb024a39a448941258dd609bc16c82d7057a176413884130982122c2448101024a0e1c23c8c5d0eb61d746a5447984e209bc2ec84130982122c09284890dd60b2c16b83931e31104e23d847904e21bac13782d1057a17640b78d1b1eca139427f84131dce040465a447b9a5211e6375826f05a225842ec82bd0a3609c41658917116a0d040fb85390e5e346c27a8f4713f509c66ab8d2b03a61bac13782d1057a35fc1388313128e11e423d8c5c9aff09bc6ab81d30dd60b447734d5783a61bac13782d10596231a695cd2b03a61bac13782d10bb2346c27a83131c7a257a695c1d31a531bac13782cb0bb2346c27a8e3d1229349e08d8d268dd709bc37585d91a4b31947b246eb8dd609bc16882cb03a634942648e5911f934960e9831704de0b2c37588fd09d2074c3c087850bb205bc2728e8f1d7a23bc132c2651b8931760fb83411b8e35fa375cc5d18ca1baa65ac1f706820b9c33886d91afe0e1c71946eb996a0c5c1378cb505a20b2c77b826f196a0b4416586eb0992340e18a88c28dd71bac65acc5d18ca074a62ec26f186f17647b24413891e064c2098e4c84df09d413748bb8bee176c451c5291c1909be0e9831704de09d60f582748e7f3bf4014426f84de1cfc6a689128e7f1cfc1378d4d11ee228c26281eb1205228e13788810dd61cfa3b2c16f06691cfe137873f122d1d8665a84a48e7f3c9c0e942718bbe09c2205c101081509b62cd826c8dd7179c23fc1f31d9509c630086ea84df07ac13a82bf1e9a05bc19a8339062e05bc424823f068e179c138847f04de1cfc69284c71c9e23d2138c4e9118623d447e84f70a3609c447f473f8e1a1c2c10389db1a0631cc1f184f509c51b1e26384c91145171639f870a88ff177c3688701194a1cb437384f51ce2378c681440b870e124215fc2bf03d73ca40b78c491df60ce462a81ea857f074c13ac4631ec909a62678d2883a7074c4f988b7139a13a42f082690bb20b2c168891f06821b4439689691402346c27a8f47140509a60e989f3139a178445b84e90fea05bc7a78849066a0ce46248efb123e25a41a38c5503d60d042f88ed713c9074e75a8f4f03a627e445a891704d217643f687eb02de13941f18edf1d1e26aa134c1d31e9e245c75a88b503ee0d043f689f90bbe05bc42483350672312477d8961068e315415f85f104ea07ac23f89dc83a73ad42ef84e904d222ec28d85c50bb20b4444988bb0a3605bc7b28d1b09ca13d462e84ff07c6074c19b823f04e222f20e9c7650ec20d1c1ab8c6901761cb462c81d30d4622840c8838900ea102a2e2c76509d205bc42483350672312477d8893068e31540f58f65115e171422d84f7186d07ae0b7833903d6009c19a83591b0211a427f84e504a231641fc45c59eaa22bc135c1011e0a355a134ceb51e9e171416882bd0bb213a413481f70682177c303867305ce04040b781d1031d09a627488d11252146c0b78f651a36139427a8c5d09fe0f8c36388f3071209a413546c78f0e1e2462c80bb12560d5c78a82708b8b3ad47a784e90bbe05bc4248335068e1714494896d03ee09d22e2c16f067208fc19a834709d2177c28d86c706821b447b48d2b0e5a17141f18f3d0c191b1e0b7833918aa0cd41a38efb18923ca47b58f25020207446a88191121a39143634f6b82de2124468833903d608fc19a835918b209441f58e4909ea09c44954c758bf631d27b1c46b0a523bd2131c59b0aea098a75acf4f12020c444a88e4782de21222c2c72f196509d60b785f1057e0d0413a8ca7047e13d472342718b363d1c374858284db15cc13142659dca) (ReplayFast.packedGroup 6 0x8a45cb47878bc213c4368476f8ee61dba3bec1f103e6247a3b9c5710aee15e44fe476f8ad6280c2b789fe8ad715ac2ba8a068ecf0ab42d6474d81d204ba07fc1b5065e03fa39ecd9b18ad1cee0cd8ad68e0b0dcc21483a48ddb0d1c72f46e1886a3c42194c2c306511b160db81768d8701a40338a988d83109c2188aba8d130664666812c8d0b0bd4573465d8076080a30cc1e30546086a304c1ff19ae1736164804305d910ce21984270a1d16661f984e489f3167c27c86088a8b17dc1da85628a8705040af45218842114a282cd1b0052044417644fd88ba131473d848289330b247458dc6892b177c65b85c11d6510ae09084d509190ffe2f485a30c110f96376860c86ef166c6ff8f4712c10c862cd82751b750c7e2ce8e4b1bb23a4a158c0bb052b073c1ae836a84870fdc26f420b854a0d820ecc1d106d506a619f86d082b314842cd85e70bba0c5430c87051a8a3c3c0d481d90b6e1bdc37c82070dc616642c185430a8a0a5424c820b048609041a981590d09090e14a81a905621b4418f824285631264215850509fa1b0c0acc69702b107662f3859b0a4218646a28f0f03521c1418a85dd05660ac411485450dc21b8c10386f90b32160c784842b0a0e07642e6849506ee13f436086c50d121a741a983e5063e0ffc36841d986420764121c65d04851c16290859b0bce0afc30182291e751b2628d86d90dce3c9c29b46619d1a16022d8c0471c8910462088d428b171b2c396850f0b6218222a0c5df1b61095612a8247024906ae0d581768997033c6674003819e15fc14b842100ce000c35087048007198431c80030489127e0ed821a889301c415180ba82b310a41b983a2801f11240ac800f098202cc05885030092006c18b84f70996127c2c587d88997015c02a8540893f13dc02c80570e5215942af85710ef911260ac83170ee50c362938d1082b31f9400780b30162140c024801b00ae015424f8101099611243d38307061a0d1c2ec8d510fa6056427044498202112426a87d2889311246a844cb8ad2006a24fc00f098202cc05885030036015c02a805302ae06fc2b481d10e9a13b428886c913b632cc1a384491c49003e02a8053001e05720c2c6990c8a04ba007c019001e0614094805500a61e4a0c2c01b016602c4281805900ae015423184e10e7a132c2f781850f0e131c6098bbd1626127c39d81590ecd061623184df07c6138468c8317030a318c3a641859d56058c1c3801b020213b41a1876f18ee06143df476f80ae01545de8b1305f205643d344cb8fca118c3b984cb09c11cf623180b30162140c270801b09ee1dcc26587e48d7b039422f84a48997132c0acc0b100aa014c00c85e506aa05622f2c05700aa0c1a29fc4eb1c7d05660bb81d1023613540ac404980920c5c35e44cb86261e421edc7a3089a1e32024c01b00921dcc05980b10a0613dc265801b00921dcc27b80b30162140c35e84c700ae015429f8bbd15e20f6c3948541868e1124183876687b71dcc24f84c70aca1dcc27b84d507b61dba29fc5e500aa14fc3be85f90ece1cec22e849f0ede1354589453f8a8214fa39dc44918e60be43b046bd8d7a1e1a2fec0c719cd0f6e274805900a617f439687330d5e1b3c24083db0a1d17f62f2805900ae01543068609068e165c2ae85fc8d7b01242e8801b016602c402b80550a061f9418887a7060e0d1c1aa8cb30f661cb4160833b0cfe0ca40b184e08ad313dc3f244cb80b2015c0298a8504562eda227c4f70f21112602b8055069f0bdc17a8af08093179400d805500a617ec75587c70ad21e1c3d384d118ca057c3a681bf068631943a684ed09a235e427a873b08e6124c0248c3b0f7e35d46338ca70996113c2248351069e1af431945698f8e3aac2fb85fb0fb2006c189879d09a2319439e84ed068634641c387990a3215a46d947d9862a1d9a3e3c4d31e5601540298019001e04a43c9c1d102bd1dd62678df28e8b13d4394458b80ae01542eb85cf0619006e3f5801b0b161fa445685e9062e0c543ba8793059231c462f82ed1b8e1d143e381010fb21f0c278845d0c3b18743014f279ece07bc11f82829e4b1abc6fb458b862e0c543ba87930bf2162a743c5190e5a1cbc39886d50dc6186c7434225844a16da1edc387088e0f6a78fc4930f861f4c26187ea9e3331bc10146bf8bda1afa78ac08f083518fe0de863e9a0f13ac6834ead8bc63ab230ac04d0c292dbe0cd8b6e800b01340024d538a1e354c3064f05876a134c1ef4f038bbe1b4277dc2b9056e02ea49ac33f12693bde1da8e2e9b130a846c447298e523712773c289050e0adc12f4e7d810639f276fc0b5016e16b276bc58f186a158a765c06d00e6106a04ac0d101293b262eb85cf06153af60cd807a9d6b15542ed4e918bf2157a747c13f02bd18c6014816b1e39000600086308e2313dc3884d9d9b3a27aa745c1db18e93a0e1648d6e9ce309041394e6d8bee3a0a735c06f00e20ce2734ce69138e13ac4d04e6989d213bc4d54e4580e6391221cc1bd0669064e21c8502822b04540b681928eb705b43ad4e5999ba138a726c29b0542163a062c29b04b100ce01980c483fb008c0fe4e4586f200a244cc34106762262393c33b0e4d34a669488889c7b179c65b4e3380aa06e407d8ea5028538362ec82ec9bc7178c7364dc7828231d46978d818552)))) (q (q (ReplayFast.packedGroup 6 0x27c27484ed11fa1bb4411409f924e244c3bf87830a22143c7d3819b08a2027c3438315191e0cfc1a947819f42180a376c4631a4d112e08f839b091903be48d892701de15cc49440ef9212249c7438921089623f44898c3b11de13ac22680ef0d961bdc39685130b761bb430640ef922630ec47784eb0bbe1b4463280ee83db085c0f640ef876a17dc23084cf09761e043c28deb1a723464077839b0726383a225c913124e3ea422688ef0896114422384e90bbe1dfc3c18fab125232dc3948c2d1b8a22142d0870d0e2a34d436783870a2237ec0cd8823013e06a43df4fab9f56244a7d4c91309d23ea47d5c4c912513ea64898c4d12513a1e2b38e869f4f3c0c48d4e878b3a3a1c7444d178bc2345a7d2c393091117162e286029dcb13bc7724c4f8c16313c2dc4fa3876a17dc23084b49f4315cc48d440f9a32103c68948df868a18ea442c885067a0d1446f81251045370629b8dc105cd168e7d08a070b4628227d0c59b0b3a28127cfc5cd0a093e760ce819b0e51355e2808d56985f0d1403c84f3185e09da70bc2b31c2d3e6e293852b04bd378607c82da84eb166c13a8de09f33164c2c682a70b5d19ae33585b48cb701a432d42e785820cec1734037806e055a7cbc1830a213e561aa82d11a453e4e1a4889e9f2313d47c54f8f8c32163a7c5c4691a3d141e2838e888cdb126467645c983ee1b5433685c90a6d1da628b85c10ed2163a7a0cf4d0baa1662752cf410ab5298626184808deb3e2c530460f8b6e1bd44ed860e9aef0d1419f889e890f17842434c93885a35da57fca9115fd2dee2cd8f668d0301ac649458381ea3a92193c5830d020c9a39fc2c91d061cfa0f3c3ad0bf611841cd83bd05aa392c63a81e700512a9e5bd8403154d024e01e80929f1b346c2ed4cd589a633527c5c22d15892986562822b044e298212ec02704b2097415385aa9f1314bc7a64f878046004c1004e178aea167470b8e2c9f0b093c1434f83889a16d27c0ca550a162a3a742c13d05a23a127bfc3890a693df61ce848e8b9b17346764f7b8a520edc2ac4f79808600ec0ae4f778052044478c4f75859231d27b9c2c919da31bc184804319ad361e039843f1b0d3dc62e885d9061537662b385190b6a376429a4f6f872e12427b6c38707c63c527b5c24105860d2419e83269ed31314240479f97320a0c2cb879e9ecb0cf446c448188ba0e2427784809eab06f42814f4f849e164a7a6c3f30b2538fe71f84f109da271a7a0c5d70b9e0c226c5c2ad1b1535de1b88d769e7b16a42d784410b253cee2fc830a8caf195c0eb4ef585363bd2738c3731ce1331e06c8cc69d6b108c0cc849d1d6a001c3344eb583321274002471b88461c6a376c2af0dd90e8e07083a2995b154475a43a3854232b202ec0c700b9001600283a29e63127433446898a1a1a22794c6470d360ea2623cc4702653c9e25083a89e3b367c1b54ef584f20aea6b8cc8106d534be0dc814298c70dcc1d2462f8b6618ba5aac05301b202ea370c19b051e1a32345c37b1ae1133634584cc881f103c37040838106065239cc48b18c6351a2bfc2d51a5d000603182970afe10b439c80008d53076c10145218332127409940e581ca18521f3c3fd0a4215fc354869d07cd14861fe852095f705cc71046698cd2001400583a2958b2b145cb823b14ad2b16118823314e50d3e1a78afa8fb70de42c940fd81fa05da3e4cb5517e22c445c08cbb15891dae2308ef48eb3049c0c647558eb21dac19e87548f8b1f1426284c90fb51f163e284c70f913c4627b84a28a2b113428a4f0f88ba1314241475986760d043ac4ed38022007c1014e5f9cbe3b4c2bc87ee9da715dc72f4def80e601c46f74eab8ba6175c2ac4e8d998a1642745c06d002201c400f82030501324e2148c928beb34dc2fa4e7b80e235a272cc0af015601cc0378e58838f05f40e34e718d2e0e9272fc7f50aea1ffa69bc07100de34da725c113027613440ae4e49804a11bc362c4e50d8a137a71fc85b09d221a2712c4ed09d22152379c41d08320e1c1f186f29c23074408d8d6682eb05d41258f2c82eb00a40ba8f1c9c0b093c7028df3850e03540494b33988a34c40218b329b7f0d1427686d09b630e246f04d439a862402619cc331c95362618a890c9af30c544624d75878212fa6a1c38911e5231e18b88c69a7f0ec425d4ce7848e0cca667c90f03e62202666c1f503e222c2661c40d198614ea660c24f1ad1328e18988f898e70d0c42d40c98192330262bc03702c11f0e3e187e498930c444b54c13923e0c444b44bbd8be20d2419f8dae976f34fc6a24b998a4e163a599c24f04ae0802364c2af0d912c4e10d81e505d52b9e1548de895c323240144ad789ca384426f4a99867a39c2542cd351cc5025e01e809693fb0b3417548ad888a36223f5c3f31c911fa6222843f19ed10e60db84388347067c0cb81a315c11f6623085fb028212ea3b0c5ef0ec2183204ac45d0bde32cc27b84c30ec100de01b80948fa70d2416183268f8f3b4c19c47bf8d0e0c541a947b3849e0cdc19985d709b6164a3d3c4450ecd1e8e2b3859d0bda31423cec3ef07091e662e88c488f2701a40338b328607076c18182a904351b9e153825e8b7b16f437385811b7e16fc65145bd8e621c042de860a8f1b1e3411b8233045a2e323c6c78d044e08bc5d6478d9732) (q (ReplayFast.packedGroup 6 0x151c101864d0592014c09880730aa104c6326813107a6000c1be87418a9633dc0ed803b040631c478c8121108e1534164830b0a8e15940f7805306aa15443a087b90f761eac370c33f1ebd19366408c830c9a194e0a8836a8c9b014c01d81db0406086c0568131084202e405a8c830c323424640836b01ea074428185d90c5b03f427045b188ce10aa2a8c5db079311c41e4442196de11ac74d413183b600ec098410d805e04321e6c3811d050df65488aff06fa2a4a1e4c46f00510df62028b0a856b04ac0cc81a3034e2c82001c3cf00060ad43b7406380c604b20e3cbdd16ce2cdc55a850d038d0ad6029803b079e0ef40018e5f056a0c0c2a885f903b6080c78c82e91d690c0e2fc81db0ab2080c2948f9e856b0ef41e781db04360aac7558b810076054407a428f8846109c2108c0a839324a45f0413182960c0c0a38f191ae103d60ed837c8007000c07a82ab0f26127a07ac0030076076c78c800303b6389c1de8eab00760df2040c4311e51018e24e8f288007000c01d81db051d000e02981db0b6203d45f782f302620f341de83c90076000c5ae806f015a365c29e8063181e3074214862c80c70ad4036806300de03d45f782f302620f341de80cd11de07241308080856b02b46cb853d00da01bc07a8bef05e604c41e683bd079202743168c0f056a0984477462d8c5a1a643228521192a2d62316c3a918c6127461042b58132020655e8c09169610040be862d01010a8e0be87408393066421189290c2a03a45ac400397de00ec02981db0b6204c407a8199025601341798151079a0ef41e485d30bf20c1479d8da1043a32d405680b5051600a466b820306da0e441308fa1023233d46a387c90d8607240018b8b084624a45e988cc800730645e68c0900062d2a0e4cbd717bd03d65f78131079a0ef407a81470546066c1a383c903b6014c5888b091e4e2bdc21180cd1b3e14f42fc8ec9119216c40e48b0d1ce21942151c3c90076076c029814716222c2457e8f2715ee108c6c0830505fe338429e8a97051e16c43458b0d00de318c56d86990ca6071a147c111040503d65f78131077a0f2401d81db00a6032c147814716222c2457e842300a2360418282ff0a7a0a8c07880f515b632b4033819719ae2c64130829105690a8e02880cb0b621a2c586806f00e2318c56d8af50d2e065c743428f828e0ef458483c9162204c4147819b01962fbc1e6803b03b6014c0288423054619342fc8d968c9b066c1a380cb1e4e3b244648b5d0392018c370864c85470a8c0a38af51e4e01a46464bef82a22e025ebcbe512522fa25c5cbf112522fca098c15102622e066408b7799060daa098c3cd02a22e141de8b77028e2b8c24e83c91702108c01d81db00a604c4591ce03026b36041b5413185e614f42fc83a90d32191409a81311646038c0378b5d8d160ba4101479383b600ec78c40d18552127c0ed803b1e320aa424f835506ba0bcc1818b1900a605445c581991f3601b40688ce11bce09f405d8bef16ba1e4c5eb841f019603a414686149f370aa424f83551b2e17e40ed8365050a01c472e8f9b007233dc1bf85589e77367c0a38f3a9f43076c01d8d09040534467118f9888833d3c2208d109ef7245c173898c963b1cb47444ae5867e0cec4134adf937627ec4f684c313a92b56297824d0b1d1cee4948b3a834306840cf8199034a2c720d0c73b032e068456f473b8e762b5256ecf7b15ca065c56e4f7b833e06645924913922633e667c807e9c8701c4721474d89361d32196c1b5065a03f22c0c3fd0b01374e17c8dd29e4f2c542868b109e4301340278af295c30be457e403980a600e457048058676201277ec46909713b0e76184f109de213a44bc52d07ee1652317c345112d05fe213862e821b039c0bf810c9dbb0e446be4eb58bb60bb407a868a9d0f01a414686329cef174c2eb855a8123106404884149ccb0fcc67b4e4989aa3dba61fc5df035111b62ef8c3e825311342dd40f389a605040ad8129004611b40798b6f1b8d38e61da87d89c1f17ec70741298282056c2a180390251388e2d38cf6899b13343234bd38ede15ec5e94e0f897637e67b882a90f05322605682d51911354e59d85b316b532262fd8c890afd00060be81970182000268ec4e91039158609d856099ab33c46a448439cca0cec1a1884291af0d0c19f88d698db03e46974c398bae174c2ec8d9b1cba1b9c2ad483d907a207441e833f11b130b61a48cb2823f044c08f8028838f065c0e34b6f8bee3352542c42f1e4d24a60668eb4924f17bc76e43ef87de39222b5c5770ad5132e21384ca92430d0471c491b885237e2225c4d50895244e2118c38921309ec79048fd8bee3dea128c27d04a123be01d8cd68fb313443ec4411886a1042224c05708911b0e03286c2919b032c5b7440989d61022442c2d31df9208e23084de8f7f010c63641c78182071a3a6c19f0e991e160e7836a8c6f01340d286368f071744711478187a60f3c6fd477f8552088232dc4eb0712132454246118cb60caa28ac4eb0a290d4e27b8d52813f244c1a9890909ee17bc04f45258a3214943084353919a24a41a98d1c8d0f13dc1a48ca688a31674335435389ea179c04f40ef88b639dc7b8409f81de244c04f84c71251027e494892701de244c3c0870d0e161c544ed86cf19663b7427c85a11226) (ReplayFast.packedGroup 6 0x26c0ed8185026a0a5c148812d1dea2f6c5f180cf167104d65ab8c27019e3042096cbd1165a2f24067c0e900c501a6003828b1b2e127c0ed803b0406014c3d54039834e12846238a8480172aec603840317f1001e07c81db007603440058d810a8e320c17f8305000e13d40298039030a138a005c0f902a20004095803b03b6002c1588202801703e40a88f1c800f03e40a881db00162c8a002c669000e0012005c0d101f200ec0ed80530a9a151c10182e9030a01a41fd80cf0076000c00080f902a2155406883d3078a14f42a6854703b6080c08c82e919ea04b42138135033205fc066800b05e62e02005c04d00ce068431c86150d36002c1d28b4508022a6a0d0c06500d62a72033c067192d05fe07c81db0076034410182e90a8e153401c4135826a2a9401cc0730bb60e0401c413588020ff4551412d825a2dc45bf85db09ae2a9a096c199025a2aec3608ac31582127415a85db01d2136454f412d83320194060812d17fe2fe42188f30825b019420181c9181a301c26b85da819f01a41fd80d1078a0f4c2aa80f902a20004001803b03b616f42a685470a96080c08c82e919ea033c6148c03158e176c20184d7183d033e067812d125230142028aca825b2fec2028abe819f2dcc2028aa880d303441e283d301f215540a880010006076c01d8053025a05fc0678069026a076c2a58203184e30445c18be718061eac24e819901960dbc60f84290009033e07c815116ed01a6096817f01a20f1407c855502a20004095804d000600ec0ed805305e609446d0821d1b0232d405680b5017237e470781a3019e06845fa8b87182a2f540d2842300d218544668c8f01c603a418d817902ee2d6a0d0c0cf05e60a3c0d084db171224a460b41a1819e04ac0d0835f06e2108c5a68b7901d21a221b8c04d0c2a18cc0748643169a1484592435f80d2019c59a428f82563b241798053070a0a3c01480e301e2068430a85030c4d0946179812b03b614f42a685470a96080c17487ab030a0a3c56e81a3019e09446118c0b12522df20d1c1a317d50946035804d0c72185434d80e90e0a2d320bfc001025600ec0ed8d9f1902080c1b287c8825b03441e283d301f215540a88001000600ec0ed80530b2e16f42a6854719ae080c174812d04a22e640bf827f0aa210743de859b0f7505fe17481db02fe086c056855082ff109c29e82f30f5606141af817f07521c1438d849d17f905fe0bf8b45167e0dc421383d716562d1459f85b3019e0f9a0bfc427009a019c0cf80e902fe18540668b6684a3076c01d80d104060f4c000812b0006014c30c82510f56105c3a0435f8d321a5c32286ab192a132c1eb412d81f2076c01d80d10b7a080c17481190222335c13085470a9a14f42cb83c507a601842aa8151000204ac0018053025a01c477a861904a200e417987c90f5616341b68d8f1cba0d7c224841f071e0e9434c8645192a2d442908b1e871f0e3c5fc412d8a7a076c096818580de1542096c185074e067c09643a796a22cb45a38b41093a10c42ed83a909ae1a541d38b4e825b013403380e90c5a2f245fc8b750bb6135c603842d19261a7c35086430c7204b406582f319022f6a316c431056a12745ff8bd10bb60dbc26b83a518361a541d3c69d19250ad6794812e830b30346128c0116a60ad424e83a701d20612313c06900ce2cc22dec1db1b02193407c43d7966e1cec58d40d181f205440ed8b230076335c07c81db0006197408c8111024215540308101000204ac0f780530b7a17e410c87c9068e0d541ae83d7015e397c3d0876701a2189c31687ef0f5e1f3c3fc84f10dc118b672f859b0ffa1f343d685dd0bce13c419f84fd194e1f7c27a8ef68c4f1d242cd874a87af00a41eb80bb075e37b22acc9f313ca35444e643d7914600a41d783d70ab210ec3b345bd97de03e22abc59b0b7915560aa80f8871f01345ed8abb180e2dd4148842d0332189a181c6410d220e3a07cc1db01f20c0a1e1c317013d0df62ef85e1139907261b782a2834707245b540f9807603e407a85d903b6080c698800102560f540ad8f19043602d405c8b6f03a2140c3164131893a244a07cc1db0076014c32e82ed0592086c05682ab06f900060ed803b00a604c400081470346197417680f90592086c6d68505016a0aac47e81428347051c0d1430380763c64713400183b600047018d810ca600040d1c7931c4d000609881db0076014c32e81a300021f2410d80ad06060544176837d9d560ebc68d430383b6197400082b18f9235c2151c05108623262000c1a303b6000c098865d0076014c64182ff05da31c40a88001077e0ebc282806f00da01cc72f841706fa2a5c57182a315b500061818cd700de01c403680731cbe37bc1308b19152e2b8c5868af500022b6a0d1c3c303b6000c098865d00c200ec02982ab093e0b2417681510aaa1ee42ab83d708760aac0ed8cd703463bd43d58cc483470f5c21d82b104c201bc038806d00e6397c3d08adb16062bdc54b8b09161a2bd43d381a300a210a414686268787076c098865d0786055417682c90d1e3aaa3e4c5f90f730b24185413183b604c4713803b1e32076c0988d810c9b380c32941318c9a076c01d82030a9a0b242a38053026201b42a841318c9a076c01d820307a6000c0298131082e1eae03983cd1f3d04c60ed803b0a9a))) (q (ReplayFast.packedGroup 6 0x7742a3c4cb0a8d1916368858a8c0315e43008e5f0aca1dcc2fc8317123a0b242e68c6f0222132c32283090ab63a441ad83b30b59191672f84cb059217e410b85468c6704e401446018af218cc300898f10da0cfc2768317123a0b2463781010ee617e429385db08b6026468b89ca8c6715e44f846319c4a13c4431462d859231bc314c38105d5189e23584a08bcb0fdc7a745c38b363e0a2dec33d1e0516d61fb858c8b67023c0c843298692276c33e8c6909ea0ca40b18e128b6305ec65745a784822dea2c1c59b05611606383867d195d15fe2d285a7017515a61428c3d0acf00fc101455f8bbe36ca2aac23f1e990f5e1eb82808aa71b4c36f8f668aa33df4014454d808e3272031c1b51e45001600280628a9700147214547800a15421e4c0050791149600287aa884300142104523800a1efa08fc005023d14860028c8883cf00140f34505800a3dda26cc0051b0d135e00285828997001445144a1800a22ea247c0051f191236002873e88cf001434543a3800a0e8a229c0051b15113e002857e82eb00140ba4449800a352a218c0051e5910b60028efa885300142824423800a22b220bc0050c6110160028e44880700143914401800a346a16ac00505a90ff600286a687d300146ef43e7800a33221edc0051ae50f5e0028cfe879b001467e43a9800a33421d3c00519b50e3e0028cd28703001438440bb800a02ea014c00500510dc6002846686df0abc74942658ae61814132436d846a29a21afc4ef0712196c2e085c30db614d2197cee51cc50c162938ed68007000c6dd42d7811e0a1a158c61b0d9216da001c0030db90a5e22e8756851f06fc633428b849e3bcc7a7424381fe0cbc2cc420f888a337207fc3f31e9a1644293872a8167347c3f585d50165033e0808d3081670fcc7a680ff09c502c600283c9048600a2051c5db00af00142a940558d420fa2029c3950911012607380cb032e05ec31e4039800a048c692401b842e0b5a00ccdd30d0a2ba2007c45d1a2d0016002801900921dd40074019852e001602b800500aa0d9c183828f00360ac4002828f001e02c40598503051600e400c8df502a634c406782ec800b0014147828b041e02c40598503001e006c051805700aa006479782350456014c64f83651dea0c1c684817705622abc5938b6315e232ec5d842b1889e0c542b4405380ae014c4ce8b6117560f442858ba6841f02cc0588019041d0a4e118822b17290016147828b016602c400c8005041f140c1588c4505d6033e0bb80598bb21382002c28f00b202c40598503019e0a2c00d820f000a015c02a8053088e142c5218a7105f208a41168a7b1f020d9464f83cb060e10741ed420f80ae01540298a39149e294c17c8229089e29441b285e4819f0a3c02c828b016602c400c8153001e34c417681770bb2140c2704059851e00e405980b100b201540298a411506033c25085031519033e01c805300ae29bc02a8a411e5e08a417c8a790f220d8c2f240399e3e1f0a002c28f016602c4281828b037e0a3c797801b00b2015c029836d06be1f943a181c306de00145358a6d062a0f441828038800b0dbc1af8737033a001406785790fc1001602c8053150210bc18a8005041e00e2067c0a300b2015c02983d1133a1bd45438ef5062a033c2178293190d0dbe02b805500a60dba1afc05700aa014c1af836f947628fc11683d114890db602b805314e22a2411683d1151d0d7e02c805700aa014c2508a8114d60f441168ce2860b15c4539428f88d2015c02a8053051e26745b7857a851f0da4147428b83a20a2c147800e834f08d40d3428b80aa014c0e8828a85ff0e1c68c42b5811e0a22158c04900b2015400784d31be238ba09ac4f102690a5e26a81211e550a3e02a805309a6057a145c11902ad09461658764838f049c706848e834f08a453641a5845229620d1c2f705ea2bca0d0cae1176506166fe85d51a3d05fe2918524826b13146fb41338a32159c29a41319df2220c1a2881e825b203c1a1888681f30cf419f881081a313dc62540cf974208ac53a409b8bae174c2ec855f1eb63aaa04cc4d518be175c2e985d9024231bc630848d1e5602640568dad1bd21e2c0ae83cf077a157a04ccc5f0bb2026404d4037836600da04ec88b068a20a204dc44b0a0a0e4c2d84099859a317a040c5810b6901fe36388ab098a2292034c4c910f9018e66d8d870b19001e6668cce8007199c54c40018076076c0298003000203e42aa806101a20f4c1e280070516026c04e8d97093e14f42a685470a960bcc66b820302320ba4067818500c601b413f827d19ea1c241fd836d079a01a403f849d188e0e9203fc07f17c20a5c5e2407f851a0a445e74069813a0264034812d17ba0a345e540698d321a5c32286ab192a354c229406380a600ec0ed80f901a20f14003828b1b2e127c2a685470a96080c1748001030a155403083d3019e335c13082f30a7a027404d8151000601a40408063182a30145658cf90259018e09880e9192a018c3208bfb157e18a403f4131969a2d0c0988aa08103027404d8297052204cc09a817f093a02020bfcb371dea2caa09ac0e9192a018c32086430c5219440e38ef5156601fc5e341338266325432386430d36194409681c71dea2f2a099cb3b1dea2cba096c71b0e0a2ff2040c0810265033e179853d013a) (q (ReplayFast.packedGroup 6 0x3e62552cdf3050526ce4d989d29547164c12c858c9543261c6ce88ae953f27544fd8d5113d92a762ef8eb2953727e427b89ea8db7211c56f89d5140626d454d86da93670e244d94a9995322a6e45e834510e92a665048f5f140527d61f78e5900511f9e4fa84c9139d1f5e3e287d70fda130c3f3443d887a1652228c5ed08a12a4e2968a3f188616ba548c3f10b252a3e2ef85e113952a366bf84e0950f0e244ea4a8586d20642391c45d0e452a0e45e8a09132e27ec4b78dd113a912e66ba84b894f32f941148bba8073048c0fc81fb007129ae3d08a6a81f303e46bb884487f30fe465b44bf94f212fa53dc2eb0dea0b3465c4a79829212d253ac5f70996158a538c29d1bd129be05c80a90575039e073863c94d7149c7368a698c4e00a2212c42f084a2a0231cc5270ed50c162bf830487f30fe474e880a80ab015431c4a59951e08ac5e04a539c2a28fa528c22714e10a9e79e858e84b30a9c12c4a41947e12f479e852d188528fe2c7859100e6015a51cc0c1191927c64f88229045629e24f8ca6f046a2ea24f7c9ef05f20bd457c49ef95de2eba4ebc3631289096e13c825a939308ac5e1499b846a08c41158b8c8ee70ab43b949998b3619aa4b8c5d70709233e12088a891633b7c2228502913b02e4654488b837a3d5405c83608dff1bfc2dd40df81be1162224cd6f09961122435c5eb098e32da433c92f126224cc1af892c8ddf1bbc4a44859916213a427888668a2b14d42e38484852311347c185150a7e16ec2198291033a3242143c07100da0a1a429ccdf10a5214671984b6909b266c2638998908321f42748880907713ac4b8480d919e23d426388f68a9b235427488d8838f111c0e3440588020baa0e3cdfb080a3172093cd05024e15340e3432f865e21aa401c3d311150d7e264835e8b930d042e447ab867a1eaa329cdb70ca5006e295801a86fb17741be4301860231b2282c50504051a0602886808e73118c39c45718592371a0acc57102b11c8e2778f5c82eb3c6c0ba44319e3610c2355c7230992131c428462f8d560cfc31746ab90760cf440443f987f20d1419e88408d230cfc40143f9913a0cfc406432f90be21341978858873f17dc2eb89c908010dee34883f9016e1aaa022c37b008a0e7a4e4c3b70ac527166d58469094122c64e184ed10b1229e4a484e912b1203e45884e9114d1d663ac880e938323fc19d897e91c30cf41a088e08b5b1cfc2d649b98236063a4d4c59b1ac122ee1b88d269137113445d480b901620fc1a2889a90170cf419f880a8f3b166c49341d3994613a40e945298a520ebc1c8846f0f39073605281cc9347244427488fa933f06f46b14953899e3e8a4a2c213125306e40af48159cbe159440a485f8af20c5442f481581360ebc20047cf8f9e200419e8814810f107420a808d010e0fac20181749247116c2698ece9147248c45189469247132426389449227257c264894e90cb244c27484f110c9244e4e084ed10ad23be477881909de205a477c4f109e623923ddc7bb10ed233e26484c51205232618b88ce90bf18042bb896690ab2154787885e9177166c75848ad99ce02ea2d6c43b0b59122e26a848b09aa3e9408f48ab921e132447c48a58992131c4dc48a3898a254a445c3bf0002157221cc3eb083105ce0b9888b09c6176421c488b82e61392177c1fb023a0bba314c2cb0c5234c2138c9d704e1221e093826891073b6447d486d92b613244a5485d865a06d4429cd4705d9203e09381c705da1fe61cd839308011fbe3f7833d067621da3f7c88b068222fa3f2cf4911ee13bc47447e18fc224f427789468fc313ac274893a82470bac178812308011f7e0de81b9096d1e9e3d388db067a220a01cc40100720bb23e6c7cd09da13cc49e47af8f5e251c276882c8f9f0d1419f88788f9b20ac275882e8f87135468c47bf88ba3c423dec7bd127613cc41647bd89e213bc41546319c4a18c44df47bb86820d14409471b8e360a0a069c0d305091ee63488d38806f319408d81d1032a00dc0c747739dbe0d82364c4f10d9104b60968773068a20923d7c4f11db505c61e4817109c91eae1a2834110291e9e19d834111351e4e02184cb0ab51d0e6d087428f23021c20c4775807e010c0ca46698cd2206427688f68c8b13b4322477385ba0d04096476593b6249a3abc757138a13ac4cf475789d226a23a5c1470f051d2605a80a505751d0e10e829d05051d0618b89228e7f029c05c84588e77132426289a28e6f134c69f439d86ba0e72395c97b098e25f2391c85d10a51c6e76282848e133ccc28146dd9c9600a236dc389090d1b261a181091a2d194e26a8d390ca63462048c68f01211b1e013801704011b064ef89ef1ab62722355cd471c2610fc3484307828a0c1a353c317121d1a8618b8904839b07340b48dd68d3311a46ab469789aa056a348c46315ad1a3e0528f588d17118c2ed46899e4a1cb2138c271137d0e7609e8306872b0e742458489072a047a1cec46506e2047c1ce84908d0b32fc0af420588c60812334c4f11a3919760a0865b88d22dba300c5770c01194608d819484330d6c10c865106d5194e1c9811e8ca317e414f82a11d4919361b982a28c03180463885790c8f0c5c48e42059dd20812322c4f70bba1912300c5790c02397c3b98317123a33b463780430bf20b444248d6901e2) (ReplayFast.packedGroup 6 0x132471c88e4800b15cc6768b190bba0c5c3c586d10dee1804002886b000e38e44858129045e31041c387c2800f1804435835f0bba2cac47a844d076a03cc1478ea2800b1e2c2b98ced16320c5c00385dd0e0e1b7c36886f70c761b5c30089151c7a00142368081013d11b63cf824d0ca500162608ced0eee245430088f7164a13147bf809f1206145c3cf8141076a03cc1248dbd1d46075400240078bba001c30085dd0da221ac37b846d1c7221fc280890a88db2cac280887a800f207448a8007139e2202002c0051ee1020628d808108d91e5618b88e88ae715dc2b98795062a0af457f85dd0bce1b4470586f704be00f404c893a84bf02644a7403d85d60b3c1668c4505e23e0c0948597055e0a2412f803d0b691e562b98c4515fe026418a879510ce20bc61f8e3d0e5a130425f88a28ae71e2c4638899119215cc1af8a7b11dd0a3e27a828e94f72264463844d15fe177471e886b1b6a13042cb859b062e340c6bc809f08c236f431c804115aa04ec16d48ef91322bfc46488c70ae6177436886f7062e0c5428088768f171e2c67685079632180447783170c0221ac2ee86d11c7a29ec283888303ce241a53dc60111e22c8c0f3890a8a0f1cb437b85071e1123be58c85dd062e245448885e70b3a18ec371c5190dae1b8c74f8d5c91330c5c79c478b95fe22641788af50ede15ec622878b05d60b342e985d90bce32dc26080991606228c1d684bb028e1bd244cc317118e2bfc2ee86d10dee21f643e88c883cf36346db81e6843b316463c821c90fb3ce42268f091195218e45f833f102520fe4318343121d20a648e8919089a3c2240dc1f70929205630085e71b8a20543898cc10b06027a40ac8ef0bba180c38688291dca21f23ecc57311911a1e43f834510350f5e1f483d68beb20fc72942bd8bea311415e442b827e10aa322c89914f518a6164881488cb34dc3144171802605c20f6c52b03d9014e23280528c4f17bc32242438bde1a1a0f3c1e70fb10086010862682e302ac0b840b19b8602c20cfc2430165019e0cf806686a717bc1a94b2d83aa0daa3f4c7a10fd210b2595cb2311e121f640b81a911a521ee440887b06be21f24e7c2b3185d010602089cf1a6520fe1a1833b107d2c866768b210edd097e12f8ee6964f36842bd878c964b36c459185c311ed2c8e48a835f11fd02062cd808096430bc4175811d10292c7e26a8b1a8a030acc0944069800e07cc0fa806888571404717425f807a097a1bdc46908550de63dc8d391a320de41bd4739852a046c0e88739031d2c6e08d81d118ae3c32402c46301fa1a2a3e7ce3d0f571f3c3d58343100907b616981ec96330c5c7774abf862e1f92556c1d10a8529862758d3c918329844604aa190f60cf44694a7b9eca2202461c3171185298646385e70c0635ec2e1489791ae206a414c81903522352404c343067620a239ec73d10391ef63de8343068220223dec87d068a206225cc4b9102d1cf61a28343110112e61a2834310f503f607e8a8c818b366c39e80c506d5010670280411f0905760b0815d035a050a12fcaa50126029c12f442b99aa12e215ec5dd057a17ac04c83150f7a10ac2bb8e3d0da2130439684bf85d60b342eb85d30bb20bc458183ad097e12ec27a8147028a32946ff83470b2e0dac5388e5b14f510ae18a82f1012e3a044998831112224fc2f384d300f22be4377823315590af6175842b01320df476180f9059a0af4303871d0d061acc58c82f102022c0c55e8abf14c22ef41a487d30b2e08fc44b88cf1542356c22e8acb090929864ab894312a229844b04b199d8626444c0898712f20e2422e8dc88857179c2158847114617ac42f8cb688570bac2ec842a8bd70c5404e43dd828e0f722e2c5eb0b8912361e4848c883b0ff420e4b118aea21d2428c85109692b1e0ba8391158d2c361f680ba9607044408e80288aa7154c6dd49dd80c202ea4c7cf791939262e4c689810986261a14bce69138e27cc4fc89dd15960a5a3f0c3150fc10dd61ba82a292ff27342ba89d492ef0c5449d4691931625dc4c7835f12fd027604e833d0d2125ee4cb8575132125ce4bd826512e52bfe18a87cc95fb3e1c3624af992b220c419f8e0a9283217c4b2894d12ba0d7c4a04af5843e389c4fe4adb95b626aa578cec1139925264a48c3f10592ba619f882a8ff30cfc416442b8ff210aa4ecccf11651270e4ec89c295c30c544334add93d627e426189d291470c544514adb89862692529cf8714a52b2e4e3838913552b1e69b8d0902ea2bec12383fd1af92b0640884ed11692afe42d88611ab621a238bc5df0e2d2af64f289cd1ab627ca543ca8713692a4e5498a0093cf0eac01449df93d2274426189f6939f381401e8f84935f048463744818c061c3435786d51d3a35744f389af0902273a1d5c3c90755097602b825d005116d651f807100ae16d401445e98bd617a44ef4abb888a3e6253ec44718a5260e53e89308e571cac26284c9130525f6277897c956b08fc0b18f40956737941f98f98955f13d42cb8184955313bc7754a918a5e2a42109cd0f04252a4e4c88241116d02460c980909523015c5498071147d233e4e988cf13010e162e885cf070925c62ec897088ef1c042438da30db211da12ec25d15212a9e05380a90b5d2a4e2d480570b0e02b454943ab87ee0e121bfc37f0756))))) (q (q (q (ReplayFast.packedGroup 6 0x59e0b38f610101059e04081d102cd0c4e6e287130dca1c3436a85e70a3235742ce8e9e82cf059c1c3818a841f3714389861b090a37f41a3859706de0daa0c5c8c7013a02cc2748d3a82cf02042f28ecb09c616ac0c58195031e02140b5816700ae083c29683ed0cdd062e2d5808109c61794765810f00ae14b41f6841506260fc420d818b066a0dfc4b8441581023b2c1ab83590176021420e43ed87da10ec20a45e5810204942d5c8c7013a179c2d58e0a8b5f35746dd87e68b570c543f7437f875e0dfa2bbc57b07660f622b9c3cb07a237ea296c5ab0b1e095c014420f8afe083a271c1171e2d12fe22b857e88f30c5c406445787e6021422b841884ab0fcc23c420f8b1e163412a8b0c82e70fcc6fe87eb02de05cc107441187e637f40b4857f1f3105a61f9816909c5094e208859315461634129843b0afe16ba25cc0271d4d11562c28402882f2b542da431f8bbe1d5c348829186761b42132c7150d9e1c4c30d870d0d46341c148408d90f61f942de8f03011a21ec5958aa10b7a099446a431388aa105a16dc90311ee3da447440818aee0202103cc330e31033e1f987b88167027426488c6811b236426488d48103033c754808d01660c540408c451a62010c08081ef1a6e0b2c3d782071146244c2348111094221b418f82bf84521afa103c5e71b8a3a74386894d0daa1abc6ed40b39192027446384c90786179c74e822f057d023604080cf011a34dc0598c451a622ccc3638f8916050236463808d0992027646183131a05023618a80cf01020a2c2f387af196e0c5c3dd4081862a081c04c82071cb2023416d809d010212e425f85830e2637144c184c90ff112fe49a8832897324dc19f883485b71ebc2f385df196e1c1c26088a313b612fc0f78f5f0971023610380cf1cb20fbc1f9852d05b602340fc840107922b5c176452d8f5e081c72c85e70bbe17ac65b87070982228c4ed84bf08d22bf2103c5e7019e231c1038e0b1d52230a279c5e71b8a32dc3898583108512e64ae8e0b1299121663e8aaf0e5111b626a839488ab095c21841718a4e0a2c04683f307de388c67b8f4d049a00a40b8857f07fa1e421cfc2eb05e20b3458142db8166396404683ef08090af669b82bd1a6e0b2c22a845708062bec45642bd9dba021a046c08d07323502145c3f31e9e0a2c2ea819e840f202443140ff87e6118c61d83971a2616640db87088167093c68580ff016504b62cb823f0b1d033e2bb812d000a07bc10385df15fe121415e80990bce25dc26486030e1a1b5435785370352171c57080cf09050af618a893c84bf097c44a83451071097e19e833f100d081e2bb812d013204b400281ef073e081c18a835f1282097c2268320840f04b40028aff073e0af4103834505b607ec0fc81ef09720b2c69b8d3102220c542f3894112be056474e895b14d2228a16dc46d06be0c5416d446d862a223a15ec00503de0c5415e439f825a001423681fb073e0b2c69b8d211a6203c41c080570bc90e7e279812d08da00140fc81fb040e2bfc0f7839f067e2b821cfc35f0bce17743808cb7153a186c45185170a320c543c7825f12963e0c53585971f1e0e7a279c12d08da001457f81ef09e612e423285018a5a1792279cc410712131618a894689730c54040446d840e2bfc00281ef0bba12e41af831505b611b225ccaff000a07bc2ee831508da0d144474207862a081a242c31510550086012802088db31041c4894f111a273c41642db911a0d1441642bd9ebe31041c48099129904b644c8577062e00140f7812d013e36ec36a86f7118e170c464412d862e179c09684f3000a0af423681ff1c52231c46588c9089a12146268c51098e165c6bc830d15aa0b6c31c448589ea13dc4a98d7888db00140f7853d1aba1b5437b887d118d0af6681835f118d0a3e488835f11f5081e416835f105d04b618b8e7e8083165c7a1403d87121212003c463110a194a002c0051096001c676803d026220fc2fa8cc106aa0b44691831711d6247404f889b120900f6002800719da18044258317121e207c020803d11b50106676831711d6243c30085dd035221ac37b89051c7a20a471c88aa807b0d541688d2310d62412003c00505b2311459080991d02179c18a8af912650016002803d19da18040038795062e12e440b88f1067e234c1aa82d11982348c04f88e70b363b32003c03d0c0233b40028317025a081c0038d69198208fc125809f008218043298b22800f00f4300800519da0c5c096820706be210c226828f08da0cfc2f3800711ba0af437c870f0c06131c71c88d688db001401e8ced062e1804096820706be0a3c421844d0bce001c41082bd0df21c3c30184c71c72225a15ec843089a170c7c181291bd6165c157822f046a33dc144841119ea2972003c5e71e121674003428f90320cfc46a4207862e1804676883d122a35a4660823f013e2dec2cd82070aa61bdc1178e92825b180430287ab025a1cf41aa82d1089a348c34384f7098e3132020cb7b1cce170a01ec0050aee00f444c8c45062a2ba4496403d800a010462282bd062a02041af825f007a1bdc04c8605129224ba040c82f067e24c2020c005118e23241af844d062e0c546818813067e0d1445f88770082027c460827509820bfa003c6e30df100163c5857319da180458c8317000a1e5443588e71c7a) (q (ReplayFast.packedGroup 6 0xf6c1fe843880632e145ce8ac906ca00c475e8bf2808b0ae409c808903a20a1c2fc82db05a20d546b48e85061624241f38195076601140a483dc83c7014c043813501120a1c0ec82b506aa0b6a044c2871e1a02240f1827b03da22ea0f1c4d5073504d6029865d00a6021c07a847903a2151a07acf0d0236022478c84631109021e029865d00a604d407a8087000903d609a805301ea15420f0c5f905aa0c2418582170c6504d6003805380a604d40a084d3027a078c556805f075a08741b2814109a62ab402f83ad043a0d7403085fb1d16078405d41e3828217ec07981cf03aa0a6c1ad836307ae078614187371b421e0a09eced3027904d6029860108f2078409a85e70c061c3436a81e3056e0a3c3a0851905220b5c04782871b420e7420e83870a690a4618b8b2a851f078c15786010bce014c23c86030e26186c2dd8447051e0b5c62e82871b420e741f5842c851f18042f384790c061c4c30d8e930b3a180418b828e83c7014c23c860103b20ad41a38355157e0a4418f413583c2014c23c86010aee00142f386030e1a1c2c38a86af13b61b3c0f182af054e1d0418b891511fe242c41284f70a1e04d41ff8447070e314c04f42a78c02179c23c86030e26186c749859d0bce11e430187150d9e1c34387831c83c70784593828283c3014c23c860103de38a425c8ed30bce3a740f181d105a60adc6cf8279073a10b408b8c4303c20a9c1e142d383a2179c0f7860103b20d6c3ba820303c2077415387a50901078e30085e700a611e4301870d0daa07bc0f18d5d0e81081e53e850e83c7180410382e080a7079c09c832f03c6014c376800480a713547248c77072e014c1f08365028e3dc20f1c4d51d160e6c0028397072a014c14183e103c60b4a197c13903de12e476985e706de0cbc13c827f1ad23c3458c8507107a0c5c1b884c7112d0cbe09c84b91da60dbc26a832f073707641aa873886df13541cb839507c2076c169432f8972135409c832f07c226741cd86a8865f017c030820303ba1c6a170c5e705c10c7635785df10ca18ec20a83f085c31804301870d10ca0dbc1b842d389121d2c248429b9a463164169874283131cdc05d413d828212e47bc844f05aa31fc63a41398af619741978ced065e0624754857b010e023c15a82d70ae61e04143829b03a2057c09e83fd087210b2043c5f905c239ec1688e851ad20d54123824b06160ff409c8edd00520e6404342e18aee11e4300828702e213cc71e4189865e15ec002818905c20a1c16d42e1865e391c00242db800a31c455f860103a211e40bc85df022e105c1708dc51c7a1c3438585e7078e1abc4ed8ee51a6a0b6c46988e70a6632cc22e831d0e050b861708e3c882f2afc00281d108f205e424a85e7082e3a7408082e3013e39f40e5441788f2371438686d50a6e171c357849509060f1a0e5c1cb031e15fc0b68416878f11e46e2870d0d5e270418b88e50eda099416d418989aa0622197c57b065e0f1c63881fb03f231bc08884dd1a6e27d226ecc6f0a520e0220dc72b0d561b841bf43c7865e15ec2fc8e2909723b4c29680f5011e07446b381910a46137462e83c7083503d67698e2903de17e43008e1f0a4235a41688e351d0a091c13e80f507fa39ca290c57708f205c42904577862e19a2296ced3097215ec2fc84d51c920e5c63b811f0bb2077410b8d6d073a3b54184814706b602ec1fe8576865f15ec296832f03a231c423c854798e23b4c25c81ef0bf2180408b820305aa085c18483470bce31f474e859715aa0f0a08bc089022e0652197c52d03de15ec30088470aa2151c69b87a10f8a12542f38e9d065e0cfc3d645478a5a1544637811103f207ec164857b0bf2151a2c6c1f903f617e41648c6f0222151a2a8c60108f20c5c40a8b2a83133c340e88e41079e06244dc452d800e15ea290c49509e713cc6f5448b88c60fbc442811f0aa112163bb84c90ee10eb629083ad1c1d0c7e4068b2b1d2e0a3e14788ec8523179c301870b13b61c3418f86d50bbe32dc14882e112e632cc4c4441585c20dba1f8c911120e23ec41084f71f2e356a1b8c6010c061c3436a8d5d1e063a74410833f013e330446e436f8d5e1b546ae85371e06171c1a182e30906215a1afcbb7013d09561b8848a82e72aec2c6415b84aa17540b9403990be027404087590232074462a8f531a9a0d7c1b7818d032a07bc2ec85d30bae0b340fd803902b609fc26085ff11460dac1d68347113a2b9c3b388510a8a13d430f85ae86df04640e88c551a9a0d7c0c681950bae00e413e87db06dd056e1f8809d01021d6408c81d118aa35341af815b09a606340ca85d90ba600e413f83ad06d612d41a3874487e302740b3808086ff22944e1415b813a179c0fd81f903de020408c81d11ea635340ca85d90ba6175c13f818f06d606cc031888b06c22b9c0ad82ad06fe062c240437f8eb602c21b7c1fb03f204640c6803906fe0eaa1afc11903a21dd464e418b8ac60f042ad41678232074462a84e31ace327204ec7d90102074404e80b3823631941b789b8813b0d7c0b3808103a2023c7088d670322040446488c7013a13a40c583871e2a02cc27e84db0bce0fc4189861d1af2248c46543f18bce371465b861d0e1a0b842e38d5882cf02040b3803706bd0fb631d8f0115390d7e463809d06be22621b7c1b30d2d) (ReplayFast.packedGroup 6 0xc43d887b5131a05e41798117042e261c4c58d610d9a35442cf85a1119a323c06686fe810700c40e881f51882086454e8f5f020214646b38e19022e020c0e589b280fb01f40188033011a3e5466081f5018a0d0c17182d310d221d443089a910e5031671f8a9d1ebe171c4398add0d92274a046c03100fa38fc153808d1cde07d410c408d806201f471f80330bbe0a9c38086d9001a216c71b82bf05aa21cc438838902e2213a006c0311c7e177c15387010db21b4439681f51b7208646ae85c10b8e147428f8109020e040c4e387d10faa2744006861309f21a6c320808d0cba26f2046c72d0d6e13dc6598cef074a129a03ec03100660f0c01881f507360d0c15388751ad2330411f838b10e500ce018808d00fa24ac06281790062245c48084e911120bcc15f839503e6177c78187011882199401940c5806201f4495803105e60c6433b867b057e195431280c880fb0234018825702f201f4197828e80fb00c40e881f505e60f1c03e8e47018a09be4fd84e913a9031615980c50b6e1bdc33185c904de09da062ce690b2e166c062823d93a613a44fc40c59bfa0fcc2ea85cf018a164203ecf031ebe05e42ef82190e022a7462081010cca145c28c803314122a1c0ca80750aaa2482019c6f70cb20acc79a85bb04ee00cc03e862b0cae08f21e3c03103ea22d43b188bd0ebe22a427482bf1e06086454e8c4111721adc3968035020a11f42e0851d0a3e0e2427c861311421a5414383a5042e1efc4574257811a00c41eb8e3f078e35a411f825687af386c77f425783ea095c2ef82190e0239bc3328f3484af095c10c43c79c7e07d42ef828f04323d7c3808a9d0cca145c12b8e6f1e6a0f1c73088ce878f38fc380861b0cca3cd4159823f0b6e0e762cb858e84af22a40848810811b00c4046892b05e60c6433b867b057e195431281ed0191075e5378502819322240f989170566177c77888271c3636fc6208d3d1862196406481d70479023601881f503fe023412b8ed10bf215ec2d485a3173d095e6b482570ca50b4616885f90a4e1a2a046c1ed00620a3c1ce84d5011a0f0e75489a6873b07d4560839b8432310408083871a650e664798ee50d9614fa17fc2ff18810e56723828e84eb09d47b686608717166c2a9437187120b5215fc5750bda167437186f90b6e08bc15f436f8526297a1aec5270afe02ec21e856286972d7c1158a4c834b0d2c4cd81a514ad0d2e117822704622992197c0310682391c408431f92020b9c4c0430b919e27545bd89d2860f0c2c1838172863b0e640458d40862727dc27589b086172acc183c59902da2a42182cdcd00790b962ef8d5e85c3245c274890085b70f8c2ab42d58bbe310431d82e50dae1ac428a42d398e62402153cae511c60d0c422429192020cec4c0428f851e222419e88e2851f0d0419d889e850f0744271426d8d12249a12fc45d1dc6003a10ecca10265083e3b286ac840b177c24382e508ed078e48b8e4f1201060e6cd8aa482e7347c6fe8f4d0b321a3c0db854a80d3347c1f98172806300c40348011003e08040378601109233b40c182050aee1d540f18e3c840b36a403441e3862e12120c1cdb700d103462ef8c8a811b07dc29c840b043101fe732809e80d301a4638803119da18241ce85cd1c2a35a44298f750d8e14140f780990c0201fc7c48a8d0f320d1c04685ff13762edc1bf408d8bce3a7442c83f880ff07bc04c85df108e023403f86ab01a230bc15989ba81a31cec426408d9b8a38f4386862f1dca097a034c08d040a15dc01886010bbe034423c85fb1f2a1eac38086d9062e03cc03481cf03aa3d7c6ae809f11060ed418240d1811a08142bb80310c0203447ca87ce81a302341028577006218040f185e71c7a1ef418b887f1002220427e818301a1078e04682050aee00c430085e71b8a38f40f1870d0e161ef41a286870e7a1b5435a8b0109fa13dc6268c4b07161af40668f9d0c790816018808d03fe3aa4002408d806202342608205041e11e210bc14116de108410b87828433177c1f6420f83a213040a08aad0bf61a6477e84ff041e0d6c4ee420f86d6331c62c41898d3211a40c4420582363dbc58d408d8c0208140e881790062391c1078e3d0c8a0c5c046887b10f21d4c3a884e3043221fc0a08de50d32134c1d689dd02bd08666e287150d9e1c2c4ed85e7196613dc493834b1896143c2198ee0841f391c3008dc50e1a1b542f3820500622afc18b884103e611fc7168537013e268c28b8f4d1bfa12fc61a839c840b00c40f6cf61163d023671e8dc50e1a23840f185bd04da0c4c04688dd013e149c10741e38682206a09ccc3b18ca26bc2fd8205000904d6231848b026a3afc442811e826b118c2458f7d05a21122029c57f0b1d00c60188ced026a014c05580af0a06370a09ac65d0931014e0188c6f022204846388ced03f207bc0218053026a0adc13c8d69027227d46388601108e106c24685e7090104e602b8a410a4a164a09ac295027200c46378ced03f2014c0888c7100860f242468a8d10a60d546b4836b1b4205444ce4087860e0daa029c11100860b2424c84d709410116038806d050900c6029865d026a021c029808908f2078c15c81d1050e04e410c81790bf20984300804505ae023c2718d67006205240f681e106160ebc1c8897105a2162461c41ed86ba))) (q (ReplayFast.packedGroup 6 0x27fc4f28d5f1405004604b80110bf602240e8814109a6150c08b8061075a0622008c03d012e022400686ed002203c407984e901ea04c42f784f701de042406286011aca162c35786d105c62af2062c00d01ea03c427480c5020504263238a02818b13dc2268353018a1bfa081c9ad062e23aa07ac6a113c903be0e88d67021e040414384e90bde13dc6a88d5b068e1ab435786b50d9603bc2878885038d00f604b800d0dda1dbc07980f5007a280c1fd8102807b1dbc07a89e513fe280c27b803d1639041e080810599d2055a069c0d30e3503ce35389f2812f025c044846903ce050426980f316de04f41b3829a81e303c44e64097801a0bcc04b86010d4e1a8426380f501fa001c18b810481eb0c5c07a40979d5a00344f289f31406247c437834309ee044409889cd020e375408489ad157a025c1074111801a280c0038ea90ede044200acea90ca6118c00a8c3d030501a622d8068826309c426189cc8223040c4f9403d8d5e17cc756891f0fe61fc44e68abd09d2130c22e803c820f27cc48f886f139a27fc0848f4b1a9e356a081ceb7135a27944ff844d09ee3c2a04bc5970b3639945004089812e044404484e9020502260838089001a03c2088c089001a1a9a081c097020e022400680f10992040a083c139011104166e287150d9e1c2c35a89db01e21de448285e71d9a13dc27e845d196610cc6268c4b0d7a171414c80cd1f3a185204bc089001a1a9c04b84e901fa07b407840978112025c23c8103801a180471e81311c8e1e9a04bc00d0d4e18040f6813110d61a82044c10702060034756891f116e1df4501809705663e540448991020a38ec618861b047e16dc2cb859d0b1e149c4ff410b878638fa081c103020f00344f984ed09d2003443781ed1399041645b877d152630c2081c00d13e60034756891f116e1df450189e505660d042f784f71abe30c47a189ff047e165c2cd8b99140103f64258ea90c6103d648e89051caa2462078c31711f103261f986c4818b0d1c15781d8812f3e54147408d8ade1674041cda51ea100f6082810b05be37dc0bf870280670d2c1138231149d00c61b7829314a1006e2ec80fc802317842f188f8801b00c4006801b19da07bc72f801f0022080401987a10ffa36ec36a86f70ffe397c2cd85b7055e0112019c01b00621fdc15f87fe8037003463785cd19da00c404c8111010e00cc2b2876f12fe132c04685f918e2026471f8c6f0202173467682c90bbe080466b8e1501063dcc00d8e351d22214c07c83b30a9e18ec3b3845b0d62345c7a0803d15b5021e2e682170cd900ce01882f3001a0b7418c867718de04442e68ced0066021c046c1f90919021e2fc8c71013238fc67681ef18de17342ef8cd71c2a020c7b98e3510a60d1c1ad80f9153a3d7c62085c1010e2a6c65340879c7e177c38389db0bf204041ae80bd1e821b6c04b8acb0c16329c36184f91966168427d87e30d1900ce0068c710062026471f8c6f0222040467681ef0b9a03140fc808d01920f240198d6906aa368412d8086819300343168c6f022231c4660846f006502362ef808c818b38fc0f785df1c2a35a407c808d953a18ec2e385190d6227444ef84828067003467681ef0b9a0b240188033067e21a443a8861057e13dc2f788711e0e17e405188728067003467681ef0b9a0b24018898d132e261c2f782bf09ee264c78385f901462652006c03100661e2403788490f6e0cec0fa800d1cbe02bc05680ab00da01bc0c681d10ca204041e68e690431003601980310fda1ffc3c4806f10921edc19d81f51cbe1d3c276839b0019020e3a482948067020c6b280328107020c72380330112020c0e88031006602344bd86ed12fe0cec2ba89fb13da2b7c274845d155226d46b38101001d0236018803301060a3c2ba80310bbe27ec4f681ed0bde25fc56f84e9040a14c412f4083806600c42ef80831f2a35a4046824b1622194c1a18e3f12fe181c31d810903ea15d433986b115be3a52046c083006600c41eb808d1da217e43b7408d806207d46b4823f0bbe1dbc1688e3f0c0e15d411b866704e622f2044c65d0edd020e0198031054e020c2ba89fa810707d42ef876f12f62c4427686070ce60b9c084800712fd01f639a8cb2806700c403e80331256245c15f89250106022448081d1011a045c10b890d0bde13dc0648f07013e0e64293808f1ace14a47a680c50321032627482bf124a07bc11786ff088e1134479808f0de60b5c6b385290322027c062c24d01e200a2046ce4f022e085a044c0f50111020e018807d1256245c01982f3063219e434e80831f2a35a4660890d047e027c2f784f70a36166c2b68ddd1c123aba041c03100fa209c778892b00660afc49288e3054e30fc37b8083011a08bc7af8c41013e05c46a1408d922e16dc094859b11e605c404f4083806201f4778892b104e245c4718c3f0dee0a9c01982bf124a17e404182af045e0a5454e82ff0a2e134440240838b6e04a42cb859b11e6027c56a846c80fb01f4723803300fa1bb40e88031010639a40478d6703ea040406284e9131a3dec6e086710a361b6404689f8818b260418f8dc10ce2146c36c89d3011b14ec1c38d40810700cc03e86ed00620744041899703ea0cec62082191d422a1a041c03103a2020c171833b0522263415f8993011a13dc32e8986811b) (q (ReplayFast.packedGroup 6 0x8f418e81ec811704e470b81d880d3015c0c6813904c201a40ad81670a9901a60c6813904c207340c887e5001a04940b7825105960d5c5998e0680af07640c6813904c239a40ad8057039604e411e82410c0a022c37886830fa601a2045c23d039604e413085a7041e0c2a034c00d0191015e0c68e6908ae01a472f818d1cd204e4130816d02b60c7402b8dfd0b2e072c0c2800d010901a60c68e6902da022c03880691bfa0c7402b408b82da3d347a085d50bae173c037831d014501a62cb818d1cd20fcc09c826102b6072c1608c3518b609640f48069143605a42e881bd0612061404540699cd204e40fb818901e601a42f680d080070acc0f98575000504e600681e7034206340e983f318ba396409c843b011e35040b682051e9a093410380470722071a103c3f31a22317404782b51cfa2a141c78410840b175c2e7852f0b0e119c16b4139811e35040b683f31bfa2b542c885d50bae173c12485990272119c14441d38c0a074c01c80c90be208f410381cb069208140b18caf0d061cd46a2826e841f13a44fd4207831a05bc102c18d03ce06840e885b283a7229c0c681e703b2059c0e941a18342003401c880e83db09740ee8f8883cf39a400687e083b3273427489f283972604274898c838f0f246358028834322a427488b482db05b4238859882b7056c0924191832225f44ba419189d220ea0c6c00d0c62020471f41858be218141a4860b0e5a19fc3e98ab5195d04e662e838f09bd03ce006896b01e6064208acaa7097a1c6a079c9ff001a25ac2f88115132603cc3fb8a070ad604e40f78185068e2edc6988a050a020e020c2c56b022a264c16580f31a1a342450285a3047e154a09cc115188a264a08ac9ff0bbe00344b5811513a227dc09c8871067e068209cc9ff022a27440e384630bbe00344b58099124a0cec1948707031a0c4a08ac0f3038e27fc006896b0fee11cc09c892513ee17c41a484e9140e1dbc0c2887118aa07bc0fd811503f20f24183411593623864226866b0b2e2b5466185b500ea04520c2c4e9069217c42ef833f0f0e2ef438081cb194e1cb42cb86d90d0613d43e98185047e26c43b48f7e83971cd4303860b0c1a13bc2cb84f5030a26c20e3c00d140e27fc502896b0ede15ec2d185a90be20d246a28bf7176e1cc43bf861b044a2f0a0d0c4ed06521c1a079c0f302720264492419186222492079c0f310e227dc27688b913a2178450382b3068a27fc3b781f304c62a745028517021d03ce07989250273003462440f382720c4c4fb88b901e63d4c4c940f3801a25ac19e89ff0bbe07cc121870113d21b64443876f01e504e64fb88b9001a25ac0c8813902b6264c19e81a10bbe27fa0d0c5f104860d246538f9113d106464fb84e913a204e4231818d9a2a0c1a09cc8b9001a25ac50281251326168c2f8813883131e842bf402f805600bc51b4183862e23120bfc3111b1105960d181a081d3193c32480e902c905ce0b9877d03ea22220b9c77d116d05661eb8e1b104d04f61a4832682733dac1a48cbc826723cc1888942826308b411d8a66825b3e4c449411783be378207ec3af013503ce6ae8e190a7503264a884e912c1022e042808b12dd031620183348117224c09280fd127102164b7808512c2022c274839712a1022e064883702b624e40458893067a25a40f980c512c202141c381170b7a1c5c68f872d0b8234b2045c0c512c202141c380c9106e25a41f987a918ba111c6ec896b1c4603fc4a884e9022e286c1fe4085819220dc1f98f1502b625846a080850116314c3d480ff018a2544274811714360c1c2938252819325bc4b4896107e603cc0bc80c5022e04e42cc8d1f025a13d41c38131026608fc658896b0a4e33dc0b985f70192093c1988f12819316640b187a912720fbc0648c370026123c46841398bbe03cc36c86d70e02237c19f8893051624e2098c59312d2149c4b5821d1d1104b62cc8d1f036e13d41f987a91e66314c6a08969088e035c05d8e230f4625aa08bc46308d225444ab84f70986249c1368733070e1b3c10341118aea25a2087c34501e204260968c3081fb0cf44b6859b048203f44a189690a82040e275896081fb25b4120859b067a2584081895109d203f2081c96112da30ec4b489570b4e1ba43ce40fd8a8225a207ac5e306861c02079c4ed12c103c61a2808281df11742f684e909ee130c493826d04d61cb439787330d5e1ae43678d5b0946144401a86fd07420c0a062c5970b3616744b68e6512d5025e1888960811312bc2598c3c810f12c42568c3c807b149c2c78d8504f22ccc0ff4011888a18d2006c0890cba021c6378101013231c4008800d007902260438c6f020202646388011003e00342b8803d9cbe1f743e587f5007a13f2043c011001a1dec18b87f4807b1d1c2788db70f95004601e8087002100f60068011007a31bc0808099011209c463886310b9a33b42c686011c2a35a44058e3c811327944e685ef08ba27cc2ac8abd026213dc1a386ad1cf21f2201ec01118e2004404c8c6f0202003407e803d06fa1dbc04485e904e2180c386870b0d5e276c36086af10aa025c78789e302b2031466089e0818b06a44c24097937e26dc7a589ca811327cc4ff8abd13ca280c20386ac807b003407e809919da173470a8d6910160df43b7803d0bd209c465b403d93e6) (ReplayFast.packedGroup 6 0x33cc05d406b8242133c00f8ed318760f7c03584b702be1cfc1d4406b824211842258203099e0224207401f899e0ef400f81af1251007e03583bd187611842258eb90726003400f80bf010e208a05fc46108961b7200fc01f015a0d8469b820280d70ef41dd83b5001a01ac00f80ad04461bd2035c00d187631941d8806b00ee11842258255187611842258c6500f3092c5524077990a358c67d83db050101ae1de84cf0319019e536850d149d011e023803b07b101760c7806302d60d82000c00105d60bc42ec85d302a22b9c1b5405583b6159a028c0af09960042026c2ed02ae0b3c254404b809608a41158a3c809728ec11a8aec805b3614599825a801f003c53b822b1749003e114836c8017224401c8892800f0cfc27684f70bde124c00383fb089a003c067859d0b3e16840258dd5194e06a4383871d0486319c1a686b70cfa192c35281c31a0e002c0168163064605f403380bf0812116c1f184e6805b13dc2768007089a124c2f7833f07f6003c067859f0b42012c6ea8ca70486319c1a687070cfa1c7435281c31a0e1674325800b009a06a435b817906360144204840d030e0f8c01681c901ca129c06b845b19e2139a028c4f709da001c22684930bde0cfc1fd800f019e167c2d0804b1baa329c1218c67069a1c1c33e871d0d4a070c683859d0c96002c02681a90d6e18ec0bc831b00ee01e4700805d00a2015403580bf092e035c6788a49077e2d2206bcb07077e290a05fc4a706ea185a035c4f70b4216742f785cb058a129c0e48681061d015622f82c701d9013619f81790636013403c817d16a633c458780518c6e185432f800901d60914195404d87f61034561802d19ea2a22005c3fb02f20c6c24987250d1e0134281843f088601440be840d070e00b40e4800b19ea2a02028c05100aa33c45a7864d168d0156585864d1609014624e8615168e038c0bb404d87f60cfc0db81bb00a22b6402680e50c2a061c00480eb00f21842028c17902f605f40338acd01262a52025c33f000e0fec22680cf0b42167c24985ef09ee13b4007804b0e4a02fc0e181c100a23d542818a21036e06ec1a48a1500ce284a028c43f088628ac512806b00a20dcc02a40bf8926012c00383fb0e4a0cfc22680cf0b3e16742f784f709da003c50b81b1087e110c51580bf1449012e19f800707f6113406785a10b3e167424985ef09ee13b40078a2f0096286406f8437086a289c51680bf86e6332c382404b838607040258437086a289c516837300d60a8a025c4591b26036c06b8a1d1416283c02580bf0c463652067c4ed09ee17bc24989271e86314439887330c361b3c2dc8513019e28cc517843b08b2036c11c8a0a819f05e4392868f1462111428181b7142a05ec0be8a1101262832007c57d0b363d0c0078725116228c2007ca330b5a28ba003c0cf01de001c19f816d09da05e418d84f70bde0fbc72c80ff0bbe329c7a18243068e166c007896d026a004c0f0400f89da0cfc07f85df09ee17bc7a1859b048603bc0b687fb001e274a07fc0ef067e05b427684f70bde03fc500837d1e8903fe7548006819f033c19f816d01e503be00380cf067e05b407984ed09ee17bc73280ff0b2e0df47a140cf800e0cfc0b684ed02f20c6c2ce8f4b05ca1cb4399867f0d5e1b3c07781a1139a135406741a19e961cb4357867f09da0cfc172859d0e661b3c077853d000e05b40bc831b09ee124c2d48a011d8e357c51983ef077228a41d0891b0d3e1a4c1c68a23072e2732003c33f02da1f0427689ad0bbe0b9412180f31286003c00389a082db13b40b6886a81df0cfc27684f70986117407784830b6214420c8c27f1939060e006818312ad06360e78e8e830b118c63b837880eb39ac03a40c7818e24aa032c065147105b6263862682d3009c1d5415b8a4e2a42098c13114fe08ac5d9413d889a2982093c917001a231a087c00d062225ba084c4eb04c9040e30c8c83050501d6201833280d3166c0344021801a25a400688d10212224c00688d1020624e469882cb00ea1194280896d106e31844a884f1020231140f782ef0042250c1c882bc8043387418286d308ba276c36f8957004235ac0794103801a01d441b833f01322544278810312860e244b7857501a1040e006896f001a20dc278833f0bbe1ea415f857501e61c042c1817112d901d60068c5503de25bc2ba807502ce040c4a14075827a25bc08c816703a2250c4b081950712113403a8cc282130034130812712de0afc131857501e625b4293810f106e04646988939067a0422087c26312da15d415981f30bbe043a093c00d12c2000c2768127106d04f604c895082130acc0f985df0212020a012c2c3067a00946e741398b3a03ca012c5bf0049049616d809e824732c414240cd8afe0c32007c5ef09ee117426185e11d76003c388871d1e86329c0cd80cd0d76109c14c80e5094903462ef8c410e3a157c0f786b31b95032615f8968818703040618b68818f003446440a386fe2b7204bc00d098a271a012c241058604f2011c097122d0076012801d004610a202ec04b0c420172016c04b018e1884016805c813b20340f1408b8a1a32ac02e40698a36023c379844704e9000e001800d062a00e44534057801a027416c400380ae0b8472c8e6904de01a418d813904c2063404580f30a52076409180031f0e)))) (q (q (ReplayFast.packedGroup 6 0x26c2ae82ed074e055458b8b15033a10bc2848064803f002c00482f9045208b400f802906ca2bda014c01f0016008c0048211045208b418a8029133a053c0a5812717d22da4079850d0a120a1453c8bed0c7e200a014c365003f002c011800905ea08a4116831502ca04c45ec814b028e09fc5b68ad31572065404240098012016c11d899d003e0da45b2401f8012016c00f8131001608ec0b2899d158a066c01480a701aa0ae4558802b006a015c68485fd02f205f44ec40578012016c562899d00520ae40ff40359b0600b40ff40298012016c4ce8ac504763bd401a826104fe00a455840358012016c4ce8ac51dea00d415d404983fa050a01ac00b062a002402d899d003e08ec15089c900922b1401a80a10e922e840b28023001a015c2e78e4d1a52168c176847b1855015e02b85910b1e0e0c0ff8f870baa148c17640579a52168c17680130f25012615085d71cee39342d140359a1207fa014c0090056016c00f81310336002c11d8165158a380403d8acf02f205f40218b2919e2342425c8430803f002402d80568033166c37d400980d229cc0058315001a00640648b6500120bc41758c4518aa1e340a3815502ca2bcc5df832d133e2ca45e0849b0a1213343a64009819200640348a7300160184014810102320ba40a381651e422bcc0d18365001201b40498c9b04fa0e041c8801f06720fba00fc2bd10b900265b28bad019606640058315013200345588035165201bc00f885d19620c6c2018ba1083e0a341338e8700ca22a46cc86431aa200240974035833205f407481c4805303240348b6500160c5400c80231a622b3c0148ab1032a03040c08875108a0d245d983651eae021a014c0c900d229cc02f802903220daa014c01900160c540348a730026017c17682cd00da00a42eb85d31a620324011800d06ca2eb401a81b506c20ab42ad8bc30b6a168a01acacf16ca2ca40c7804919ea00d41c88bb4819300640348a7300160c54030800d039e05440a582ed1a6205942e985d7113a0d841ed82ad0ab62f0c2c785a2810f0bb4567832d021a2ca2042c181104d006600c800b062a03cc01180c7057e247a00cc0230016031c18a878900d229cc02f80610be2247c03b8019172e080c0ef81dd010a0d1c5db809f173216942cb8453074e19ac5b28bc10a16049a042c00b062a2ecc19980818692035a03bc4d31e6e0ed42b084ca803301a4005802314e60c540f780190f1a2d94006836502ca051c0d9818f159e2ca40bd882680d3008c0348d650ede01dc005831500be004c04c8e5f0c52132c1768f370202051c0aa8adf15de2a7a03bc00b062a017c0098e5f0aea15bc079862909960bb479b8101028e055404c8af115de1562034c00b00ae04c417b8a3b133a2b1472f806900ee04fc3b780799e0a0ed41d1855c80ef002c17b8a3b062a00340d98e21148e3614531832512f501a60118d6480af0d944ce4039934a26846a889aa8043127c58940198dea1e3400583630296059411980188017008c0108057001a002c04c80391062259c3cb81670af224fc377895902123712005c0570132000c0068023004205e404085dd0dde259c2bc8dc50e1a1c3c46f800b00d201dc4b28e7503520d1c49982ef158d01de38589db001a008c010808112b21e6c0b889631d123d2c27a8f8b12a901a60bc80810dde3714389861b0e1a256400185dd127e11347c185c303523a642cb894112660c344b1402d988a00b46844057801a008c02b88d080470c5c16e80cf01da0034011831100ee25b42cd80db112625a40fa857505620c8407a844d106e01a44a1407785ba003401182dd0622033c00680c900ee25a4188800d01b6224c2ba8087010a1614075407781da0b740678311001a036c44980770192149c11f8619049e3cdc49c8183000e20dc0e88079068e0dac13d8a8502c630da03cc0790e4d032616e80cf0622003406480f280ef0c4400689690aca0c4400680db11261ea42bd8527010e075415c836b190a021403b80eb868620da043c311001a036c4498085001a1ea416e8343067620dc04380d6810b03b4188800d01d602144a88371128503362bf80cd04162e6206dc00d062225bc06d80ed81d6000a06dc00d062204442f182b3068207c4618823f0c761b5c16e80830b2e036c2c785171b7225a206dc0db12d903ae188800d0bc63aa426a86ed0f861f344b48d39106e0e1c0fa810106861c5c780863a803b0744209401380260072072cd55012a35440df812b020d038e2fb813b028200a471983b711fa0e9c25a40df98de34c46424071854a01c41f4868481b73d7c60940d7801a24e418888e281a3003409940cf821e031a05fc17f030502ee2f88e56811321d42cd8872810f093c29380cd00ee1baa03ec33f01a101e6341807c80ef1104127845480e701c403980ad015e3a32035c5f11331007e091836a802b15a414140058f860014230844b04d2044c0ad8653000a319461d824d15aa164c1fa80150bee0452002cc65099e0614002839308c2112c0ba400598ca133c61d800d003e1f7c0358005113a01da002c06b04d204846328c3b000a00346d3839308c2112c6328c3b00f2047a035c46100d617dc61e865280d715ec13484cf003e1f7c1c984610896319461d812104063b4c0ee806b00c233d40a384b71e7e021c14f8284810f) (q (ReplayFast.packedGroup 6 0x1404c8009068e3b0c016800d00160c540f581ef000a0d1c0048565153e156401c801f176e028a00fc00b062a00340f581ef000a0d1c0048565052e113400f82af045227c41e98bb8805b159426083d507a20a5c54f8559007211340d3801f8dfe2edc54d40199a6e006428080108033001469b8013188a34c402184cb00122ccc00c80a905960d5c00f85490f8e331200fcc451a62010c529401986b2100c2bf83f50b29003e2cd8dae800b003c00280090cb615ea007c00500120064015801f0f0a0dac00781511a62006c176400f800a002c02582f905ee003a015c11903a2041200fc00b000a0c54004800d03d6006400f834f055e15ec01680298132004c2b28d2b0052040417681050bb2073c0d58a8c80530d241be8a9f0ab200a42cb859b1536149c6fe8039005613dc09e833f10c100ae0018869012e2b2c03e40298692000c5de8daf10b621a46b08860803f0abc04c80130aca13d4347801f1b220adc2bd837d005a00a401581cf036213643f480af0886014400885d3070a0bb41e5810113de00d44c5402b81320df42bd80130aca041472c8101002211bc29486c507ee00d40158986806b000c1a48a9f194e183c19f8088805726044c58991132a1c8c4bc4029823231540e88191032900660058315000a00242b28023017e031c09384f7069e00640e8836b055e007c15b802901ae30b4398861b025203442d9808f09b60e3c20c402982de0cdc4848a848033002c18a8023017e049c27b80c70aca209c778800711c600643c281930a0610fc014888902b20244159875d089a0342014c00b062a008c0638827000e238c27b85650f66027c7a3859b0e620ac448f4019818e0abc00f87b3013e00647a3401f8052075a008cd91080a07e4214400f94ce08d45d14005801215ec015800b062a001400f812b0012159400787ff0be202640018a03007634c417882ed006a265c0f785d90bae04fc2a283490b2e182c39686d50b7a36ec45e8a0900222cb40c4403b81322a3c00185f10ffe04ac0a2811d02320dac2658875005a00d44cb854506920cfc013c5971b5d003e015800b062a001400f80090aca003404c800306fa003c0a2811d02320dac0168dad099617c401385450b2e00ec07c8083025a36ba01dc01108d600ea013c11d001a36b42658149028a051c0a182130e9200ec01383af0ac602c476f403b823a0e04202400f800a0bc401d800f03a23bb413f836a801f00ac00282ed0bae00346988dad05e200ec0fd8401075e158c2ec81df003e33c401f836b001e004609f84d3085a0044767403f801a36b40d681d5029a050c2bf8ecf0dce108c1f780d28077002c2f8800505da175c2ec83151a620bc404c837d0006007c0068c9d007e3bb467880f9007606b40a681431d9e151427a804080770bc464e805f05da1764006804d09c100ae00f85d1005e17dc015403593da265c04c834913f602544ea402f8af60022002c01f001200142e8802b0bee15ea015c00d0366003e0a181bb09c10016011800b024e007c0958315001a1e2400281b3028602fc05280b7037613dc70984e1013a116c2ec8761018a0202002c00b004600ac0028de3062a2404269813f0be21e2400f8009001a11a401a842d06d6052c0e881a513e200bc61e811706f6035c23385db09ea0b0c1a4800f0a2e11d41f2403588d20ec427f84b4805f11a40058023027e0c543c4802b085a0dac0ea8cd9048e0052015c00b004600242b28315005e00ac01a8889018e0abc756812700660564778813d0106023406885970b3601fc079403380160c540b1816f18ca035c14780030b0100ae01784d3005e00d409f8a6f00160c5401185f1018e007c004856503fe05cc48f802b04560bd452d8bb701b2017c04f8ceb07ce28fa015c00b062a008c5c98b8f06a20d24471833707ce242409380bd01b203740708aab00ce00cc5c8802b011500d61b5814b03fe0692017c01f001a050c014c7490f09007e07b813b026e03ec546400980160c540068009045a08a4113821105ea007c014802f02ca04c45ec803b028e03643a480a105760a840798e7700ee0bb4024402f801208b4113800b05ea007c01482f9045200bc4ce8af7028e1c7c004822d0452002c17c802f15ee089c17a801f0052267401d8211062a003469780f319ca01da017c009045a002c00f82f9042208ac18a800d053e1d2453780a106c60aec5aa80bd01aa03845228a35005e00d4615402f801208ac1168a55004628dc0178181008a292c0cb80e6808b0024116822b1516295400582f9148a0834027800d036603dc254816114b23e04255819d084a0192014c78d0dea2e6c14f8c7a803f002c00482f905ea084411382fb045a0c54011800d003e1e3437a8b9b15d6051c06c81b905e2031c0798789019a0d7c48f401f84c2002c00482f905ea08a41168023001a007c13c827d133a2f6457b8ab70296051c0618ad1021a32c459e401f8016002417a8211045a0c54006801f03f607e401481650262051c6d682ed01e603f4214402983f207ec005800904220c540148365133a051c06f82ed01e60114180814f01c500d603c80f2805307e40fd800b00120be4114822d001a2bdc13f82b9152e00a40558d371ac500a6005800904220c54116822b05f22914079822915ee0d8c571820d009e003421483af1612) (ReplayFast.packedGroup 5 0x1430c81d1104e2ef44718015068e320c1b18daf0506056200ac00b062a008c0e888270006378c063800d000a186419985d90ba629c46b28015001f03c4444400980160c540118de3018e003400286191c561dfc110821f01e60dac05380b903ca16740e880750006209c5de80d6800b002c00c83150046003c2f880c7000a0d1c0048565001a049c013801f00520344226845100d619ac079809f0b2e0c344448037056605647568d3c80533aa4007402780460064005800f08c60c546938ef0803f00640058023001e0c5406b801f065238c448f401f801e002c00c8315001a0a9c0e880b2801f008c00c81270016009c0638005068e00242b283150be2003c068844d00d61144335809f01e6165c2938544801f009c234800b00320c5401185f1018e003c2728d490b320f8c27a809f0b3639446ee400f804e3794234800b00320c5401185f10006378c3c480c7000a0d1c0068cb1003e100c0cf816f1ada027c0ac800e803f00140068cb1005200640138009003e378c6b1802b0f4a00ca015cd4719e20412014c0271bca11a400c800b062a008c0018789018e00141a381d103aa100c06b82a70052058c67880bb16de04e2014c4e50b320492013c00300460064093800b000a0d1c0048315001a02fc04e81eb120213dc0724019803200ba00fc4d3037206bc3ef83c502bd0066002800d0032007c293802709a60ed42a287df0e41009e00f8527000a003400c8c85002600246978027020a0bb417881af0ba60d8405682ad019a062c4c74027800a003400c889d0012002c18a8f55002634bc01581eb003e02641a3856502022a7c01a83d5004e0abc01480310c1e165c01e4027801200d41e583c100160c541ea8005003202641a3811d001a000c0098d2f005607ac00f852706fa0694039802d01f2009c5294035800a006404c800d003e149c44e8c85006a00e44f88071128a1f5c0d780528073002c18a8009000a006404c83470202156408e800d0006004c697802b003e149c1be8565078a0f3c039816913ce0e7c00881ef03ba03e43688a9d0e5a1da201ac009000a006408e800d003e149c642829f13ae0f3c15d83c50f4200b60b48010803f006400680050ee6004c0168545003e175c680402d801a001400583150032227404c801300120d1c2b281eb1a5e3d54015885d00b20bb4175810103de00b454f401f876a10ac53a80ad06c1006600583151ea6002400c8005003e00342b28347059631140f78d310202010c04c80130216271454c81eb005b15645db89eb13f235444e9401f9a6e0044294800d00160c541658d3700223d8c0f580191a62040462281ef1ea6))) (q (ReplayFast.packedGroup 4 0xb0c1a480bf1966001c39788270cea0bf40958018801f0024002800d001e074408d8c65004a0dac02e80630286006626a801c801f002c18a8023018e003400286191de2209c007801f00320a0c02a8284803f166c2ce809f173203ca00cc023018e002c18a8889056600340028ef1104e003c50f8d6501e1003e06386190b2e0aac24f8d651d5a0a0c0074015800a003465c81e50a560abc00583150046031c09380090c320ccc3b58347017e32cc398861b1d5203446b2812880130024011800b062a1e2400a8019039e07542bf801e80330054004800b062a008c2f880c7001a001430c8025093e00641a3801f0b2e182c3988d650c361e7c7a88888803f002400a800d000a18645cc4019801200340028025093e086c0f280150a4e18641b58333055e0e7400583150046035c1a48003024e17c46f180c7001a001430c8c4f177a36bc2268827003e0a3a00ac005002a0064012c2a9053a0daa00cc0150046002c0638315013e166c00181270be2378c00680050c32127c10d81e500320dac19982af01ae0d245de8025189e209c444844d003f0b5c06840198046002c063809f0b36000c2f883470c161cc430d8019055e35942db401980160c5401180c7000a0034081888904c6247a00ac0230016031c18a809f0b36000c2f88de3001a) (q (ReplayFast.packedGroup 3 0x4400482a90c32342404c837d004a000c0e880f90e0e276c1558b991506085421480190bb206fc05a80010136159400b815d008e3b3c22384f51a7a319c15983771165005e269801a802b001c006800515ea0074178800f004a186400481d1002e005464e401d8032174c2ec8007001a001457a800f004a074415486191a12085405a80ad1606054c0a283af0976006a00cc007001a001457a800f015a085430c8009004a074417582ed023a2c0c10080158a52034a007c007000a00340104009800e00140068c8113fa32e2003c0050412002c18a8023001a002409380c70be2003c7158cb9002a14ac0f280d70ed6) (ReplayFast.packedGroup 1 0x340028619000e2bd400780b50552009468481d1003200041da801a8003002c18a8007001a001457a801d05e2004c00780ad002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21757 : (runProg 6 (evenMask 217) (s21757,get4 s21757 0) p21757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21757 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4921,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5858 u114 114) u124 124),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1928,Z7809,Z1928,Z1928⟩,(R u28 Z3091 28)⟩,⟨⟨Z271,(R Z5201 u112 112),Z271,Z271⟩,⟨(R Z1123 u94 94),Z6864,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2157,Z3594⟩,⟨⟨Z440,(R Z5380 u124 124),Z440,Z440⟩,⟨Z1379,Z7267,Z1379,Z1379⟩,(R u109 Z2440 109),Z3833⟩,⟨⟨Z663,(R Z5549 u124 124),Z663,Z663⟩,⟨(R u65 Z1703 65),Z7481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2740 u54 54) u61 61),Z4298⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4947,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z968 u84 84),Z6581,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),Z7838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R Z5266 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z6931,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2207,Z3670⟩,⟨⟨(R u76 Z482 76),Z5408,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1458,Z7304,Z1458,Z1458⟩,(R u57 Z2518 57),Z3876⟩,⟨⟨(R u7 Z719 7),(R Z5715 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,Z7576,Z1779,Z1779⟩,(R u63 Z2834 63),Z4356⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4975,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,Z6760,Z1032,Z1032⟩,(R u71 Z2019 71),Z3424⟩,⟨⟨(R u7 Z336 7),Z5316,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z7027,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2242,Z3752⟩,⟨⟨(R u76 Z529 76),Z5460,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 Z1518 62),Z7372,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2632,Z4080⟩,⟨⟨Z762,(R Z5769 u112 112),Z762,Z762⟩,⟨(R u100 Z1852 100),Z7630,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u57 Z2939 57),(R Z4547 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5027 u124 124),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1076,Z6804,Z1076,Z1076⟩,(R u121 Z2112 121),Z3525⟩,⟨⟨(R u71 Z370 71),(R Z5337 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1299 28),Z7199,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),Z3786⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5492 u112 112) u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1605 u127 127),Z7412,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2664,(R Z4246 u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5803 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1870 100),Z7717,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4610 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4927,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R (R Z5869 u120 120) u124 124),Z917,Z917⟩,⟨(R Z1948 u54 54),Z7821,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z290,(R Z5206 u124 124),Z290,Z290⟩,⟨(R (R Z1128 u94 94) u118 118),Z6875,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2183 u110 110) u122 122),Z3611⟩,⟨⟨Z459,Z5386,Z459,Z459⟩,⟨(R Z1389 u92 92),Z7276,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2461,Z3854⟩,⟨⟨Z680,(R Z5567 u112 112),Z680,Z680⟩,⟨Z1729,Z7487,Z1729,Z1729⟩,Z2761,(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4952,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z6649,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u7 Z1990 7),Z7847,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373⟩,⟨⟨(R u71 Z322 71),(R Z5275 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z6945,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2222,Z3690⟩,⟨⟨Z491,(R Z5413 u124 124),Z491,Z491⟩,⟨(R Z1470 u61 61),Z7330,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u121 Z2547 121),Z3880⟩,⟨⟨(R u7 Z725 7),(R (R Z5735 u112 112) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u36 36),Z7584,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2872 u120 120) u127 127),(R Z4364 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5005 u112 112),Z88,Z88⟩,⟨Z1053,Z6776,Z1053,Z1053⟩,Z2032,Z3443⟩,⟨⟨(R u7 Z341 7),(R Z5321 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z7032,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2254,Z3758⟩,⟨⟨(R u76 Z576 76),(R Z5467 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1566 63),Z7380,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2644,Z4108⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5774 u114 114),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1857 100),Z7668,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2946 57),(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5040 u112 112) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1081,Z6810,Z1081,Z1081⟩,(R u121 (R u109 Z2121 109) 121),Z3550⟩,⟨⟨(R u1 Z398 1),(R Z5366 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z7206,Z1322,Z1322⟩,(R u62 Z2360 62),Z3803⟩,⟨⟨(R u109 Z629 109),(R (R Z5497 u114 114) u124 124),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z7442,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2668,Z4256⟩,⟨⟨(R u65 Z854 65),(R Z5809 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u45 45),Z7728,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z3020 57),(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4935 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),Z6149,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1954,Z7826,Z1954,Z1954⟩,Z3317⟩,⟨⟨Z294,(R Z5216 u114 114),Z294,Z294⟩,⟨(R u7 Z1139 7),Z6909,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2188 u110 110) u122 122),Z3633⟩,⟨⟨(R u76 Z469 76),(R Z5398 u112 112),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7285,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R Z2477 u64 64),Z3861⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5575 u114 114) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u100 Z1739 100),Z7496,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2769 u118 118) u125 125),Z4334⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4960 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 (R u20 Z984 20) 28),Z6685,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R u7 Z1996 7),Z3384⟩,⟨⟨(R u71 Z327 71),(R (R Z5292 u112 112) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1189 20),Z6969,(R u20 Z1189 20),(R u20 Z1189 20)⟩,Z2232,Z3710⟩,⟨⟨(R Z517 u12 12),(R Z5424 u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1490,Z7340,Z1490,Z1490⟩,Z2563,Z3884⟩,⟨⟨(R u71 Z740 71),(R Z5745 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1796 100),Z7602,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2884,(R Z4413 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,Z6782,Z1060,Z1060⟩,Z2050,Z3471⟩,⟨⟨(R u71 Z361 71),(R Z5325 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),Z7126,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u76 Z2272 76),Z3763⟩,⟨⟨(R u76 Z583 76),(R Z5471 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u63 Z1572 63),Z7388,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2652,Z4189⟩,⟨⟨(R u96 (R u76 Z796 76) 96),(R Z5781 u124 124),(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u100 Z1861 100),Z7678,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u121 Z2956 121),(R Z4581 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5049 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1093,Z6815,Z1093,Z1093⟩,(R u121 (R u109 Z2128 109) 121),Z3568⟩,⟨⟨(R u65 Z418 65),(R Z5370 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7224,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u62 Z2367 62),Z3809⟩,⟨⟨(R u109 Z638 109),Z5532,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1666 1),Z7463,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u20 Z2675 20),Z4276⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5840 u112 112) u114 114) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1903,Z7789,Z1903,Z1903⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4685 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4942,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z6337,Z961,Z961⟩,⟨(R (R Z1974 u110 110) u118 118),Z7832,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3333⟩,⟨⟨(R u7 Z305 7),(R Z5228 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z6920,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2194,Z3647⟩,⟨⟨(R u76 Z478 76),(R Z5403 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),Z7292,(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,(R u57 Z2509 57),Z3868⟩,⟨⟨(R u7 Z710 7),Z5708,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1751 100),Z7520,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2826,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4968,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z989 20),Z6749,(R u20 Z989 20),(R u20 Z989 20)⟩,(R u71 Z2012 71),Z3390⟩,⟨⟨(R u71 Z332 71),(R Z5305 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1222 96),Z7007,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2238,Z3719⟩,⟨⟨(R u76 Z522 76),(R Z5429 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7348,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2585 u54 54),Z3958⟩,⟨⟨(R u71 Z748 71),Z5757,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1817,Z7623,Z1817,Z1817⟩,(R (R Z2902 u54 54) u64 64),(R Z4532 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5017,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1070,Z6795,Z1070,Z1070⟩,(R (R Z2080 u112 112) u120 120),Z3509⟩,⟨⟨(R u71 Z366 71),(R Z5333 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z7183,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 Z2334 109),Z3780⟩,⟨⟨(R u76 Z594 76),(R (R Z5488 u112 112) u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 Z1582 96),Z7393,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2660,Z4200⟩,⟨⟨(R u1 Z828 1),(R Z5798 u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1866 100),Z7703,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2963 121),(R Z4594 u112 112)⟩⟩,⟨⟨⟨Z267,Z5194,Z267,Z267⟩,⟨Z1103,Z6835,Z1103,Z1103⟩,Z2147,Z3582⟩,⟨⟨(R u65 Z427 65),(R Z5376 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),Z7261,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u63 Z2409 63),Z3828⟩,⟨⟨Z652,(R Z5540 u124 124),Z652,Z652⟩,⟨(R u65 Z1692 65),Z7473,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u20 Z2684 20),(R Z4291 u114 114)⟩,⟨⟨Z895,(R (R Z5848 u112 112) u124 124),Z895,Z895⟩,⟨Z1920,Z7798,Z1920,Z1920⟩,(R u121 Z3059 121),(R Z4712 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4922,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R (R Z5860 u114 114) u120 120) u124 124),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1931,Z7811,Z1931,Z1931⟩,(R Z3092 u64 64)⟩,⟨⟨Z287,(R Z5202 u114 114),Z287,Z287⟩,⟨(R (R Z1124 u94 94) u118 118),Z6865,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2159,Z3596⟩,⟨⟨Z446,(R Z5383 u112 112),Z446,Z446⟩,⟨Z1384,Z7270,Z1384,Z1384⟩,(R (R Z2452 u112 112) u127 127),Z3835⟩,⟨⟨Z664,(R Z5552 u112 112),Z664,Z664⟩,⟨(R u65 Z1704 65),Z7482,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2741 u54 54) u61 61),Z4299⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4948,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z6625,Z969,Z969⟩,⟨(R u7 Z1984 7),Z7839,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353⟩,⟨⟨(R u71 Z319 71),Z5268,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z6938,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2210,Z3672⟩,⟨⟨Z483,(R Z5409 u120 120),Z483,Z483⟩,⟨Z1459,Z7305,Z1459,Z1459⟩,(R u57 Z2521 57),Z3877⟩,⟨⟨(R u7 Z720 7),(R Z5718 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),Z7579,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 Z2836 63),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4976 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z6761,Z1044,Z1044⟩,(R u71 Z2021 71),Z3425⟩,⟨⟨(R u7 Z337 7),Z5317,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z7028,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2243,Z3753⟩,⟨⟨Z545,(R Z5462 u124 124),Z545,Z545⟩,⟨(R u62 Z1519 62),Z7376,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2634,Z4086⟩,⟨⟨Z773,(R Z5770 u112 112),Z773,Z773⟩,⟨(R u100 Z1853 100),Z7632,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2940 57),Z4554⟩⟩,⟨⟨⟨Z194,(R (R Z5036 u112 112) u114 114),Z194,Z194⟩,⟨Z1077,Z6806,Z1077,Z1077⟩,(R u121 (R u109 Z2115 109) 121),Z3528⟩,⟨⟨Z387,(R Z5338 u124 124),Z387,Z387⟩,⟨(R u28 Z1300 28),Z7200,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3787⟩,⟨⟨Z599,(R Z5494 u114 114),Z599,Z599⟩,⟨(R u96 Z1640 96),Z7420,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2665,(R Z4247 u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z5804 u114 114) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z7723,Z1871,Z1871⟩,(R u62 (R u57 Z2972 57) 62),(R Z4613 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4931 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z921 20),Z6017,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1949 u54 54),Z7822,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z291,Z5208,Z291,Z291⟩,⟨Z1129,Z6876,Z1129,Z1129⟩,(R (R Z2185 u110 110) u122 122),Z3613⟩,⟨⟨Z460,(R Z5387 u120 120),Z460,Z460⟩,⟨(R Z1390 u92 92),Z7278,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2463,Z3858⟩,⟨⟨Z683,(R (R Z5569 u112 112) u120 120),Z683,Z683⟩,⟨Z1732,Z7488,Z1732,Z1732⟩,Z2764,Z4316⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4955,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 (R u20 Z978 20) 28),Z6653,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,(R u7 Z1992 7),Z3375⟩,⟨⟨(R u71 Z324 71),(R Z5278 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z6946,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2224,Z3691⟩,⟨⟨Z493,(R (R Z5415 u120 120) u124 124),Z493,Z493⟩,⟨(R Z1472 u61 61),Z7336,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 Z2548 121),Z3881⟩,⟨⟨(R u71 Z733 71),(R (R Z5736 u112 112) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1792 100),Z7585,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R Z2873 u120 120) u127 127),Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5006 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,Z6777,Z1054,Z1054⟩,Z2038,Z3456⟩,⟨⟨(R u7 Z342 7),Z5322,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),Z7033,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2266 u12 12) u36 36),Z3759⟩,⟨⟨(R u76 Z577 76),Z5468,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1568 63),Z7381,(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2646,(R Z4112 u120 120)⟩,⟨⟨(R u76 Z785 76),(R (R Z5776 u114 114) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1858 100),Z7669,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u57 Z2947 57),(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5043 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z6811,Z1082,Z1082⟩,(R u121 Z2123 121),Z3563⟩,⟨⟨(R u1 Z401 1),(R Z5367 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7213,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u62 Z2362 62),Z3805⟩,⟨⟨Z631,(R Z5501 u124 124),Z631,Z631⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7443,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R u20 Z2670 20),Z4260⟩,⟨⟨(R u65 Z856 65),(R Z5812 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1899 109),Z7729,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z3021 57),(R (R Z4666 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4937,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z6213,Z943,Z943⟩,⟨Z1957,Z7827,Z1957,Z1957⟩,Z3319⟩,⟨⟨Z295,(R Z5220 u124 124),Z295,Z295⟩,⟨(R u7 Z1141 7),Z6911,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2189,Z3635⟩,⟨⟨(R u76 Z470 76),(R Z5399 u112 112),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1398 28),Z7287,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2478 u64 64),Z3862⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5579 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1740 100),Z7497,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2770 u118 118) u125 125),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4962,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z985 20) 28),Z6705,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R u7 Z1997 7),Z3385⟩,⟨⟨(R u71 Z329 71),(R Z5294 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1195 20),Z6975,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2234,Z3713⟩,⟨⟨(R Z518 u12 12),(R Z5425 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7341,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2570,Z3885⟩,⟨⟨(R u71 Z742 71),(R Z5748 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1797 100),Z7603,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2888,(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5014 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,Z6790,Z1062,Z1062⟩,(R Z2053 u36 36),Z3472⟩,⟨⟨(R u71 Z362 71),Z5329,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z7143,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u100 (R u76 Z2277 76) 100),Z3775⟩,⟨⟨(R u76 Z585 76),(R Z5474 u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1574 u32 32),Z7389,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2656,Z4191⟩,⟨⟨(R u96 Z798 96),(R Z5784 u124 124),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1863 100),Z7683,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u121 Z2957 121),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5052 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u54 54),Z6816,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2136,Z3570⟩,⟨⟨(R u65 Z421 65),(R Z5371 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z7225,Z1341,Z1341⟩,(R u62 Z2368 62),Z3823⟩,⟨⟨(R u109 Z641 109),Z5533,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1672 1),Z7467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2677,Z4278⟩,⟨⟨(R u20 Z877 20),(R (R (R Z5841 u112 112) u114 114) u124 124),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u109 Z1905 109),Z7792,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u57 Z3032 57),(R (R Z4687 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4943,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z6513,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7833,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3335⟩,⟨⟨(R u7 Z314 7),(R Z5229 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z6925,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2196,Z3651⟩,⟨⟨(R u76 Z479 76),(R Z5404 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,Z7296,Z1447,Z1447⟩,(R u57 Z2512 57),Z3873⟩,⟨⟨(R u7 Z713 7),(R Z5710 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1753 100),Z7537,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2827 63),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4969,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z990 20) 28),Z6751,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,(R u71 Z2013 71),Z3405⟩,⟨⟨(R u71 Z333 71),(R Z5308 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z7017,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2239,Z3722⟩,⟨⟨(R u76 Z523 76),Z5454,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 Z1507 62),Z7349,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2586 u54 54),(R Z3967 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5758 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1847 100),Z7625,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2904 u54 54) u64 64),Z4540⟩⟩,⟨⟨⟨Z141,(R Z5019 u124 124),Z141,Z141⟩,⟨Z1072,Z6797,Z1072,Z1072⟩,Z2083,Z3519⟩,⟨⟨(R u71 Z367 71),(R Z5334 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1282,Z7186,Z1282,Z1282⟩,(R u109 Z2336 109),Z3782⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5489 u112 112),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u96 Z1584 96),Z7394,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2661,(R Z4226 u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z5799 u112 112) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1867 100),Z7713,(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4596 u112 112)⟩⟩,⟨⟨⟨Z268,Z5197,Z268,Z268⟩,⟨Z1105,Z6836,Z1105,Z1105⟩,Z2149,Z3585⟩,⟨⟨(R u65 Z428 65),Z5377,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1350 28),Z7262,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u63 Z2411 63),Z3829⟩,⟨⟨Z653,Z5542,Z653,Z653⟩,⟨(R u65 Z1694 65),Z7474,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R (R Z2714 u84 84) u114 114) u120 120) u124 124),(R Z4292 u114 114)⟩,⟨⟨Z907,(R (R (R Z5850 u112 112) u120 120) u124 124),Z907,Z907⟩,⟨Z1924,Z7802,Z1924,Z1924⟩,(R u121 Z3060 121),(R Z4715 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4923,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u114 114),(R Z5864 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,Z7814,Z1937,Z1937⟩,(R u62 Z3193 62)⟩,⟨⟨Z288,Z5204,Z288,Z288⟩,⟨(R (R Z1126 u94 94) u118 118),Z6866,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2161,Z3609⟩,⟨⟨Z450,(R Z5384 u114 114),Z450,Z450⟩,⟨Z1385,Z7273,Z1385,Z1385⟩,Z2455,Z3837⟩,⟨⟨Z675,(R Z5553 u114 114),Z675,Z675⟩,⟨Z1706,Z7484,Z1706,Z1706⟩,(R (R Z2744 u54 54) u61 61),Z4300⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4949 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z971 20),Z6633,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1986 7),Z7843,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355⟩,⟨⟨(R u71 Z320 71),(R Z5270 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z6940,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2212,Z3677⟩,⟨⟨Z484,(R Z5410 u124 124),Z484,Z484⟩,⟨Z1461,Z7306,Z1461,Z1461⟩,(R u57 Z2522 57),Z3878⟩,⟨⟨(R u7 Z722 7),(R Z5723 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),Z7580,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2863,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4977 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z6762,Z1046,Z1046⟩,(R u71 Z2023 71),Z3427⟩,⟨⟨(R u7 Z338 7),Z5318,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),Z7029,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2245,Z3755⟩,⟨⟨(R u76 Z573 76),Z5464,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 Z1520 62),Z7377,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2635,(R Z4094 u112 112)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5771 u112 112) u120 120),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1854 100),Z7636,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u57 Z2941 57),Z4556⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5037 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1078,Z6807,Z1078,Z1078⟩,(R u121 Z2117 121),Z3531⟩,⟨⟨(R u1 Z389 1),Z5363,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1302 28),Z7201,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3789⟩,⟨⟨(R Z621 u45 45),(R Z5495 u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7421,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2666,(R Z4248 u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R Z5805 u114 114) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1893 u45 45),Z7725,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3018,(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4933,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z922 20),Z6081,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1950 u54 54),Z7824,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z292,Z5212,Z292,Z292⟩,⟨(R u7 Z1132 7),Z6878,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2186 u122 122),Z3620⟩,⟨⟨(R Z461 u12 12),(R Z5388 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1391 u92 92),Z7281,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2472,Z3859⟩,⟨⟨(R Z699 u94 94),(R (R Z5570 u112 112) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1733 u36 36),Z7490,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R (R Z2766 u118 118) u125 125),Z4326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4956,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u20 Z979 20) 28),Z6661,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,(R u7 Z1993 7),Z3376⟩,⟨⟨(R u71 Z325 71),(R Z5279 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z6955,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2226,Z3707⟩,⟨⟨(R Z514 u12 12),Z5420,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1485,Z7338,Z1485,Z1485⟩,(R u121 Z2550 121),Z3882⟩,⟨⟨(R u71 Z736 71),(R (R Z5741 u114 114) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1793 100),Z7586,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2875 u120 120) u127 127),Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z6779,Z1056,Z1056⟩,Z2044,Z3469⟩,⟨⟨(R u7 Z343 7),Z5323,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z7048,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2267 u12 12) u36 36),Z3760⟩,⟨⟨(R u76 Z579 76),Z5469,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u63 Z1569 63),Z7382,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2648,(R Z4114 u124 124)⟩,⟨⟨(R u96 Z787 96),(R (R Z5777 u114 114) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1859 100),Z7671,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R u57 Z2948 57) u61 61),Z4576⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5044 u114 114) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1084,Z6813,Z1084,Z1084⟩,(R u121 Z2125 121),Z3564⟩,⟨⟨Z410,Z5368,Z410,Z410⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7216,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u62 Z2364 62),Z3806⟩,⟨⟨(R u109 Z632 109),(R Z5504 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,Z7459,Z1659,Z1659⟩,Z2671,Z4273⟩,⟨⟨Z859,(R (R Z5814 u120 120) u124 124),Z859,Z859⟩,⟨Z1900,Z7730,Z1900,Z1900⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4668 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4938,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z6273,Z956,Z956⟩,⟨(R (R Z1971 u110 110) u118 118),Z7829,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3326⟩,⟨⟨Z296,Z5224,Z296,Z296⟩,⟨(R u7 Z1143 7),Z6912,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2190,Z3644⟩,⟨⟨Z472,(R (R Z5400 u112 112) u120 120),Z472,Z472⟩,⟨(R u28 (R u20 Z1403 20) 28),Z7288,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R Z2480 u64 64),Z3863⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5582 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1743,Z7498,Z1743,Z1743⟩,(R Z2771 u125 125),(R Z4344 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4963 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 (R u20 Z987 20) 28),Z6729,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u71 Z2007 71),Z3386⟩,⟨⟨(R u71 Z330 71),(R (R Z5296 u112 112) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u32 32),Z6985,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2236,Z3716⟩,⟨⟨Z519,Z5427,Z519,Z519⟩,⟨(R (R Z1496 u94 94) u125 125),Z7342,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2581 u54 54),Z3886⟩,⟨⟨(R u71 Z745 71),(R (R Z5750 u120 120) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1799 100),Z7610,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2899 u54 54) u64 64),(R Z4415 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5015 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1064,Z6791,Z1064,Z1064⟩,(R u100 Z2057 100),Z3498⟩,⟨⟨(R u71 Z363 71),Z5330,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z7173,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u100 (R u76 Z2283 76) 100),Z3776⟩,⟨⟨(R u76 Z587 76),(R Z5475 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u96 Z1580 96),Z7390,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2657,Z4192⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R (R Z5786 u120 120) u124 124),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u100 Z1864 100),Z7684,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u121 Z2961 121),(R Z4583 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5054 u120 120) u124 124),Z247,Z247⟩,⟨(R Z1101 u54 54),Z6827,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2138,Z3575⟩,⟨⟨(R u65 Z422 65),Z5373,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),Z7236,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2401,Z3826⟩,⟨⟨(R u109 Z644 109),(R Z5535 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),Z7469,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u20 Z2679 20),(R Z4286 u112 112)⟩,⟨⟨(R u20 Z879 20),(R Z5843 u112 112),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u109 Z1911 109),Z7793,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u57 Z3033 57),(R (R Z4688 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4945 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z6521,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7835,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3337⟩,⟨⟨(R u7 Z316 7),Z5231,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z6926,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2198,Z3663⟩,⟨⟨(R u76 Z480 76),(R (R Z5405 u114 114) u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1448,Z7298,Z1448,Z1448⟩,(R u57 Z2515 57),Z3874⟩,⟨⟨(R u7 Z714 7),(R Z5711 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z7562,Z1756,Z1756⟩,(R u63 Z2830 63),Z4350⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4972 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z993 20),Z6753,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u71 Z2016 71),Z3413⟩,⟨⟨Z334,(R (R Z5310 u120 120) u124 124),Z334,Z334⟩,⟨Z1235,Z7020,Z1235,Z1235⟩,Z2240,Z3727⟩,⟨⟨(R u76 Z525 76),(R Z5457 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 Z1509 62),Z7351,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2613,Z4062⟩,⟨⟨(R u71 Z751 71),(R Z5759 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1848 100),Z7627,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2933 57),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5022 u112 112),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1074,Z6801,Z1074,Z1074⟩,(R u57 Z2086 57),Z3522⟩,⟨⟨(R u71 Z368 71),Z5335,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,Z7187,Z1288,Z1288⟩,(R u109 Z2339 109),Z3783⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5490 u112 112),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u96 Z1585 96),Z7397,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2662,(R Z4228 u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R Z5800 u112 112) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1868 100),Z7714,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4600 u114 114)⟩⟩,⟨⟨⟨Z269,Z5198,Z269,Z269⟩,⟨Z1108,Z6837,Z1108,Z1108⟩,Z2151,Z3589⟩,⟨⟨(R u65 Z430 65),Z5378,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,Z7263,Z1367,Z1367⟩,(R Z2423 u45 45),Z3830⟩,⟨⟨Z654,(R Z5544 u112 112),Z654,Z654⟩,⟨(R u65 Z1695 65),Z7478,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2719,Z4294⟩,⟨⟨(R Z911 u84 84),(R (R Z5854 u114 114) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1925,Z7804,Z1925,Z1925⟩,(R (R Z3069 u124 124) u127 127),(R Z4716 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4926,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u114 114),(R (R Z5866 u120 120) u124 124),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R Z1945 u54 54),Z7818,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z289,(R Z5205 u120 120),Z289,Z289⟩,⟨(R (R Z1127 u94 94) u118 118),Z6867,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2162,Z3610⟩,⟨⟨Z457,Z5385,Z457,Z457⟩,⟨(R Z1388 u92 92),Z7275,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2459,Z3839⟩,⟨⟨Z677,(R Z5557 u124 124),Z677,Z677⟩,⟨Z1712,Z7485,Z1712,Z1712⟩,Z2758,(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4950 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 (R u20 Z972 20) 28),Z6641,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u7 Z1987 7),Z7845,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3372⟩,⟨⟨(R u71 Z321 71),(R Z5271 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z6941,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2215,Z3689⟩,⟨⟨Z485,(R Z5412 u120 120),Z485,Z485⟩,⟨(R Z1469 u61 61),Z7329,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u121 Z2544 121),Z3879⟩,⟨⟨(R u7 Z723 7),(R (R Z5732 u112 112) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1789 u36 36),Z7583,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2864,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5002,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,Z6766,Z1051,Z1051⟩,Z2030,Z3430⟩,⟨⟨(R u7 Z339 7),(R Z5320 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),Z7030,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2248,Z3756⟩,⟨⟨(R u76 Z574 76),(R Z5466 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,Z7378,Z1553,Z1553⟩,Z2643,(R Z4100 u114 114)⟩,⟨⟨(R Z780 u12 12),(R (R Z5772 u112 112) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1856 100),Z7660,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u57 Z2945 57),(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5038 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z6809,Z1079,Z1079⟩,(R u121 Z2119 121),Z3534⟩,⟨⟨(R u1 Z392 1),Z5364,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z7202,Z1313,Z1313⟩,(R (R u109 Z2347 109) u125 125),Z3801⟩,⟨⟨Z628,(R (R Z5496 u114 114) u120 120),Z628,Z628⟩,⟨(R u128 (R u96 Z1642 96) 128),Z7437,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2667,Z4254⟩,⟨⟨(R u65 Z853 65),Z5807,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z7726,Z1894,Z1894⟩,(R u63 (R u57 Z3019 57) 63),(R Z4616 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4934 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z924 20),Z6089,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1951,Z7825,Z1951,Z1951⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z293,(R Z5215 u112 112),Z293,Z293⟩,⟨(R u7 Z1137 7),Z6881,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2187 u110 110) u122 122),Z3632⟩,⟨⟨(R u76 Z467 76),(R (R Z5397 u112 112) u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1392 u92 92),Z7284,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2475 u64 64),Z3860⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5574 u114 114) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1735 u36 36),Z7492,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2767 u118 118) u125 125),Z4332⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4959 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 (R u20 Z981 20) 28),Z6677,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,(R u7 Z1995 7),Z3382⟩,⟨⟨(R u71 Z326 71),(R Z5283 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z6968,Z1182,Z1182⟩,Z2228,Z3708⟩,⟨⟨(R Z515 u12 12),Z5421,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1487,Z7339,Z1487,Z1487⟩,(R u121 Z2551 121),Z3883⟩,⟨⟨(R u71 Z739 71),Z5743,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1794 100),Z7601,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R Z2876 u120 120) u127 127),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5010 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,Z6780,Z1058,Z1058⟩,Z2045,Z3470⟩,⟨⟨(R u7 Z344 7),(R Z5324 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z7105,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u100 Z2270 100),Z3762⟩,⟨⟨(R u76 Z581 76),(R Z5470 u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1571 63),Z7383,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2651,(R Z4116 u124 124)⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z5779,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨(R u100 Z1860 100),Z7672,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u121 Z2955 121),(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5045 u114 114) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1087,Z6814,Z1087,Z1087⟩,(R u121 (R u109 Z2126 109) 121),Z3566⟩,⟨⟨(R u65 Z415 65),Z5369,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7223,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u62 Z2365 62),Z3808⟩,⟨⟨(R u109 Z635 109),(R (R Z5506 u120 120) u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1663 1),Z7462,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u20 Z2673 20),Z4274⟩,⟨⟨Z864,(R (R Z5838 u112 112) u114 114),Z864,Z864⟩,⟨(R u109 Z1902 109),Z7732,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4684 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4941,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z6329,Z958,Z958⟩,⟨(R Z1973 u118 118),Z7831,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3327⟩,⟨⟨Z298,Z5225,Z298,Z298⟩,⟨(R u7 Z1145 7),Z6915,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2191,Z3645⟩,⟨⟨(R u76 Z477 76),(R (R Z5401 u112 112) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z7290,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2507,Z3866⟩,⟨⟨(R u7 Z707 7),(R (R Z5584 u120 120) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1749 100),Z7499,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2825,(R Z4345 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4964 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R u20 Z988 20) 28),Z6746,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,(R u71 Z2010 71),Z3388⟩,⟨⟨(R u71 Z331 71),(R (R Z5301 u114 114) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1210 96),Z6990,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2237,Z3718⟩,⟨⟨(R u76 Z520 76),(R Z5428 u120 120),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7346,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2582 u54 54),Z3939⟩,⟨⟨(R u71 Z746 71),(R Z5755 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,Z7615,Z1805,Z1805⟩,(R (R Z2900 u54 54) u64 64),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1067,Z6793,Z1067,Z1067⟩,(R u100 Z2069 100),Z3501⟩,⟨⟨(R u71 Z364 71),Z5331,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),Z7179,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u109 Z2332 109),Z3778⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5479 u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u96 Z1581 96),Z7391,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2658,Z4196⟩,⟨⟨(R u1 Z823 1),(R (R Z5796 u112 112) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1865 100),Z7687,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u121 Z2962 121),(R Z4584 u124 124)⟩⟩,⟨⟨⟨Z265,Z5193,Z265,Z265⟩,⟨(R Z1102 u54 54),Z6831,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2145,Z3581⟩,⟨⟨(R u65 Z424 65),(R Z5375 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),Z7246,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u63 Z2407 63),Z3827⟩,⟨⟨Z646,(R Z5539 u120 120),Z646,Z646⟩,⟨(R u1 Z1677 1),Z7472,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u20 Z2681 20),(R Z4288 u112 112)⟩,⟨⟨Z882,(R (R Z5845 u112 112) u124 124),Z882,Z882⟩,⟨(R u109 Z1914 109),Z7796,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u121 Z3058 121),(R Z4704 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4946 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z6529,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z7836,Z1977,Z1977⟩,Z3341⟩,⟨⟨(R u7 Z317 7),(R Z5233 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z6927,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2204,Z3665⟩,⟨⟨(R u76 Z481 76),(R (R Z5406 u114 114) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1449,Z7302,Z1449,Z1449⟩,(R u57 Z2516 57),Z3875⟩,⟨⟨(R u7 Z716 7),(R Z5714 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u114 114),Z7566,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u63 Z2833 63),Z4352⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4973 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z6759,Z1023,Z1023⟩,(R u71 Z2018 71),Z3415⟩,⟨⟨(R u7 Z335 7),Z5313,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z7021,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2241,Z3732⟩,⟨⟨(R u76 Z526 76),(R Z5458 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 Z1510 62),Z7370,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2623,Z4064⟩,⟨⟨Z758,(R (R Z5768 u112 112) u114 114),Z758,Z758⟩,⟨(R u100 Z1851 100),Z7628,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2935 57),(R Z4546 u124 124)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5023 u114 114),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1075,Z6803,Z1075,Z1075⟩,(R u57 Z2099 57),Z3524⟩,⟨⟨(R u71 Z369 71),Z5336,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1291 28),Z7193,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),Z3784⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5491 u112 112) u120 120),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1591,Z7398,Z1591,Z1591⟩,Z2663,(R Z4245 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5802 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1869 100),Z7716,(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R u62 (R u57 Z2970 57) 62),Z4608⟩⟩,⟨⟨⟨Z270,Z5199,Z270,Z270⟩,⟨Z1114,Z6854,Z1114,Z1114⟩,Z2154,Z3591⟩,⟨⟨(R u65 Z431 65),(R Z5379 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,Z7266,Z1378,Z1378⟩,(R u109 Z2438 109),Z3831⟩,⟨⟨Z657,(R Z5548 u120 120),Z657,Z657⟩,⟨(R u65 Z1698 65),Z7480,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2735,Z4297⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R (R Z5855 u114 114) u124 124),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1926,Z7808,Z1926,Z1926⟩,(R u28 Z3081 28),(R (R Z4724 u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21757 ok21757)
