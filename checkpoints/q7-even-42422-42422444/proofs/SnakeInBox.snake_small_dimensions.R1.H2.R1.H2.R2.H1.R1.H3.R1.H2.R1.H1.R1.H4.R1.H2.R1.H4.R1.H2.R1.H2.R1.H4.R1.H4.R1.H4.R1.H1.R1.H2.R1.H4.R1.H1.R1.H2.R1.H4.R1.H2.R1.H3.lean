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
private def s21077 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8634112140179386712092) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 7010429357724455305228) (lf 127005875364007) (lf 127005875364007)) (lf 12396716473473078771728) (lf 16712130743)) (node (node (lf 81000834017453136398098442) (lf 963869283015376948) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030849709) (lf 5903651740395191353366) (lf 132503030849709) (lf 132503030849709)) (lf 1549304248956297302) (lf 3309873)) (node (node (lf 7748434236364146507923) (lf 8855401037858544992332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325111) (lf 8781541976481743814682) (lf 12819325111) (lf 12819325111)) (lf 6913024035) (lf 3416479)) (node (node (lf 990879889489084564) (lf 1103473177566429196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15637979273) (lf 7969885246033140170794) (lf 15637979273) (lf 15637979273)) (lf 827437) (lf 1117004866834595916))) (node (node (node (lf 1204363) (lf 8633895976193365557292) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 6272613637970259607564) (lf 1400875) (lf 1400875)) (lf 5839167571) (lf 2105565)) (node (node (lf 81605370723245044590002182) (lf 9150639001836842729524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8781397859094644441110) (lf 12550824099) (lf 12550824099)) (lf 14832787611) (lf 3211591)) (node (node (lf 1237015) (lf 9150593983432754987092) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 7453367399271520305184) (lf 1597507) (lf 1597507)) (lf 128108608643239) (lf 1116978478823964700)) (node (node (lf 12819112095) (lf 8559919828922833928200) (lf 12819112095) (lf 12819112095)) (node (lf 13758980291) (lf 8560262124484747264048) (lf 13758980291) (lf 13758980291)) (lf 8855513644349823500462) (lf 117657073123414))) (node (node (node (lf 10000375941) (lf 9150548925446248644652) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 8560081960708442816524) (lf 1417261) (lf 1417261)) (lf 1531272257522401300) (lf 3514795)) (node (node (lf 1187857) (lf 8855401025763917086774) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8560289131788860375062) (lf 34638307581975) (lf 34638307581975)) (lf 15101304989) (lf 3539285)) (node (node (lf 10805764233) (lf 1117010363385938006) (lf 10805764233) (lf 10805764233)) (node (lf 117111747289283) (lf 6494001601647080685604) (lf 117111747289283) (lf 117111747289283)) (lf 7047274597) (lf 1035926879402246196)) (node (node (lf 10805813393) (lf 8191075019440519381000) (lf 10805813393) (lf 10805813393)) (node (lf 112713566560397) (lf 8560199086184591867974) (lf 112713566560397) (lf 112713566560397)) (lf 1153054011328954544) (lf 1117015862219309152))) (node (node (node (lf 1188959098322862084) (lf 8855256909476329340980) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 7010456383720266088468) (lf 7449468971) (lf 7449468971)) (lf 119311441649815) (lf 3227925)) (node (node (lf 14027071633) (lf 963872581550260282) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 7674611231267590848538) (lf 1531963) (lf 1531963)) (lf 1585320401457315920) (lf 3457387)) (node (node (lf 10537361555) (lf 1080992560946430052) (lf 10537361555) (lf 10537361555)) (node (lf 15503843527) (lf 8191210143922015158310) (lf 15503843527) (lf 15503843527)) (lf 131407411962027) (lf 1053942377423388726)) (node (node (lf 3557138469) (lf 7969786148149640167432) (lf 3557138469) (lf 3557138469)) (node (lf 7449862223) (lf 8191327260602071187536) (lf 7449862223) (lf 7449862223)) (lf 2040053) (lf 1080992560946429963)))) (node (node (node (node (lf 286739) (lf 9150666010240467468316) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 7674521151578461880332) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16174948559) (lf 1117028512710705334)) (node (node (lf 95118293049477) (lf 1008905279289163828) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 7010483406417541988374) (lf 132503030833297) (lf 132503030833297)) (lf 16711885015) (lf 3473717)) (node (node (lf 46732801122309) (lf 1080976068271964236) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819292319) (lf 8560226083593100328986) (lf 12819292319) (lf 12819292319)) (lf 15772442819) (lf 3441023)) (node (node (lf 2214846491) (lf 1103500665357533196) (lf 2214846491) (lf 2214846491)) (node (lf 15638143113) (lf 8560262121186212380714) (lf 15638143113) (lf 15638143113)) (lf 7584211051) (lf 1008922873824018516))) (node (node (node (lf 1597587) (lf 8633913990591875072044) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 7453205258689818394636) (lf 96218878664867) (lf 96218878664867)) (lf 14295916739) (lf 210014640652382)) (node (node (lf 1433745) (lf 9150422830154240180278) (lf 1433745) (lf 1433745)) (node (lf 3557187605) (lf 7969849206241004863510) (lf 3557187605) (lf 3557187605)) (lf 14966939803) (lf 3162443)) (node (node (lf 10256777044239291965446) (lf 1117009263874310228) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 13624713411) (lf 8781532972581023940640) (lf 13624713411) (lf 13624713411)) (lf 135805324288167) (lf 837764098019508268)) (node (node (lf 14966579355) (lf 6124994647185017716744) (lf 14966579355) (lf 14966579355)) (node (lf 15772246211) (lf 8560262132181328658494) (lf 15772246211) (lf 15772246211)) (lf 1974385) (lf 1053959969877868630))) (node (node (node (lf 13221666949) (lf 1053936877919043628) (lf 13221666949) (lf 13221666949)) (node (lf 95119232770189) (lf 7674737324360576057356) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834406036) (lf 3326217)) (node (node (lf 5435957261) (lf 8855446061760190873654) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 6272613645666841002010) (lf 105015642742935) (lf 105015642742935)) (lf 1826911) (lf 3342681)) (node (node (lf 14563942549) (lf 9150666042126304673878) (lf 14563942549) (lf 14563942549)) (node (lf 117111747289221) (lf 8560145024297365651492) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341) (lf 1080962875676033076)) (node (node (lf 15100813457) (lf 8560027915313891016712) (lf 15100813457) (lf 15100813457)) (node (lf 990904631520952460) (lf 8560226107782356140102) (lf 990904631520952460) (lf 990904631520952460)) (lf 1666396739890462770) (lf 128652189450340))) (node (node (node (lf 106507) (lf 9150422829054728552500) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 6272613642368306118676) (lf 11879702695) (lf 11879702695)) (lf 135804653068439) (lf 3326231)) (node (node (lf 1543675923) (lf 8855446063959214129210) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 7305703371390492999706) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1585320401054597152) (lf 3391859)) (node (node (lf 12550627475) (lf 9150639029324633423974) (lf 12550627475) (lf 12550627475)) (node (lf 15637995717) (lf 8191246172719034187814) (lf 15637995717) (lf 15637995717)) (lf 130857656139946) (lf 1116992772206690358)) (node (node (lf 99517413499013) (lf 7674737322161552801800) (lf 99517413499013) (lf 99517413499013)) (lf 16040730831) (lf 991351) (lf 1117024658312331376)))) (node (node (node (node (lf 1138821) (lf 7896017206044386557996) (lf 1138821) (lf 1138821)) (node (lf 319497) (lf 6272586616372495335436) (lf 319497) (lf 319497)) (lf 132506252353741) (lf 1693419988264484952)) (node (node (lf 6346382602072256233604) (lf 1035926877187637300) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 7231862349700968775702) (lf 3959873587) (lf 3959873587)) (lf 1777877) (lf 3359035)) (node (node (lf 14295408787) (lf 8855491109851092566092) (lf 14295408787) (lf 14295408787)) (node (lf 17248542897) (lf 8781623041275036631066) (lf 17248542897) (lf 17248542897)) (lf 7047258149) (lf 128652189450247)) (node (node (lf 2080595991) (lf 1103489670777962516) (lf 2080595991) (lf 2080595991)) (node (lf 1044953874094915720) (lf 7969885249331675054128) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 132507192090831) (lf 1053958868151468043))) (node (node (node (lf 4630585349) (lf 918828888695078956) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 8560027917512914272268) (lf 129204227498147) (lf 129204227498147)) (lf 14430134419) (lf 17249018097)) (node (node (lf 1695883) (lf 8855355989767643299894) (lf 1695883) (lf 1695883)) (node (lf 134152566751396) (lf 7674728322658879438870) (lf 134152566751396) (lf 134152566751396)) (lf 122060556288154) (lf 3178833)) (node (node (lf 14429642899) (lf 9150639019429028773972) (lf 14429642899) (lf 14429642899)) (node (lf 14161633475) (lf 7674755349754201849888) (lf 14161633475) (lf 14161633475)) (lf 9076870068535266394310) (lf 819754097288069172)) (node (node (lf 1318945) (lf 8191029983444245594120) (lf 1318945) (lf 1318945)) (node (lf 5436448843) (lf 7969903274725300846660) (lf 5436448843) (lf 5436448843)) (lf 7584161873) (lf 1117010364661170262))) (node (node (node (lf 188423) (lf 8855491092258906521644) (lf 188423) (lf 188423)) (node (lf 96768634470540) (lf 8191291194421656813580) (lf 96768634470540) (lf 96768634470540)) (lf 1761367) (lf 3260685)) (node (node (lf 5436088337) (lf 1116992771199893558) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220161174) (lf 7453205266386399789082) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14967038159) (lf 3440993)) (node (node (lf 118757994446996) (lf 1117015860944076896) (lf 118757994446996) (lf 118757994446996)) (node (lf 12027664488512300269574) (lf 7231916401692590342182) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 136905372803303) (lf 918834388602028086)) (node (node (lf 15235063971) (lf 7231871349203642138632) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 8781650087062056714310) (lf 5436465223) (lf 5436465223)) (lf 2007219) (lf 136347495727111))) (node (node (node (lf 1155211) (lf 9150503893848021368884) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 8191075026037589147668) (lf 12819226795) (lf 12819226795)) (lf 9076770979996205891734) (lf 3522845)) (node (node (lf 10403094675) (lf 8634112156672061128762) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 7453340374375221149722) (lf 102816351084699) (lf 102816351084699)) (lf 9445746397716005191840) (lf 3252619)) (node (node (lf 18143888236557) (lf 1103463281693196296) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027382921) (lf 8191327237512327004198) (lf 14027382921) (lf 14027382921)) (lf 925803) (lf 1053944574500093963)) (node (node (lf 98967120789636) (lf 8781541966586139164680) (lf 98967120789636) (lf 98967120789636)) (lf 14966972615) (lf 974951) (lf 8855256896282189807644)))) (node (node (node (node (lf 1138823) (lf 9150395803058917769260) (lf 1138823) (lf 1138823)) (node (lf 860197) (lf 7674539165976971395084) (lf 860197) (lf 860197)) (lf 15101206673) (lf 1153058410315284696)) (node (node (lf 7527046286980775231620) (lf 8634112153373526245428) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 7453232285785140805654) (lf 12148170899) (lf 12148170899)) (lf 16711950553) (lf 3350935)) (node (node (lf 12147925125) (lf 8855401042256591503444) (lf 12147925125) (lf 12147925125)) (node (lf 17181425840) (lf 7305703374689027883040) (lf 17181425840) (lf 17181425840)) (lf 57731273252903) (lf 963856091224653852)) (node (node (lf 6375596055) (lf 1103512760522489876) (lf 6375596055) (lf 6375596055)) (node (lf 99740291179273090748661770) (lf 7969930285327948841008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994831) (lf 1117009265149542484))) (node (node (node (lf 4630683653) (lf 9150503889449974857772) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 7305676342096147333132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 46734814781461) (lf 2105585)) (node (node (lf 1433759) (lf 8486457137089800208438) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 8560199059796312801302) (lf 1499191) (lf 1499191)) (lf 1810645) (lf 3375445)) (node (node (lf 7896026205551422750854) (lf 9150593984532266614870) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042086981) (lf 8781587015776552484896) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266164902) (lf 1008905281637974068)) (node (node (lf 1297089471455674384) (lf 7010456377123196321800) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388872717) (lf 8191327254005001420868) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011731804368) (lf 1053965467167572064))) (node (node (node (lf 1237127) (lf 7896026217641687826484) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 8781623033578455236620) (lf 3288719403) (lf 3288719403)) (lf 52232641372183) (lf 3260687)) (node (node (lf 11879456909) (lf 8855491097756464660534) (lf 11879456909) (lf 11879456909)) (node (lf 450613) (lf 8781370839695903424538) (lf 450613) (lf 450613)) (lf 53332690018385) (lf 3391845)) (node (node (lf 1269787) (lf 9150666047623862812768) (lf 1269787) (lf 1269787)) (node (lf 13893165251) (lf 8560081975002093977638) (lf 13893165251) (lf 13893165251)) (lf 136355549880550) (lf 100064618643510)) (node (node (lf 12013887651) (lf 8191102041038283653128) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 8560226109981379395658) (lf 6375989323) (lf 6375989323)) (lf 1859795) (lf 1080990363735162982))) (node (node (node (lf 1155085) (lf 8634031088580233429044) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 8560145015501272629268) (lf 16040583343) (lf 16040583343)) (lf 53332287348821) (lf 3277089)) (node (node (lf 12013723795) (lf 954875277900152908) (lf 12013723795) (lf 12013723795)) (node (lf 102816283967642) (lf 7453376403172240179226) (lf 102816283967642) (lf 102816283967642)) (lf 1859683) (lf 3449251)) (node (node (lf 1279039888305586188) (lf 1103500665089097736) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15638077637) (lf 8781695105466144456742) (lf 15638077637) (lf 15638077637)) (lf 925797) (lf 963882479503720524)) (node (node (lf 6912598055) (lf 8560289124092278980616) (lf 6912598055) (lf 6912598055)) (lf 1712209) (lf 7986798647) (lf 8634085118581622439964))))) (node (node (node (node (node (lf 286727) (lf 8855473069064303984668) (lf 286727) (lf 286727)) (node (lf 819750800901554310) (lf 7453151215494289850380) (lf 819750800901554310) (lf 819750800901554310)) (lf 14027448525) (lf 16577781975)) (node (node (lf 112709673787525) (lf 8634040095779488186420) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686383) (lf 7010456384819777716246) (lf 16174686383) (lf 16174686383)) (lf 14564384981) (lf 3375413)) (node (node (lf 1220629) (lf 8855446073854818779212) (lf 1220629) (lf 1220629)) (node (lf 12819325103) (lf 7674755346455666966554) (lf 12819325103) (lf 12819325103)) (lf 15772475619) (lf 3359103)) (node (node (lf 990879889489084556) (lf 1103486371706159116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15638143185) (lf 8560181056392919564330) (lf 15638143185) (lf 15638143185)) (lf 630829) (lf 1117004867103031372))) (node (node (node (lf 1335435) (lf 8855256905078282829868) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 7010483400919983849484) (lf 58827831877675) (lf 58827831877675)) (lf 5839151123) (lf 2007261)) (node (node (lf 1187979) (lf 9150666023434607001652) (lf 1187979) (lf 1187979)) (node (lf 12550824083) (lf 8560054944608236683286) (lf 12550824083) (lf 12550824083)) (lf 14832722075) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 1035944469373681748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 7674728328156437577760) (lf 4765294659) (lf 4765294659)) (lf 135805726957799) (lf 810742500255236140)) (node (node (lf 14966595743) (lf 8191020976244990836744) (lf 14966595743) (lf 14966595743)) (node (lf 129206375243971) (lf 8781623053369664536624) (lf 129206375243971) (lf 129206375243971)) (lf 1080995317913600174) (lf 1035945571099918422))) (node (node (node (lf 11074117765) (lf 1008900881242652716) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 7231979437793722482700) (lf 26941055131661) (lf 26941055131661)) (lf 121510599237781) (lf 3178761)) (node (node (lf 1140957193) (lf 9150548930943806783542) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730988573316399126) (lf 8781695096670051434518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14832804045) (lf 3359063)) (node (node (lf 14563942551) (lf 8855473100950141190230) (lf 14563942551) (lf 14563942551)) (node (lf 14295867589) (lf 7231871364596804927524) (lf 14295867589) (lf 14295867589)) (lf 66528037642343) (lf 1053941277911760948)) (node (node (lf 15100813469) (lf 8560009900915381501960) (lf 15100813469) (lf 15100813469)) (node (lf 990906280989769924) (lf 8781560015069509140550) (lf 990906280989769924) (lf 990906280989769924)) (lf 974931) (lf 126453166162020))) (node (node (node (lf 1122437) (lf 9150404814656219037748) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 7453178241490100633620) (lf 4228243495) (lf 4228243495)) (lf 122609976631495) (lf 3211543)) (node (node (lf 14027202705) (lf 9150548933142830039098) (lf 14027202705) (lf 14027202705)) (node (lf 34638576050203) (lf 7969759136447480545306) (lf 34638576050203) (lf 34638576050203)) (lf 1585320401457315872) (lf 3285391)) (node (node (lf 12550643867) (lf 1117021358502264932) (lf 12550643867) (lf 12550643867)) (node (lf 15503909063) (lf 8560145025396877279270) (lf 15503909063) (lf 15503909063)) (lf 131407411765419) (lf 1053942377691824182)) (node (node (lf 6778363941) (lf 8191147077034557440008) (lf 6778363941) (lf 6778363941)) (node (lf 14027448523) (lf 8781623070961850581072) (lf 14027448523) (lf 14027448523)) (lf 2007253) (lf 1080992562758418538)))) (node (node (node (node (lf 548883) (lf 6715425585324827770924) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 8559964867118130970636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15101206733) (lf 2039929)) (node (node (lf 112710479093893) (lf 8634085131775761973300) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686353) (lf 8191075027137100775446) (lf 16174686353) (lf 16174686353)) (lf 1777879) (lf 3506485)) (node (node (lf 10182836931262867980292) (lf 1117004865827799116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015911309471) (lf 8781587012478017601562) (lf 105015911309471) (lf 105015911309471)) (lf 15772442787) (lf 3473791)) (node (node (lf 2214846487) (lf 1103503963892465676) (lf 2214846487) (lf 2214846487)) (node (lf 1044953874766020804) (lf 8781623050071129653290) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 7584211047) (lf 1008922874092453972))) (node (node (node (lf 1597603) (lf 9150422824656682041388) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 7674566187574735667212) (lf 102816082665643) (lf 102816082665643)) (lf 14295916691) (lf 210014640652350)) (node (node (lf 1695889) (lf 918834386253217846) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 8191210135125922136086) (lf 3557072917) (lf 3557072917)) (lf 14161633435) (lf 3195211)) (node (node (lf 84023517546408279781031942) (lf 8634112170965712289876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 7674737335355692335136) (lf 14161584323) (lf 14161584323)) (lf 131407143526567) (lf 94567328940076)) (node (node (lf 12819095703) (lf 6493929528659879837704) (lf 12819095703) (lf 12819095703)) (node (lf 8634004080183119200394) (lf 8781623061066245931070) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7584211049) (lf 1080981567373705302))) (node (node (node (lf 13221798021) (lf 1080958476085919788) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 8560181039900245147660) (lf 97318390243469) (lf 97318390243469)) (lf 9002984002601856041108) (lf 3178765)) (node (node (lf 2214731785) (lf 1035927976699265078) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 6493974574551758274586) (lf 135802505322663) (lf 135802505322663)) (lf 6510338135) (lf 3318163)) (node (node (lf 14563844233) (lf 1035951066443448416) (lf 14563844233) (lf 14563844233)) (node (lf 954875284410613892) (lf 8560262117887677497380) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584161893) (lf 1116991672695062580)) (node (node (lf 11208532131) (lf 6272640657369000624136) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989720716) (lf 8781587036667273412678) (lf 990906280989720716) (lf 990906280989720716)) (lf 2023669) (lf 131950455947364))) (node (node (node (lf 221195) (lf 918833286741590068) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 7010483405318030360596) (lf 12819243183) (lf 12819243183)) (lf 9076798002144061571270) (lf 3195163)) (node (node (lf 1812111379) (lf 9150593969139103825978) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 7674638252865355120666) (lf 105015911276715) (lf 105015911276715)) (lf 123710025179297) (lf 3424627)) (node (node (lf 6862900449933387776138) (lf 9150666050922397696102) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277897) (lf 8781541983078813581350) (lf 13356277897) (lf 13356277897)) (lf 130857655943338) (lf 1116992772475125814)) (node (node (lf 810742502000967812) (lf 7969885227341442498568) (lf 810742502000967812) (lf 810742502000967812)) (lf 13893198023) (lf 8121147495) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204357) (lf 810742497637990444) (lf 1204357) (lf 1204357)) (node (lf 860199) (lf 7010456379322219577356) (lf 860199) (lf 860199)) (lf 123709085556881) (lf 136905775456473)) (node (node (lf 7526974222789667537028) (lf 1053941275965554740) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 8560027923010472411158) (lf 12282405043) (lf 12282405043)) (lf 16711885013) (lf 3391803)) (node (node (lf 10537312389) (lf 9150639015030982262860) (lf 10537312389) (lf 10537312389)) (node (lf 17248542881) (lf 6494001599448057430048) (lf 17248542881) (lf 17248542881)) (lf 6778560549) (lf 136348502523915)) (node (node (lf 4228112411) (lf 1103490770289606676) (lf 4228112411) (lf 4228112411)) (node (lf 1044953874766020744) (lf 8191246178216592326704) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 132507192090799) (lf 1053958870366240852))) (node (node (node (lf 1409392645) (lf 8486421102795223040044) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 7010510422517748121612) (lf 129205167038635) (lf 129205167038635)) (lf 1728707) (lf 17249018081)) (node (node (lf 1302663) (lf 9150503894947532996662) (lf 1302663) (lf 1302663)) (node (lf 134152566751380) (lf 8560172038198548529174) (lf 134152566751380) (lf 134152566751380)) (lf 120960373571738) (lf 3211601)) (node (node (lf 12282224791) (lf 9150666041026793046100) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 8781559994178788212768) (lf 15235375299) (lf 15235375299)) (lf 9076870068535266394278) (lf 819754097556504628)) (node (node (lf 53328528777233) (lf 8559964864919107715080) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388921869) (lf 7969930296323065118788) (lf 44535388921869) (lf 44535388921869)) (lf 132507192074417) (lf 123154362826848))) (node (node (node (lf 319495) (lf 9150638997438796218412) (lf 319495) (lf 319495)) (node (lf 95119165653132) (lf 8560226075896518934540) (lf 95119165653132) (lf 95119165653132)) (lf 52232775720983) (lf 3162383)) (node (node (lf 5436219409) (lf 8634112154473037873206) (lf 5436219409) (lf 5436219409)) (node (lf 1107986125593821334) (lf 7674566195271317061658) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 14967038111) (lf 3490145)) (node (node (lf 118757323341960) (lf 8855473106447699329120) (lf 118757323341960) (lf 118757323341960)) (node (lf 12027736546106338197510) (lf 7674638259462424887334) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175145191) (lf 954863185621057590)) (node (node (lf 11476983971) (lf 7305658325498614562824) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 8781695123058330501190) (lf 6376005711) (lf 6376005711)) (lf 2023651) (lf 136348502524004))) (node (node (node (lf 1269899) (lf 7896161325630509187124) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 8560036929110215540756) (lf 16040452267) (lf 16040452267)) (lf 9076798002144061472918) (lf 3178785)) (node (node (lf 12013707411) (lf 8855491099955487916090) (lf 12013707411) (lf 12013707411)) (node (lf 104466155454634) (lf 7305793443383040573466) (lf 104466155454634) (lf 104466155454634)) (lf 9445746397716005126304) (lf 3375481)) (node (node (lf 15944730714125) (lf 1103464381204840456) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638143175) (lf 8560262118987189125158) (lf 15638143175) (lf 15638143175)) (lf 876645) (lf 1080966174479351866)) (node (node (lf 810742502000967812) (lf 8191291192222633558024) (lf 810742502000967812) (lf 810742502000967812)) (lf 16040714439) (lf 974935) (lf 9150422815860589019164)))) (node (node (node (node (lf 1204359) (lf 7527091331768779194412) (lf 1204359) (lf 1204359)) (node (lf 401417) (lf 8781343810401557757964) (lf 401417) (lf 401417)) (lf 16174948497) (lf 1121531563521933528)) (node (node (lf 385041) (lf 8855473082258443518004) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 7969741119849947774998) (lf 12550856883) (lf 12550856883)) (lf 2040025) (lf 3547567)) (node (node (lf 14295408773) (lf 1008922871475208276) (lf 14295408773) (lf 14295408773)) (node (lf 17181425824) (lf 8560081971703559094304) (lf 17181425824) (lf 17181425824)) (lf 61029808136231) (lf 85771235917852)) (node (node (lf 6375858207) (lf 1103509463195516966) (lf 6375858207) (lf 6375858207)) (node (lf 12175328513094792527882) (lf 8560226095687728234544) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407411994799) (lf 1008923973335646294))) (node (node (node (lf 9463472261) (lf 954857685714108460) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 7453250294686092181516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 48933972254741) (lf 2105569)) (node (node (lf 1695903) (lf 8855392018564662329398) (lf 1695903) (lf 1695903)) (node (lf 4228309031) (lf 8560226081394077073430) (lf 4228309031) (lf 4228309031)) (lf 1810637) (lf 3391829)) (node (node (lf 10805764245) (lf 1035945568885309526) (lf 10805764245) (lf 10805764245)) (node (lf 11953940561512599404548) (lf 8560262115688654241824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9076870067985174806694) (lf 98965107015732)) (node (node (lf 10805829789) (lf 8559982879317617229832) (lf 10805829789) (lf 10805829789)) (node (lf 114912724082885) (lf 8781623064364780814404) (lf 114912724082885) (lf 114912724082885)) (lf 1153054011731804336) (lf 1080987064931844192))) (node (node (node (lf 1368199) (lf 8264961099116549947444) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 6051225691885624573972) (lf 4228259887) (lf 4228259887)) (lf 103367511432038939215151174) (lf 3293455)) (node (node (lf 14026940557) (lf 9150639002936354357302) (lf 14026940557) (lf 14026940557)) (node (lf 8120623157) (lf 8191102050933888303130) (lf 8120623157) (lf 8120623157)) (lf 53332690018337) (lf 3457381)) (node (node (lf 10404098780955983101962) (lf 1053968763756265572) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14430036163) (lf 7305766428382346068006) (lf 14430036163) (lf 14430036163)) (lf 7181262891) (lf 100064887078966)) (node (node (lf 15235113123) (lf 8560036922513145774088) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 8781587038866296668234) (lf 7449731147) (lf 7449731147)) (lf 1859763) (lf 1117019160485757030))) (node (node (node (lf 42334217805837) (lf 8855392017465150701620) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 8191237155624174780436) (lf 7583703085) (lf 7583703085)) (lf 66526426882133) (lf 3195179)) (node (node (lf 14161207443) (lf 8486457149184428113996) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 7674737332057157451802) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3506553)) (node (node (lf 121506840682651) (lf 1103509461182251016) (lf 121506840682651) (lf 121506840682651)) (node (lf 14027366537) (lf 7305703380186586021930) (lf 14027366537) (lf 14027366537)) (lf 925773) (lf 112159514984524)) (node (node (lf 6912663591) (lf 6051198665889813790732) (lf 6912663591) (lf 6912663591)) (lf 62128917192781) (lf 7986667575) (lf 1053928081826021404))))) (node (node (node (node (node (lf 155659) (lf 8855491083462813499420) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 7231799293808627335180) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 132505178595533) (lf 16577781943)) (node (node (lf 112710479126669) (lf 8855401024664405458996) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 8559982887014198624278) (lf 11879686289) (lf 11879686289)) (lf 14564384981) (lf 3391797)) (node (node (lf 46732801122323) (lf 1035940071327170636) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819325087) (lf 7969930273233320935450) (lf 12819325087) (lf 12819325087)) (lf 15504007363) (lf 3383707)) (node (node (lf 990879889489035404) (lf 1103490769752735756) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14564335753) (lf 8781541985277836836906) (lf 14564335753) (lf 14564335753)) (lf 1957999) (lf 963886877550231636))) (node (node (node (lf 1597579) (lf 9150404810258172526636) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 7231844329804901122060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430150867) (lf 17181868252)) (node (node (lf 1187975) (lf 8264979114614571089974) (lf 1187975) (lf 1187975)) (node (lf 6863008549520194945170) (lf 8560081966206000955414) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14967005387) (lf 3260743)) (node (node (lf 10256777031044682629126) (lf 1053958868151599188) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033730115) (lf 7969876233336327274528) (lf 5033730115) (lf 5033730115)) (lf 131407277777095) (lf 819749699241558060)) (node (node (lf 10671579287) (lf 8559955857719852957704) (lf 10671579287) (lf 10671579287)) (node (lf 15772262603) (lf 8560289146082511536176) (lf 15772262603) (lf 15772262603)) (lf 1080995317645164718) (lf 1035945571368353878))) (node (node (node (lf 13221601413) (lf 8855446056262632734764) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 7453340366678639755276) (lf 97318390292645) (lf 97318390292645)) (lf 121510330671253) (lf 3227913)) (node (node (lf 2214731789) (lf 1008906378800791606) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 6051252716781923729434) (lf 105015642841255) (lf 105015642841255)) (lf 14832803997) (lf 3424599)) (node (node (lf 14563860617) (lf 8855491115348650704982) (lf 14563860617) (lf 14563860617)) (node (lf 13758931077) (lf 8560036937906308562980) (lf 13758931077) (lf 13758931077)) (lf 7584161895) (lf 1053941275965161483)) (node (node (lf 1319057) (lf 6125057697579801018376) (lf 1319057) (lf 1319057)) (node (lf 936861435992506508) (lf 7969930297422576746566) (lf 936861435992506508) (lf 936861435992506508)) (lf 811059) (lf 128651921014884))) (node (node (node (lf 1187977) (lf 837768493448773684) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 6051252713483388846100) (lf 7449600047) (lf 7449600047)) (lf 122609976631447) (lf 3227927)) (node (node (lf 7674638256168252833928) (lf 1008908577824047162) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414164371814629418) (lf 8191120065332397817882) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1585320401457250336) (lf 3482023)) (node (node (lf 10671579283) (lf 1117024657037197412) (lf 10671579283) (lf 10671579283)) (node (lf 127008023044291) (lf 8781505954281794551846) (lf 127008023044291) (lf 127008023044291)) (lf 129207851638955) (lf 1080963975187660854)) (node (node (lf 6778429477) (lf 8560081958509419560968) (lf 6778429477) (lf 6778429477)) (node (lf 14027448519) (lf 8781650092559614853200) (lf 14027448519) (lf 14027448519)) (lf 2007221) (lf 1117021359509012586)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527082324569524437036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319525) (lf 6051225687487578062860) (lf 319525) (lf 319525)) (lf 16174948557) (lf 8121147497)) (node (node (lf 112711552835717) (lf 8855446060660679245876) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026328720) (lf 8560009908611962896406) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16711885015) (lf 3522869)) (node (node (lf 10537312403) (lf 8855473095452583051340) (lf 10537312403) (lf 10537312403)) (node (lf 860289795624386718) (lf 8191327230915257237530) (lf 860289795624386718) (lf 860289795624386718)) (lf 1053968771877191842) (lf 3506559)) (node (node (lf 4228128799) (lf 1103473178103300116) (lf 4228128799) (lf 4228128799)) (node (lf 972891882010476680) (lf 8560145030894435418160) (lf 972891882010476680) (lf 972891882010476680)) (lf 7449960551) (lf 116557561495636))) (node (node (node (lf 7158066364012550996100) (lf 7822338316140471222316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 7969714092754625363980) (lf 129204361732267) (lf 129204361732267)) (lf 1761491) (lf 210014640521278)) (node (node (lf 1302667) (lf 8486421108292781178934) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 8560145016600784257046) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122060556353738) (lf 3244363)) (node (node (lf 10671546515) (lf 8855473099850629562452) (lf 10671546515) (lf 10671546515)) (node (lf 15235326147) (lf 8560181050895361425440) (lf 15235326147) (lf 15235326147)) (lf 135805726941351) (lf 1116987274648551468)) (node (node (lf 14966579351) (lf 7674521149379438624776) (lf 14966579351) (lf 14966579351)) (node (lf 1679437) (lf 7674737355146901635140) (lf 1679437) (lf 1679437)) (lf 7584211025) (lf 1080981567642140758))) (node (node (node (lf 1105927) (lf 1116987273641754668) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 8781541968785162420236) (lf 792728653582860428) (lf 792728653582860428)) (lf 9003002017000365523092) (lf 3195149)) (node (node (lf 5435957257) (lf 1053942375477182518) (lf 5435957257) (lf 5435957257)) (node (lf 855784546461073558) (lf 7010483408616565243930) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101321431) (lf 3375457)) (node (node (lf 87970997764232) (lf 1053965465221365856) (lf 87970997764232) (lf 87970997764232)) (node (lf 1630279) (lf 8560054953404329705510) (lf 1630279) (lf 1630279)) (lf 8121032805) (lf 1116991672963498036)) (node (node (lf 11476967587) (lf 6494001586253917896712) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 8191327255104513048646) (lf 1695823) (lf 1695823)) (lf 2007267) (lf 131948912345099))) (node (node (node (lf 352267) (lf 8633995059783214399540) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 7453205263087864905748) (lf 16040468655) (lf 16040468655)) (lf 8191327264458147414166) (lf 3375389)) (node (node (lf 1812127763) (lf 1080966172667314234) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276699) (lf 7969786158045244817434) (lf 105015911276699) (lf 105015911276699)) (lf 123710025113761) (lf 3473779)) (node (node (lf 1286173) (lf 9150666053121420951658) (lf 1286173) (lf 1286173)) (node (lf 14564335815) (lf 8560199068592405823526) (lf 14564335815) (lf 14564335815)) (lf 129207784521898) (lf 102263910334522)) (node (node (lf 98967590576290) (lf 8191246156226359771144) (lf 98967590576290) (lf 98967590576290)) (lf 14966972619) (lf 8121147479) (lf 9150395794262824747036)))) (node (node (node (node (lf 1335429) (lf 8633886968994110799916) (lf 1335429) (lf 1335429)) (node (lf 401445) (lf 7305604284502109274124) (lf 401445) (lf 401445)) (lf 132505178579089) (lf 9445854497302812360920)) (node (node (lf 7527046280383705464964) (lf 1080962874132430900) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 6494001593950499291158) (lf 12550840499) (lf 12550840499)) (lf 16711950553) (lf 3440955)) (node (node (lf 12147990677) (lf 9150666036628746534988) (lf 12147990677) (lf 12147990677)) (node (lf 17248428193) (lf 8191102054232423186464) (lf 17248428193) (lf 17248428193)) (lf 13134550210374361710628) (lf 819740903148535836)) (node (node (lf 6375596059) (lf 1103496267847827476) (lf 6375596059) (lf 6375596059)) (node (lf 1044953874766004360) (lf 8560181059691454447664) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 132507192058063) (lf 1080980468130512980))) (node (node (node (lf 2483134469) (lf 8633995055385167888428) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 8191102043237306908684) (lf 102816082649251) (lf 102816082649251)) (lf 1728659) (lf 2105593)) (node (node (lf 1433735) (lf 8265096208204882935862) (lf 1433735) (lf 1433735)) (node (lf 1098977826827436180) (lf 8560181045397803286550) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 122059885199514) (lf 3244369)) (node (node (lf 14429708439) (lf 1008923970986836054) (lf 14429708439) (lf 14429708439)) (node (lf 8338874188302428700867) (lf 8191291205416773091360) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8781695141208057757862) (lf 954862086109429812)) (node (node (lf 1297054836638056464) (lf 8781325793804024987656) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 42336231399437) (lf 8191291225207982391364) (lf 42336231399437) (lf 42336231399437)) (lf 132507191877809) (lf 1035951068658057312))) (node (node (node (lf 581639) (lf 9150666019036560490540) (lf 581639) (lf 581639)) (node (lf 96768634421388) (lf 8781587004781436207116) (lf 96768634421388) (lf 96768634421388)) (lf 48934106488855) (lf 3211535)) (node (node (lf 9731940489) (lf 8855473083357955145782) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 8191075029336124031002) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1008928926440472734) (lf 3514795)) (node (node (lf 118757994446984) (lf 8855491120846208843872) (lf 118757994446984) (lf 118757994446984)) (node (lf 12027736550504384708614) (lf 7969786164642314584102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712016103) (lf 963870384875814966)) (node (node (lf 12013854883) (lf 7674593206973476683784) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 7969930299621600002122) (lf 7449747535) (lf 7449747535)) (lf 2023635) (lf 136347495727115))) (node (node (node (lf 1400971) (lf 8265096207105371308084) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 8560081965106489327636) (lf 12819226791) (lf 12819226791)) (lf 9076798001593970114710) (lf 3211553)) (node (node (lf 14161191059) (lf 9150639005135377612858) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 7674728324857902694426) (lf 104466155454618) (lf 104466155454618)) (lf 9445746397715736690848) (lf 3408249)) (node (node (lf 18143888187405) (lf 1103473177297993736) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564253833) (lf 8560289140584953397286) (lf 14564253833) (lf 14564253833)) (lf 876621) (lf 1116994971229945914)) (node (node (lf 98967590576260) (lf 8560226073697495678984) (lf 98967590576260) (lf 98967590576260)) (lf 16040845519) (lf 974903) (lf 8634040082585348653084)))) (node (node (node (node (lf 1335431) (lf 819749696892747820) (lf 1335431) (lf 1335431)) (node (lf 860209) (lf 6051252709085342334988) (lf 860209) (lf 860209)) (lf 8855446076609906966672) (lf 1153058410180968664)) (node (node (lf 385055) (lf 9150620987438333214772) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 8191102048734865047574) (lf 12282388643) (lf 12282388643)) (lf 14967087307) (lf 3178821)) (node (node (lf 14295670933) (lf 8634085149367948017748) (lf 14295670933) (lf 14295670933)) (node (lf 140750240481440) (lf 8781442900588476366880) (lf 140750240481440) (lf 140750240481440)) (lf 108203214782563847118798886) (lf 1053928081825431563)) (node (node (lf 10805829787) (lf 1103509466550960216) (lf 10805829787) (lf 10805829787)) (node (lf 13893214411) (lf 8781587024572645507120) (lf 13893214411) (lf 13893214411)) (lf 1080995317913796814) (lf 1008923973604081750))) (node (node (node (lf 10000343173) (lf 9150539918246993887276) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 7674611223571009454092) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1531272257522516036) (lf 3162371)) (node (node (lf 1695919) (lf 963870382527004726) (lf 1695919) (lf 1695919)) (node (lf 4228309015) (lf 8191327228716233981974) (lf 4228309015) (lf 4228309015)) (lf 1810589) (lf 3424597)) (node (node (lf 10134659209) (lf 1053959967663226966) (lf 10134659209) (lf 10134659209)) (node (lf 13758931139) (lf 8781623044573571514400) (lf 13758931139) (lf 13758931139)) (lf 1908841) (lf 98962757812235)) (node (node (lf 1319071) (lf 6125039683181291503624) (lf 1319071) (lf 1319071)) (node (lf 121510062301387) (lf 7674755370644922777670) (lf 121510062301387) (lf 121510062301387)) (lf 1085498367650955440) (lf 1080987065200279648))) (node (node (node (lf 1630343) (lf 819754094939258932) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 6125012668180596998164) (lf 7449485359) (lf 7449485359)) (lf 103367511432038939215151126) (lf 3326223)) (node (node (lf 11879456905) (lf 9150666024534118629430) (lf 11879456905) (lf 11879456905)) (node (lf 991287) (lf 8560036932408750424090) (lf 991287) (lf 991287)) (lf 53332689952801) (lf 3424615)) (node (node (lf 102815008792731) (lf 1080990361923141732) (lf 102815008792731) (lf 102815008792731)) (node (lf 15503777987) (lf 7453340380972290916390) (lf 15503777987) (lf 15503777987)) (lf 61030076604459) (lf 1035927978913873974)) (node (node (lf 8338730055520019054755) (lf 8560054936911655288840) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 8560262138778398425162) (lf 6375989319) (lf 6375989319)) (lf 1728691) (lf 1117019160754192486))) (node (node (node (lf 80999653353768227677749252) (lf 9150539922645040398388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914795126800) (lf 8191291198819703324692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526963769431) (lf 3309867)) (node (node (lf 12013756563) (lf 8855392030659290234956) (lf 12013756563) (lf 12013756563)) (node (lf 4228341815) (lf 7969885237237047148570) (lf 4228341815) (lf 4228341815)) (lf 7181492323) (lf 3187075)) (node (node (lf 88521223348365) (lf 1103463281961631756) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638143173) (lf 7305793452179133595690) (lf 15638143173) (lf 15638143173)) (lf 925741) (lf 1053954472319729740)) (node (node (lf 127005338427555) (lf 6124985642184786214924) (lf 127005338427555) (lf 127005338427555)) (lf 62127843418129) (lf 16712130791) (lf 1080949679992897564))))) (node (node (node (node (node (lf 548875) (lf 9150638988642703196188) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 7453160222693544607756) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15101206735) (lf 16577650871)) (node (node (lf 112711552868493) (lf 9150548929844295155764) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 8781343815899115896854) (lf 16174686381) (lf 16174686381)) (lf 136904298930391) (lf 3424565)) (node (node (lf 46732801187861) (lf 1053954470105088076) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292335) (lf 8191291202118238208026) (lf 12819292335) (lf 12819292335)) (lf 15504007331) (lf 3408255)) (node (node (lf 1302559) (lf 1103496267310956556) (lf 1302559) (lf 1302559)) (node (lf 15638077577) (lf 7969930282029413957674) (lf 15638077577) (lf 15638077577)) (lf 62129856929895) (lf 963886877818667092))) (node (node (node (lf 1335443) (lf 7527109346167288709164) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 7305631306099873546252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1745107) (lf 7449862207)) (node (node (lf 1302673) (lf 8486340043499488362550) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 7453340372176197894166) (lf 1482805) (lf 1482805)) (lf 14967005339) (lf 3342663)) (node (node (lf 10256777044238822162438) (lf 1080980466318475348) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5033746499) (lf 8191237162221244547104) (lf 5033746499) (lf 5033746499)) (lf 131407277777063) (lf 819749699509993516)) (node (node (lf 12819095707) (lf 5903633718300100444168) (lf 12819095707) (lf 12819095707)) (node (lf 15772278987) (lf 8560226103384309628990) (lf 15772278987) (lf 15772278987)) (lf 1076488969238724782) (lf 1053959969609433174))) (node (node (node (lf 11074183301) (lf 9150593961442522431532) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8560145011103226118156) (lf 97318390292621) (lf 97318390292621)) (lf 9003002018649834406084) (lf 3260681)) (node (node (lf 3288473613) (lf 8486511180285328752694) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841239) (lf 6125039693076896153626) (lf 105015642841239) (lf 105015642841239)) (lf 14832738461) (lf 3490135)) (node (node (lf 10805747849) (lf 9150639020528540401750) (lf 10805747849) (lf 10805747849)) (node (lf 14295801989) (lf 8560081973902582349860) (lf 14295801989) (lf 14295801989)) (lf 8121032807) (lf 1053941278180196404)) (node (node (lf 1843361) (lf 6493992579054663139336) (lf 1843361) (lf 1843361)) (node (lf 990906280989769868) (lf 8191291226307494019142) (lf 990906280989769868) (lf 990906280989769868)) (lf 679987) (lf 128649974808587))) (node (node (node (lf 1138699) (lf 8855274923874838855732) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 6125039689778361270292) (lf 11879702699) (lf 11879702699)) (lf 135804653068487) (lf 3277079)) (node (node (lf 1204243) (lf 8634085135074296856634) (lf 1204243) (lf 1204243)) (node (lf 1414164371814629402) (lf 8781415875692177211418) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 12986944728738332016672) (lf 3359091)) (node (node (lf 12550660251) (lf 8855491124144743727206) (lf 12550660251) (lf 12550660251)) (node (lf 8486466157489704943750) (lf 8560172046994641551398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857656139978) (lf 1080963975456096310)) (node (node (lf 99517413499043) (lf 8560145008904202862600) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966989007) (lf 8781650096957661364312) (lf 14966989007) (lf 14966989007)) (lf 2023543) (lf 1117021359777448042)))) (node (node (node (node (lf 1106053) (lf 7822230229749414133804) (lf 1106053) (lf 1106053)) (node (lf 401447) (lf 6125012663782550487052) (lf 401447) (lf 401447)) (lf 14027432081) (lf 8121032793)) (node (node (lf 112711552966797) (lf 9150593965840568942644) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 8781370837496880168982) (lf 3959857203) (lf 3959857203)) (lf 16711885013) (lf 3424567)) (node (node (lf 12147925139) (lf 9150621000632472748108) (lf 12147925139) (lf 12147925139)) (node (lf 12819243169) (lf 8560262112390119358490) (lf 12819243169) (lf 12819243169)) (lf 7047258181) (lf 117656804573195)) (node (node (lf 6375612447) (lf 1103486372243030036) (lf 6375612447) (lf 6375612447)) (node (lf 1044949476048404616) (lf 7674737344151785357360) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 132507192090855) (lf 1035944471588290644))) (node (node (node (lf 872488965) (lf 7896125292435443646508) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 8781370831999322030092) (lf 102815948431523) (lf 102815948431523)) (lf 14430134467) (lf 1720439936224313406)) (node (node (lf 1433739) (lf 8633995060882726027318) (lf 1433739) (lf 1433739)) (node (lf 99517816152213) (lf 7453367393773962166294) (lf 99517816152213) (lf 99517816152213)) (lf 122060556353690) (lf 3342667)) (node (node (lf 12282159251) (lf 8855491114249139077204) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 8781541979780278698016) (lf 13624729795) (lf 13624729795)) (lf 131407143297191) (lf 1116987274916986924)) (node (node (lf 14966841503) (lf 7969669054559328321544) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921925) (lf 8781541999571487998020) (lf 44535388921925) (lf 44535388921925)) (lf 62129856716849) (lf 1117010364392734806))) (node (node (node (lf 73735) (lf 9150620983040286703660) (lf 73735) (lf 73735)) (node (lf 96768634470564) (lf 7969930265536739541004) (lf 96768634470564) (lf 96768634470564)) (lf 9003002018649834291348) (lf 3244301)) (node (node (lf 3288604689) (lf 1080963973644058678) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220161190) (lf 7305631313796454940698) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101321375) (lf 3408225)) (node (node (lf 972865490509791368) (lf 1080987063388242016) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 56630687883331) (lf 7010555472807673069606) (lf 56630687883331) (lf 56630687883331)) (lf 8121098345) (lf 837769595577647158)) (node (node (lf 12013838499) (lf 7010510420318724866056) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 8781623065464292442182) (lf 5436465227) (lf 5436465227)) (lf 2007251) (lf 131950724382820))) (node (node (node (lf 614411) (lf 8855355988668131672116) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 7674566191972782178324) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061571222) (lf 3440925)) (node (node (lf 10134659219) (lf 1116994970223149114) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 8560081968405024210970) (lf 105015911211163) (lf 105015911211163)) (lf 8302034753247350751392) (lf 3506547)) (node (node (lf 18143888236565) (lf 1103458883646619656) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638077639) (lf 8560226090190170095654) (lf 15638077639) (lf 15638077639)) (lf 1071985919098699946) (lf 1035930178205564986)) (node (node (lf 94569074278532) (lf 8560181037701221892104) (lf 94569074278532) (lf 94569074278532)) (lf 16040714443) (lf 8121147447) (lf 819740900799725596)))) (node (node (node (node (lf 1597573) (lf 8855247897879028072492) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 7453178237092054122508) (lf 303113) (lf 303113)) (lf 16175079633) (lf 1153058410315284712)) (node (node (lf 7527046286980976582794) (lf 1116991671688265780) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170915) (lf 7010510428015306260502) (lf 12148170915) (lf 12148170915)) (lf 1843417) (lf 3309887)) (node (node (lf 14295474325) (lf 963886875201421396) (lf 14295474325) (lf 14295474325)) (node (lf 12752126112) (lf 8560036935707285307424) (lf 12752126112) (lf 12752126112)) (lf 1892455) (lf 918820095219302428)) (node (node (lf 4228112407) (lf 1103503964429336596) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 8781541988576371720240) (lf 1663051) (lf 1663051)) (lf 132507192058031) (lf 1117009264881107028))) (node (node (node (lf 4630618117) (lf 8855355984270085161004) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022243) (lf 8560036924712169029644) (lf 129205167022243) (lf 129205167022243)) (lf 48933972369477) (lf 17248952545)) (node (node (lf 1695879) (lf 954863183272247350) (lf 1695879) (lf 1695879)) (node (lf 134152566636692) (lf 7674755344256643710998) (lf 134152566636692) (lf 134152566636692)) (lf 1843421) (lf 3342673)) (node (node (lf 14429905047) (lf 8855446079352376918102) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 8560226086891635212320) (lf 1613893) (lf 1613893)) (lf 9076843046387410583718) (lf 963869285364187188)) (node (node (lf 10625756950164884652048) (lf 6125012661583527231496) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5167996941) (lf 8781587035567761784900) (lf 5167996941) (lf 5167996941)) (lf 141303419117745) (lf 1035951068926492768))) (node (node (node (lf 1122439) (lf 7527091336166825705524) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 8560262104693537964044) (lf 1433647) (lf 1433647)) (lf 47834326425623) (lf 3244303)) (node (node (lf 10805715085) (lf 9150620988537844842550) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 8560009910810986151962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 3539297)) (node (node (lf 118757994430600) (lf 9150639026026098540640) (lf 118757994430600) (lf 118757994430600)) (node (lf 12027736550504854511622) (lf 8191147093527231856678) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16712081641) (lf 1008906381149601846)) (node (node (lf 15235080355) (lf 7969741112153366380552) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 8191291228506517274698) (lf 5302214727) (lf 5302214727)) (lf 2023603) (lf 136348770959460))) (node (node (node (lf 1663115) (lf 954862083760619572) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 7453340371076686266388) (lf 16040452263) (lf 16040452263)) (lf 1777753) (lf 3244321)) (node (node (lf 10403111059) (lf 9150666026733141884986) (lf 10403111059) (lf 10403111059)) (node (lf 104466155389082) (lf 8781532969282489057306) (lf 104466155389082) (lf 104466155389082)) (lf 9445746396616225063072) (lf 3424633)) (node (node (lf 1279038238836817932) (lf 1103486371437723656) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15637995657) (lf 8781650069469870669862) (lf 15637995657) (lf 15637995657)) (lf 876589) (lf 1116994971498381370)) (node (node (lf 3691372583) (lf 8191327221019652587528) (lf 3691372583) (lf 3691372583)) (lf 8781650092566125297862) (lf 7986798679) (lf 1008892085149630492)))) (node (node (node (node (lf 1597575) (lf 8486322023603420708908) (lf 1597575) (lf 1597575)) (node (lf 860169) (lf 6125039685380314759180) (lf 860169) (lf 860169)) (lf 1728595) (lf 2105589)) (node (node (lf 647215) (lf 8855491096656953032756) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 8560036930209727168534) (lf 12282388627) (lf 12282388627)) (lf 14967087259) (lf 3195205)) (node (node (lf 7822230220957683957892) (lf 8855446078252865290324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17181311136) (lf 8560145022098342395936) (lf 17181311136) (lf 17181311136)) (lf 108203214782563847118569510) (lf 1116978478555529244)) (node (node (lf 10805829783) (lf 6124949611188743929864) (lf 10805829783) (lf 10805829783)) (node (lf 129206509478091) (lf 8191327243009885143088) (lf 129206509478091) (lf 129206509478091)) (lf 1080995317913796782) (lf 117656804687958))) (node (node (node (lf 11074084997) (lf 963864884968865836) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 7305703363693911605260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1531272257522515988) (lf 3318163)) (node (node (lf 7600842271574581133446) (lf 8486466144289054965814) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691307031) (lf 8560262110191096102934) (lf 3691307031) (lf 3691307031)) (lf 15101305037) (lf 3490133)) (node (node (lf 14563860629) (lf 1080981565830103126) (lf 14563860629) (lf 14563860629)) (node (lf 14295802051) (lf 8781650066171335786528) (lf 14295802051) (lf 14295802051)) (lf 66527500755045) (lf 98965375451188)) (node (node (lf 1319069) (lf 6493974564656153624584) (lf 1319069) (lf 1319069)) (node (lf 114912724082829) (lf 8191264204709729747014) (lf 114912724082829) (lf 114912724082829)) (lf 1153054011731607728) (lf 1117015861950873696))) (node (node (node (lf 1122313) (lf 8633895980591412068404) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 6272586620770541846548) (lf 3154468903) (lf 3154468903)) (lf 122610110881943) (lf 3195157)) (node (node (lf 11879587985) (lf 8633995063081749282874) (lf 11879587985) (lf 11879587985)) (node (lf 991285) (lf 7305676349792728727578) (lf 991285) (lf 991285)) (lf 53332287299617) (lf 3457383)) (node (node (lf 10671595675) (lf 1117019159478976612) (lf 10671595675) (lf 10671595675)) (node (lf 14430101703) (lf 7969849215037097885734) (lf 14430101703) (lf 14430101703)) (lf 13355938164155175485482) (lf 1035927979182309430)) (node (node (lf 1351717) (lf 7231916385199915925512) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8781623067663315697738) (lf 7449731143) (lf 7449731143)) (lf 1108019663920054450) (lf 1080992562489983082))) (node (node (node (lf 81000834017446539126980612) (lf 8265105214304626065460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 8781650059574266019860) (lf 11879702701) (lf 11879702701)) (lf 66526963769429) (lf 3326251)) (node (node (lf 14161240211) (lf 963882477154910284) (lf 14161240211) (lf 14161240211)) (node (lf 11732412989545260630046) (lf 8560181047596826542106) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6913024067) (lf 3219847)) (node (node (lf 720662262378037388) (lf 1103464381473275916) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564237449) (lf 7674737340853250474026) (lf 14564237449) (lf 14564237449)) (lf 827469) (lf 1080976070084001868)) (node (node (lf 127005875298467) (lf 6272559594774731063308) (lf 127005875298467) (lf 127005875298467)) (lf 12396716465226540220432) (lf 16712130775) (lf 1116978477548732444))))))
set_option maxRecDepth 524288 in
private def p21077 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32d6262862499670a4c1584cb180b206ac05f4caf862a1892656c38902a1324e02c8c928c8b06d433b8645009d16de2db86249957030c017804e9953130c3124ca7804607ba652c305017d0cb615981f080fb0cb403e4c8b84d606bc6454ca38076037462e824b012a0c445f64c97835e193a63cc3110c4931ce2d285a317fb140c2b64bf98906109461d4bf786460d425f8c591017d29b607781388cc30fd4380464f84f22ff2085c07d02161984327470589b6114c0db8c7302491c0613c85a48dfb009c00986fc8dff09e418641f3980207ca37ec0f9056607aa37cc32306a50f961f283668de310342e0400180fa0004113465183120cb6328867903690cae196832b0bbd0b563188bf4859b0b342eb82d48c9701a432546ef80922fe2376c11917e11bae03787008dd301a463c45518c721542372c18b192d1ac603486b08dc717845fb407f80d201fa113c06d044d056e035815a86ab01541aa435380aa0d4a03ec06900f90e66037839886a301541a8435780aa0d5a095c051025504960288124824f0144093412980a204a2091c051024502060348080873701bc1cd46e18bc229b236ec6f90dd51b5637c86dc8d8b1be4362468f8df21a3a330c6f10cc11aa637e86e8801b1bf4006469b8dfa1aa2346c69b0d1919c634d86708da71b5436946bf8daa1afa36fc6e50dc11b6e37286de8d931b9436d463d8e0a18f234cc6990d911ade34c86b68cf31b8c33c469f8dfe1a7a2e4c6ef0b911b9e37685c88c7b1b9c2e4400d8c7a0032629c0ed00a2314a637c05b18dd304e03a8c12983b18c460e461d8bc2187230dc5e10c352fee2f08bfa813301c404c409580e2025215ac5e50569080e02d8202875701dc1d5420b80b6082a103c05b040d081602d82048413016c104423f80ea08fa11cc075047108ee03a823a847b01d411e46d980ea1b6230ac5e10c2911262f184488273016409c409380e2024a048c0710121025e0388096889f178c227444b8bc6112a223c5e3088d11362f1844c8567179415942b78bca0ada30bc5e10c2d05ae039816a980b17946024ca18a1200b2536c4890bfe1852501ca6d02e205bc5014a6d945205cc5364c9f98e606d21b3c05d06cd327626a86cb885a12ca34bc6cb0d2d326e310831895330aec15e8a988d5f1a643574c99881a0f0a64bc0e902453256014834a9927067c05f4c91839607ba647c36308e1196613985a687e30fc429d40a18cb20282646c49709ed322e0718c8987ce02fa325c64b00fd321e20b84f6990b16bc1ff4c8398e606e2355c6ff0d55320603a8267017d0a2614480be98ff050c1c9468181421a040924c7d80b609a405f4c7b881e02fa358c02f00fd194e05086530dfa1ac41ff436d86da055232ec65d01411c062ae839a8803137420046e98ca60282030c7010dd21722027c04f00c100c6027803100c131360508c4d037119f6365867c97e709b42d346a78d321a9a325c64b0141195632a80a0880302842008bf30ca531e602780c300fa018463bc6450c9d311602d8c44844b01b41124c758e0e1a4e380869298e7199433b4c5d80e203641258c5c98e306c418d4c6f84d2080a636c36308e9190632086be988b09a46224c6b981a138a37bc6f90ded196e32d80a08d8f1b1c36a870c8d771c0435d4c69851e0b9a633c5f3099618b2632c1a70619312e625831e98c70a4417e82e69897035c62547038e0a1c0c61a4c6187d202fa62dc0d518b5191637886448d231c143484c5f81760c32326c6ff0c99317602180908cf71bfc33d464b8ca61bf43254c5b80e200ec04846578cae028262cc0a106a6195c351c6f10d45315e076863e98ab1a04050463f8c7e0282332c6f10cc91a0633286f10cad18fe32c8667024509f605085af0cb609f431f8680989701c40be8c4a98a70644091466b8dfe19aa628c1b5014231366268672989f0c34135831e8cbf06d408586750dfe197a0fac27505a507b60f6801503e9313637e8652989701040484c49814e02a41864c4780b609d4622c1cb0405310e02d827503960812620c5e90c562fae5f58610987f03741464c3d8c0e04dc14e82d09877178c1a184c3088d075e0ea81d70bbd021626380848c83190437d4c3983620c7a61bc13705a530d62f4862c8d0b1c043424c33822a30c62f28293056530be3008c20985b30040164c2b808607ba614c5f50c59309e2f18425090a131408b8448984b178c14a811d0565308e2ff8489184318d430cc5e10c311bae37585c8983f10542df46bd8df21af22a8c5e10aa217f430b4c1d8bc2155c30a4c1b88b61ae4361c7050d85306617a82f7054208ea60bc66f0d0f1be434341c185160a0c05f4085838202140c14c158b9a2fb2609c26f0475304625d83a50785303e2708c0d8dee1be43684c0b839e073417c4c0985ea0be403a81cd04e208ea158c5e505611876319861c980f1a94333c6e30ccd301614a82b0980702c405b802c9803073c0e885de97ff16e42e0826d17fb0fd405f4bfb8c6a187230dc5fd0c352fe6014832b065a047c15785de97ef125430e4bf58bc218725f9c6fd0d612fc608781e7005911ce13685a488db11cc2ea846c97df173c5f6c4c70c491b660e9823888331c0436c4407880e106405f4beb8de62fa63828702926f2fa448f847b126d2fa623e847f123110ae214842b0059) (ReplayFast.packedGroup 6 0x290e3f482dd0ecd1dce2a7853d0c2e1dbe2a587d68edb17f430bc6350c2d1d3e017864a8e530ce44dc87730af21db2249c6350926186219cc3391ac20ce43a786351aea29ac50486170aae15543b7876d0ee61ca405780a30022008c14681ef04f6078c0fd8b40941317fc63b49ff8d861172393c1c706350ce650483390c761c9a4fdc07700ea174c2b6472780ee01cc25b84b30baa2ee219cca090d621c9c4ff872f0e420ce425f89fa86731e0c03d87d70f0602bc0568071004a0044246879906960c3419c82fd1485282624689ff14121cbc548857d0fd12a46548807700e22d0e2068ab189760f1a548c3b113fe1c9c5048d750f061e6439780250022008c3eb834b03de0ce40f18a91057e2d0a504cc231ad928165588a09075e2812558c3b3076a2ac26bcc2fd15572aac15f8b609aef18d418d4d75815e35ce01182029adb31dc6b5c6351943126c30c4c77816202b403b80730baa135425a472798ee1c9a5dcc4950c312b262438d0894d718d405880af015a01dc03984b7194212c4259830d0baa18645dc831a8e6712fc3994a69838e0c7a530c40b09ed27ee03b807113f5172635f85c8948b131c1e3468d8b061a32511c07700e612c2510c491089127fe4ff8d6c940317a430849ff85ba31da4fdc40b078d1cae2bf872a937301c403a828704a11ac603880730d611f06532817113f51d8e2a3854d0f851cce03b807108220f1a360c0750ec61b040b8817314d11b063b1807100ea27fc0b78a208d6313040e181828d1b16043bd448d80ee01cc25c848c89cb1a34360448d884e12ca1d8c0af015a29846b58733091a0c3401080ad027204840398c230e421dac14883b105ce1a5434786b1027a1392358c0730ed60484511814109cb26e410885f505850ec601080ad0ed604e403b807100e610b465086b1198612d43e08d6f0f0613245228a0118520ec438686d309c912363998a61004202b409c8d73159212345354d738c6a29aa564ca61015a008409c8733159135c6578825294bf14f452f4ac99a1229ae17e876a94bf0fe41c9476380e201d40398a11159205d452f473394d602b4057830d0c421d8c3994d6f8c421b2a3b1c07700ea0c6c09d82b30bb615b43b14d6d85ba1c9a3b1c2dd0ec51f8e6b685790ae61f8a6b6c7c90ae21f3a3b1c7630ae61d6a511c07100e6284e5118a128e670b7416f873294d702b401086b10271288e5008a6b02e6288a509ca13159931de2c0875a8d9704ec18d46b180ee01cc365404f805e013c63b86b09ad701c403981bf1ad312f40c14d67837e0c6a6b2c76b05b21d32320c641087d1b7636e87089ac702bc051828c9ac31ddc16e874e94c31d3c05680210272308c16e8776942729840ba8a12940305bc0b88a009abf09bc0e982049abb09a46ac4d5b826e1094223836908e107660ec81db0bbd196e03682590cb535660e58204977313ac26a4b2783d2046415b4b25964a136426f8b26964b2ee426e8b249aaf036412380949aab069c177816a9aa717c43154d51834202fa6a7c0df0347068c05f4d4d84ce09146a5c1cd047127966a589e504222d626a5c21d041e086c4ed47038e061bca671c42d19c535266a280bf00e60be26a3c55d0731351603a8271017d1a0602886809a87012c0164d418a0a18142ef4d3f850a021c12841a5834a03dc09c4c55831631540944d3d81b2025269dc30105360bca69cc4c7011e061269bc49709e134d669a854f0a96225a69ac8a30a9a2252699c26b061934b6696831e9a632fa43144d2f89362fea68ec6350c02071c18d831f04d60c340d781ab1a3a187624c861c9a3b071c3098d1c9a5b322c27b4b5d9a4211e42658d2905f61aec5ae4d2b8362138a54dc2bd153534a62108479087d349e25b86249a4310846904d2589c6348e369870c9a4311e4633843f1a3f1af43844d1d89ea0e1c0aa4d1b822a0aca66dc4c519b534662eb8d17823a0aca68ac6310c2d344e21684ae9a2303c40b54d0f89761892686c6350c49342e2f086310c4934262ff86189a0f12e421384489a0b071c31d84f69a070a5417c4d01852a0ad267fc295056533f62c2862899f7181c23a4cf98c0e0b42643c637190d33de212844899eb15343084cf38c0e04dc1684cf18bca1892677c6370c4933b631d81c3063533ae25d83a5095933a625e8ce299cf181c09b848b08dd33963038137090a11ba671c163095d338621384b9088d337e31c86248513109c256428185020a2266ec5cf0c49336e08b844899b3041c0bb4cd7850e0c7a66ac2e919a71a443364cd1846615a2667c23305e533361198ccb852a0bca638c28f05d12d763678aa798e2138a54ccaa715320afc5ae4cc98c761892663c2b3008e0ac2632c27105de3192662c07101ae02fa0f5c01303d5330e25d84b28dcf147436d86e6998301140494c898c9a1a82590c1a301c23222578c5e503e11a5e281856685ff096c32d869705fd29de06383b5006e192a522caf114ee05cc5224a2994520ee45904cbf8076024a553ca99154d32f6268842d095932ee0d280f702d532e615e812289eb125c277c4f50c4213ba65bc0fd052a05aa650c42d096e1334256445f8272117c0ab467b83da07bc14b82b280ff032401b83b900fd03fe0b580ff09590006326867b00012f5e2858ca0977f2efc1e983dd17792efe5eb83d1177d)) (q (ReplayFast.packedGroup 6 0x1ece378831904ce08fc00e874f9902067418d4715802a004c11f80b902d51bc605480a7047e009c0b5466f81e2047a336c2fd1a41192e166860884c729c4378403782ee12ec1ce83a100ee09040b482f105de08bc31280370f7200b420783450795066e2b885730ff900de2e585e1075a003c02c805b023e0b5c33683bb0e761ecc02e805b00ae01342f0866f006e041c38f82db0e2900de4cb898f132226344c98971033600dc13183dd0186192a337c05b00b2260c4be897f1302041c16087148cdb017402d805900ae01342f083ad0e7619b4337874f020e1ece3cb82db0ea51d3e02d805900ae1ba438a897712ea0b044b9466f932e26544c7898d12e20f4c064819b04c61d3a336c98312de25f44c28987131625fc4c0819b019a0f74074845904c61a020bbc159073a0e84110807700f20efc04680870cde1ecc3dc8db9123a05dc33685730fed19b666c866d0ae61a4463888e49b7b15c42b9894e9b7322242b9888a923b246c2b9891c82ef1fe40bb88e68f7308ac0b380be8f671ecc2b987b88cdf091c3378db898eb0bf46318c750c5536e66dc86390e9333543a44db980ee0c646dac2711aaa069c00d80be99ab15c42b989268e9324bc36bc579124919c62c6889a8cdf091c03c815904421d2466a8027003605a40b2823f1a8a09cc6c3866f0ae215cc3fe817711d919be6c3831703620c6431a87df0ff611fc0838cd90cde19b433886f70d7a1a4436b843f09d2170c2e3861105d216c44794cd59aaa36d431c8cd51b7205aa3fdc7fb0af2201266ac0770456059c3e280be82ef041c1478cd502ed1f7e4b6857912c51f2e2c584cb17d51f163e285710ae61f2a3e2c7c50af21f7a6ddc2730b452c962e08a718b7e29be13985530b4d1d261238749003605946a2831909b318e46d9443b88ee29bc26c84df164a10ec5384a6f94de2ed426d8b228e93091c03b8d551b6a18e43a4802d045202fc6dcc19d062d1d263a185710e9136de23f8479110d36d66aa831894fb0b7442f4a6f887629f426d8a6e9b6736cc4498571112936ce2bc8573113d1cee39d85730e85117e0d6845e8e0b063c3824ce7885a339a6adc4851ab5193e038864e8f2b12ec3ca46eb87b61baa374c02f0dd136be25e8dae9af7131c6bd4db18c72335a671c4bd19c51b9602886e4959318cc564472b8b061caa36cc26f0db136be0b184b09b5b01ac0368c709b570fd413980be9b530a6c167448f884e123a6d3c483088d3696245846c9b4709a41044da1804e004c0f84d9f8396081a6cec2cd0ed1366e2ed853689cf06c42734d998bba0b4a6cbc29505e90d5619183549b2b29b40ab4d938a92150c4ad49119b2624442bd8579120d24466c989610afe24426c9c5710aea15cc4844d9185f20914604464f80ae03543274c9f81da05c40628c9e997f035465f4d8f839a07ba6c6c427095d362e0d48d109b13141c0164beb8bd22fac3144d878c7216fa53fc99714fe189431c85a299730be41864c1383a6304a64fc18b193e32e22cfc5090746159a2cec59d017a167a6c2c2690409011602280908f0b36143c4847d0f09361623f847b0f35360e26381848cfb173c2e584748cb7163c29a4225844a19f432d4d8182ea01f6062807c9ab7181c6ad40058d4a1a8c3338657000a049229cc5d90ba611c229ac5390ba614d26bfc5e90c5135f61d285669af7023c1e54d758da634a42718103036205326b6c4bb19e135862ff86169a3b108421e4c9580b6015c4fb821116e131de05b80b300ba016463b84d49843017402c842508e12fee3ab81fb0f692dde24d805d00b6016402b8c9508da2ddc4fb89b113b227b415f8455185e1d525bbc49b1842126c64a8bfb0bfa016402e846d016e02d402d85570b4a08445b88b69153a2ddc22a87a30b161eaa64ac0b70166017402c84d50bfe31de216847098a3180430b4bfd897a18925b2c05b00b20a4c16945658d861b322b1c5630aca14c25adc23f05360bd254bc4bd030915be281856e95231664281853094d702ac05485a69487063462847b783ae080a095c19101da04aa3d6c3330bbd1ea625d839d197907260e4841309e50f962f5861087230e441f28394891f123c61d47a5834235123cac3a507911dce04782508edf004c64a472980ee01d45fe45a186721ca4371876f0f2a1dcc2d0876f015e008c1018729076202c40568c230f4a35ac68e87b68b4307ec3b787ad1ad60ce44dc80b1015e168439486e30ede1e540118203076202b401285ff06ce0c34521861305fa2a5c5b28b5b16be161c22a87a8948701d40398b4d15ba0b8c5b147ad8c6a27ec65047958c6a26e403b80750ece1f6414881fb0bf21f3c52184fb13f615ac30c85850912123c37387ad08421e52521c9b90fc51ef62c6851c8edf0ce44dc8559067226e4521876f05ba1dce2bc875a8edf1b8c057802304061ca4056807500e61f743b581fb169a2b74171830d16c51b8e19c89b90a7a1dbc37186170ee6153c2a287dc8ee71f642a387e88dc71dbc29e80af0046080c394833913720ec405880ad14d61d9c3ec85470fd218d42ff86e30f5a0c343de84d50ee529ae2a7876f015e008c101853d0e520ec405880af015a15143ee875f0c6a1b8437187a50f6f0c3426a87b70ee7132c6bc476f867226e43b985fd1486153c3b747738a7a0ce44dc86170ee6) (q (ReplayFast.packedGroup 6 0xc0447340378f720e7401b807711e2200425d850d115e16046858852915f342c4b1450d897622bc31c8cdf0b9e174425781670c1614340e0831f063207141818d488b8f171c1564801806e1ee44898573097615dc4004913806e23c448985730aee247249ac1c1063d247616d881c922700dc45787b891e323c4483c81511e7160444948f18ae615dc40948ed8c060d8c23548af897622ba473cc131b5122be69d830119be304c2e58da890b710342a985b8906b16142dc47ad86621eb2400c5c910991f8623d847f12691f362bb883a8f8f18942e784ae8f7300dc378c6df0de11e4614d830105e91bc637885810afe20d2378c8490b06241a36fc5730aee15d4418417782ee20542c1886c872f010c0494037806e0e5c31c82870cb2093c12883ab008600ac0f840db81b6024a32cc3e307de16fa21dc43502d212ba1cbc2870c720e5c2a885570cb10e5e1cb8037050e1e442b9857f0c72244c36f82db115d0e5e3c882870c720e5c36f82d911990e5e1438639045e08ac01b83970f72172425186f10aa215d445589050bea10ea3dcc791050e00dc2ba863912161b7c16d88aa8dbf0c0418c443b8442163421d86df0e161ee23c8c0370f211ee63dc862a8f8b0f8c1d547b985f60c6232cc5c10b760f8c32c47918f2215cc2bf886c8f2321ac2ba88928ee318c42ab8bf48ec3254423c89408e8b180c298471d8a9a224a114c32f07d60eaa0bbc5750ae621aa01bc03709760e7403b8cdf050e34fc2e785d1049e094425782f3011a059c18180bf003a07c201bc229006e05dc38e87c5081a1d8238ec06b00d21d1438e87910ee233646698dac8ec300dc3b087b90f8b15cc2b887cc8f731f842bc87c68ec30e7431c8287164905de0bb8801077e1d84177839d00ee216c3e287b901c2038c18e47618ec205da400c17702d212ec1ce83a1045e01dc47387c5005a1ee404682851001239e0bb885b85de13ca402cd2309c11ff62718c0d0c211fee2488c3a8ff3155429a47f5802e07c23e5c42f00591d3e09b8da48e9310c401647158b16150c62045c78b8e10fa378c30116b51b5e2f8858b0c511a1e18582d08ce306f418d466f8b1219c2329c4310bbd189e16e885a8bc3034c329455f85ba2282279c639123900de114803685af36540aa42298abe0e741d08077037e0b5c04784bb1a7208a40c142d7803a02d411f422982c2057c2f0822904ce0b5c27945e1847e02fc0e6828504a917262f08d0c8abf023c25d8163030612bc2ee8bef06260bd216bc04704a9072631c83188337173c66f4037897600dc25785cf03360dbc3a4419b806e05dc3fb84bb095e17742ea85cf1a260b5c0e4836f033510ee27e858d0abd066e664857303360bec2b888ed05fa0b3c467436f8c72343a16bc03702ee12ec25784350bb217542e7841f1a260b5c31384bb19920dba1e0c6bf0df628021b7c6390c6a0e746dd87f709760f0421d853b0a660dbc1b483ca887719bc2f9843b020e1bc435f86d70fbe364c479828f0b9110ee3fc84790d0d0f06337839d1b761fdc25d83a100ee0f041df808d010e047c279801d045202fc21d85330a7a1b5c35f86f1020e1fea36bc6fb0fbe11ec500443b8cde1b5c08381bd0ff210ec34346d78be61b5c14785c90de21afc37d87df08f6364c30846f19a5210fc23d89568b9325544b089671a5213ec2e446d791ce23cc47884cb0b1629fa337c9450af224f2313c5cf1a1d13ce11f80b500591366090845c85af173c0e4c4bb09b218920cdc5731b7a066c69081070ae21ff20cdc5730ae224fa0bbc4bb095e173c31285dd05ea08bc11584351a260e841ce8077060a0c4c18083110272066c00781768337047c0168057029905de05f808d04aa00fc20780e4806f00dc31d817703921c5433784bb19761fdc1ce84f300ee1bc46da8dbb199217442e582d70335098e40481071265066e131819b0c4e041c66a42638ff6098c31381070dad189e4cb898f0c4e2662131c8f311b224bc17e8107131d072625d839d00ee07243dc87c508220a1c131473b8b16354a279c6f1082213cc0ce816b004e006c11f8c8104e616fa0bbc077073a05dc3788db50e761d3c18c4413850e361a0bbc4bb073a0e8403b8169045e1cec3dc802d0826021c27983cb01be1fd201bc177006e1f2c6dc480187961fd602582548f9718e431a8dbd05be255a178c05118a905de0bb82f1006d146628c8bea8d2b11f43e54687900a201c40087f50996150c2c58bea85e31d8403b839d0de236d4178840d0e921fdc1108db30d0e1fdc65d85730c6a15c44b282db059a233a343ccbb02b21fec08386350fbe11fc34a85790d0d1a5616d82cd11991a1e4b088f3051e0ba434a86870d7a0ab4289844092e315c44b2476185e208bc1ce8077081e1ee4007866f00b2015c00781f112e20952178c2f109760f2c38a866f19761d84013816b033a05441bf814c8f6706c418b4761847e099c0f882548a1b1f9416d876085e30bc411782ef02d212ec1e5839d074201dc1a2866f005a1ecc31a850c92e30c540a6450d80ba016c02c82cd1b4a1822178c61f05e212ac2ef822f02d212ec1e5839d074201dc1a2850d0cde00b43d9c05d00b6016431c8dbb0a6a0df40f88255062a054201bc0370f6525be13985ba923b0a1c18c47b380ee0e743788db50f651fde0e9826f047d) (ReplayFast.packedGroup 6 0x1c3435d8d74887b017402b864b0e0e1c3435d86d3087a380c270464b8bce017402d80590c5a18a417d85850a6a192a320c75909361804059805900ae006c007864105ad0b9e3ac85d50a4602dc059805b00b213545b48b770f5e0b643b482cd05f60c0463387750e0e0a3c34982e702b21efc3c084c3095d2da6550860105b227c2550c4cb0f5d27b602e805b00ae27b41088b6893e3132c3aa49b580b601643cdc2bd05762a723acc5ff0f361d645fc87d38f021efe2bf87d28eb31e6c30387b505b62fe43a8857f0eb11ed616e87308f37122c592805900ae006c007811f0f1306fc0aa46418c82054a3abc48318411ce602d80590bb6174c169463d851e18f238ac4b9095919060df811e8a4719043df8d250a45190600e87150f6a36a42f582df05ba1ce43ab82931a2e0acc6e9878902061e6c3c284210c8218423fcc639050e16ea3ddc6bb1a391c5616f82dd0e2a1ce2291c5230e720b7c16c87bf0eae1db624d8c2e8a471eec291876d0f7e0b7438ac7570aab18145b245238e2a1eec2918b650eae0b742aa87be8f771c5405b80b50b491c563dd805b00b21fe43df82df05ba1ce43ab82931a2e0b3461b8b650f0a0bec30287150f691fe63fc8b7700ba016c02c87b50b1626d45508b6b08b2308c3cd49b596ee132402e805b00b2015c5fd82110c020b4c4da89f10bba116467d879a8ff3017402d87f89c070cdc1fc838e88a311443c2879708f21efa700c52f1b7d37fe61881f0890f17fc24343d989920f62473c4bf11cd335625e8cd49813130c604464f835e193a266c4b70999058625e81609bfb180436f463f80a218fa17fc18d05fd0016028800499df33bc0424d2389c2348c3164dfb86c6122c1c94df9850a09fc05f4487890e18526a7c26d1a9d200640085b88e071c0c5004df784aa094c13f823e9beb02e405d85a281ab01cc03b84b2812b035404a4df38c0e11c26f8c5db0ba60b426f7c18d00f937b629685de9bd7181429b4de9826a05526f3c58f0b2e08fa32ac13102010006000865494d729ac2df4de5839630da6a0c2931a8113362668d1291bf160c2bb88de9bc7163c2b446538c06194a6f0c07300ea0be26ebc0771bad377e0d782f49a930f9c26a416182c235226eecc9d0961376e133826d0ad137666a6856883d7009c0f54dd7865200b25dfc28704a90f661ec8bbe9bab09c411f4dc79b8e20626dcc059035603ec3e58138985318b46148db89ba704dc61b8cf91ba309d41024c0d981a12ca6e7c2790b4d37361d083c29b97057c2574dc98c0a0a7c2ef48e391d6132c4714dc790d2088c4504299852e0a64016429f853a0a7a6e2c1ad02a9370e2168dac853f0a7c0164dc1936611644f74dbf84ee08125c4cb8917520b8c5874cef898233ba522c08f148936f609b82cc9b77045415b4db98be2235a4f2c9e5043e087410989cc9b6b03cc07a85de8bfb17a42fe4dad897a12b26d4c5470f691d763ae85470ed1352621a84ae994b0c0c652401f801e007c02b805d06960e32686c6030a6533560b184b2991b175c30c480b85be202a643c30b1a912ee6302853294c3125c643498b8be61b1c31445fd8be617d446144958bfa18cc24a85550c29239e319849514c11b7e3198bb88817125430a423588163232042c235010a262c36f88e711991b7e6868235010a258c66a82db1125021604285d10dbd30ae0e68c2a9b4f0b746c1c2df10b91b7e36f84c71b05365623e89169443045c5104235846a0b7c04282950ae6364e2c0881498d706c463549358c7224d26c4c6030bbe32662828d8898130d0c64c4a7f930600b2363c6c708b927fe6138878810b02144c5c4bd1316173c6c1497f93fe1bca042ca7f02c630244bf82f9182602126c1ccdf109133de2418cf6846b343411a8ce3909a15dc4b142359a1a354a042c16305f2076c01582f5060a12f4671842d09a212cc11a8085075530de3038c369aa716042b988529a63058c3c8422584b20892045c08b1b0534962ab8d2e9a1b308c31a898b0baa3282674cd250c59307629e876c891317fc2448c1c909321242b885770ae6212a4c5c4bd02c633a4259898b1819161e27e85f90b0e14760fd851c98f7100c63d4d0b84ee1eda66cc0ab09a933560b18cd484f709ec5ac4cd3852a346a35ec6bd19a610fa66ac29518123012669c1030565320626586d698e30fb41d54c5787f21324270485785ba215a62ac4090b71303e3018c0e983309dc101469d839a2652006c00d0d3a0cea607c3630a6d262e056898a981b0fb426a4bf380ae01640aa4b5b85420bca11ac01d03ba08d405f4b2580b2015c0a94a7f80e6008c4bf4a7185ba21824ccc2f505ee01d4150499780e601d417b42a185420a8c016499584ce08ea4c9c329075526462128da6931f014462b4805900a18a24c6c4cb08fa20146bf4945822e25124c5c0b9035e30624c3c4cb08fa2faa473c3011a76181c47349858aaa1db230dc5550c352586180831a90a317c42c584cb1a612126428857d0af22122428c9610b0221424c1c6050a0e177a4c0c04101230364048497f85f20bd4138823a92fb178c2618cde92ef176c1794037806e25d62f184b919bd1fee21387fa92e712e4213804b008e11324b3cc0f140125160df8184923b11fc462491387de16e2457c4cb0c5120065f985c08f731814169450d9a76)))) (q (q (ReplayFast.packedGroup 6 0x88c1a684bb0aea1e0a1a6c0b1015a01dc0398ddc8033006405880250a7a30746b083668447006405880250a7a088c243849506cd088e70f8a5b0e5e01d43ee8d410fce006439987830d621c8403d8637069a01dc038807500e6123425b84cd01aa12c43cc87b10bba132420b85f31bc21ddc1118a3d14760ebc60d847714cb071c27b4a5b9372387a3eece1d0fb915be03b80750add287e2eb85db0a612876038807504a11f063e08a5a94132874562817314c9102e038801100ea008c0f8824c867305cc50f40a39a060ce200cce2708161f5c2a087dd016202bc0568019014601d4039853d1906152c3f48e210c2b175c6cd440b8a7a126c05880ad00ee01cc504840b0c2a18846ee4a0980ee01cc2ea8a091c5312dc2594e278a7a31443eb80750a82152c3ee87e91a8215cc3f34e2199723882712c07700ea15b20dbc171036d388e35183529c43265c7054e1f9c3e1f5a681c07500e6340a70fc54b0fd138762a087d69c370444098848502a53866014843319862dc65b884ac9c2f38541178b5a9c2b00b40b489989c27094c06c8092846f301467f8047046d384626e818f0371383e1f787009c1b0e7c2b34e0b93720ce24c4c6e91311221e16e88869c130dcc23a462785be189a6b8c5d1004601d400880711bc235c419c4e0786be11c2702c22b05e5380e0e184f09bcb08cc69d47858f0a1eba46bc2d911ad378e2cb85ba8bf3140c2b44237846608dc0f7451d8bf2147265ac5e31969075610181d50561377e6da802c9b17330c6c584ac8133010404c4daf852e0ac26a7c3f51a9d36a61d28dae9b3b0fd41f68696951706a46ef4195832206240ca8a8a9b1b1094303813708e135d62f184b90c491b1e2f986c70c59025621085f318ce132c23c86c6807700ec04a4ce5884a339260dcd1d0842306a17bc23305ee0bcc2ed84a90ad935ce1fa8c209a83140c6f14d158b1e1a5a507c17502de283a5a3c3a106690b260e582c904ea080a533c273047d0876533821d0432084c5a04a6794ce083410a8b5894cf2d1c1078b4494bb130c22749fd93fa29740b88a66990b33ec64241e383c2078c44b4cfb8a8e15342a7895c990b32144b2854512bd32162a0854b12d5320e6b980be984309e42d14bfb81da04925e6c1a705de03fa541c18d1505264e19383d706a51ece17d87b287c70f8c4c94b71835205aa508c06d00d628425b5c3d507be29225b4c18b1906048a55ec03f03e129ee31984f69443074c137820287d70fac197836693db07b464889a38526011c15943e187c20f542704833874a330a3e9c60306c614ea3dfc13702a91ed61e783fe890f18cc2434789853200b408782b28c03180440d878905ba20e23c4cc1d1066150441846018a7a1ed441c86011a2a20dc3c4854510651e26302853d0f1220dc68a88390f6b153441847898a9620c21e0c42108f60f0421f4765852637946e94759823a124422546298bd6163431446dd8dba18b23a5c5e51a811d0647282fd11891cde18383188e6b130c1e547318a0614ca38fc58518811c4e05f86eb837a0c2418b467f875212b2325c271061919160df83168a370a1c28cc6390639124e20682810ee635ec047834504aa0734016404b8096375a205c633081506760ce816a844f034c642400381a6157413083cf00d6000c35786ea800719fc32e8003044d115e0e58202847b01d413780be847308f411c81db0acd053e25c8d8c8143115c0a780a108ee02dc05984d50062148c16f84cb0a32124c39c87b48a33016c02c85188927132c02e805b0e0614f429b85470e81115e0a782df0e6d110e2818cd0829f053c22b87ae829f028405b80b309aa00c4291805b00b2124c081851b16ee19143b482cd05a60bec2ee8d210f2e053c22184ae8c8b040c32284910f2d19164da8d208a370284291849b1541124e0508477016e02cc26a852300b6016402b814d0362115c55084e30d9a2fa463382fb136a367222bc49b0143016402b80a102a5108e35286670249028600d800f0142047c02c80570f11028629180b70166135402e805b00b2109c25c84af08462ddc24985f30a361d2c23e8bcd16e22af422b80a1029e1cc228dc42705be2ddc61d87d289272ddc3d784270e6e12e428d84ae8847109c05b80b309aa12e425785230062132c39b84930a361eba074c0e90846117228dc51b029f02cc02c805700361904180814e8c83016c02c82cc829f05ac0df81170922053a173c4c5144100c617382df0061146e16d8754887b1d941fd875085cf148c3ac8737016e02cc26a84cb13da148c3ac8737099602dc05984d5006211f402d805905ce2dc454e843d0e06146617d89b5059a1cc221ec73708ae11f4305853d0e6e132c248843d0e690b9e2f3805905ce1d0430287310142108422b873509222af2173c51b0a3102864da8c35057e1b1a018c7590a4600c43a5873709962dda026c0cb0c8900c629182e70c821d6455080b7016613543cb87af08a2017402d805900622dc455e8bcd0c96179c31686290582146c3b486050fb500c629182e70c821d6455080b7016613543d787970842114438985e700b2015c026801b001e10f41be864b0c5a18a401886cf0d7634a408181070e3e06fc0a6403184ca138427183d501a2063405086a90cf2190c0da816d020e047c4d1803114f5192e02c80570e0e) (q (ReplayFast.packedGroup 6 0x1d1e1248c2a8e8700fc648471d850e093a38ac4851b1908f602d823c851312e4144417d82fa336a370c06914211b3661a8c2885ff033c17f46318976373211ac4bf0469185614e89828b97109438a455f808e30b20dbc0c5036d15760c88bfa8a3706f418b45018baa3662273c6351919124e1c383811af5082613a82088913153449242d589360b520b0c161113d003627d850100190d9e29e861482c3224c0b0855f110612244508d2d111611fc43c836719ca29f20b0cd2d1116349445081611106132c28d8d9282c334b44458d251142058431c83670bd233d437d85810da615fc40a886d085a12ec25784ad0c4a00dc2e58cbb08de11d436684e907f20dcc60d41619a5a222c27381610996220a0b0c4e7099218e43a18747085a370c0b0855d112623cc40a82870cb215fc43683a10925139e31888830dc2139c48346e19a5a222c24488a108fe27fa273c6311106139c28dcd2d111617a438e880505f614f428d8c6b0c2118c62af863105f61b8445085ed0e3b34b444587030a7a201448346e18abe34b444589070be6155c40246cd836236c21b3c4c90bd20d9a26cc41f09b22aaa1b3c3671b65157e69686cd11150d9e69683671116157c366c47d1a4a22822afcd2d06ce222c2af86cd17d2319c17d863189e6241a2afcd2d1116138c0d88db1120d0f9621382e686cf220c44f83e506ce181c42f86310abd0d9e441889f07ca18c44508a7d1106227c1f2863111420d9c23b8d2d111611fc43c8425068e178c3a187471b1a0d6c14f8137191e0b4a1a3c11b068e112a318c6310dc10d9e1f2889f110634b44458639184622841b3828305ba217c44c871d106a2faa44cc1370c0e1d0c3a38c8b155636f461e8c8f04090d9e31c8c3906cd20163fc8c1b0b0a0fe4402436789c61b345f4836687cb220c44f855307ca139e24488a087cb14f4696888b07ca0bec38182dd08fe217c43c84b91ab50f9629e8893113234b444583e508fe21e453e8d5b14c6326a1f2cd2d11162fac1f285850df61b4c2c088150826146c1fc84e694c730f45318dbc83bb07fc0ee4d2d89d6227e44f85791125299631d84c11a5a33b24bfc97f0c2129862608e02877733841dd828892db0fa43f144eb892e105c27581c709dd13ae20b84b712da13ac530496d8c6e29924b4c96912d616344b649698b12162c4b44ddd93461e223dec4fd0f79372e0c7818d0e05366e269855c9b17140c283823e854b03e415242738ada159c13985a49ad3130c22345878a8a161a3e1c28f05590b4e16882d304ea1f0a646cc8d056100ee01d814c9aa30c0414d8cf29a8f15e44264d43885a33aa67ec765196533e60e2831e99af280c2ec88328fcf1f9c29945198382146264ecbd70ad9272664e89c8889b109c1d28d8b08991f761ed87dc955f2814557409781ae025a598c3010636050416647cb81ea1f2a53fc637038e335a0ebc2930e9629fa06dc35b0c0e10942f1834706d60a7c70d8c3703ae00b2020c04101b528ae59883b51455336e06b8cc98082024a647c48b191d3276109821893930864108820d1391320e2e58cc898fb142c5014c61804e004c0f74c1d938613744fc468782660a6c3434c1b8c720a1c2e04bf18b262fc24d1c9a31965301e28283650a612da6023803f02a52c26016810f1bfd2b461498c36958b0a4c6598c31059e011c64841a380ee0fb40d14aab8baa17741684a638506081252ec34314b9296e31c8cf094a706bc26a4a3d846615b2501c3a50ad91f9e2ed85d3059d1f8e13c8d508fbb0c946a347d989760f2a3e7c59d0b4a0fbc2b647c98c0a0b42398c2670e611f0e0eb8204864f0c9c71147b581ba31f23d8c3d1031611543d8800709991ec60c5845500091be61e886f886a3038c1a8479d875612ec257479b8a5637b21a8c26d18c1001600283508f331154266478b89be2da23c3c1d9047d1e0e33486a706ad1dde60381288ec711641ab47339aba0c5a398c24505191cae62283168e4306ac09c40cd819a384238dc32706a517862d785e088030f4c20046a980ae037405f4699831a096c35444818656350a1f1c69909010eee1dd83e28e23112466d8d108dc70a7c67c455d897a372a000c06704c215741ed871100011b062f281cb03e11ace0c584550251013e061804e87330ebc360855d0d661aac1cc46c1875e1ed2340c60104a5156e0b38d968a7f163c39844cd8d0200140058350843308645a2821f1389086610b821913b5121e3cd8aaa86cf33f42dd40fd81fa05aa111cb09174e2aec59b8c9f14a5006600c80110046121c1b38720803301c4010801100e60064111848d1ad2047a111c1bf00320084008848d023d006600c8223099a26e429f45498a9211ec23f879c8a931e1c23e878a844712ec0e3834c803301c4039817f0032088c2a6871a844713342ad822300ea15243e4455b8dc6156c3604543884211ec21f44cd8d1a006426687cf0a861f0a266c4cd00311c860f78cb28a9335042a446e380ee01c40398a030dc62b440ba8a168dc701dc03880731406298a346c7290fc51806008802303e115263b180188a7f1a343958600899b14fc2a487d886cf0d9c00c44879a061b8a1b3c9b90446153c3e742238a9a00661118019016202b403b807306ce1f5c2438c9d097615fc3c1448780ee01d403984b50bb215b21b3c0190fce) (ReplayFast.packedGroup 6 0x1d142da8a1c80830194093874b06e2102420b840d039600fc02b8759157a32443bd8275188e0b2c1628a531862346c02086870b6a09f4298874300e6176425a468783962874128827d017e1a1c6f3477b83961d6455e879b188a080c13b877a8f3718143a4477b8eb21d2c1b88127143e00fc64881cb157a103402b8a1d04fa28841288d1b197d1d663a5840d039600fc6c28d9f1abe2af46198cbf04a232423a5c1270006072c01f838b1c02104c648474985260b42093c1cb024e367c01f8dff0396049c6e886739b0a1a62093c673039600fc0f88529052614843608057024e01c421a41278ce6072c01f81f1070e000c02b8127078a1d0e03b837b1bb9049e0e5803f0d8214a429081f10ce60a4c02b812700ee10d2093c673024e0e1c00182c90e2d1c6e3fb82508e2f149c34b81cb007e07c429482930a421b0402b84350ef615cc3be46e180e20942339cc45188e19cc34cc147062d19ce02b803f039607c410180af024e0dfc05e80b9188e28846658c4506320c5c07a8c9b0c7606fc26a85dd0ca303f4257452b88561d6221ac5df064f10d4193437f90f210bc3a44127839600fc093410b8066042a1bdc3310e950b265028aaf0592281a193c43300590b261dc8ab684df04840c5819503322b52001c38100060dec0e5826f1b0a367c6df85bd18a23212033c067024506de5c88b1915d228fc26f81b684df015c01f838106d6000c00c826f04fa14ac30286c1039607c46ff82af17ed09f630281cb0a6207c42828ddc84df0dac1c081cb040609dc50f8b37007e051c07a425b87a20f541e78bc283731ec45cb412782820b2409e8dff0e5503d60e5832c8007000c07a82771912115a07ac003007e072c6ff80030396367c1b58a1f007e0cb2040c3df0f05019e22a87828007000c01f81cb04b5000e02b81cb009603d465482b9024e0dfc1b5837b007e1b040018c8d00e602bc6ac851700ce2f245ec83d704f9019e137807100ce01cc07a8ca90572049c1bf836b01a21d0c0dc8241010109be0578d590a2e01c403980f519520ae4093837f06d60dec04f827d179209bc120874284fb09f435286670d66314c587427d86ae1c6c22a8bdc84df026c040ca4b17822bfc1d981710ca20202111c1710e2d06e60c583d10f6218fc0768b0e800732a401f8c5100ae072c025812701ea062c09080510572051c1bf836b06f6175c30282cb0f92357c1028dbf015e02e412b85bd005a32440f88321067a09046418115197e344411186e10372000c5d383d10f62260c17f400397a62e0c5e0800315fd06e66478b9481eb32a4093837f06d603d409e826f031a0bec1bd803f0d82072c02b8abb156a30a455283d101a2357428b86051be236d402581b915720c9c33b426f86f600fc36081cb00ae04f455d8ab5155a30a455283d11ba20b2c1628ca30a2e282c12d804b09022ae4039871b150a1a9433c81b684b7043c0f840f59952049c1b5837b007e1b040e58057019e096c09e8abb156a2ab41e880551ba20b2c162851704de03c407a8a850f3601ac0c48c911586090412e827c84df0154067804b09022ae403980750e362a1455186a303122faa12dc13d06d62ad41bd8abb024e096c0c680cf19520dfc01f86c10396015c02a83d104de19cc3028d588ce7063417d80cf185237c46da8c8d0372019c34c867284df09bc09e8aa3185201b46264ca9828e2cda647cb9b0f622e825d3cba70f622ea2093c147024e2cde6228b2d988e0c5a093c37f028e2cec1b58b2d027a2a3422a837b166e0f4401f86c10396015c0938ad79b0a04ae6e88316824f0ae428b860506ae1a94333812b024e2b5c0738073191b120415781f09913072c01f8dfe8f93357409e87c89907072c01f8ccb03e12b3651e83ef19a12a3e38386d6926f24dc4ac894908f224ca544c94f099624fa541c50b046215a2540c7b115d9064e0c981910316065c5664193950206240c98a8895032a0c5404a8799062a3c0c48a86990706440c58ad898d708cc1284815902a315e644807e987301d46d5455d88a61572176c1a705da03f261acc9b063e07143f14c2d9822315c6754c2b8bc632a2614cabf09be2aea603c05100a62a7a5fdc2bf155900f602b803d1bbd05fe086817e8bc310b4237417387aa1782085c0eb02e6042a318c33d0c612fde2ef82b301ea12025f5c06d04b2195a5c4c5c1078e03640224b718bae176c2994045878e01141e148399072242c2c1884c907316042bf883894bb354c6714a11874a1a5a218c49114b903ce245813702a22844013843101e621e46e9485b8b1e216a53ec3630e29298e2b8816094c300a400b811e92db181c4b64a11826e05443df803d023d27fe2cd869687c70f8c3344983990a15645c4496d88e2241e55582750a0107d6057829f03e923ce57685af162107d630381f50dc500060b88189018a000246cc57910dd104620885c0915f04c429c48a1919e15cc46c44e5888213943e1489f89ca0ab244cccbb1a251e1e2eb85d10bba1e1a449c0f90e41222e2ed85d70bba07643fb8a670a65220e5b884b28237044408d802c836f06240db43bb89720eea070c0e112d91ef62f887bc90f3180c647476387ba1d8a3d8c0d10f6121b62f988ae90bf0e8470c422787aa089a1a3c491068d20d631d8a60897f12fc641481587a22fda402c603180d))) (q (ReplayFast.packedGroup 6 0x1040e5803f082e01b46e88c910a4e14842a98c47058a0b2c13a800709920ddc1c380650d82015c3a38731007a080c1fb8c8680db01040a38001024200fc0e5806d032a07c2036c041028e1cca035c06b01a60c2a035c3d3033201440358b010a5a2b3c56f85af00da1002003c041028e072c0378ad6800b1334003800480df105c020803f0d82072c02b85290a4207c4157826f01ce0eb407a803f0d82000c0008041028e0e2420b838706ee145c2948521039607c408a82af197e048c1ea812b03160644068800b05722cda005c05100d601bc32e863f0d4e002c1a98af907662852037c06900de285a035c06b131d064602081cb007e105c0f882af0a4214a4360803c825704ac514803d80ee177c198803c82570ecc1d78a248247048c5918b350bbe129451541238316048c5248b6b14a2293c22a83550bbe03b42538a188247062c03480c502462ecc5d683df0f31048e03483b503722f1c5de84a50bbd03d607383ad082e0ddc1c383890082051c0008003007e1b040e5856f0a52148429381f1022a0abc65f80f517ca2edc52a85df076a12945ed40f581ea048c3d88bbb07722962091cbaf0772293207acb29077228ba073c41706ee0e1c0208389028e000400181cb007e015c091819101ea039c09581938396149c0f88be317962ce45ce8bb70e8611540c580cf06462f6c1eb800481eb01040a38b2c81cf048c0c8841706ee01041c48147000204840288003007e072c02b82b9044e357c1028dd11b7e02bc05c80bd120e25b407a80d303262eac59e8bcf1716065c1e8806d0c7e0bfc52180e701da0b840b6816b1621064e06982b9047a064c2548b3f0f622f420c9c0d30242064c12d832507a22c0459780ed0f150c96028863f0cae03b43328b010d662b6212dc06d00d62b9a11ec1211be20ae402b833504b600b407380f1032638a431f84d50b79089e15c81210d82072c28b85290a42149c0f882af0e8609bc12d8a8701ea034c1138bdf17861ec459940f581ea2e8a113c06f00a2197431f86a701da264c58042038ace1c6a0c8c417070e0194001803f0396015c6ae8c4504d2154c293828d03e21cc412585f90e860f144884123882e0ddc1c380410712051c0008003007e1b040e580570b0a15bc29485530a4232440f882af024608f42fc8191049610d43ec877f0b121df20c8c2af0d82072c0b98203015e10d20b9c3d50a2e0ae43a1826f044e05cc1ab89930df211545d8417382e62be4579832507aa14b456f8af915e616bc069839882e70f54028806b032203b40b9863f0617034458c423d839600fc20b81f1070e000c02b8a210e8e1d0c1e28716844f1a9435186670d6a314c113852c824701040e5803f082e15bc0f882af022a043c64882410a42154c29485170b0a0ddc1c380650712051c000812100061b0402b812300ea1cc45108747007a0ae43cd87430ace0c846aa87f7061608f41e6833b06a61a943338c53160a1acc569433b86762eb21edcaf515d6286453b8b028247145c0e5812304df01cc21a412384de0f6c0c8812287b72c145708afb15ea11541ef85df06ae129435084231605048e028806b01da19445bf8bad1656177c2528bbd07b61f7435686af0cca197409180cf057231145c7465187be0d5422a8bb3170e177c19184a506a62f5435084238d561f721aac783024909be5e38be1176a2c1c137845506aa03b421145bd80da01ac572456f8396374433980408a5b2ba45408aca882f01040a381cb15ae01040a3803f192236c401f80410396000c55e810f07120194000812100ae105c30282010f360c24346802d0a5a02fc1ae8a908a5f25444a08d21125114b664c802d06ba0e2c29883e91841105e65480408713052c020433b80a22e3c5248bbd165609741ed818b14ed088e331869f067501060e5804104450e1616f816086eb01b4034806f14750b2606480d1145906e6191805481eb06e458e4041807e010407a85dd039607c467f800102420e240a88dff188a080c62380b9017a21e464d81c7037e1354328427d84fa115449b845317262f1c2d78bd084fb0144164845917c22c345f3827d173d0b265e28afd179e2e4413ec06b02e5049e22a88148083072c01f8057157a0acc1498203015e09dc13e4001839600fc02b8127000204f40208abd056633fc07c829304060ec43c480b904ee201409c4041827a0102111c03f1bfe367a000c1cb000236146e88699000201066448d9e8003049c0e5803f00ae2af402080010f36080c0578223028e0acc13eca1f06ba0a62111c1cb157a00040cac79b0e55015602a83df18b1000602081cb0006049c55e803f00ae311c16282b31866051c000837106ba1e24039807100ee00641e282c914162a341118a84800309f4648807300ea01c403b80190ade09045618a0b151a2ae45518001150901061ba81cb0006049c55e804100ca00fc02b827708ae0a4c15981470a5a1d24297838b07d209dc0e58c91032a1cc43a18c72832b0e2c1f48713048201cc03a807100ee00643948a8515662a945058ab515722a8c6b9819500aa0f5c12c8a7686eb072c0938abd06ea052c15982930b79010609381cb007e01041c283750296105c55e82b31bfe16f660c8a1e882f072c6c28dbf0b79010609381cb007e015c3a58371008214e455e8c91082e1d946cf441786fe) (q (ReplayFast.packedGroup 6 0x2d4059805b00b20c343ba8a9905fa0edc519401f824e05cc064801b00a2027c291847f05ba1d4a00dc173164a040c02b805902aa06c40648005024e148c02d801b013e19045b282fb061e179c4f2853d0976007430886fb0da613a41fc801e803b064c3cb401b82e62c94081805700b205540d880c9000a049c291801b0f2e00743d78d290d761b3c27483f90976007a00ec1730192006c3cb8769164a040c02b805902aa06c4093852300ba369426484e30d9e1aec21f841f0b8621e43ed81fb032d006e0b98b250206015c02c815503620324093852300ba006c6d284c909c61b3c35d82dd0ea610fc20f85c310f2065200dc1b100ba015c16e87530eaa34a435f86bb0df61b3c0738a5f09d100160938005003600c43ab80a080370324002c05b000a015402c8313059a027409385230256001404e8127014202cc05b84d50322014400d801d1929039e0338610803b052467f801d056501566788127013a0282002c005024e02740c880a100aa33c40598127016e135431c80a10a46029402d805900362fcc10d821101ce31741888731059a332c0b5812b146a2b6c58a8a9d193e2d82095c9f105ba2a82073c05b00ae27945898b57070613745a94055816e02cc00d8054800b02740c88127016e02cc00d800500ab13540738c05056200760b585dd095d00160028cf10255001604e812700aa02cc05b84d50c7200740078af10332064429181a3000a00740078af100b6016402b83f909ba26c44ec82bf041e084c4f18c1d18f231741be82cd079610f20d1c05b00b2015c4d389bd13820afc10789f1137e31e43204199813a049c02a8191016e02cc00d8149014233fc159816b0bba13542574055824e027402880b70166017402c8057135e27ac02a845909aa27da02ac05100ae016c4eb8059135e2fcc10782bf13c21d54187864080a311443c24005813a049c05b80b309aa06c402c8057029a06440d88127013a2fcc291805d00b6015c00d800f023e17940db81a30f5e1c640d981b9000a274c4ea82dd0706066402a40058372068c387818f00b6015c002838300a227942a785b70f55001602e805713d20f7416e800503f20152028c0a500ba016c02b838313ca27244f785b70e620b7402883dd04be0bc20dcc05b00b2015c0dc41a380b6016402b81a3037326a44d68213070626ca0dbc05b00ae27644f98213070627e20d1c05d00b6016402b845913d2274c1c182131b8106662a389da813f016c02c8501013d027609380e7085a016c02c805714b602744f288790ab1065e02d8059153633a20cac2dd0ea61d7423f87fc813b049c07385e5195e02720c8c1bf0321064e69087ae8323049c04d809d014105ce09380e68257007400781f0824f125c093409b80b2015c0df809a82531264093c05900ae071c0aa41238f7a1f9207ac08f04a9039e018805d00b202842458c771b49034e24d848b0f5d0326248811d1649027e02e8059091637ca04ec05900ae122c0aa409b822a0532040c20f138d01fe15e82bb153d01be5fd8b6280db35f42ec8cea801b13fc006406b88f63472033c5ed0bde1d52028cb4d0422277201ec5db0bae177429b8d0b143d002e2488d170bb6175c2ee811d186230942f1844b164a002c05783b10f6e16840a9838106d614da005cd170bba002c01e404184e21e1a01dc1a5007500f61a38789067e14aa005c2971a2d001e64b81a30acd000e3e08a0902ea05bc5064001807e1b040e5805700060004020838900ca105c1c38377000e095c04e809f1ab2115c28b85290aa6148429382b9192207c408a82af007a09bc00580710496092465f86ed075a0c841bd805100ce11543bb835280cf019c5cb826116f5019e12c825d1709014604f809b00a201ac5c882591701014635286a30cce1ad462988f307fd002e02b803f03961b04020841706ee001c12b8d5908ae14a4290852703e20abc000826f071201941c38553007a324412082b90a2e027c04e81470006002c0288067179e2eec52c8c5700d5019e03680ed18a6019c3318baf149a193403f406d96022bdc0938a1a80a3027c04e826104ba01b4037808108aa0142040cae90e622b7a037c0ed18a6019c33186650c9a19dc0db8731147201fc5be406d80da314c33486650d4e19dc03581b70e622e02036caed0e622b8a035c6f913262ec2028c081025100f615c8517013e027436081cb04de01ac130825d00a21cc45c78b99007a2baa035cb0b17c600f45e54051970e2b845bf803d81da019a005c00704ae356422b81cb007e07c402b8742800f072c01f805700da311c6e881f10e860004003806d188e0ae40e58dd10a2e0154020803f082e07c4087806f007a34ec08a830902d632441258387028e06641bb800307b20f1438b8051001603240688a2680ab066422c87770ec501465248bbd076a2eb201ec06f0082072c01f841700da37440f88115023a324429385210aa6261428b8c4705720b141658387028e001c26484f506ee00040908da503320e2400186c100ae00f413786e10dda0c840288cbf075a09f409486630cd21aac353876300d62ef40c98bad0fba2dfa028c1cb03e2047429385210aa6261428b82b9099213d40908da503321b041ba8051044e01ac0b9805507fa24dc164405187b232441208517033201440c983db067603b422c835480df) (ReplayFast.packedGroup 6 0x14860218047030914662ed82d289ef2fa443640ff863613c407f84f689ff04f428042cd8d960b3227ac0b909d3029c146443d832e10f41c744dd840a09a412744cd85be226a20ec0a9017a1072253c4b9132112766af8dbf0ad112262458e0688a302a404943df86120f7a0ddc309037508063028597040214ca21ec3eb0789108e1cb8250882f174c16943ef9b62006429e80e18ff2306c07084f287a3105420280be8733386c016436d8922341c1e88ce085130ea419184b4839300ac00b81ee81a724ec4a58d29124502960698309060e029421e839908a20fd414440d3873210f429e80a506da072414586390032105c07380d305130fbc144436d8b6a0722052c43d06da0e6400c84a7052633f424e82fb060e0c2421184510b2214f460d85e90b0a15343158709099a029424444cd8a8e24ea244c7cd0911127631c84f30939129e21e83990032129c1838309084611442c8853d18361292253c43d07320064279841703920a2c13784a585be23c220bc41707310fb6688814f07da112a21ec3990a7a10f400c84230c7216e224eccb31862127418d443d873214f431c843d0b7112764f6813b0599120616f888888b30b7c4404447885a366a21ec399003214f421e8283082e101a21ec6390b75105e31c8670847308e42b5436d887a0e641b685b50dd6111a1b6c399087a00642118399087a14f420b82010c0a006420381bd02660db221ec3990c7214f421e8307061211442ca85b8887b0e6422c80190392039c0de843c88b314f41cc86390b2a0c6c30283610a6237c40a08c7e88a318e400c80e719f202fa0ddc1bb0635112e21384b90893220c07884b2888f102420d8639003214f40738de3017d10f631c801906360c240ca4435814e3362215c58f0b71108e1848307080d0db66f8836d0a61105e30287e6880f102420d80be88031eec38343fd9b2a246a1b6c37106d90f7e09982cc8683130c1ef8449088e0d0408d43df898610a405a811b0692113a1a8c24f06a209421edc595196107ce21381f287b304dc1ebc42d10f10e662a6860b190a0e640e3853d077200640e3863b07ab125c05bc4b709ee13c426780b687730c1c10083b9062d0f4619f811a87731814135826d0fcd070e24b81c2876f0b7c44a41f38bc625cc0f943998a9e0e6400c8cfb05be22546598c310bca011c302829b0f2234ec07881cd076b0a6419243998a9e0e6400c853d19f6181416f88950526268c618810f05320ed416785331bd60c1c1b085a2876b006414c82930bca18140ff8324825f04bc01643998a9e0e621d7c5b10b5626321ccc3990c1a183c16f88950bca0a4c6598cfb0c0a140c2ef841f00160ebc49386bd0da21c242718d7f0c5a06c42c282fb1bb20c5a1d9c421020e227c21f43af8992339c54443998a9e253a1c4c29318620dfe06482b086f710bc1404375875228f21b3c3a90acd0d5e04784c7030505be0b78c62859318ec53441c383861ac4164883486ab16642cd80be86a709446008351808607c219dc28b183d0cc61108a02825304a41264007884a0a02002c005000d0c9e0028c38864b001421a4323800a0c9a185c0050e850bfe002837e85e3001461a42cb800a157a08dc005023507d600281f481c3001407042c9800a2992162c0051939036e00280da85430014584429f800a1f2a14cc00519310a060028d8883af00140eb427d800a1462137c00517e10986002848080970014025425f800a0d4212ec0050fc5096e00286e284af001470b423d800a3722113c0051c29080e0028b5a83f300146fc41c1800a1e220dcc0051a9d06de0028dd68367001465241a3800a0a620ccc005053d065e0028c7a832b001449a4193800a0a820c8c005133105ce00287a482d700146a2412b800a0a02094c0051989049e0028b208247001464b40ff800a322a073c0050381034e0028bfe8193001437640bf800a02fa05bc005080d00b6002802c816b001421540b380a23342052c42108f61af2050c0ff0961027e10d89d0813b0bec634409b811e094a041c005106605a467583a505de32742b58c97082a019e0418ab080bb08cc4bb8a3c80b70164177883280b30e94501856b0a06198202bcceb1b52176425d83a514062f342584055800a0c9c33f802c80a300145eb4031890a341a00fc3411ad1007607580cf031205bc32f401b83fe2ee2002c0050252308c050800502522ddc29184cb000a308c31a879f0afe35b43bc400f8c761c9a002c173000a188409385230192003c23b848b003630c43208cb30e721554081814905f60c0418f801d1a9a007c2658d210e06151c3c7401f8f46151c62085850b1a15a43d3401b801e122c00d81270a4600c4095801e80630b743aa401f801e006c23b8173019200140938523003e040c0a4803105ba12ec3a8843d1b62160c392403189c21b3c16e86bb1a521d4a00fc00f0916006c033847702e60324093852300ba016c02c8057029a0acc0d887fd06ce065200dc00f091605cc064812701a61da429180b7016a02cc02d805909aa132c00d810319fe0c346bc87748037132c4da801c801f05cc064809b000a049c052805d00b6016402b800f02aa006c0288da5013e14e4264849f003e1da463b8603097612743ed80930f0207ec0188d9705f60c3c36689e50b061c2429e872d0daa28f409140318ed2))))) (q (q (q (ReplayFast.packedGroup 6 0xdd628483748f370b7445a477789e636c44dc81a10eeb07040e2802904de0d9a371c5e50eed197616e8774847b178c213861506d905f6281823c812705f4659864d02fa32cc37182df10d6024c3cf417d8dc6369c0be82dd115615ec467417d82fa19723c3c55301c11b8e3c386e319661934049c9b90e3a2efc6d884f304e21e3c0de81c5080e05ac0498413002a164453346e38f0e1d440be84a78af21b8a06dc4a7091a036a102cdbd187a08123c3c65d19660b7c3cd45198f0e178c303813705a6146471247a59966193616f87910c991e8e435879f8b06204a3cdc5810afe20323a8c2df0afe215a38ac5790b7904a60b981288dc70b743a8464d912a15ec4354507826a193201ec29300790dfe681837e82cb004c0b241dd8a0e077219dc639067510a628486e2803f10a400f40db81b61c52178c62105e1108e143842282cb02b40b245299a0614a202aca2300a9020e041805b80b6015a3ccc1c5062d1e5e3948d9d03f11e4e2bf886e8f2315fc46c478f860213ca0becbbf056e05f46d842d38bc6109430381370e2a0d1c169835b033119362698da482ef05dc634864c88df10b4237478b901e34744084789837e0c7a28cc5d90a3113166de8c3d1b090d2e6b180b6865314dc6838ce106520d2a225c4c50dd6045c0df844b03011e1e38a82290a6d1e16262894483bb0a740ee478389aa35241fa85be8f030c046ea477f837e1efa3bec38705ad1dee07e86e084e70e946be84bb147a09cc1fa80bb0141054e0ab8153033e04e23bcc3a51afa09cc2ce83e9008911be44c846e8eef18ec693465d85ba19743bac57f0b02206a32ec2dd103a160c455464d8c9a237c32e45ed8bda25fa0ebc32303ad1da62a588088ec710341c645af880e16ba3b0c10f023200b23aec065017d1d665b4867a8eaf24a42a589328c5b04540df82b7063e2a5c021862c8eab10342df4753921a15fc4ae47518e8e233a3a5c8f70a9623ba103c2071b3e36ba3a4c76112510f160cb83c48e8f15fc2bc88b08e8b32ec56e4727880e104a2b0c5610e4d1d0e3ef857312e11cee4a089291a52254239cc11d18611cd6137856881ab03547124733805a0ea416243678d5601d40288367005917ae2f685eb12751cb61fa82728caf0fe460840d58bb203521e1c65707851cae2c088228e4f253c2be88428ddb10341a1873480db13242c2806c8d971b2c6a388548ac316042bc88448a17142c2b042d79b8a0b5a2b0c0510ac201d435546778bba19da2d2c7110e3625922cec0a9015616922b0c59d00a2158405786ec8e2f1c5c2bf858110591c96197835904e51c6e2bc857f12291c66709824e8e2f20ec2c188f8877b12bc25a83bd12261e72389c93312b234844a447118af615e4485470f9c4a09bc35546f985d612ec1a6802c8cff1aec33f843f0f251bb628486ab18061692371c3a30ad91b8660684ae8d9b1b342be857b0af220c2366c6cd1096160c48446cd8afe160441b46cb8afa16044b246c18bae177423746bd8bae1774636446f9c1211ba32fcb9b041e2dba329c603053214ea05ec0bd01560a32075c0eb0cbd0dee329837b00590f4e1ee83d313d103860708db08d6b310c6ae83188d67317462545a19a061682358c9f904222dd2357c7cf0ad11ab635584730f9e142460146ab8ad215ac03b805081c326e407046a78e4235ba352c0c518990ef61de87c48d471a8c107821113c11a8e4eb821b16a91a8635082bf05762aa2350ca9b16bd1a7e187860e8d3b183c18d4699848a1a72343c21116f11a0610d821704222d02298c2790a6119fe35d8573087e1e3233bc5db066919ce05e8c5e89d30c7c18d8d3304d613a2338c29b05d60662334c91d116d199e17e873a84a701d403882528b4732dc2d144fd89fa163428e466380ea01c4340465d8aea209a23dc47b10e611f443a465787d60e320dbc3f9036d19460d182b0836f35ec0db8a448c9b237c4144001870e0002320c5d111150db6246836c8037141c00d42eb8976217a020c2eb00810b1e163889285430a840f841d78bca075a226c4bb0899112e2138710844f265c11343ed8526374a12bc99704ad080e4cb8202875722842bc857111990d2e22583ab01760fb2195c32b009301241a542e7822e13140c040b5816a0b9a282c50506ba0cf42198b468c6f06bc699462d849634f2307c2d70abf06ac0aa403d8bca006429e803c8a9b153c2af82dd0a9900f601e835d0345183624b8d04846b18ec0e382348bdf12ec1e583c3011a021c1ce81b304ad170e083854288f711fc23d887e8b7b0b7c538454d814a153446745b79c0a02fa000c371000214d22dac39d156112ce0b384b30962177454544b382ce12ca211c4230e3916c60f481191a010dfe14a837f19fd157e1f7855e8837174401e40e588360714145806501c90ce64fe8a0f06722b1a2d7c35907ed0ff63f083fc8b570bb40d385a39a220aca2cdc1af035611b22cbc6391ad916562ca881d0ae620822cac5770b0223322afc6f10c7235b42af456f892233822afc2dd014a15346c145558846093a29cc0d704a114de2258d06807713146138117037e061401d8180800f178c00345319bea0c32296c5290a4d059619181651985104631b84108a57011c14c85328a530c140d981c50329149e31c8319063606f407344dd9abe1372291c087078d) (ReplayFast.packedGroup 6 0x6fc21c41178bc61e1408b80891bfe109c30a4129803e04cc07081290792024a094c01f026603842ad864c80d718140cc82cf05a207fc097401f803e04cc0358607026e122c0e58129037e1dfc0a8806303ea081418481d30622094c354848917de122c09b860706be12243a785cf0bba0f9c195838a83a704dc245877f00c607d4102830900ca181c20581d3017d04a609b860701e606f40e2829d060e0c3c09481d3849e12246af85008397180412d406b826603840e5806b03a609fc2bc81df0136094c6af83df03f2065c522839f094d077e16f879283a704cc07080f50c9901ae0e5801f04fa04cc07080a5012617a430886f50de61bec35d8be90da615e426682df111a21ec44284cb09c201ac31483f9066e30440b041cb826603846d085090c0215cc0e581bf03a609fc6ae824507be07e40898c0303a21abc1c241d3837e04cc07087890c8a1884183852103e207440e686af094d072e05286010bd2007c13e86110df61b4c3798be90dea106409980e11b42077c3268579099a13ec25381cb0a2a09fc6ae824504960cdc1ef86af087a018c02841cb883217a40e58537066e0aac44688850996195c27041cb8a2a13ec1f5401f81b604cc0e581d3003e0f94049401f8922178c21884c318760d0c00f839118f204f455541d38922102c220809309860d0c1a0801f049e0e440e983b4839704cc07085090c02072c32644418c8a0c0422541cb8922130c1a183410722072c1da43eb92a6148c4a143b59ad213fc227429d99e636f414e84dc86f302fc0fc8736847f122405f413382661b8c099863b0592071c11a81c3092e024c30084b701fd04ce09989b9047e0e24618813306f2103419e82871b6213cc3758307038a104c0a38149017e0e0e1f9838c86f308fc6188c3305260ac40f3804702660a1c6d884330dd61dd211fc13306f208fc2a989b9026e122c206825b0e3a0a1c6d886eb038a104c1938d5f0d8230da12dc1370a122da412d8199188630da1bcc379047e09f409980a5081a13cc20982fb0e3d08fe09989b9050e18e43c78db109e61bac18381c50f12024c13381cd047e09bc39343798266154c248813306f210c41a1840d18120fac1c681471b610de6099837d012604cc1bc837d8c7232d21bcc13312e607c40e682679b62071421141338c1615641ec83791966182c1bc83b50ab20f2404780f501360df4249825304ce06fc0aa8133032e0e0c0fc43c984a6144a1dac7a506f3182c2ac83b506f230cc0f481e71862043c1e48d030df10f26618850501910bc61d184290b3e0924122859905e20f221bcc3b50c16156430282411b421424300844104fa156c0b684c7011e06fc1be84931a72060c25882cb095629141bc83c88ab71804289c165094f0b7c6d944418c0214242ac8605092210c41a18c3b023617740e681ff1a7e0f7c3dc82cf027a0c1c05f81970ab510e661986010a121814052811303e206640ff82cf05f631042b9858515060e12089c08902262a5a1dac60b0ab21a343268c31021e182c0f381e9052617942ac860507690d6e2f281e703d218141498c31021e0ed20fac1f506b625b2155c6bb0af2129c27d84390a260aac22044398d761a1420c85150b8e0aa421c80608a6f246448f85238996319c3d984e2894f250c40185c312590dce2b98160860b1cb42b342db80ae0214182863905b618b2182c4a705b702140ae805682bf14ec1b9853282bb04540df8dbb011634e433d4085810a015c0df8db10e2902163a8823500ae06fc02b808505b618e4182815d063616dc29b815e85b7103c16d8522810b015c2638085109218e45f7831b0b6e069c0d784ae8b6f313c18d459586ba1c922adc55906c20e321c1c4c7073a0f1a1bec37d070635ea258c98912f10c1631c8c148117044c045427d85be11ea0afc4c7074a057c258415d8c723054712815d060a09f4055819484fb0c1471281b304de38320aec4c719be174431c831905ea0a2c0ae8639182a38941378e0d04f914de0d7830d04e209e42b4450980561fd21dfc2a305e901761d2853680af0efc02b82dd0755015e1df805d0a12156c6818057180a33fc11b81c918fa1d822adc715077f017428484bb0b2e337c6b880830ae60e12041c4bb19be17342e7808319d635f41fa852680bb0b741df83ab0b2a142425d855b069a0efc17583a50b6e17bc02e81e703460c8c22482b28b6f0efc2914595877e1c522adc2350a11148e2bc872a877f142425d85971c1618e4291828709e636c43128673034207142e7816b04ba1c7412884131b420efc44145238a460b742ca452385ba142470585230b2e160440545238c72156a036cc4100da1c0a0b2c503097616dc02e83a505d627fc34b8a03046200b40b28355032e148a318c3a5097618e42068b888bdf12ec02b834d00ba0bac328408d811a09522dbc4bb069a01622adc4bb074a343c2e785cd095a330c6be81a90b2609bc1e88522881f15e4201c581102d0d1668183451a060a54201840f0366156c2db43458c6217ba02ec08d068a1e5202cc3a5147a01742ec808280af08cc666805900ad14b620684128a131d44049865d03d2079c25387770865028e051858f0aa6350468a86390b760e9c2968d4c886718e42798db113720a1c0d081c5038215540148dd5045605ac6aa84070cb2104c21983f50969)) (q (ReplayFast.packedGroup 6 0x27b43c386b4806b00d431c80791862268c65982931866043c02886050aa61e1c14c8ac503de324435982010037006c3dc80e507b5014603c8c33006a18e46188cb30d6a0f7c1668307080e014418083891b620a1c0f38413038a05240a3826f0b4e299c1f98555067a1d8a028c0350c7201e465986b507be30cc61889a30eda00140f78d8f0d660744072873514b900d603c876d000a30c408789a319661b2c38d87430712079c19e805105e212741ef80348133268c0588cfc80f31db403c8005013226e42c0872e81331db403c80050af21fa2047c09902ad01e603c81c7011e36c43b68005046a1c6a047c0790eda001411a883880f31db4047800500f234d41f78178811f023c698808f0eda01e40c18607026e05f431c878905060a2c0444183811e06fc002876d00f214f40c180e10e960f943ab81e50a9624dc2bf89151a72040c28784e4830701e4047853d042a18e43c481bb05060a2c002876d0c72101c52e826f0b71023e3b68005011e060c3c78de50e85060e0478d3b00f214f43b681ed030614346098605190a18e459889c883070c0429e82150c72060a0eec76d0d95060e293859118a9023e03c876d011e05f41f780050eda01e4047817d14ba18e429e81dd05a603cc0de81c504de16ec18784c482fb0f64642408f800a1db403c853d011e05f4070874282fb023c002876d14b9023e3b68079000a14f404780e10e960a3c3b4817d0eae15e42888949126e0eca0bec53d01c208f4642408f8d9620e429e863080f3023c3b680050c7201e40bc82871b621bac0e2837903be0dca0bcc581103101e604786390eda001403c81bf0f1206ec6d8896105060a2c07380f194ba09bc1d3823880f3023c31c876d000a03c41438db10f1e13cc37581b1038a0de40ef81d700f225d40f2857311ea201c10287c3182e05e2078c0f10b02211a078c0f10ae605f42c08853010620e20bec1e502fa160452e8839105620f40ff81830f86213c34486830d1613ec2f886c90c7a1b4c28a841f066e10dc6164205900e041c49841839a2a35042c7839f0db20cec1ef816b1b7905f60f285810fd620ac420883d051e0812078c97d107102d62488a5d10721034376885b09860d0c62d83c2813b040c683408f800a1db404785791145023e04e8d31042a02740df876d000a15e438d874311ee023c263808b1a7207941478183020603c4156815900a21a0c348833105d1027610a876d000a02d42bc871b0e86256449982631bca079447b87c30d061a2c34886bf1a52252430383a5085a330c07e8159013902d6002876d042a178c38d87431bca109c419844d00ba0bac65d8349090a19c40be8417016908563b680050d95081623c83b283ff20f408387ea83e702f426a41df84de102420941dd8c0a350436c853e83b3159422e41a9909231f4366408183521a0404089c4835308541068217139903f64198ceb197606a407e82d083af094412a81cd0f01074e2ca83a30669022e0df808a83331004436419789ee1ae20bbc88f1b6e21f2099c621063504a60ec8718816b33ac6be8a03106610d40d48326813733ac1d28304800b001404d8011004607bc659858105be1c8a04dc09b000a32cc4f68ad11346363c0e482a11862040c00580a5016a165c63e8848816b15fc2c08717078220ba04dc005013602d408bc1ed046a024a05ac09b000a07b40498117016a04a413e812f81e610340de81c50f52039c05f8d87060e09dc6de4129814a00140948d5103da024c21682df11e201b4675883305f6134c07e8cf28253280437a86bb016a16040f6809305be23c43c5840d066e304208bc005013607b43fd80928137070c04d40f5873e08e204dc005016a25d431c87890516359c1848283017e0bec0df8961014a2ff42e7809b097a280438186f509921a4c2578dad02b20e741d38176816b0b7c207409b813609f2058c13710f20bfc0ff8500813706fc23b81370efe181c22385e109a2026c183875c81370c5c3da8dbc8113111c216823e80d72fe461387390c0e07cc049401f8cde0582002c0050dc6007a002c133003e32cc04480e11862043c08e8047000a01d403b80af016231cc355806a81130f643b2406b816202b403b8073020602942a484d5096a107c500867f0de9001600f813301c230c40878c331966079c023800504fe091469d806b0df22442035c0510d5a0c2c2b64005803e30c465981e70712043c6198047000a0cf41a286f8806b0cf421483a3049208b41e240058dd604cc00f8c311966079c035810f1866011c00280350c420c8c0eb86e10b460c0469d83171abe051c4f24035986632cc0f3831f063207143c08554800b007c6198c310dd632cc0f3806b0712043c0238de50b4600143108034800b043c659804700a20c7c18c81c5060e0014144406b821e011c14985e50eca0a7c1404035864601541d48367086a048c17b8448803f007c09980e1046a0b7c3c8401f803e0f6408b8129003e022413e80b5050a06fc1298133077205b43028241014a03d4263809b011e022c69c8035027e04bc03582d106ba0cf433b829b0ac61902097c30902d6065c2da403596762d2c4ce8a5718f200d46f78ba881eb04cc07087a4816b04cc094811701c203d43d2408984a61e14044812f048e077405a412f8922110208bc01f07b2007c094811704fa) (q (ReplayFast.packedGroup 6 0xe9425d83a1010e01dc0ed801518260e742068801181e294c0c8408799ba0ef203bc23b132a25ba02cc36f1686173c66182ef00ea0164202852680b3173c66a8cc300960bbc25d804501b2035c18e404b8976016402584b30c7235b4331828700ee0954127808704560c9c1e885be80ef012c25d86390c4a35b433184b300b201dc1158249021901de14385d10cc60944179808702461d52025c059097612a41ce807719be17441438a8b05ea0be40b58087082a012a03bc05907420e742548077004e004c151822715160be40b5812b010e095431c8d6d1b41016625d8a2300b212ec0cd84ac80b312ec21d8059006e0e741d081a902ce04ac0db81e9011906de12b802d05de079c127404b84a209541e5822f009506a625d8059006e0a541d0843b05f208bc2d8802c8333001446880050b0220940028863033222a41bf83750ae6236a0ccc00503320b84002857911ba18e41438db109e610342df81bd0dfd06662bf88b2832f162c079419598ca09420c1c3630c0611d433e86bd0bb20dea0bec3550885031e06280c7163505e600285bc82ef1c840a84169923605a4697855702b505a6002879b1241056e2bc891e825f0fcc1f4838a805300a40108027038104a61fa8dce822f0bbc6ea411388f605da086c3d11561021600280851b4d04262ce84730aa903d60b4873281e7257c079857912d503ce4af863901e622746b6857f121d03ce00288d6806700bc01989a481d30b7c42c40e585b2221a037c07f00dd034e33a866b01da056a05ac0b503c6079440c40b583c62132021c233050e1c7463583511b42010c60584a30589029643882d911650266109821f139d025e0e782a481170d7420d408983660bd203cc57911a101ae25d82730ef101862c088d080a310842f884cb08f221b40cc898b0e0e1c2438686bb0d8a1b4c694845b09c600e4372834f044500d623284691801006e2338463180100361fa83f0800b01441ec801b1862040c005876d001a001401a4051803630c4081800b0eda0034011800507da00d600c87a10f1a0f043eb401b801a001439f82df0eda1f5a006c01b0132003200dc0350c0a00341498cb3134630c4619810f053201442a98787040218e40f78c91158a1acc00d4051801a00d44d18cb306b607bc6c781a8806b00346198179001a002c3b68c310206268c6598005006a079c064806100a236c4279863907be07140a48147060e02940ef840706b210cc19e838c80c3321403085eb07fa184437a86f30d762fa406986bb00d6150c49f857100f2379449e407985d615ec47f406b9236245c640892680c325444af873b1282259442886b8806b30c40878cb3134607bc4f68d8f03a20f7c0d486390d66039438785970de100360068035038e36c46fe82350c9a1692006c06b001a181c01a81bf026e122c3df811300ca07d4044400d801a01ac01a800507ca26143c38061016a025c03c808b01e600142bd80e881e70edc4b240e992160b7c435409788b22502045c1bf1a720434081808b0be6132c6908d2905f61ae435d8d670d861b3c30f84d909c218540db400d80d600d400283e50eda06fc6d88c85016a025c00683ad0b49003664280971282257c4b284cb001a2a3a06dc10301a332b40a640a5837a07141bc40a18a721552035c06b006a02844ba842d01490286035803509e60c041848307050e18e46d88783038a02fc0ef865903ae028425d8267197e0e5c3fb8080816b12044a8406b80d600d421680db014b04dc303848b01e621e424481bd038a072c1bc831305390186030892880d7001415c806b014a120422c847d012e08f416f80d0812f0b7c07a406d930e11f42d6896680d71db4002894112a2259444b87ff012e24a4036857b020e242c39d806b032d025e3b687fb0b49023e3fd836d084e00546008128810712ec2e4407987fa11e4494400d8d7617dc44b87d50fa224a439d847908420032036c951112e1ffc494895f020e320468f8d28806b01b401a81c3022d01b601a800500da125442682350b06242a036c03503da00146fe8897109a07840e18235092e1ffc041890b00f613ac2ac8c85146101ae2c285891422258a01ac035000a02d430380e900d611fc0478639026e35442528079012e01b2035c06b006a001403040e9806a0014240406b80d600d205ac035000a120401a808f016a09f4052800505720424068ca010df61b4c37986c317d2018439e88810bd2261c26583c10842319c1f089670ffa03a42f6826501a2372c31f410985be00d205ac63906fa12440f68093081a0d0c21886ed0986316c4c08763072a0f0c29285be811f00d400283b7000a00d42be82df102500d601a81dd011e1db441c81370c72181c0978097837e2fbc0dd84890329023e2458d5117f20df453e85188107316c04b808e806b077431c876d000a225c426895103c6250405a892908f2020c0df8d67037625840ca8307107200d452e4083800a1ffc1d9828f1072297404188ee816b18e41be80b4820b06fc54b40fd903215f445140f5912a220434a889080f30b7c3d1406d814a181c216806d05f603f2030c2df10ed00d62c880f4801b041408482a91a3a003403040038006083419c40118bba1dea002c03500461db40028079002232cc0f7857913721fa20bcc1c70c760b240078497016309ac05b40518c72) (ReplayFast.packedGroup 6 0x132c04e8066803f02c402c8037003e020c04d800b02ee15cc497409b803e020c03b80370ae6255200fc03701620144036863517ea14f430c85e70c3630bc4308161003e13f436d870b10da019c04e800f09920bec317403780a200dc44a808381620164005815302ee249a01bc0370c6a18642e985d70c36026c11b8082813700dc02886350c3227ec2e985d70c36010c201403780a218d430c85d30baa186c01b84e7112a15fc04d886e806f014401b80b3021e22540a9c077129d043e058805100b218d46848c2f09ae054c4938a8902cd02ce028800b112900de31a861900a2174c2ea861b006e002c04d8790806f02c40288059185e02cc028803700ce043c3c9403780da13ec31a861913f602c45fa853d0bce175c61782b300ee23240ad803703f61084148857f0dce240c2b085850b3e0322059c57f0166054e43088670cda21ea059c63502ee35b447e40b180a218d46848885127e15fc6b6890081070bcc18186ae80ef18d430c85d709ce3424617809d038e003c16480b300ee06bc699849f1b21014616c80510ee230bc3b386350162020a04cc4b70131020e0418051185e1dc445d86351a12230402c8b5d1191020e0418ce0820f15ec455405185b218d46848c2f00a215e445e4051985e18d430c806d05b2162c2ea85790af622ac61d84bf116e0144462408786320914179406d810e186c617806d0b02041a036c06d010e0a9c02c86350c32174c2eb861b1a1230bc0a9875f117e232c463881f03ca058c45380430ae6234a021c0430b91058e31a87c30d061a2c5f486bf18ce34a417d88b909e630ac3a3415385b2021a021c043159a33443808cce81070a9c31a8bf5070203fc0a98163010601220b1c6351a1230bc53081bf0d39054e07f863517ea0e046848c2f01061dbc0a9406d80da021c31a861b17ea30bc2ab82d911a901b6043861b185e15ec036810f838e239a083c2d91195021e30d8087020e18d430c85d30baa186c5fa8557021e30ec4918573013624aa087c6350c32175c15981070c36043c08e88fa821f18d45fa8557020e186c087857b1259043e31a8d190c31041e08386351a12186c5fa8557128615e449d410780b218d45fa861b020e155c0bb810f12a608d43a9410f8c6a186c02c8177185e16842bc894b0163003c16481c7016102ce27386350c32175c159804717ea155c617861b0b42003c164810f02c6027433080b30c6d05de69486bb0d9e11e42658d2109c60bec0d88d76820f016431a810716ba019a083c6351a12071c25b8076813b071c31a8bf51a1230bc27783870d39016631a86190bae040c15980590c36041c043c8910ee215e444d40598c6a18642eb810305660164043809d17ea0b642ab887b0af221da0a8c2091b460c62043c151038e12dc04341518c6a2fd42ab86351a12054408386190bae040c159888502df15e4440415180b20b6431a86190bae040c1598067099611e421080590c6a18642eb81030566179c2e9861b02de16142c6816102a2025422e82fb0d8a1b445534151824205440d88ce905822a6c6af856882df132c436898b0e1a04843698d2b02a1041e16c80598ee230bc02c816f02f2041c3f886350c32175c08182b30af205da0bcc09d0ee230bc45d8579116d01663b8810300b105be61786350c32175c08182b30ee221842bc885c80b318d430c85d71a1230bc02c81bf0c1e0c7c0a8816f04d603740d281ab002605fc14683571aae32e20bbc85d020e1fba0b7c635185e05dc18d416788f218d430c85d70566040c69486bb0d9e138c0d8831b05f634820b1c63b038e0b24007826b069504ae095820f042226aa095c9a904362a52086cd4d046e1a6204fc09f13be08445a8409f841e027a036c2d9115901ae40e82db104901762bd805d00d601b44c285a90e85017602e806b0af215c44ad406b821a020c086805d00da03cc2d4816d09ae1ca40b286ca80bb043403685a902da0b8428b858b190215e4383870d0d261aec369812b02c601ac494849100b901ae0b6806b0ba635aa0b1cc810e0e1aec34985790b161c34369812b021a01b42b88925091e258a086c163021a15e44c2890482c71c44036c4cb075e01b2086cc810af21c2437b810d1216162c2bc8c810e0e1a4c35d870d0da604ac07f88f88257132c23c842100a210fc0b784e2821b17cc23e83af0c2103fe25c85c881eb092c33d40e9800a03a446140e7837a37a206bc42718760ca2025cde10095016e07786a6802b005402d40d582f2228a012c0250b5d026607f831e80d301a4352408d8a06142a043c633159201de30e84991bfa29ec3be84f080eb02644f3821116c5019e033888d0af22222033c0671a4a223a033c0050c4d016631a8d66808b001416c88dc806f001401b804511d500de472876d006d011616e88a4806f00dc2bc88e8806f229416e8d2511d5005631c84bb19e200540338045006e12a403a4045881a0112025c1b305e5011625d83c7002a012c0338059008a03642e0855300ed019e25d83a501aa335c63e856b01ea059c2c9826f07a2019a03bc3c700ee011202cc16300b233ba03bc0d914d501d666f80598ba20be200ac4bb00b20e9403a86250f8e0e7400a85d115160bd40b58a6f067501d625486250bca00da00ac059074a0e841ce80750976021c00a84cf01ce104200ac04b00b2)))) (q (q (ReplayFast.packedGroup 6 0xb7402080630052002c00c80350a961514079803d05320acc6078103027a052c02b82350b49015e3a48a9b0a5d01260208025009201d415e89a913ca086400c803500ae01ac09a8c85010737ec1b1825f0a6901ae01282bd135200d416e8005034a365c4db8d4d13960b8c3a54057806a011469a4049806a01140208d3513ca001401282dd0432010418789bd06220bec00c80350016012427486371a66079c0f4824b0356069c0428c850306267c0a68155136e040c24b81710ed214ba024c005004a0b744f280410052002c17d8019006a33fc0818119190a0a64607869f092e1c4c2a5852e806b349403580050092382c01282dd0c7200d4041813309e60c6429381bd050603c201ac0350c72009416e80850092001470586731892015c2cb883880af36c4143825d02e6015a043c45703a901ae52d803480af104c20680a0809300d431c8057009233c202bc079063101266028cff1a06002c31c80850bca001429480ab081201246d884130f0e0dfc0a4813b028e048c1f9838d1b4a182437740498a52102467f8119180a0a5400586390bca00140e481ef18160744250849f0946165c2ef804900d6015c18f8d87028e0e0a02bc30f00ad01ae204848b029618242a98361071d015e2048639000a01ac1fb805706be1a72035c5b3025d015e2dc837707ed00d601a8025008a0b742ab874d112e015c2798db1037a06fc0e2806b08261024206817304cd01ae137837280af009401a82dd0aae01140434035806a18e403580e103da272402b842b06e2196a02bc0350aa2038402b406b800a288401a8551004a0b740228d4100c305842b9889680af01140b0802505ba15dc40c4035804a011416e800505aa225c079863901c215040fd81ed016a05445a2402580ae01842cb8005008a01040cc82db00c2015c4558035004a29fc2c1806a806b018402b8639008a01040cc800505b60214049854d0a8e0fbc05188ca804b001416d800b0cd222ac31c8085012600a43ad858300d613cc6d8828704ce07a40f382fb04e206f40e28173005a310420380350cb21614012408582ba18b202bc04500820664030800500ae0b6c3f788cf02ba041a02bc061001602140208005008a06640b680570cd2233c2a78a010afa01ac05b83ab0de62fa400280450082066402b88c50eb6059446586d7190213246a188bc816f05b402b8106810b01140208199000a05b402b82c9001e09ac31d81c7092e1d6c05b4079980a04346654061800a0114020808510c5011616f8041054e018402282d9000a01e2059c35502fa192c2fc406185b2001403088250ed636c40de81c511a215cc2bf88db116609bc296406185b2001403040b18bf6019c69184e1057a0762052c1bf05cd00a60098028813b33a404a8d210362048406d409b865e0ccc29d408f8c0604c409b802d1b720d94402812308d502366188cff1891021e40c8581112d020e145879880ef001445482d910d101b600280a4808b011406a405981aa15ec687887080a3039407440438bea31d2020c49b003d00d61438d87064e108a018c195062d008e1a9824e803715bc2f184b919be006c212834719ee0444046836d0036309c5fc85e304622a0c2b683a7011e180c084401b984e120c06b801b067e10941a382568037309c2418bf9000a006c2cd8023006219cc0284031867e120c00d859b004600c408e8c2717f2024c0028035003e359201ac33f084a0d1c6138bf900b2046a018c425068e309c5fc800504a61c64632804104e20c3411786550059008e21285e30046180c600836c804700c40888023067e10942f1848d059617fc4ba8558804700c4241801b0b360cfc2128347184e2fe4222811d03e218040e6802300ca32fc09e846d18e200d41358250806b32f405f4023823a120c00d860117f20e4c011846d02aa04a409384ed0ff21072011c11d084a0d1c0f884830bc600d41dd401b89060dac00d81a10abd006e021836b17f210941a38229067e00142f1802300da006c2e5406d884a0d1c1cc4023804602bc1868d0303e1010e1b5836906c600140218023015e082c4e44043800a2fe4613835f0086014419f8425068e064c036811b005a04c408081170e3101b65fc8425068e309c02cc22f0e3101466248d33198205ac126404386d6120c073403794c6035200fc63517ea155c01b8077008600dc273806d0c6a007c2bc86190bae0acc30d8c2f0b42179c2e985d51a1201442be883f0192016438486d50b0e15ec49e808311fd01662c5862b0cce0bec04388e080a300dc273806d0c6a007c2bc858b0c32179c2eb8c2f00a221b431582fb0e820c6408682f280a3010c01b84e700da18d400f857917ea18642eb82b30c3630bc2d080590a7a179c2e985d50e0e1c2435d868f0daa002c02881770af623e42c3857d124a20ec0648083867a074a028c58b056605a40fd851d0b0e15f4210843f0a3e17144a6884308aa0b0c06483750e81010e31a801f0af2016430c85d51a1230bc45e8043118a05dc45b8c3b020d010e03b803780a230bc01b885d0af2007a01bc63517ea014400f806d0a7a18642f385d30bae186c6848c2f0b1605bc01b86d70e0e1c24349868f0daa05442bc873f010607ec2c3851d0a3e05842e2804310ca0bf417282c30442048422a856d0ad2383c35040838afa204a01bc0510992) (q (ReplayFast.packedGroup 6 0x3cc6538056803300d40048213004a000415f81fb04220b74002826b09ea02f46b1830f051a1aa406080d901c626cc4d0801d027e29b400f8018803b00241088213138601144d2803302ea00744dd818901d500760048213042227d44e18025057e26cc0fb8053000a069407b845f02ae1ac460e8461031e0f4c0344007843a27245a4826b187d00060128009057e0aec0fd820d04260b740228005000208744e48b49152604f406e81ab056e051400f80f30e9a02cc03040018482009400482bf0576083c1098045000a0004122824913ca2e345528a41028204f40638a75021631945774001804a002415d81fb04260b74002800103d2079c003806f00ea332c09e804107620acc079808b0381001e0f381e9004a00240fd82dd000e00744f2813d0082023415980f3143a0b1c0a2808e803b001c0d58025001207ec16e8005062234cc6788cff1a0604f402d8d610033020c079400783ce07a40128009057e083c1098005154a092c1428a0b000e02b46818d32800f009400481fb05ba084c10882bf13660104079820f154a0c3c54681f700a600140e0835d156a106c29a82b30246052c5608abf031e0f7426d80688003009400482bf057607ec108820f04260b74022801900022a944d9827f061e0c4401f804101e61d3402b80510092019c04a8d7510f9000600c8025008a00240fd820f04260b7400389e5059205140a08067003e2e8458d80f309be136c128865f174a193c0004007803206ac00280070c2e358469985d7034a0be2003c01903560014187831104960094022800903f60844109803505ba0354079874d003a25ec4d089c318f2001c3c284c117da019c03683fb010600f2003c74d0fda05c40ba89bb134a0bb40d280f7008e001c08f401d8356001401f8057034a0b1c17c8d328033009402280090576083c10982dd00de01d45c68141027a05141258133163e29e400f8a47030a02aa004c035004a0b7402280050012017c10f821913ca266c00c806f003a2c5c18a80df02761cc4539802d0482092c6578a370186042c56e81a501ee05ec0ce8d6119960162016c00900be08640f68009043e017c4f28035003a2c5c06f828d04da1a1c012801900de04ec16e803105650076004805f003201d4012821f00de279410c818d003a02a406c8285146e00bc016804b199601340b681710e89012e004805f0432279400e828503d900b66a5807903d900760d8800900be279410c821f006a1cc401682410496007451b402d806a002402f89e504321cc400c828d1aee00b201cc1eb027100b601282dd006a002402f89e50032087c1368687006208640168d6309ea2d34037899b008a001401c85d31bb6371c4b482b31a1a29b201cc0390ad615a43d681ed18c2176416582b28073371c4b482b3005214aa018c26d0bae176c5b886171bb625a2016cccb03d90076004802f00be006403a818d004a087c03782191b0201f4539816d02e2011c56e8cbb1996142410140199a5e002410f805f13ca0c3c58b80cb04d60c4401a802505ba0014049801909d20a3466980d901c628dc5b78cab0c8e192433c86b7019a2dd400e802d101205c403d8add07fe12a41e78b6c805b009416e80350012087c02f89e5003209ac14680d9146e15f400ec8550af6013a00cc0930012087c02f89e5061e2c5c065831113360864022800504820a14125824518f228dc042802f009e1ba465580b1003205c432182af0b6e2b7434d804b06fe0f34251832116da15d41cd4019830e069c03e817115b9002600c89db004a0b7400280a3016e2c5c00482b7056230146dd821d027a052c0378a9f16e60bb431b8add16ea114c26d83e30ab9002605b80a30032276c012804100ca02d400e8103022a0abc09e806f180e2a7c03f8311001201c46648c5b0492032419e802d05f20baa016c3450b55002658b8b59019e062c01282dd0016001451b802d15ba01cc01885ab18ca0b840d98b4d079a09641218beb00d220f411286651a420024092402d831605c406981b4803b02dc05a862100322c5c01282dd0146010401a804519fe29cc00e8a37030a03140ba88090fe60bf45b1831104f602c200ec0b7016a00644ed8063003a03d418b401d8146009416e801913b60104014806305660a5c038802d0bb6175c67f8621016e00d4022800506222d6400e81a7061a09e42998b7906ce25a200eca73162e2b740c0801d197e00e419e8b66816f028c00c89db004a0b740208065006a00140de814702820acc67f806f0bae176c339830d02d609e42998b790ad225a205ac0a30032276c01282dd0082018c0328029133600d40228005162e0c6c18f826b0e62328c1468a370482079c04280c519e202c4157813d02962a7c5b980b500e6069c25b849f005a07e45ba835908a6136c2368938816b031456e8cb901da05c40d7870516e902c61598a7305da042c56e40ab82ea1fb2049c02505ba00d4022809301a9028e01a8045004a010404cc0d505ba024e2bc889680d70bf403b40578916303c1b188af05310126012804500820b743a683d4803300d402280490082006469a403d80a2009416e804500ce132c43e8113084202c200cc041006a321402b802505ba010403180290016006401a803d05320acc6078103027a051c0a5806b126e2a6c389406b803218ec04c4057804a) (ReplayFast.packedGroup 5 0x28c0078009090e01e4005802911c6007408182b301a217740de819d0dc212ec2d2401d85fa006e38985790a5d002600780090ab2006c0de87970e85006e2ac800f02660d3400685050b49002600481f28007000c6bb8143003d0036593865103ce0702003c9cf04362d3a001c0010026006c01282dd000e000c01a8005003a04ec08c8d6f062e01e41d8829900461b2c006842f0041008e01a8119000a0ec414c813f027604f409c82d709ea0084015835d0a7601546fa402182320324328401d800e0adc00e8021037e041412583168043006c00382b30bb6001467f83b1056e00740f481a306ba14ec2ee81cf000632ec0108133062e003409c81ad095d003609a848b03f200344764021800a0ec40cf81c5028604e41aa88ed14ce06e417580a0803b009416e80350d95006e00380030baa175c00d8603000a069409c81ad056635bc257401b8002004e01a8558800f000c000803500261754003801b0c06156200dc005034a04e40cf81ad026612ba009c045004a003c033800302420b7400280410e9a004c0d2813900a2029c05d819f035a132c099814f095e044c20f85dd0d8e02240354013804a0114020801300360b7443e848b026a17d43a6800300020014216802103f2326c18b8319028206fc30f80810d460074600809708de01dc13085df09920a4417e809f09f210dc36e4021885a0d7c268846a803b10b40128045026a0b74020874d002607e418b8319038a324c30f822b0045004e0128045006a0b740098c2301f9006601a8045004a0b7407e4013800600d40028139001313d428d40038242004c07b80ef001203e415a8025008a04c400c8021000604b407d803505ba00740a1801f01f9007609986e1062e009402282dd0dbe33b403b87ed05fa02445094003804a011400082dd000e00740338ced038e1fb418b80910005008607b83be803b0094022803505ba0014003805101aa01dc17e805d012a1fb443e81bf0302130c01d4019804a011407780f900120ad409880f70242000401a82dd05ea0064003805101aa01dc17e800f00ce017404a87ed014a21f200cc0f701f20bd40048131025a03ec0098021004e000401a800f0dc212ec3108623097a0c9438c80190a06362c2288df6803332842ac400981de03e400980270659001e309801e800300d401282dd000a0024109820f041a07ec15d8001000e00640378075171a00fc09e80dd09ea358c146804104da03cc5b88057056600e200cc0350012084c10680250576000400382bf041e00644f28aa5027a1bf40048213041e009415f8019154a00d410682bb0002001c4f2803f03f60b7400287211ac2))) (q (ReplayFast.packedGroup 4 0x308c00080091a66004c3b980188027344465d80d0801f002c3d4842d000e009416e8045184600d43a680d5000606fc0e281b300ee003c0ac8cbb008621e40cb400f9066298a005c0030002001400581c7092e183c1c384b70c19002e022800700ce009400182fb00020b74002804100a2044c2fe887d09960272003c007000200d402085588013122c0d581a10b360ddc0aa40078006001400380090a06002c24583630fa6166c37f400b8012140c0018005000e312401480010e42002c06882b3056e06842eb830d015e09e4059815f0eb1002e00180070002009416e8985001e00d400582fb0206006a007c0050592071c24b869f0c6e0e1c2774009800e00d400280030a6200a400487d3001e176c6634009800a00d4001802505ba261400380130a6219cc005802900020bec3908a53003a16ac00f82b30206002200fc5dd0bae12d404d879c80270b2431d81c7096e18dc69b400f86c6141c32980af061900262978573128e255c6908930800f26140038035004a0b743a14007804a0b744c28d030052301467f8047053208dc01a8a030b49000e0038041000600041eb8012800f000c00080a3001e0074004851b19360c5c003814719fe004415940078006009409582bf057a001a00ec115037e0342004c02500060b7401a80010082) (q (ReplayFast.packedGroup 3 0xd400686ca8007028c0028001040e003c15b80090006288400381bf002e002c33d400f801e175c2ee80a3000a00041038009000606fc0e3800704ea326c5108ccb03fa02e40578761029204ec1ae84710021003e05180050002081c00480af03fa28840038003037e0ac415981190ec207bc005c505014100260518001000a021a003c0a3000200146228daf18dd000e13a8269062d000601a8007004a011400080ff013100060228007006a00940058c2301aa0b74000857b00d90006005842d000e01146118035000220cc01b4001801610b40038045184600d40018001002a00da000c003000a319400780070016) (ReplayFast.packedGroup 0 0x2505ba028c0028001040e261400480af0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21077 : (runProg 6 (evenMask 217) (s21077,get4 s21077 0) p21077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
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
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h54 h63 h64 h76 h84 h94 h96 h100 h109 h114 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s21077 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5047,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,Z6892,Z961,Z961⟩,(R Z2055 u36 36),(R u121 Z3048 121)⟩,⟨⟨Z271,(R Z5384 u114 114),Z271,Z271⟩,⟨Z1212,Z7173,Z1212,Z1212⟩,(R (R Z2267 u12 12) u36 36),Z3550⟩,⟨⟨Z436,Z5722,Z436,Z436⟩,⟨(R u96 Z1580 96),Z7382,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u57 Z2522 57),Z3875⟩,⟨⟨(R Z701 u94 94),Z6050,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1860 100),Z7669,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u62 (R u54 Z2790 54) 62),Z4546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5218,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z6934,Z1023,Z1023⟩,(R u57 Z2086 57),(R u126 Z3202 126)⟩,⟨⟨(R u7 Z317 7),Z5413,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z7226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u109 Z2328 109),Z3644⟩,⟨⟨Z493,Z5772,Z493,Z493⟩,⟨Z1659,Z7462,Z1659,Z1659⟩,Z2643,Z4116⟩,⟨⟨(R u71 Z739 71),Z6729,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u109 Z1902 109),Z7728,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2874,(R Z4600 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5283,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z6990,Z1076,Z1076⟩,(R (R Z2162 u46 46) u58 58),Z3337⟩,⟨⟨Z334,Z5478,Z334,Z334⟩,⟨Z1358,Z7290,Z1358,Z1358⟩,(R u126 Z2390 126),Z3715⟩,⟨⟨(R u76 Z577 76),(R Z5805 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1743,Z7490,Z1743,Z1743⟩,(R u20 Z2670 20),Z4294⟩,⟨⟨(R u96 Z798 96),Z6790,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1957,Z7821,Z1957,Z1957⟩,(R Z2930 u118 118),Z4668⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5324,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1145 7),Z7059,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2224,Z3415⟩,⟨⟨(R u71 Z369 71),(R Z5553 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,Z7338,Z1447,Z1447⟩,(R (R Z2475 u46 46) u64 64),Z3806⟩,⟨⟨(R u109 Z632 109),(R Z5857 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u100 Z1797 100),Z7602,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2758,Z4354⟩,⟨⟨(R u20 Z875 20),Z6835,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1997 7),Z7843,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2992 121) 126),Z4711⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),Z6912,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u100 Z2062 100),(R Z3069 u127 127)⟩,⟨⟨Z290,(R Z5397 u114 114),Z290,Z290⟩,⟨Z1224,Z7193,Z1224,Z1224⟩,(R u100 Z2276 100),Z3568⟩,⟨⟨Z460,(R Z5740 u114 114),Z460,Z460⟩,⟨(R u96 Z1585 96),Z7390,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u121 Z2550 121),Z3883⟩,⟨⟨(R u7 Z707 7),Z6086,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1864 100),Z7683,(R u100 Z1864 100),(R u100 Z1864 100)⟩,(R u63 Z2827 63),Z4562⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1050,Z6940,Z1050,Z1050⟩,(R u121 Z2117 121),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z321 71),Z5429,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1291 28),Z7261,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u109 Z2336 109),Z3661⟩,⟨⟨(R Z518 u12 12),(R Z5777 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1692 65),Z7467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2648,Z4200⟩,⟨⟨(R u71 Z746 71),Z6751,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u109 Z1914 109),Z7792,(R u109 Z1914 109),(R u109 Z1914 109)⟩,Z2878,Z4608⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5299 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z7017,Z1108,Z1108⟩,Z2185,Z3359⟩,⟨⟨(R u7 Z338 7),Z5491,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z7295,Z1384,Z1384⟩,Z2401,Z3732⟩,⟨⟨(R u76 Z585 76),Z5814,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1756,Z7537,Z1756,Z1756⟩,Z2677,Z4302⟩,⟨⟨(R u96 Z804 96),Z6804,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1975 u118 118),Z7825,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4680 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z7070,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2234,Z3430⟩,⟨⟨(R u1 Z389 1),Z5569,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7346,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R (R Z2480 u46 46) u64 64),Z3835⟩,⟨⟨(R u109 Z644 109),Z5864,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u100 Z1847 100),Z7615,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R (R Z2767 u118 118) u125 125),Z4362⟩,⟨⟨Z907,Z6864,Z907,Z907⟩,(R u71 Z2013 71),(R u63 (R u57 Z3019 57) 63),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5199,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 (R u20 Z978 20) 28),Z6920,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2070,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z294,(R Z5403 u114 114),Z294,Z294⟩,⟨(R u57 Z1248 57),Z7207,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u100 (R u76 Z2283 76) 100),Z3589⟩,⟨⟨(R u76 Z470 76),Z5747,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u96 Z1641 96),Z7394,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u54 Z2573 54),Z3958⟩,⟨⟨(R u7 Z716 7),Z6138,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1868 100),Z7714,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2854,Z4575⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5262 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,Z6957,Z1056,Z1056⟩,(R u121 Z2125 121),(R u126 Z3301 126)⟩,⟨⟨(R u71 Z326 71),Z5461,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z7267,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R u109 Z2345 109) u125 125),Z3689⟩,⟨⟨(R u76 Z523 76),Z5784,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1703 65),Z7474,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2660,Z4254⟩,⟨⟨Z758,Z6761,Z758,Z758⟩,⟨(R u54 Z1927 54),Z7804,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u54 Z2890 54),Z4616⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5307,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7028,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2189,Z3376⟩,⟨⟨(R u7 Z343 7),(R Z5497 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1390 u92 92),Z7301,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u109 Z2438 109),Z3760⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5841 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1787 u36 36),Z7580,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2697,Z4326⟩,⟨⟨(R u65 Z847 65),Z6810,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),Z7831,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2953 121),(R Z4685 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5371,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z7079,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2239,Z3458⟩,⟨⟨(R u65 Z418 65),Z5577,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,Z7364,Z1490,Z1490⟩,Z2503,Z3854⟩,⟨⟨Z654,Z5958,Z654,Z654⟩,⟨(R u100 Z1851 100),Z7627,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u62 (R u54 Z2774 54) 62),Z4407⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z6868,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,(R u71 Z2021 71),(R u63 (R u57 Z3029 57) 63),Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5206,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z6927,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,(R u100 Z2074 100),(R Z3120 u92 92)⟩,⟨⟨Z298,Z5408,Z298,Z298⟩,⟨(R u121 Z1271 121),Z7221,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u76 Z2287 76),Z3613⟩,⟨⟨(R u76 Z480 76),Z5758,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7437,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2623,Z4086⟩,⟨⟨(R u7 Z723 7),Z6166,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1894,Z7723,Z1894,Z1894⟩,Z2863,Z4584⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5266,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,Z6975,Z1070,Z1070⟩,Z2145,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u71 Z330 71),Z5468,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z7281,Z1341,Z1341⟩,(R u126 (R u109 Z2380 109) 126),Z3707⟩,⟨⟨Z545,Z5800,Z545,Z545⟩,⟨Z1729,Z7482,Z1729,Z1729⟩,Z2664,Z4286⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z6770,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1937,Z7812,Z1937,Z1937⟩,(R Z2925 u118 118),Z4658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5318,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z7033,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2207,Z3386⟩,⟨⟨(R u71 Z363 71),Z5503,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7306,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,Z2459,Z3776⟩,⟨⟨Z599,Z5850,Z599,Z599⟩,⟨(R u100 Z1792 100),Z7586,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R Z2714 u84 84) u114 114),(R Z4346 u114 114)⟩,⟨⟨(R u65 Z854 65),Z6815,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z7835,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2961 121),Z4700⟩⟩,⟨⟨⟨Z247,Z5378,Z247,Z247⟩,⟨(R u71 Z1175 71),Z7143,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2243,Z3472⟩,⟨⟨(R u65 Z427 65),(R Z5711 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7377,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2507,Z3861⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6014,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1856 100),Z7632,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u62 (R u54 Z2783 54) 62),Z4518⟩,⟨⟨(R u20 Z924 20),Z6881,(R u20 Z924 20),(R u20 Z924 20)⟩,Z2030,(R u57 Z3033 57),Z5038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5048,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z964 u84 84),Z6895,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u100 Z2057 100),(R u121 Z3058 121)⟩,⟨⟨Z286,Z5386,Z286,Z286⟩,⟨(R u96 Z1217 96),Z7179,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u100 Z2270 100),Z3563⟩,⟨⟨Z440,Z5735,Z440,Z440⟩,⟨(R u96 Z1581 96),Z7383,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u121 Z2544 121),Z3880⟩,⟨⟨(R Z702 u94 94),Z6066,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1861 100),Z7671,(R u100 Z1861 100),(R u100 Z1861 100)⟩,(R u62 (R u54 Z2792 54) 62),Z4548⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5219,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,Z6937,Z1032,Z1032⟩,(R u57 Z2099 57),(R u126 Z3205 126)⟩,⟨⟨(R u71 Z318 71),Z5415,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z7236,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 Z2330 109),Z3645⟩,⟨⟨(R Z514 u12 12),(R Z5774 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1663 1),Z7463,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2644,Z4192⟩,⟨⟨(R u71 Z740 71),Z6745,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1903,Z7729,Z1903,Z1903⟩,(R Z2875 u127 127),Z4602⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5292 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z7001,Z1079,Z1079⟩,Z2175,Z3351⟩,⟨⟨(R u7 Z335 7),Z5479,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1367,Z7292,Z1367,Z1367⟩,(R u126 Z2391 126),Z3716⟩,⟨⟨(R u76 Z579 76),Z5808,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u100 Z1749 100),Z7493,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2671,Z4298⟩,⟨⟨(R u96 Z800 96),Z6791,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R Z1971 u118 118),Z7822,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z2940 57),(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5325,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u7 Z1146 7),Z7062,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2226,Z3424⟩,⟨⟨(R u71 Z370 71),Z5557,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1461,Z7339,Z1461,Z1461⟩,(R (R Z2477 u46 46) u64 64),Z3823⟩,⟨⟨(R u109 Z635 109),(R Z5858 u114 114),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u100 Z1799 100),Z7603,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2761,Z4356⟩,⟨⟨(R u20 Z877 20),Z6836,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u71 Z2007 71),Z7845,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z2997 121) 126),Z4712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5193,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z6915,Z969,Z969⟩,(R u100 Z2067 100),Z3071⟩,⟨⟨Z291,Z5399,Z291,Z291⟩,⟨(R u96 Z1228 96),Z7199,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u100 (R u76 Z2277 76) 100),Z3569⟩,⟨⟨(R Z461 u12 12),(R Z5741 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1591,Z7391,Z1591,Z1591⟩,(R u121 Z2551 121),Z3884⟩,⟨⟨(R u7 Z710 7),Z6090,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1865 100),Z7684,(R u100 Z1865 100),(R u100 Z1865 100)⟩,(R u63 Z2830 63),Z4564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5233,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,Z6941,Z1051,Z1051⟩,(R u121 Z2119 121),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5458 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1302 28),Z7262,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u109 Z2339 109),Z3663⟩,⟨⟨Z519,Z5779,Z519,Z519⟩,⟨(R u65 Z1694 65),Z7469,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2652,(R Z4232 u114 114)⟩,⟨⟨(R u71 Z748 71),Z6753,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1920,Z7793,Z1920,Z1920⟩,(R u54 Z2879 54),Z4610⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5300 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z7020,Z1114,Z1114⟩,Z2186,Z3372⟩,⟨⟨(R u7 Z339 7),(R Z5494 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,Z7296,Z1385,Z1385⟩,(R u63 Z2407 63),Z3756⟩,⟨⟨(R u76 Z587 76),(R Z5838 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1763 u114 114),Z7562,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u20 Z2679 20),Z4306⟩,⟨⟨(R u65 Z840 65),Z6806,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1976 u118 118),Z7826,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2949 121),(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5367 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z7073,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2236,Z3443⟩,⟨⟨(R u1 Z392 1),Z5570,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z7348,Z1484,Z1484⟩,Z2487,Z3837⟩,⟨⟨Z646,Z5866,Z646,Z646⟩,⟨(R u100 Z1848 100),Z7617,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2769 u118 118) u125 125),Z4364⟩,⟨⟨(R Z911 u84 84),Z6865,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u71 Z2016 71),(R u57 Z3020 57),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5202 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 (R u20 Z979 20) 28),Z6923,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,Z2071,Z3105⟩,⟨⟨Z295,(R Z5404 u114 114),Z295,Z295⟩,⟨(R u121 Z1265 121),Z7213,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u76 Z2284 76),Z3591⟩,⟨⟨(R u76 Z477 76),Z5748,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u96 Z1642 96),Z7412,(R u96 Z1642 96),(R u96 Z1642 96)⟩,(R u54 Z2579 54),Z3967⟩,⟨⟨(R u7 Z719 7),Z6142,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1869 100),Z7715,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2855,Z4576⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5263,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,Z6962,Z1058,Z1058⟩,(R u121 (R u109 Z2126 109) 121),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z327 71),Z5462,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z7270,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R u109 Z2346 109) u125 125),Z3690⟩,⟨⟨(R u76 Z525 76),Z5786,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1704 65),Z7478,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2661,Z4256⟩,⟨⟨Z773,Z6762,Z773,Z773⟩,⟨Z1928,Z7808,Z1928,Z1928⟩,Z2911,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5308,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7029,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2196,Z3382⟩,⟨⟨(R u7 Z344 7),Z5499,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u92 92),Z7302,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u109 Z2440 109),Z3762⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5844,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1788 u36 36),Z7583,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u100 Z2698 100),Z4330⟩,⟨⟨(R u65 Z849 65),Z6811,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z7832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2955 121),(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5373,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z7105,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2240,Z3469⟩,⟨⟨(R u65 Z421 65),Z5581,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7370,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2504,Z3858⟩,⟨⟨Z657,Z5962,Z657,Z657⟩,⟨(R u100 Z1852 100),Z7628,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u62 (R u54 Z2777 54) 62),Z4412⟩,⟨⟨(R Z915 u114 114),Z6875,(R Z915 u114 114),(R Z915 u114 114)⟩,(R u71 Z2022 71),(R u63 (R u57 Z3030 57) 63),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5211,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u20 Z987 20) 28),Z6931,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,(R u100 Z2075 100),(R Z3121 u92 92)⟩,⟨⟨(R u7 Z305 7),Z5409,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z7223,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u100 (R u76 Z2288 76) 100),Z3620⟩,⟨⟨(R u76 Z481 76),(R Z5768 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z7442,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2632,(R Z4100 u114 114)⟩,⟨⟨(R u7 Z725 7),Z6442,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1897 u45 45),Z7725,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2864,Z4594⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5271 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z6976,Z1072,Z1072⟩,Z2151,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u71 Z331 71),Z5470,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1346 28),Z7285,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 (R u109 Z2382 109) 126),Z3708⟩,⟨⟨(R u76 Z573 76),(R Z5802 u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1735 u36 36),Z7484,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2665,(R Z4290 u114 114)⟩,⟨⟨(R u96 Z787 96),Z6777,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1951,Z7814,Z1951,Z1951⟩,(R Z2926 u118 118),Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z7054,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2210,Z3388⟩,⟨⟨(R u71 Z364 71),Z5504,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1398 28),Z7329,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2461,Z3780⟩,⟨⟨(R Z621 u45 45),(R Z5853 u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u100 Z1793 100),Z7598,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u54 Z2729 54),(R Z4348 u114 114)⟩,⟨⟨(R u65 Z856 65),Z6816,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z7836,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2962 121),Z4702⟩⟩,⟨⟨⟨Z267,Z5379,Z267,Z267⟩,⟨(R u20 Z1195 20),Z7149,(R u20 Z1195 20),(R u20 Z1195 20)⟩,Z2245,Z3519⟩,⟨⟨(R u65 Z428 65),Z5712,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z7378,Z1553,Z1553⟩,(R u57 Z2509 57),Z3863⟩,⟨⟨Z682,Z6022,Z682,Z682⟩,⟨(R u100 Z1857 100),Z7636,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 (R u54 Z2786 54) 62),(R Z4532 u114 114)⟩,⟨⟨(R u20 Z926 20),Z6887,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2044,(R u57 Z3034 57),(R Z5043 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5051,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z6909,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2059,(R u121 Z3059 121)⟩,⟨⟨Z288,Z5387,Z288,Z288⟩,⟨(R u96 Z1222 96),Z7186,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u76 Z2272 76),Z3564⟩,⟨⟨Z450,(R Z5738 u114 114),Z450,Z450⟩,⟨(R u96 Z1582 96),Z7388,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u121 Z2547 121),Z3881⟩,⟨⟨(R Z704 u94 94),Z6074,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1862 100),Z7672,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2825,Z4554⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5220,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z6938,Z1044,Z1044⟩,(R u121 Z2112 121),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z319 71),Z5424,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1282,Z7246,Z1282,Z1282⟩,(R u109 Z2332 109),Z3647⟩,⟨⟨(R Z515 u12 12),(R Z5775 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1666 1),Z7464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2645,Z4194⟩,⟨⟨(R u71 Z742 71),Z6746,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u109 Z1905 109),Z7730,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2876 u127 127),Z4604⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5295,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1103,Z7003,Z1103,Z1103⟩,Z2180,Z3353⟩,⟨⟨(R u7 Z336 7),(R Z5488 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z7293,Z1378,Z1378⟩,(R u126 Z2393 126),Z3719⟩,⟨⟨(R u76 Z581 76),Z5811,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u100 Z1751 100),Z7499,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u20 Z2673 20),Z4299⟩,⟨⟨(R u96 (R u76 Z801 76) 96),Z6793,(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R Z1973 u118 118),Z7823,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2946 57),(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5334 u114 114),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1149 7),Z7068,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2228,Z3425⟩,⟨⟨Z386,(R Z5566 u114 114),Z386,Z386⟩,⟨(R (R Z1469 u30 30) u61 61),Z7340,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R (R Z2478 u46 46) u64 64),Z3830⟩,⟨⟨(R u109 Z638 109),(R Z5860 u114 114),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1805,Z7604,Z1805,Z1805⟩,Z2764,Z4358⟩,⟨⟨(R u20 Z879 20),Z6837,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u71 Z2010 71),Z7847,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 (R u121 Z2998 121) 126),Z4714⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5197,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 (R u20 Z972 20) 28),Z6918,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,(R u100 Z2068 100),(R u28 Z3080 28)⟩,⟨⟨Z292,Z5400,Z292,Z292⟩,⟨(R Z1231 u84 84),Z7200,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u76 Z2278 76),Z3570⟩,⟨⟨(R u76 Z467 76),Z5744,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1605 u127 127),Z7392,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R Z2556 u114 114),Z3885⟩,⟨⟨(R u7 Z713 7),Z6118,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1866 100),Z7703,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u63 Z2836 63),(R Z4568 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5258,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,Z6942,Z1053,Z1053⟩,(R u121 (R u109 Z2121 109) 121),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z324 71),Z5459,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7263,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R u109 Z2342 109) u125 125),Z3665⟩,⟨⟨(R u76 Z520 76),Z5780,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1695 65),Z7472,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2657,Z4246⟩,⟨⟨(R u71 Z749 71),Z6759,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1924,Z7798,Z1924,Z1924⟩,(R u54 Z2881 54),Z4612⟩⟩,⟨⟨⟨Z88,(R Z5301 u114 114),Z88,Z88⟩,⟨(R Z1123 u94 94),Z7021,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2187,Z3373⟩,⟨⟨(R u7 Z341 7),(R Z5495 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1388 u92 92),Z7298,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u109 Z2428 109),Z3758⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5839 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1765,Z7576,Z1765,Z1765⟩,(R u20 Z2681 20),Z4308⟩,⟨⟨(R u65 Z843 65),Z6807,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z7827,Z1977,Z1977⟩,(R u121 Z2951 121),(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5369,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z7076,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2237,Z3451⟩,⟨⟨(R u1 Z398 1),(R Z5574 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1485,Z7349,Z1485,Z1485⟩,Z2489,Z3839⟩,⟨⟨Z652,Z5869,Z652,Z652⟩,⟨(R u100 Z1849 100),Z7621,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2770 u118 118) u125 125),(R Z4400 u114 114)⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z6866,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R u71 Z2018 71),(R u57 Z3021 57),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 (R u20 Z981 20) 28),Z6925,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,Z2072,Z3118⟩,⟨⟨Z296,(R Z5405 u114 114),Z296,Z296⟩,⟨(R u121 Z1268 121),Z7216,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u100 Z2285 100),Z3593⟩,⟨⟨(R u76 Z478 76),Z5750,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u96 Z1652 96),Z7420,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2584 u58 58),Z4062⟩,⟨⟨(R u7 Z720 7),Z6150,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1870 100),Z7716,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2857,Z4580⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5264,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,Z6968,Z1060,Z1060⟩,(R u121 (R u109 Z2128 109) 121),(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u71 Z328 71),Z5466,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1339 u94 94),Z7276,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R u109 Z2347 109) u125 125),Z3691⟩,⟨⟨(R u76 Z526 76),(R Z5796 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1706,Z7480,Z1706,Z1706⟩,Z2662,Z4274⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6763,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1931,Z7809,Z1931,Z1931⟩,Z2914,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5310,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7030,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2198,Z3384⟩,⟨⟨(R u71 Z361 71),Z5500,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u92 92),Z7304,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2452 u127 127),Z3763⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5847,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1789 u36 36),Z7584,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u100 Z2700 100),Z4334⟩,⟨⟨(R u65 Z851 65),Z6813,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),Z7833,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2956 121),(R Z4687 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5375,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z7126,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2241,Z3470⟩,⟨⟨(R u65 Z422 65),Z5582,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7372,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2505,Z3859⟩,⟨⟨Z663,Z5978,Z663,Z663⟩,⟨(R u100 Z1853 100),Z7630,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u62 (R u54 Z2780 54) 62),Z4414⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z6876,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,(R u71 Z2023 71),(R u63 (R u57 Z3031 57) 63),Z5025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5216 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u20 Z988 20) 28),Z6932,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,Z2080,(R Z3123 u92 92)⟩,⟨⟨(R u7 Z314 7),Z5410,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z7224,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u109 Z2323 109),Z3632⟩,⟨⟨(R u76 Z482 76),Z5770,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7443,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,Z2635,Z4107⟩,⟨⟨(R u71 Z733 71),Z6694,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u109 Z1899 109),Z7726,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R Z2872 u127 127),Z4596⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5275,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,Z6977,Z1073,Z1073⟩,(R (R Z2157 u46 46) u58 58),Z3317⟩,⟨⟨(R u71 Z332 71),(R Z5475 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1347 28),Z7287,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 (R u109 Z2384 109) 126),Z3710⟩,⟨⟨(R u76 Z574 76),(R Z5803 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u100 Z1739 100),Z7485,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2666,(R Z4291 u114 114)⟩,⟨⟨(R u96 (R u76 Z790 76) 96),Z6780,(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1952,Z7818,Z1952,Z1952⟩,(R Z2927 u118 118),Z4664⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5321 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z7055,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2212,Z3390⟩,⟨⟨(R u71 Z366 71),Z5506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z7330,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,Z2463,Z3787⟩,⟨⟨Z628,(R Z5854 u114 114),Z628,Z628⟩,⟨(R u100 Z1794 100),Z7599,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2735,Z4350⟩,⟨⟨Z859,Z6827,Z859,Z859⟩,⟨(R u7 Z1995 7),Z7838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2963 121),Z4704⟩⟩,⟨⟨⟨Z268,Z5380,Z268,Z268⟩,⟨(R Z1206 u32 32),Z7164,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2248,Z3524⟩,⟨⟨(R u65 Z430 65),Z5714,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1566 63),Z7379,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z2518 57),Z3866⟩,⟨⟨Z689,Z6030,Z689,Z689⟩,⟨(R u100 Z1858 100),Z7660,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R u62 (R u54 Z2787 54) 62),Z4540⟩,⟨⟨Z956,Z6888,Z956,Z956⟩,Z2046,(R u121 Z3046 121),(R Z5044 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5052,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),Z6911,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u100 Z2061 100),(R u121 Z3060 121)⟩,⟨⟨Z289,Z5388,Z289,Z289⟩,⟨(R u96 Z1223 96),Z7187,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2274,Z3566⟩,⟨⟨Z459,(R Z5739 u114 114),Z459,Z459⟩,⟨(R u96 Z1584 96),Z7389,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u121 Z2548 121),Z3882⟩,⟨⟨Z705,Z6082,Z705,Z705⟩,⟨(R u100 Z1863 100),Z7678,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2826,Z4556⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5224,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z6939,Z1046,Z1046⟩,(R u121 (R u109 Z2115 109) 121),(R u63 Z3231 63)⟩,⟨⟨(R u71 Z320 71),Z5426,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,Z7259,Z1288,Z1288⟩,(R u109 Z2334 109),Z3651⟩,⟨⟨(R Z517 u12 12),(R Z5776 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1672 1),Z7465,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2646,Z4196⟩,⟨⟨(R u71 Z745 71),Z6749,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u109 Z1911 109),Z7789,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R Z2877 u127 127),Z4606⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5296,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z7007,Z1105,Z1105⟩,Z2183,Z3355⟩,⟨⟨(R u7 Z337 7),Z5489,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1379,Z7294,Z1379,Z1379⟩,(R u126 Z2394 126),Z3722⟩,⟨⟨(R u76 Z583 76),Z5812,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u100 Z1753 100),Z7520,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u20 Z2675 20),Z4300⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z6795,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R Z1974 u118 118),Z7824,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z2947 57),(R Z4679 u114 114)⟩⟩,⟨⟨⟨Z194,Z5337,Z194,Z194⟩,⟨(R u71 Z1158 71),Z7069,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2232,Z3427⟩,⟨⟨Z387,Z5568,Z387,Z387⟩,⟨(R (R Z1470 u30 30) u61 61),Z7342,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2479 u64 64),Z3833⟩,⟨⟨(R u109 Z641 109),Z5863,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1817,Z7610,Z1817,Z1817⟩,(R (R Z2766 u118 118) u125 125),Z4360⟩,⟨⟨Z895,Z6854,Z895,Z895⟩,⟨(R u71 Z2012 71),Z7850,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3018,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5198,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 (R u20 Z975 20) 28),Z6919,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,(R u100 Z2069 100),(R u28 Z3091 28)⟩,⟨⟨Z293,Z5401,Z293,Z293⟩,⟨(R u57 Z1242 57),Z7201,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 Z2282 100),Z3575⟩,⟨⟨(R u76 Z469 76),Z5745,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u96 Z1640 96),Z7393,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u54 Z2572 54),Z3939⟩,⟨⟨(R u7 Z714 7),Z6134,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1867 100),Z7713,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2852,Z4570⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5259,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z6945,Z1054,Z1054⟩,(R u121 Z2123 121),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u71 Z325 71),Z5460,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1322,Z7266,Z1322,Z1322⟩,(R (R u109 Z2344 109) u125 125),Z3670⟩,⟨⟨(R u76 Z522 76),Z5783,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1698 65),Z7473,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2658,Z4248⟩,⟨⟨(R u71 Z751 71),Z6760,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1925,Z7802,Z1925,Z1925⟩,Z2888,Z4614⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5305,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7027,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2188,Z3375⟩,⟨⟨(R u7 Z342 7),(R Z5496 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u92 92),Z7300,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u109 Z2431 109),Z3759⟩,⟨⟨(R u76 Z594 76),(R Z5840 u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1779,Z7579,Z1779,Z1779⟩,(R u20 Z2684 20),Z4316⟩,⟨⟨(R u65 Z845 65),Z6809,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z7829,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2952 121),(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5370,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z7077,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2238,Z3454⟩,⟨⟨(R u65 Z415 65),(R Z5575 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,Z7351,Z1487,Z1487⟩,Z2502,Z3840⟩,⟨⟨Z653,Z5954,Z653,Z653⟩,⟨(R u100 Z1850 100),Z7625,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2771 u125 125),Z4404⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6867,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u71 Z2019 71),(R u57 Z3022 57),(R Z4960 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5205,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z6926,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,(R u100 Z2073 100),(R Z3119 u92 92)⟩,⟨⟨Z297,(R Z5406 u114 114),Z297,Z297⟩,⟨(R u121 Z1270 121),Z7218,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u100 (R u76 Z2286 76) 100),Z3611⟩,⟨⟨(R u76 Z479 76),(R Z5755 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7421,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2613,Z4080⟩,⟨⟨(R u7 Z722 7),Z6158,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,Z7717,Z1871,Z1871⟩,Z2858,Z4582⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5265,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1067,Z6969,Z1067,Z1067⟩,Z2138,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z329 71),(R Z5467 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7278,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u126 (R u109 Z2377 109) 126),Z3696⟩,⟨⟨(R u76 Z529 76),Z5799,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1712,Z7481,Z1712,Z1712⟩,Z2663,Z4278⟩,⟨⟨(R Z780 u12 12),Z6766,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u54 Z1934 54),Z7811,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2924,Z4656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5316,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z7032,Z1129,Z1129⟩,Z2204,Z3385⟩,⟨⟨(R u71 Z362 71),Z5501,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,Z7305,Z1393,Z1393⟩,Z2454,Z3764⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5848,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1790 u36 36),Z7585,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u100 Z2709 100),Z4342⟩,⟨⟨(R u65 Z853 65),Z6814,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z7834,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2957 121),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5376 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z7139,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2242,Z3471⟩,⟨⟨(R u65 Z424 65),Z5584,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7376,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2506,Z3860⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5994,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1854 100),Z7631,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u62 (R u54 Z2781 54) 62),Z4416⟩,⟨⟨(R u20 Z922 20),Z6878,(R u20 Z922 20),(R u20 Z922 20)⟩,Z2024,(R u57 Z3032 57),(R Z5036 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5217,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u20 Z990 20) 28),Z6933,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,Z2083,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z316 7),Z5412,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),Z7225,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u109 Z2325 109),Z3633⟩,⟨⟨Z491,Z5771,Z491,Z491⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z7459,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,Z2638,Z4114⟩,⟨⟨(R u71 Z736 71),Z6718,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1900,Z7727,Z1900,Z1900⟩,(R Z2873 u127 127),(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5279 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1075,Z6985,Z1075,Z1075⟩,(R (R Z2159 u46 46) u58 58),Z3326⟩,⟨⟨(R u71 Z333 71),Z5476,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1349 28),Z7288,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2388 126),Z3713⟩,⟨⟨(R u76 Z576 76),(R Z5804 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u100 Z1740 100),Z7487,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2668,(R Z4292 u114 114)⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z6782,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨Z1954,Z7820,Z1954,Z1954⟩,(R Z2928 u118 118),Z4666⟩⟩,⟨⟨⟨Z141,Z5323,Z141,Z141⟩,⟨(R u7 Z1141 7),Z7056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2222,Z3413⟩,⟨⟨(R u71 Z368 71),Z5538,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z7336,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,Z2472,Z3789⟩,⟨⟨(R u109 Z629 109),(R Z5855 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u100 Z1796 100),Z7601,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2745 u61 61),Z4352⟩,⟨⟨Z864,Z6831,Z864,Z864⟩,⟨(R u7 Z1996 7),Z7839,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u121 Z2964 121) u125 125),Z4710⟩⟩,⟨⟨⟨Z270,Z5383,Z270,Z270⟩,⟨(R u96 Z1210 96),Z7171,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2254,Z3525⟩,⟨⟨(R u65 Z431 65),(R Z5719 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u32 32),Z7381,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u57 Z2521 57),Z3868⟩,⟨⟨(R Z699 u94 94),Z6034,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1859 100),Z7668,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u62 (R u54 Z2789 54) 62),Z4544⟩,⟨⟨Z958,Z6889,Z958,Z958⟩,(R Z2053 u36 36),(R u121 Z3047 121),(R Z5045 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21077 ok21077)
