import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s21737 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100061195714588) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 7674512144379207122956) (lf 819750800901554310) (lf 819750800901554310)) (lf 14430134467) (lf 3490135)) (node (node (lf 1400971) (lf 94566053740588) (lf 1400971) (lf 1400971)) (node (lf 1369155862660497424) (lf 8191327228716233981974) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 6913040483) (lf 10201333767)) (node (node (lf 10134659219) (lf 100062403919926) (lf 10134659219) (lf 10134659219)) (lf 11584825526706189451290) (lf 991349) (lf 100062269456395)) (node (node (lf 15944730714125) (lf 117655798153302) (lf 15944730714125) (lf 15944730714125)) (lf 14564335815) (lf 3211553) (lf 10201169948))) (node (node (node (lf 1204363) (lf 8053686300) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 7674638245168773726220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 52232641470535) (lf 3359079)) (node (node (lf 385035) (lf 819754094670823476) (lf 385035) (lf 385035)) (node (lf 12550856883) (lf 7453367399271520305184) (lf 12550856883) (lf 12550856883)) (lf 13208400238163494748198) (lf 5637373963)) (node (node (lf 99516071190675) (lf 102262098395194) (lf 99516071190675) (lf 99516071190675)) (lf 4228309039) (lf 16577642678) (lf 6845726731)) (node (node (lf 6375858207) (lf 8053981286) (lf 6375858207) (lf 6375858207)) (lf 1663051) (lf 3309867) (lf 98966248030260))) (node (node (node (lf 9463472261) (lf 128649974808604) (lf 9463472261) (lf 9463472261)) (node (lf 11068316686594672459788) (lf 7453250299084138692628) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 9076798002144061472918) (lf 3391859)) (node (node (lf 1695879) (lf 963869282075836468) (lf 1695879) (lf 1695879)) (node (lf 12148162708) (lf 7674728331454972461094) (lf 12148162708) (lf 12148162708)) (lf 1957999) (lf 837764098019508268)) (node (node (lf 118209782145171) (lf 8053882956) (lf 118209782145171) (lf 118209782145171)) (lf 5033730115) (lf 3178761) (lf 117657073090646)) (node (node (lf 10805829785) (lf 8781325793804024987656) (lf 10805829785) (lf 10805829785)) (lf 6376005711) (lf 3473723) (lf 117657945505878))) (node (node (node (lf 1630343) (lf 837764094328520748) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 7453232285785140805654) (lf 7449468967) (lf 7449468967)) (lf 6510338079) (lf 3506557)) (node (node (lf 9731940489) (lf 98962892423220) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 7453367408067613327408) (lf 855784546461073558) (lf 855784546461073558)) (lf 1657386792661942320) (lf 963869285364187188)) (node (node (lf 972865490711134344) (lf 8053882964) (lf 972865490711134344) (lf 972865490711134344)) (lf 13222035588) (lf 3195157) (lf 9328967780)) (node (node (lf 10773132750418740527108) (lf 8781559980984648679432) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16040714439) (lf 3162443) (lf 94563637493788)))) (node (node (node (node (lf 155659) (lf 102259682131996) (lf 155659) (lf 155659)) (node (lf 1450151) (lf 6272568601973985820684) (lf 1450151) (lf 1450151)) (lf 48933972369477) (lf 3318163)) (node (node (lf 80999653353768227677749252) (lf 94564711661612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686289) (lf 7453250302382673575962) (lf 11879686289) (lf 11879686289)) (lf 6913024067) (lf 10201653350)) (node (node (lf 10403111059) (lf 963870383869182006) (lf 10403111059) (lf 10403111059)) (lf 104466155454634) (lf 2023543) (lf 100063611633671)) (node (node (lf 10478020865789331144716) (lf 8053882976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 14564253833) (lf 3195173) (lf 10201530396))) (node (node (node (lf 1597603) (lf 6845792284) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 7674755338759085572108) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 119311441748119) (lf 3359083)) (node (node (lf 647215) (lf 837768492375031860) (lf 647215) (lf 647215)) (node (lf 12550824083) (lf 8781559994178788212768) (lf 12550824083) (lf 12550824083)) (lf 1630363545429098538) (lf 6442680331)) (node (node (lf 810731505810817156) (lf 102262635364410) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819325103) (lf 210014640652382) (lf 117656804573268)) (node (node (lf 14966595743) (lf 909811794976522266) (lf 14966595743) (lf 14966595743)) (lf 129206509461699) (lf 3178801) (lf 100065759494198))) (node (node (node (lf 11074117765) (lf 128650914381852) (lf 11074117765) (lf 11074117765)) (node (lf 96768634470564) (lf 8191246162823429537812) (lf 96768634470564) (lf 96768634470564)) (lf 66526426882133) (lf 3408249)) (node (node (lf 7600842271574581133446) (lf 1053941275965423668) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228309031) (lf 8191327237512327004198) (lf 4228309031) (lf 4228309031)) (lf 62129856897103) (lf 94567060471852)) (node (node (lf 7896026205551489900678) (lf 8053981260) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 13624713411) (lf 3293449) (lf 117656804851798)) (node (node (lf 2617548835) (lf 7453223270889304653832) (lf 2617548835) (lf 2617548835)) (lf 7449731147) (lf 3244351) (lf 10201383008))) (node (node (node (lf 1188959098322862084) (lf 8633913990591875072044) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819243183) (lf 8781397859094644441110) (lf 12819243183) (lf 12819243183)) (lf 14967038159) (lf 3408255)) (node (node (lf 10805715081) (lf 98964100399156) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220062870) (lf 7969903263730184568880) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 974931) (lf 98965375451188)) (node (node (lf 32437539397651) (lf 128650377510996) (lf 32437539397651) (lf 32437539397651)) (lf 56630687948871) (lf 3277079) (lf 7517028363)) (node (node (lf 11611185285) (lf 8781650052977196253192) (lf 11611185285) (lf 11611185285)) (lf 62127843434573) (lf 3391821) (lf 1053936877918584860)))) (node (node (node (node (lf 548883) (lf 102261426962460) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 7674521151578461880332) (lf 1351817) (lf 1351817)) (lf 12544308436063486623764) (lf 3440993)) (node (node (lf 774698310208405636) (lf 94564845912108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 7674755346455666966554) (lf 3959857203) (lf 3959857203)) (lf 1603345245797105700) (lf 10201686136)) (node (node (lf 14161240211) (lf 100063075139638) (lf 14161240211) (lf 14161240211)) (lf 4094124085) (lf 8121147447) (lf 102263910203450)) (node (node (lf 2214846487) (lf 128650377511008) (lf 2214846487) (lf 2214846487)) (lf 14027366537) (lf 3227943) (lf 94568201322540))) (node (node (node (lf 1409359877) (lf 117654187327516) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 6124994653782087483412) (lf 33538393350187) (lf 33538393350187)) (lf 122609976631495) (lf 3285391)) (node (node (lf 1302673) (lf 837768494254080052) (lf 1302673) (lf 1302673)) (node (lf 3557187605) (lf 7453277329477995986980) (lf 3557187605) (lf 3557187605)) (lf 131407411962027) (lf 128652189450268)) (node (node (lf 10256632915856606773254) (lf 8053751884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 860289795624386718) (lf 3187075) (lf 9060515924)) (node (node (lf 12819095703) (lf 7453115184498247565320) (lf 12819095703) (lf 12819095703)) (lf 44535388921869) (lf 3424565) (lf 10201366604))) (node (node (node (lf 1105927) (lf 810742496564248620) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 7453178242589612261398) (lf 3288719403) (lf 3288719403)) (lf 1549304248956297302) (lf 3506553)) (node (node (lf 3288473613) (lf 963869283015376948) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 7453367404769078444074) (lf 34638307581975) (lf 34638307581975)) (lf 16040935598) (lf 94566053412871)) (node (node (lf 119307280507029) (lf 117655797940308) (lf 119307280507029) (lf 119307280507029)) (lf 14161600707) (lf 3293453) (lf 9060532320)) (node (node (lf 11476967587) (lf 7453340364479616499720) (lf 11476967587) (lf 11476967587)) (lf 14027448523) (lf 3547567) (lf 128653061865572))) (node (node (node (lf 1187977) (lf 94564443062316) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 7305703369191469744150) (lf 16040452267) (lf 16040452267)) (lf 53332690018337) (lf 9060483083)) (node (node (lf 14027071633) (lf 837769594302578742) (lf 14027071633) (lf 14027071633)) (node (lf 20938948662) (lf 7674755366246876266558) (lf 20938948662) (lf 20938948662)) (lf 679987) (lf 98965375615028)) (node (node (lf 10404224882845128286218) (lf 117655261151318) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 12027736550504854511622) (lf 3195163) (lf 9329115238)) (node (node (lf 56628540137507) (lf 6051198665889813790732) (lf 56628540137507) (lf 56628540137507)) (lf 62127843418129) (lf 3244369) (lf 98961147199516)))) (node (node (node (node (lf 1138821) (lf 5637767196) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 7453232280287582666764) (lf 58827831877675) (lf 58827831877675)) (lf 48934106587207) (lf 3391845)) (node (node (lf 139275) (lf 94566053888044) (lf 139275) (lf 139275)) (node (lf 12282405043) (lf 7453232291282698944544) (lf 12282405043) (lf 12282405043)) (lf 61029808136231) (lf 5100503047)) (node (node (lf 46732801187861) (lf 102262635135034) (lf 46732801187861) (lf 46732801187861)) (lf 4094074909) (lf 7986798679) (lf 102263641915450)) (node (node (lf 4228112411) (lf 128650377511012) (lf 4228112411) (lf 4228112411)) (lf 14564335753) (lf 3162411) (lf 98966247669812))) (node (node (node (lf 2483134469) (lf 6845890588) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350181) (lf 7453178241490100633620) (lf 33538393350181) (lf 33538393350181)) (lf 9076798002144061571270) (lf 3457393)) (node (node (lf 1433739) (lf 98962892226612) (lf 1433739) (lf 1433739)) (node (lf 33538661720085) (lf 7453277330577507614758) (lf 33538661720085) (lf 33538661720085)) (lf 130857656139946) (lf 9329115164)) (node (node (lf 84023517546408279781031942) (lf 6845890636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1556640) (lf 3293443) (lf 9060614228)) (node (node (lf 53328528777233) (lf 6124994647185017716744) (lf 53328528777233) (lf 53328528777233)) (lf 1495239061920055308) (lf 3227961) (lf 10201366612))) (node (node (node (lf 581639) (lf 819749695819005996) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 7305649325995941199894) (lf 3154468903) (lf 3154468903)) (lf 122059885199514) (lf 3391869)) (node (node (lf 5435957257) (lf 98962892390452) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 7969903260431649685546) (lf 105015642742935) (lf 105015642742935)) (lf 131407344681134) (lf 819754097288069172)) (node (node (lf 88520954912905) (lf 8053850196) (lf 88520954912905) (lf 88520954912905)) (lf 55531042021443) (lf 3260687) (lf 9060679776)) (node (node (lf 12013887651) (lf 8781541966586139164680) (lf 12013887651) (lf 12013887651)) (lf 13893198023) (lf 3227975) (lf 10201530480))) (node (node (node (lf 352267) (lf 94564443127852) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 8781505945485701529622) (lf 1450033) (lf 1450033)) (lf 1585320401457315872) (lf 100065759780918)) (node (node (lf 1543675923) (lf 100063074943030) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 8781650087062056714310) (lf 34638576050203) (lf 34638576050203)) (lf 2023603) (lf 963870384875814966)) (node (node (lf 837756402512576650) (lf 117655798054998) (lf 837756402512576650) (lf 837756402512576650)) (lf 14027382981) (lf 3326235) (lf 94568200896540)) (node (node (lf 10847144912192639614982) (lf 7010429357724455305228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14027440272) (lf 3424597) (lf 98962892029980))))) (node (node (node (node (node (lf 155653) (lf 100062001020956) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 7969660049559096819724) (lf 11879637157) (lf 11879637157)) (lf 14430134419) (lf 3342681)) (node (node (lf 1663115) (lf 963864884700430380) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 7453205266386399789082) (lf 11879702701) (lf 11879702701)) (lf 7181475939) (lf 10201653344)) (node (node (lf 10403094675) (lf 100063075008566) (lf 10403094675) (lf 10403094675)) (lf 105015911276715) (lf 958565) (lf 100064618659894)) (node (node (lf 33537319477269) (lf 6845923424) (lf 33537319477269) (lf 33537319477269)) (lf 1712327) (lf 3244321) (lf 10201235484))) (node (node (node (lf 1597579) (lf 117653516222492) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 7453340366678639755276) (lf 129205167038635) (lf 129205167038635)) (lf 52232641372183) (lf 3408231)) (node (node (lf 385031) (lf 819754094939258932) (lf 385031) (lf 385031)) (node (lf 12282388643) (lf 7453376406470775062560) (lf 12282388643) (lf 12282388643)) (lf 1925227) (lf 117656804573212)) (node (node (lf 99516071190661) (lf 102262635266106) (lf 99516071190661) (lf 99516071190661)) (lf 4228309023) (lf 1693419988264583256) (lf 8053686279)) (node (node (lf 10805829787) (lf 128650914431082) (lf 10805829787) (lf 10805829787)) (lf 12175202411205714526218) (lf 3375405) (lf 100065759297590))) (node (node (node (lf 10000343173) (lf 7517011996) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 7969759133148945661972) (lf 97318390292645) (lf 97318390292645)) (lf 9076798001593970114710) (lf 3473779)) (node (node (lf 1433759) (lf 98962489638964) (lf 1433759) (lf 1433759)) (node (lf 12148048020) (lf 7453376409769309945894) (lf 12148048020) (lf 12148048020)) (lf 62129856929895) (lf 94567060373548)) (node (node (lf 6715326495144419672198) (lf 128649974825036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 5033746499) (lf 3211529) (lf 117656804687958)) (node (node (lf 10805780625) (lf 7453178234893030866952) (lf 10805780625) (lf 10805780625)) (lf 7449747535) (lf 3522875) (lf 117657945538646))) (node (node (node (lf 1122313) (lf 837764095133827116) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 7674593214670058078230) (lf 7449600047) (lf 7449600047)) (lf 6376054863) (lf 3539325)) (node (node (lf 10805715085) (lf 98963563511860) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161190) (lf 7674728336952530599984) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 202317723467824) (lf 98965106982964)) (node (node (lf 972865490711117960) (lf 128649974825044) (lf 972865490711117960) (lf 972865490711117960)) (lf 1630279) (lf 3162391) (lf 7517011979)) (node (node (lf 10773348927598900822020) (lf 8781587002582412951560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 16040845519) (lf 3195211) (lf 94564442800156)))) (node (node (node (node (lf 286731) (lf 102260219002908) (lf 286731) (lf 286731)) (node (lf 1368201) (lf 7231799293808627335180) (lf 1368201) (lf 1368201)) (lf 46734814781461) (lf 3342687)) (node (node (lf 81000833945388945089052676) (lf 94564845879340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450129) (lf 7453277323980437848090) (lf 1450129) (lf 1450129)) (lf 15772442819) (lf 10201653360)) (node (node (lf 12013723795) (lf 100062269800502) (lf 12013723795) (lf 12013723795)) (lf 104466155454618) (lf 991351) (lf 100064618807350)) (node (node (lf 10478020867438799912972) (lf 128649974825056) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 1630345) (lf 3227941) (lf 810742501127651372))) (node (node (node (lf 7158066364012550996100) (lf 128649974677532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 8191264172823892541452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 122610110881991) (lf 3391851)) (node (node (lf 81605370723245044590002182) (lf 7896044232040197341236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 8781587015776552484896) (lf 1482805) (lf 1482805)) (lf 1630363545428901930) (lf 9328918556)) (node (node (lf 98966046916740) (lf 6711574604) (lf 98966046916740) (lf 98966046916740)) (lf 12819325087) (lf 210014640652350) (lf 117657073008724)) (node (node (lf 10671579287) (lf 909820591069544490) (lf 10671579287) (lf 10671579287)) (lf 15772246211) (lf 3211569) (lf 100065759658038))) (node (node (node (lf 13221601413) (lf 8053981212) (lf 13221601413) (lf 13221601413)) (node (lf 96768634470540) (lf 7674755343157132083220) (lf 96768634470540) (lf 96768634470540)) (lf 66526963769431) (lf 3424633)) (node (node (lf 1187857) (lf 98963563380788) (lf 1187857) (lf 1187857)) (node (lf 4228309015) (lf 7453277332776530870314) (lf 4228309015) (lf 4228309015)) (lf 7584211023) (lf 94567328907308)) (node (node (lf 7896026205551422750854) (lf 117654455763028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 14161584323) (lf 3326217) (lf 117657073287254)) (node (node (lf 2885984291) (lf 7453232278088559411208) (lf 2885984291) (lf 2885984291)) (lf 6375989319) (lf 3277119) (lf 10201464928))) (node (node (node (lf 145136138895364) (lf 837764096207568940) (lf 145136138895364) (lf 145136138895364)) (node (lf 16040468655) (lf 7305676347593705472022) (lf 16040468655) (lf 16040468655)) (lf 14967038111) (lf 3441023)) (node (node (lf 11879456905) (lf 1053941276368257076) (lf 11879456905) (lf 11879456905)) (node (lf 8120623157) (lf 8191264192615101841456) (lf 8120623157) (lf 8120623157)) (lf 974899) (lf 98964099989511)) (node (node (lf 32437673615379) (lf 128650914381908) (lf 32437673615379) (lf 32437673615379)) (lf 12027664488512300269574) (lf 3293463) (lf 8053899271)) (node (node (lf 12148056197) (lf 5534689831825006821388) (lf 12148056197) (lf 12148056197)) (lf 62128917192783) (lf 3457357) (lf 94565516541980)))) (node (node (node (node (lf 548899) (lf 1053944574500093980) (lf 548899) (lf 548899)) (node (lf 1450121) (lf 7453178237092054122508) (lf 1450121) (lf 1450121)) (lf 12544308434414017740820) (lf 3490145)) (node (node (lf 79174300680324) (lf 1053936877919043628) (lf 79174300680324) (lf 79174300680324)) (node (lf 3557187619) (lf 8191264180520473935898) (lf 3557187619) (lf 3557187619)) (lf 13134604253569890156580) (lf 94567328481308)) (node (node (lf 7748434236364146507923) (lf 100063612010550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094124077) (lf 974951) (lf 102263910301754)) (node (node (lf 4228128799) (lf 128650914381920) (lf 4228128799) (lf 4228128799)) (lf 1777861) (lf 3260711) (lf 94568201355308))) (node (node (node (lf 2483101701) (lf 117654455762972) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 7305586274501646270484) (lf 26941055131661) (lf 26941055131661)) (lf 135804653068487) (lf 3375473)) (node (node (lf 1433745) (lf 837768494790950964) (lf 1433745) (lf 1433745)) (node (lf 4094074917) (lf 7453340379872779288612) (lf 4094074917) (lf 4094074917)) (lf 131407411765419) (lf 8053293063)) (node (node (lf 10256777031044682629126) (lf 117654455763020) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819243169) (lf 3195139) (lf 9328951380)) (node (node (lf 14966579351) (lf 8781280757807751200776) (lf 14966579351) (lf 14966579351)) (lf 42336231399437) (lf 3473717) (lf 10201530444))) (node (node (node (lf 73735) (lf 810742497369554988) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 6125039690877872898070) (lf 3288719399) (lf 3288719399)) (lf 14564384921) (lf 3187075)) (node (node (lf 5435957261) (lf 963869283149594676) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 7674728333653995716650) (lf 105015642841255) (lf 105015642841255)) (lf 131407344681134) (lf 94567060668460)) (node (node (lf 88520954929289) (lf 6711672916) (lf 88520954929289) (lf 88520954929289)) (lf 15235342531) (lf 3162383) (lf 6845890571)) (node (node (lf 11476983971) (lf 7453367386077380771848) (lf 11476983971) (lf 11476983971)) (lf 14027448519) (lf 3457347) (lf 10201464932))) (node (node (node (lf 1253513) (lf 94565516804140) (lf 1253513) (lf 1253513)) (node (lf 12819226791) (lf 7453277321781414592534) (lf 12819226791) (lf 12819226791)) (lf 53332689952801) (lf 94568201674796)) (node (node (lf 14027202705) (lf 100062001201206) (lf 14027202705) (lf 14027202705)) (node (lf 20938948660) (lf 7969903271426765963326) (lf 20938948660) (lf 20938948660)) (lf 13651122103079349665842) (lf 837769595577647158)) (node (node (lf 10404224882845061103626) (lf 117655798022230) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 98531217821735768159698950) (lf 3244315) (lf 9060679792)) (node (node (lf 56628540203047) (lf 6124985642184786214924) (lf 56628540203047) (lf 56628540203047)) (lf 12396644407632502292496) (lf 3342673) (lf 98961684070428)))) (node (node (node (node (lf 1204357) (lf 6711509020) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 7453250294686092181516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232775721031) (lf 3424613)) (node (node (lf 253969) (lf 94566053969964) (lf 253969) (lf 253969)) (node (lf 12550840499) (lf 7453250305681208459296) (lf 12550840499) (lf 12550840499)) (lf 65427854647335) (lf 5100503051)) (node (node (lf 10182836931262867980292) (lf 963872582892437562) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094009373) (lf 7986798647) (lf 102263642062906)) (node (node (lf 6375596059) (lf 128650914381924) (lf 6375596059) (lf 6375596059)) (lf 1712265) (lf 3195179) (lf 98966247735348))) (node (node (node (lf 4630618117) (lf 128649974775836) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 7453205263087864905748) (lf 26941055082509) (lf 26941055082509)) (lf 8191327264458147414166) (lf 3482023)) (node (node (lf 1695883) (lf 1053941275965358132) (lf 1695883) (lf 1695883)) (node (lf 93091568025196665124454420) (lf 7453340380972290916390) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 130857655943338) (lf 810742500255236140)) (node (node (lf 100615582834835) (lf 7516979276) (lf 100615582834835) (lf 100615582834835)) (lf 1441952) (lf 3318163) (lf 9060679764)) (node (node (lf 1297054836638056464) (lf 7305586267904576503816) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1695823) (lf 3277113) (lf 10201382996))) (node (node (node (lf 1122439) (lf 819749696624312364) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 7453223278585886048278) (lf 4228243499) (lf 4228243499)) (lf 1826911) (lf 3416479)) (node (node (lf 3288604689) (lf 1053941275965521972) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322663) (lf 8191264189316566958122) (lf 135802505322663) (lf 135802505322663)) (lf 62129856716849) (lf 819754097556504628)) (node (node (lf 119307817394325) (lf 6845923412) (lf 119307817394325) (lf 119307817394325)) (lf 55531042086981) (lf 3293455) (lf 8053850123)) (node (node (lf 15235113123) (lf 7674755336560062316552) (lf 15235113123) (lf 15235113123)) (lf 14966972619) (lf 3260743) (lf 810742494416699420))) (node (node (node (lf 614411) (lf 94564711563308) (lf 614411) (lf 614411)) (node (lf 62125695688749) (lf 7674728322658879438870) (lf 62125695688749) (lf 62125695688749)) (lf 1585320401457250336) (lf 102264783069242)) (node (node (lf 1812111379) (lf 100063611813942) (lf 1812111379) (lf 1812111379)) (lf 32439015923739) (lf 1859763) (lf 100064618610742)) (node (node (lf 18143888236565) (lf 1053959967663243350) (lf 18143888236565) (lf 18143888236565)) (lf 14564253893) (lf 3490077) (lf 98966247473180)) (node (node (lf 10847144912193109417990) (lf 7231790286609372577804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5839167571) (lf 3473749) (lf 98963563118620))))) (node (node (node (node (node (lf 286725) (lf 100062269456412) (lf 286725) (lf 286725)) (node (lf 1368229) (lf 8191020978444014092300) (lf 1368229) (lf 1368229)) (lf 1728707) (lf 3162463)) (node (node (lf 1155085) (lf 963864884968865836) (lf 1155085) (lf 1155085)) (node (lf 1450159) (lf 7453223280784909303834) (lf 1450159) (lf 1450159)) (lf 6778806307) (lf 10201333771)) (node (node (lf 12013707411) (lf 100063611879478) (lf 12013707411) (lf 12013707411)) (lf 105015911276699) (lf 958549) (lf 100064887095350)) (node (node (lf 10478020867438799962132) (lf 128649974808672) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 14027382921) (lf 3277089) (lf 10201333788))) (node (node (node (lf 1335443) (lf 6443139100) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 7674728317161321299980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 103367511432038939215151126) (lf 3424615)) (node (node (lf 385055) (lf 819754096281436212) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 7674755349754201849888) (lf 12282388627) (lf 12282388627)) (lf 61030076604459) (lf 6442680327)) (node (node (lf 810731505810817156) (lf 102262635282490) (lf 810731505810817156) (lf 810731505810817156)) (lf 11732412989545260630046) (lf 25502318652) (lf 8053686283)) (node (node (lf 10805829783) (lf 666609718516678668) (lf 10805829783) (lf 10805829783)) (lf 99740291179273090748661770) (lf 3440941) (lf 100065759363126))) (node (node (node (lf 11074084997) (lf 8053882908) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 7453277320681902964756) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3252619)) (node (node (lf 1695903) (lf 98962758074420) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 7674755353052736733222) (lf 1499191) (lf 1499191)) (lf 7584211051) (lf 94567328809004)) (node (node (lf 7895918115861830975622) (lf 8053899340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97322144410151951708749891) (lf 3227913) (lf 117656804704342)) (node (node (lf 88521290481808) (lf 8781343808202534502408) (lf 88521290481808) (lf 88521290481808)) (lf 5302214727) (lf 3162431) (lf 117657945702486))) (node (node (node (lf 1188959098322862084) (lf 837764095402262572) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702699) (lf 7969741119849947774998) (lf 11879702699) (lf 11879702699)) (lf 6376054815) (lf 3359103)) (node (node (lf 11879456909) (lf 98964100382772) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974220161174) (lf 7453376415266868084784) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 974965) (lf 98965375418420)) (node (node (lf 1269787) (lf 7517028436) (lf 1269787) (lf 1269787)) (lf 47834057990211) (lf 3211543) (lf 9060679780)) (node (node (lf 12148056227) (lf 8191327221019652587528) (lf 12148056227) (lf 12148056227)) (lf 1712209) (lf 3244363) (lf 94564711235612)))) (node (node (node (node (lf 548875) (lf 102261024309276) (lf 548875) (lf 548875)) (node (lf 11879620745) (lf 7305586270103599759372) (lf 11879620745) (lf 11879620745)) (lf 48933972254741) (lf 3375457)) (node (node (lf 81000834017446539126980612) (lf 94565516967980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 7453340374375221149722) (lf 1466419) (lf 1466419)) (lf 15772442787) (lf 10201530375)) (node (node (lf 14161207443) (lf 100063611977782) (lf 14161207443) (lf 14161207443)) (lf 104466155389082) (lf 8121147495) (lf 100064887242806)) (node (node (lf 1302559) (lf 7517028448) (lf 1302559) (lf 1302559)) (lf 14564335813) (lf 3162407) (lf 819749700382408748))) (node (node (node (lf 1089541) (lf 7516880924) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 8781559983183671934988) (lf 1417261) (lf 1417261)) (lf 122610110881943) (lf 3441003)) (node (node (lf 1187979) (lf 837768493180338228) (lf 1187979) (lf 1187979)) (node (lf 4094074931) (lf 7453232293481722200100) (lf 4094074931) (lf 4094074931)) (lf 1630361895557480490) (lf 9060515868)) (node (node (lf 98966248267908) (lf 6845792332) (lf 98966248267908) (lf 98966248267908)) (lf 12819292335) (lf 210014640521278) (lf 9060483156)) (node (node (lf 12819095707) (lf 909831586185822270) (lf 12819095707) (lf 12819095707)) (lf 1053955576127045770) (lf 3244337) (lf 10201235532))) (node (node (node (lf 11074183301) (lf 6862999537914772619308) (lf 11074183301) (lf 11074183301)) (node (lf 96768634421388) (lf 8191327227616722354196) (lf 96768634421388) (lf 96768634421388)) (lf 66526963769429) (lf 3449251)) (node (node (lf 1140957193) (lf 98964100251700) (lf 1140957193) (lf 1140957193)) (node (lf 3691307031) (lf 7453340383171314171946) (lf 3691307031) (lf 3691307031)) (lf 7449960551) (lf 94567060504620)) (node (node (lf 88520954929301) (lf 117654589980756) (lf 88520954929301) (lf 88520954929301)) (lf 15235326147) (lf 3178765) (lf 9060515936)) (node (node (lf 2886000675) (lf 7453250292487068925960) (lf 2886000675) (lf 2886000675)) (lf 7449731143) (lf 3309887) (lf 10201530464))) (node (node (node (lf 145136608681990) (lf 837764096744439852) (lf 145136608681990) (lf 145136608681990)) (node (lf 11745452199) (lf 7453250300183650320406) (lf 11745452199) (lf 11745452199)) (lf 122609909481630) (lf 3473791)) (node (node (lf 14026940553) (lf 1053941276905127988) (lf 14026940553) (lf 14026940553)) (node (lf 20938407988) (lf 8781560002974881234992) (lf 20938407988) (lf 20938407988)) (lf 811091) (lf 98965107179572)) (node (node (lf 85231410240267290920763402) (lf 8053981268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12027736546106338197510) (lf 3326231) (lf 9060679782)) (node (node (lf 810742502000967812) (lf 5682263784414951669772) (lf 810742502000967812) (lf 810742502000967812)) (lf 62128917192781) (lf 3490125) (lf 94566053412892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102262098051100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768164659336) (lf 7453205258689818394636) (lf 96768164659336) (lf 96768164659336)) (lf 12544308436063486509076) (lf 3514795)) (node (node (lf 94567664820362) (lf 94565517000748) (lf 94567664820362) (lf 94567664820362)) (node (lf 3557187603) (lf 8781559990880253329434) (lf 3557187603) (lf 3557187603)) (lf 1603345245796859940) (lf 100064886702108)) (node (node (lf 1220629) (lf 100063612026934) (lf 1220629) (lf 1220629)) (lf 4094124061) (lf 974935) (lf 102263641899066)) (node (node (lf 6375612447) (lf 8053981280) (lf 6375612447) (lf 6375612447)) (lf 1613961) (lf 3309863) (lf 94568201519148))) (node (node (node (lf 4630585349) (lf 117655797940252) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 7453160227091591118868) (lf 33538124898341) (lf 33538124898341)) (lf 122609976533143) (lf 3408241)) (node (node (lf 1695889) (lf 98962489573428) (lf 1695889) (lf 1695889)) (node (lf 4094074901) (lf 7674728330355460833316) (lf 4094074901) (lf 4094074901)) (lf 129207851638955) (lf 9060679708)) (node (node (lf 10256777044238822162438) (lf 117654589980748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12752126112) (lf 3227907) (lf 9060532308)) (node (node (lf 14966841503) (lf 7453151213295266594824) (lf 14966841503) (lf 14966841503)) (lf 44535388872717) (lf 3522869) (lf 117657945423956))) (node (node (node (lf 188423) (lf 810742497637990444) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 7305631311597431685142) (lf 4228259887) (lf 4228259887)) (lf 14564376728) (lf 3219847)) (node (node (lf 2214731785) (lf 963869284357554228) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 7453376411968333201450) (lf 105015642841239) (lf 105015642841239)) (lf 131407344681134) (lf 94566053412875)) (node (node (lf 119307817394327) (lf 6845890644) (lf 119307817394327) (lf 119307817394327)) (lf 1613893) (lf 3211535) (lf 128652189450336)) (node (node (lf 12013854883) (lf 7453376393276635529224) (lf 12013854883) (lf 12013854883)) (lf 14966989007) (lf 3162439) (lf 10201530468))) (node (node (node (lf 106507) (lf 94566053675052) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 7453340372176197894166) (lf 16040452263) (lf 16040452263)) (lf 53332287299617) (lf 98966248153140)) (node (node (lf 7674638256168252833928) (lf 100062269636662) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 8191264200311683235902) (lf 1531963) (lf 1531963)) (lf 2023651) (lf 100064618512438)) (node (node (lf 12550660251) (lf 117654590095446) (lf 12550660251) (lf 12550660251)) (lf 14430036163) (lf 3277083) (lf 8053981195)) (node (node (lf 10846928735012479320070) (lf 6272559594774731063308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 12396716465226540220432) (lf 3375445) (lf 98962489376796)))) (node (node (node (node (lf 1597573) (lf 128649974611996) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 7969759128750899150860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232775720983) (lf 3457381)) (node (node (lf 385041) (lf 819754093328646196) (lf 385041) (lf 385041)) (node (lf 12148170915) (lf 7453277327278972731424) (lf 12148170915) (lf 12148170915)) (lf 13208400242012121219142) (lf 5637373959)) (node (node (lf 10182981046450943836164) (lf 102261293056058) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564735) (lf 7986667575) (lf 102263910498362)) (node (node (lf 4228112407) (lf 8053981284) (lf 4228112407) (lf 4228112407)) (lf 1777801) (lf 3244331) (lf 98966247833652))) (node (node (node (lf 2483200005) (lf 7516979228) (lf 2483200005) (lf 2483200005)) (node (lf 11068316686594672508964) (lf 7453223277486374420500) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 9076798002144061571222) (lf 3506545)) (node (node (lf 1302663) (lf 98963563315252) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 7969849215037097885734) (lf 99517816152213) (lf 99517816152213)) (lf 129207784521898) (lf 819749699241558060)) (node (node (lf 100615985504407) (lf 6845923404) (lf 100615985504407) (lf 100615985504407)) (lf 1597507) (lf 3326211) (lf 9329115220)) (node (node (lf 10625756950164884652048) (lf 7453160220494521352200) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5436465227) (lf 3309881) (lf 10201464916))) (node (node (node (lf 1237127) (lf 819749696892747820) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 7231871356900223533078) (lf 7449468971) (lf 7449468971)) (lf 6510338135) (lf 3441021)) (node (node (lf 5436088337) (lf 98963563479092) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 8781559999676346351658) (lf 135802505322647) (lf 135802505322647)) (lf 202317723713616) (lf 837768496066019380)) (node (node (lf 720660063086346376) (lf 128649974808660) (lf 720660063086346376) (lf 720660063086346376)) (lf 46734412128261) (lf 3326223) (lf 9329115232)) (node (node (lf 1351717) (lf 7969903241739952013320) (lf 1351717) (lf 1351717)) (lf 16040714443) (lf 3293511) (lf 837764092583575580))) (node (node (node (lf 1155211) (lf 94564845781036) (lf 1155211) (lf 1155211)) (node (lf 1369121227842879504) (lf 8191246163922941165590) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1585320401054597152) (lf 10201653332)) (node (node (lf 1812127763) (lf 100062001266742) (lf 1812127763) (lf 1812127763)) (lf 11584834534455804051498) (lf 1728691) (lf 100064887046198)) (node (node (lf 18143888236557) (lf 117655798071382) (lf 18143888236557) (lf 18143888236557)) (lf 1630405) (lf 3522845) (lf 100065759117340)) (node (node (lf 88859811120685952352403462) (lf 7305577262904345001996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5704933443) (lf 3490133) (lf 98964099989532))))) (node (node (node (node (node (lf 548869) (lf 100063611633692) (lf 548869) (lf 548869)) (node (lf 11879637129) (lf 8781316788803793485836) (lf 11879637129) (lf 11879637129)) (lf 1728659) (lf 3277151)) (node (node (lf 42334217805837) (lf 963864886311043116) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450157) (lf 7453232287984164061210) (lf 1450157) (lf 1450157)) (lf 7181492323) (lf 10201653348)) (node (node (lf 14161191059) (lf 963870382661222454) (lf 14161191059) (lf 14161191059)) (lf 105015911211163) (lf 958517) (lf 1053942377691824182)) (node (node (lf 10478020867438799962124) (lf 7517012064) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1777863) (lf 3293473) (lf 10201366556))) (node (node (node (lf 1597587) (lf 6711574556) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 7453376395475658784780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 103367511405016791359471638) (lf 3457383)) (node (node (lf 647199) (lf 837768491838160948) (lf 647199) (lf 647199)) (node (lf 12550824099) (lf 8191264183819008819232) (lf 12550824099) (lf 12550824099)) (lf 1630363545429098570) (lf 9060483100)) (node (node (lf 83572884127876) (lf 1053944575440011322) (lf 83572884127876) (lf 83572884127876)) (lf 12819325111) (lf 7449862207) (lf 9329115212)) (node (node (lf 12819112095) (lf 909804098395127820) (lf 12819112095) (lf 12819112095)) (lf 12175328513094792527882) (lf 3457325) (lf 100065759461430))) (node (node (node (lf 10000375941) (lf 8053899292) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 7453340371076686266388) (lf 792728653582860428) (lf 792728653582860428)) (lf 53332287348821) (lf 3375481)) (node (node (lf 1695919) (lf 98962892292148) (lf 1695919) (lf 1695919)) (node (lf 3691405351) (lf 7969903258232626429990) (lf 3691405351) (lf 3691405351)) (lf 7584211047) (lf 963864887317676076)) (node (node (lf 7896026202252887867526) (lf 128650914381900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 13356277955) (lf 3260681) (lf 117656804786262)) (node (node (lf 1335331) (lf 7453205256490795139080) (lf 1335331) (lf 1335331)) (lf 6375989323) (lf 3211583) (lf 10201366624))) (node (node (node (lf 1188959098322862084) (lf 837764095536480300) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702695) (lf 8191102048734865047574) (lf 11879702695) (lf 11879702695)) (lf 12913153249393488019486) (lf 3383707)) (node (node (lf 14026940557) (lf 1053941275965571124) (lf 14026940557) (lf 14026940557)) (node (lf 1107986125593821334) (lf 7674755358550294872112) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 974947) (lf 98962757812235)) (node (node (lf 32437673631771) (lf 8053899348) (lf 32437673631771) (lf 32437673631771)) (lf 56630151012419) (lf 3227927) (lf 9329115236)) (node (node (lf 12148121765) (lf 8781623031379431981064) (lf 12148121765) (lf 12148121765)) (lf 53331750412365) (lf 3342667) (lf 94564845453340)))) (node (node (node (node (lf 286739) (lf 102261292744732) (lf 286739) (lf 286739)) (node (lf 1450149) (lf 7453160222693544607756) (lf 1450149) (lf 1450149)) (lf 12544308436063486623812) (lf 3408225)) (node (node (lf 95117487743109) (lf 94566053838892) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691421747) (lf 7453376403172240179226) (lf 3691421747) (lf 3691421747)) (lf 1603345245797105732) (lf 10201653368)) (node (node (lf 12013756563) (lf 100062404050998) (lf 12013756563) (lf 12013756563)) (lf 102816283967642) (lf 8121147479) (lf 102263641767994)) (node (node (lf 2214846491) (lf 8053899360) (lf 2214846491) (lf 2214846491)) (lf 1712325) (lf 3211559) (lf 94568201224236))) (node (node (node (lf 872488965) (lf 8053751836) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 8781623033578455236620) (lf 26941055131685) (lf 26941055131685)) (lf 119311441649815) (lf 3457387)) (node (node (lf 1187975) (lf 837768493448773684) (lf 1187975) (lf 1187975)) (node (lf 3557187621) (lf 7453250307880231714852) (lf 3557187621) (lf 3557187621)) (lf 131407411962059) (lf 9060532252)) (node (node (lf 1237015) (lf 7516880972) (lf 1237015) (lf 1237015)) (lf 12819292319) (lf 3162371) (lf 9328918612)) (node (node (lf 14966579355) (lf 5460866824533992112136) (lf 14966579355) (lf 14966579355)) (lf 44535388921925) (lf 3309873) (lf 10201333836))) (node (node (node (lf 13221798021) (lf 810742496027377708) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 7305604289999667413014) (lf 1433647) (lf 1433647)) (lf 1549291054346977364) (lf 3473785)) (node (node (lf 2214731789) (lf 963869282746941492) (lf 2214731789) (lf 2214731789)) (node (lf 7986405415) (lf 8781505956480817807402) (lf 7986405415) (lf 7986405415)) (lf 16040935630) (lf 94564711235595)) (node (node (lf 84122774184073) (lf 117655261069396) (lf 84122774184073) (lf 84122774184073)) (lf 13624729795) (lf 3195149) (lf 9328951392)) (node (node (lf 11208532131) (lf 7453277314084833198088) (lf 11208532131) (lf 11208532131)) (lf 7449862223) (lf 3350935) (lf 10201383012))) (node (node (node (lf 10268844169) (lf 94563637755948) (lf 10268844169) (lf 10268844169)) (node (lf 12819226795) (lf 7674611229068567592982) (lf 12819226795) (lf 12819226795)) (lf 53332690018385) (lf 3506559)) (node (node (lf 11879587985) (lf 98964100481076) (lf 11879587985) (lf 11879587985)) (node (lf 171531867439156) (lf 7453367415764194721854) (lf 171531867439156) (lf 171531867439156)) (lf 811059) (lf 98964099989515)) (node (node (lf 10404098780955983101962) (lf 117654455844950) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 12027736550504384708614) (lf 3162395) (lf 8053899275)) (node (node (lf 1368103) (lf 5903624713299868942348) (lf 1368103) (lf 1368103)) (lf 53331750395921) (lf 3178833) (lf 837768490630152220)))) (node (node (node (node (lf 1106053) (lf 102262634922012) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 7453223273088327909388) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 3375461)) (node (node (lf 94567463469188) (lf 94566053871660) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959873587) (lf 7453223284083444187168) (lf 3959873587) (lf 3959873587)) (lf 56631493189671) (lf 102263909990428)) (node (node (lf 46732801122323) (lf 100063612108854) (lf 46732801122323) (lf 46732801122323)) (lf 4094074925) (lf 974903) (lf 102263910334522)) (node (node (lf 2080595991) (lf 8053899364) (lf 2080595991) (lf 2080595991)) (lf 1777873) (lf 3326247) (lf 837768496938434612))) (node (node (node (lf 1409392645) (lf 6711672860) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 8191029990041315360788) (lf 24741897609229) (lf 24741897609229)) (lf 135804653068439) (lf 3441009)) (node (node (lf 1302667) (lf 98962758008884) (lf 1302667) (lf 1302667)) (node (lf 3557072917) (lf 7453250308979743342630) (lf 3557072917) (lf 3557072917)) (lf 130857656139978) (lf 8053293067)) (node (node (lf 10256777044239291965446) (lf 6711672908) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 1556656) (lf 3252619) (lf 6845792267)) (node (node (lf 1318945) (lf 7674512142180183867400) (lf 1318945) (lf 1318945)) (lf 1495239061920104460) (lf 3211577) (lf 10201333844))) (node (node (node (lf 319495) (lf 810742498980167724) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 7453205264187376533526) (lf 7449485359) (lf 7449485359)) (lf 14966939803) (lf 3375485)) (node (node (lf 3288473609) (lf 98962758172724) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 7674755355251759988778) (lf 100617327796375) (lf 100617327796375)) (lf 16040706222) (lf 94567329103916)) (node (node (lf 119307280507017) (lf 7516979284) (lf 119307280507017) (lf 119307280507017)) (lf 46734412128323) (lf 3244303) (lf 9060614240)) (node (node (lf 15235080355) (lf 8191246156226359771144) (lf 15235080355) (lf 15235080355)) (lf 16040730831) (lf 3211591) (lf 10201530470))) (node (node (node (lf 221195) (lf 963864884029325356) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 7969849206241004863510) (lf 16040583343) (lf 16040583343)) (lf 1585320401457315920) (lf 98966248185908)) (node (node (lf 1204243) (lf 100062403854390) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 8191327255104513048646) (lf 33539064422427) (lf 33539064422427)) (lf 2023635) (lf 100064886947894)) (node (node (lf 12550627475) (lf 117655261184086) (lf 12550627475) (lf 12550627475)) (lf 963883583311200390) (lf 3293467) (lf 9329115248)) (node (node (lf 10847144907794593103878) (lf 6493920523659648335884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12396716473473078771728) (lf 3391829) (lf 98962757812252)))) (node (node (node (node (lf 1204359) (lf 7516815388) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 7453277316283856453644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 48934106488855) (lf 3506533)) (node (node (lf 647185) (lf 819754093865517108) (lf 647185) (lf 647185)) (node (lf 12148170899) (lf 7453340377673756033056) (lf 12148170899) (lf 12148170899)) (lf 13208400242012121219110) (lf 9060384796)) (node (node (lf 10182981059645083369476) (lf 102262635233338) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 4228341815) (lf 16577650871) (lf 9328918604)) (node (node (lf 6375596055) (lf 128650914381926) (lf 6375596055) (lf 6375596055)) (lf 972891882010476680) (lf 3260715) (lf 98966247866420))) (node (node (node (lf 4630814725) (lf 8053850140) (lf 4630814725) (lf 4630814725)) (node (lf 11068316684945203691532) (lf 7453232284685629177876) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 9076770979996205891734) (lf 3359091)) (node (node (lf 1433735) (lf 98964100186164) (lf 1433735) (lf 1433735)) (node (lf 12148162724) (lf 7453367402570055188518) (lf 12148162724) (lf 12148162724)) (lf 1071985919098699946) (lf 819749699509993516)) (node (node (lf 118209782161559) (lf 7517012044) (lf 118209782161559) (lf 118209782161559)) (lf 4765294659) (lf 3482023) (lf 117656804655190)) (node (node (lf 1297089471455674384) (lf 8191029983444245594120) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 5436465223) (lf 3359035) (lf 10201530452))) (node (node (node (lf 1368199) (lf 819749698234925100) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 7305658333195195957270) (lf 4228243495) (lf 4228243495)) (lf 6510338127) (lf 3473789)) (node (node (lf 5436219409) (lf 98964100350004) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 7453340386469849055280) (lf 135801968320663) (lf 135801968320663)) (lf 202317723713584) (lf 98961147199495)) (node (node (lf 972861642219094152) (lf 7517012052) (lf 972861642219094152) (lf 972861642219094152)) (lf 55531042021381) (lf 3178773) (lf 9060532324)) (node (node (lf 55528894341157) (lf 8191264170624869285896) (lf 55528894341157) (lf 55528894341157)) (lf 14966972615) (lf 3342663) (lf 94563100622876))) (node (node (node (lf 1269899) (lf 94565516869676) (lf 1269899) (lf 1269899)) (node (lf 11216124826914795126800) (lf 7674755344256643710998) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1859683) (lf 117657945825366)) (node (node (lf 5570224147) (lf 100062269702198) (lf 5570224147) (lf 5570224147)) (lf 11584834534455804051482) (lf 135255098540210) (lf 100064618643510)) (node (node (lf 33537319477275) (lf 1053959968602800214) (lf 33537319477275) (lf 33537319477275)) (lf 13356277897) (lf 3178785) (lf 102264782405660)) (node (node (lf 12282355879) (lf 7453151215494289850380) (lf 12282355879) (lf 12282355879)) (lf 1761491) (lf 3359063) (lf 100060658843676))))))
set_option maxRecDepth 524288 in
private def p21737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34411985318a62087a2b4c391157e2a2453682d1073215a4318859300ae09540fa8c3783922f7e1088aae96fb037c1cd8ad6957f2afc52882d1039a015c12a8bc9158f01e4070859d043a2b0e1168b7c957f073403c82550bb30be4110859d0c8a164402b825518622d1a1ccc19900ae0b445ef4391956e2a1c5308055186e027c06f8ac507322b1c61d859d0c8a17641c88385157e2b0c20f833f06d530ee17c80e104aa30ba61bcab705f2038412a8b7d185e08b42984c1f983e30dc546406d81ae01b260fcc1f156e272c5438a611862159a617c07900fa088410f81cb045a2e7c556456781fa066417c807902e6014c2b986450ace2f7a60fcc3104be307c4e18a8b185e294260fc25f00ee066460f82f9039a309e110859b0caa309a60fcc1f15950dde0308376983f097c0cc8c1e98732e1c2e44bdb844215d65ed85748b9b18242e64c1f94da27345aac0d716a92fb612f80570332307c5f64c3795762b7c4e88a7504a6035c61ac19718670b345aa4c3185920b2c5304c2f81ae06745aa45e78b9e179a616c6530add30ae0d280c896cf2d9c110455380ae154a2acc559015530a61648bec984f171c5f64c2581e60f4c0644c2381e630861ea80c8983f2f242e44c1d89b60fd260dc5d50a81306626d828089a3031c2684c1797ba06fa5fcc34317f12e0e5c180aa982b09645a34c1381e62e122ebc5d70bc719542f14b85810209940644553859207f2034c0530156154c329854100d200145a4455781562e1409940678156154c2ab86530c8a15042ec806706d5304602f82670191303e0368bb3037d30260cc8077181130361648b4698170b445aa4c0981fa301e1688bae980b0884007816c98070b141984c0180d22ec42ce4b91877a014c5c84bff84ee13525fec05300cf001c033455d8aba02aa5accb590b392fee029813297ef014c5fb4bf9894a0e9a5fbc0ab0aa6194c2a08b8c97eb08bc13e4bf38aa602aa5f8c5450c8a16b41404bef80a601b2210c42116092d265a481f68c83196c32084f297cf014c5f34bed85f20c925f5cbb10b592fa65a1806c97cf00cc0324be581aa094c5aa4bc380a6019a5c6c05317852d560298b8d0c1216540fa800f000a2d525c6c0530a9215ac5c64b83970607ea2e5c6310b952d7623980ab16ba06fa2d0c6090b412f8e02e81b3085a05122efc5cf0bbd15562aa80aa97c32ecc0dd4bdf81fa04c210dc07904352f765c3858297b718c42cf4bd9843a2f5e0448bd58b4218242a84bd380fa03941228b9e97a306dc19c4bcf8a4a192432d86588c9719343254bcd8ab602aa5e5c6010c2a19ba2fbc65b0bed2f263228591168d2f1e28a845d0a592f160d68330978700d40344bc181c62dea332c6670cca2cc226cc3e109b12efe1eb80c8977b03845be4b41816202dc5a04bbb843a2d9e0558b670b352ee63298598976f073424c81fc976b19142c84bb38b062ec632285449753015c5d44baf80aa02ac5c281388b7f199c2df4bad818a0cc25d5c21d0a6316642988b6e975300c4032454f8caa153a582c4f30a4a2c1431f4ba7974614b25d2c50116622e8e2928b050cc92e864b88616969f13cc5a78616973f01240484b9380f2015c0e68b93043a163c5cec6550b352e0e5c185909737015c5c94b7d80fa0104048453b8b1a1654298853b0a8217745be4b998aae02aa5becb7d00d12e5e32285d8972b165430485dc972707340fb4b9186860db25c7c34308460dca29bc05501ae02ac2a985570a6214dc2a08567171b019400181309717022413e854f0b5719542d54b8981060f440644b81970202aa5c3c6450acd2e162b38b838c8a155a5c0c55916ff2c4c09845af8a7616ba5bec00706d92dee03e8b408ac7194c2b14b7980aa00cc06a8b7780ca2d0e0558b430a812dd6318857496e708b413e4b5196a216325b8c19702612dbe2d4827c96db194c2c64b6b8caa15c22eac6530ba92da6055857116cf19542aa4b65805207b25b1c07904a22d7e06d8b5e969b02ac5a6855a96c303241dd8b5f837602ac5aecb430afd2d6e080814296b314dc2a2806c96af15a4318859296ab04c40328b538ac62d4632985408ac319542b04b4f8cce18fa5a6c1f5169714ec2ca462b8cb618aa5a4c595015614ec2ad4b47839a07d25a2c27d015616a45a1c6530aa52d060238090967f02cc1984b3d8cda18e626f853f8a7e18e259dc50b0a562ce657e852283af19a429541d583aa075c27f4b3783860a2c19d4b3580de070c0b04b33827e0b9a598c50b0a592cbe14c82c0949b149423d8a4d0cb12cb6229843e965711e428283fb0c2217e42084b298a2e14b2526c65b0c1d16c62928a4d0b6117e632685f8964f03c419d4b258bea17fe33385fe964719342d84b2184de089258fc4770c9619343084b1d86160c3c04081d104de089a58dc4350862044a58cc2bd020a04922e2c6530b892c5e05a80c503892c562ed8b138c6215a2588c29b057d2c3e05d80c100552c3628184951617149430d8a4d8c9a1972524c3e3019128de5268a37083e2922584c0e9034a054c0e246058ca61812583c101024d110613584d68877110427b843a960b199c32b4b0383a60892580c6490c33196c30c4aff8a4a169c31d865e95fb191c4b8c6670cc9253e4a78957089225c24a7c44b089a253a57dc1d304da0802291c5010a45) (ReplayFast.packedGroup 6 0x2e74110821d045e0e4417c85d8872307341298b9f0b1e2e7410e822f04222aca10fc0ab058a2a1c55d8ab715720be412d8391143208cc10f859f0b962ea21c8ca871576066455b825b05f22ae405582c500fa0e444e580d70ace298402e8b8315320c945b285c90b8e28fc2dc8b9d008e0404110821f038e072c116802b155a198c15582ec97072a1c0cc82f901c6096c6178b798b3e172c192453197622f0a1c8ca8715762adc55c83910a622c2454c406d80a601b25b2c18f18192d260298c0e8ccf09445d54663803a2d92330c0751715197e02b8b488cbb015c5c1453b80b214ea32dc19116f116ae12d85aa8caf03641f9465580f62fe2329c25f1811193602c8bb68c8b0f1c5c7463b80c23092318c19117f518be0c88be48c5309645c9406b80a601aa249c503092505b603b816c83eb015c0fa421d80f208720b7c07702dd05ce03b817286df01641b7436d80b20db2044c07501110e9603d83a486d701641b5437380b20dca1b8c05906e105c603b817083f3015c0fc41fd80ae07f20fbc05703ed07ee02b81fa8273015409c413380aa04ca09ac055026904de02a81368263015409843a380f60e8a045c07501150aee28382ba882b141420a44138a0a104a208c5050821088603c8220874f01ec1d3440f8a0a103a10fc079043d12562818494891f140c24744918a061242312c64d0c49186e326861a8c2b196c32b45e98cb617a229ac6450a6916e632285b88b1719142c545e18ca62fca297c6530a5d174632985e08b8717442e145b58ba216d22bec5d10af9184e30a86128c03185430045fd8c2a17f22f6c6150bd915ee30a857a868b18ec1a246278c7618ba310c63b0c4d17ae31d85ea8c3b18ec30e453d8cce14f2305c6670c51182633386208b9f173c30546038b9e180a2f9c5cf0be516f630485bc8c0f18c430345bb8c6216ea2c2c6310b0914ce32a85328b1319542c445258cc6149232cc6610a49195e32c85248c87195c292463f8cbe14922e9c65d0a4913ce32184f28a7b18fc27943458ba60d1200ac53d002914e629c80148a6b14d400a45338a660052297c52f00292f6606a806580a601925d4c2f90332096c1924b9f80ae30525b8c0fd00aa2dc22c8c18f0b212c860408b209633013458c409780fa025a1d6c0830759080602f820084570204115422581020892113c081044d2c0e0408b0284530204114414380ba050a0a4c05d0291052e02e814a812301f4048409580fa02520a3c05d028d051602e814482f301fc0bc4afb80be2bea5bfc041187916661088aac8a8b09dc5df427f84a201e45d540ab815609fc2a28aba8b1b063c2c64545866a2b340e68a8d00ee2b7c1298b5b148e151451180d1046600dc0c08bd88a8b2a345ad8a47159a073403b8adf04a601f4071854513a2035c5d485410ca6166410e822d045e2e7c559456f823a0ff4582454580ee2b3456f854501be0e6c57845459852042c0128b5b058201042a2822d045e07b45594545839a094c5d5427f815630142a28c3b04aa15bc13f8a8714262a2454180750466073410e8365179109fe0cc827f00ae2dfc4e68a1b1536035c017817d00cb2f840324b7f80ee095417c8b7e84ff01dc12a8ab713962a6450c82f901ae05f4017823304fd15be6008a8914362adc4e68b5b0ade2902622c22d055607b22b7c18101ae066403b80fb17521504329856f02dd30065ad825500f2311451c8a871386284c01881cd01ae08cc600821c988b01e45ad825503320be46228b7f839a2dfc1104c47936a06044d84c4580f2286451f823301f6060410f857502d92d6e0d2805d029a2d6a2a2c5451875164603b80fb02f605b22a2cc05015616444e685450669303e23a8c0e987f122c015458d81ae05ec5f08ba88a8b2adc06b805704aa01f40718c3f029a29041648ba90a82151432986450b1a16b40fa827d039208b45cf8aae8b4f18ec2d345918b220cd2620c0d716b3014c5ac4c0d82f615c22c8c07904aa30140558c41039a30fc0a685910c8a167411082f9138628e46218b5100ae3032621c0d71751300602b8c009883038c12a8c050156272c543805301ae0be461f814d147e00c403285410ca616646174c3f834a01740a1801b187b038c049c07d012530ee5458c27157130a602e81a502a6050a613cacb183f097c2cdc077039a0be4110859b0caa171c0cc8c28980b3014055459580ee1654304857702dd3016584833497b703dc08085ab17af2f5c0be817b13fd2f5e50a818114752f2612a8b4696ff167432285918b22015c12a8c0c968f036c13e4ac384662eaa55fc2c917d917661088a848b5701e40cc82f917b605b2298c0e1158614c22b8c1bb0ab701e42c285810c6219542cf8571180914c612a82f901b601e429843658b56166a13fcbd7043d02ae60f80ab15762b7c5668a75151a03f40cb825300ae0b345a38b7f0b2502ae0558a8b15722b2c539807703320be412f81cd05a2309a055c2550ad22afc2ec8a8914da286c03b819901fa0b44046cbdf01a2015c0e4823b007207d42ca858d0c12194c2ad85390aa215ac2d480ab002a023409c827f06ca0fa456a838515ad176612a8079039a2f242ec8a509793073403c805704aa0b4461d82d1039a01e402b825505f22f241104c3b942608cc10e8bc99792167255fc255156e2a1c50c807905f2)) (q (ReplayFast.packedGroup 6 0x15c02289b117de15042a48b6d0bc216bc5cd83bb050101165f981b1039a036c5f0818f036e01141b38bd7029e0bb21b3c0db04a6015c5b181bb0776160c2c38bb50b5e2e6c140c281099215a451642e980761664055836705d2036c0e6807907d6199c1168b7b016602c406d8bef039a094c5fc45bb88ea2fbc5d981bc87d72b1c0c780db039a01e412980570b1a199c51e822d009202440738a4b07d628aa174c0db069a272402481cd00f2199c116818f15be26f40d88bfb02f602444da80b501ce276c176815113ba11d40df82e909b62f92176c1010286049416282ab05da2e7a2c9c5bb0b252fee06d825300ae2d8c0dd83bb0b06161c5da85af17360a042648be58ad227825eec2cd16e12c2611b8b088b332a1c2cc8ab6934f269c1df806115c915be2b783bf00c22b52562c0e7012516fe2df86429457032c5f74a2988e210740de8bdd0265269e1e089a7036a2baa513c4230271269e1dd83c30cc7032413b8aec8adf0f042b781b515b515be1dd83c3019209dc56e456984ee135a1b3c03b01b62b12174c2510b0e16bc1404041868e0dda01dc599039a094401d80d700820ba42b48a1485d3010401d859906ce0ba22b4c233005e15a21b3c1cd0cc6035c5f98be516b50ba6020803b01ae16640e6805704a201e417482310466269c4ff8bf301f600c462185410a862ec45b68bb90a5e15840fa8b9b0442122416782c7145628a42b783670706289a515c48901f6269c1288079145615be5cc81670add28ae19e83bb06ce0f045138a2b158710d41bb466381ae094403c8ac28083010401d80d70b32073412880ab15be295c0d8866301662fbc5fcc54116da2ee40fa8221058a0bd41984663958e2a5c024866297cb0b1453f8b9e97ab105c1bb457582da15d41104bc9828600940f64041807601042cc4a7f969615245f7404180820124071866397560ba60e6825118820872020c063042900ee01d80df01a20104514839b1361010601d80df0082271c1cd8aa4808316640208b8f05d11986024809285d3073412889c9045e08742ce8bb503ea0b1417489b516b6198a174c2e91391010606580410125154656f8a7e8a73031c198403b8b32073412880ab0cc200ec50a89c7046608742ce85a1176a15440fa82c50a722f5456f8a5713a706c408081428a7328545eb8bc9147500ee0e6805704a201e45f289b1046618a410e859d0b422e1c5da855103ea0b145fc8b5b137a065c07e8133179a105c1b483bb13aa0ddc19e83470a7200ec4e94bf99362311c5e489b485db164c2dd82ec97cb08445f24bf395be283a5f2c1cd17c301e41a686670466285a5e4c037011119862cc86611792271c1a68211152d2f560a78bb69793073403c8bc1045a199a331cadf137919862cc81cd0cc2198c4e34bb795be295a331c0790cc6199a330c59901c62b144da82e9139201243308bab845a0242562c66315892e2e585849295bf0b345cf8b5716e12b162cc8661839a09fa2cccadf1532036c2cc89cb0cc2014c06d818f04a201e41a68aad00922e2c116809101ce2b145f783eb8a82151c2a485e10b0a16bc0df83eb05012e562c18b9397622fba5c5c25100f209f433385ad000a14c25b7c18f02f600c45ec4b65839600cc2b4459995be1662330ca1902fa08cc12880790cc200143334b098072072c0448bd50439166654c80db0b320d3603c822f06992b7e56f8a191612272c01780d10466094413e85310b592c26584859896a72d4c5e14b0981a208cc03c834d8396199a1a5c34d069613fa56fcb7f1396035c5638aad17de15242d7804901c609445b98090958f035c1288033045e072c2b4c21d0a621672174c251045e00f410fc1cb056e08740f0858b0b3902ae05582c5043e0ba42b445c78302171a174c2e90669298632c83918c2611da11dc25301a200e411d866085d302ac10f82e915120e4450d80d1058a16a44e6802f16822b3450d82e1139a094c16281f5001e07245578ac7034a0604520814d020229822f6c5ed0cb12b1e01780d103322e2c5e145a997be034412981c9047607d45b68b6e85d3087c129839101560b140e685a9142608cc174821c8b53073412982e90442087417c823314450e4610f839115be309c54543918722087c05582c516122a2456689cd0332035c5b28a9b0c5e16345368a41008e2b1c0a88ad916922b5c07385a9000a2f0c2a48bab012116a612981f516da16a45ca8090958f0b143178a6d159a035c1298b9303ea00140e48bc3155e15245638bab8b5e2e561168bc897270b143178a6d159a035c5a58b6d0a9216a45f38bc9155e08b45634b65858a2d940e48aaf171f012461e4b8b8a822e0e616816e96f32b541c18ad696cb2c64520803101ae094c0fa8b41969615245e14b19808e30f2584c21f072202ac1628b0913a22e7c5a5854900d92c260e68253058a2e7c2c78b4b173a152411082f900da270a563c1011682298658c81450a3e0b8a1c8c21f01560b141c885688b932de411043918722087c05582c50b922a6c2ecc0db0bb2198e1168bbc8bb3094c13e85ad176a30dc0fa45c984a607345cf8bb5158d171e07d85aa8723087c05582c5072215a656f8a8b1596096c17c81cd04420ba62ce8bb503e90b8617084f905d10e461c88acd161215a22b3cb9506d90e4610f825301560b140e68b9f0b1e) (q (ReplayFast.packedGroup 6 0x1e402b827f0b0215141f589d113620be403e82210b3a2e745c3855507320eec4de805d019206cc4ef83cf09ae27821f5c259039a15c41f54589843a16745da858785922e7a2c0c27f00ca09640e6807900ae16044e889b105f2066403e82210b3a2e745c3855507320eec4de805d185516060328259039a01e402b803b00b615c451182f9033208842ce8b9d170e15541cc83bb141e06940a980c9061a19ea2b8c287177915be5ee8a7484ff09fc03245458332063c54f44f3977a02444e3804702f626d213fc03b04b20734141827f07d7288c1b3c2f903320b242e4427f977a2afc4e8406580762a1c02289cb04fe28641b384f31532063c1f580cd005e0192279c03b06660d9a264c0cd005e2f0a1f5c17d06662a621b3c045139609fc50c80cd005e2adc5438abb06ce05b42a08bc286cf2a1c55b8045139609fc50c80cd005e2f0c0be8a99030228fc55d85410b8a0cae5d482c516b630c213fc03b008a272c543827f15320cac1b3803317a62ab21b3c18f17b105b617c825b185a2ee40b6800f04410cae072817b147e011c143809082db0be40cc816c84ff00ec0228ab7150e09fc4e58bd3155a00cc072825b05f230bc2ce8bb100d50b3e12d82f9015509fe1998aba825b0cac064411f84d206d4611411b836a0ba2082c127025a041415f40e188ea0fca055c18f0ae1022619f836a806f00dc08d4045842600ee01d8a8b15962ae40558045139e2b7c5398089153a063c07081e3143d039e2a08bee81c301f406a818f0362017403b825900ae2fbc2a08b6d0bc22e7c16280e101ce2b9c5b7811f148a07c6080814a81c3269c0708ae707062b92044cacb15be29cc04480cb01b203345738a1f00fa0e0c572823b15da12640f8423b836201742a241f184b218a45cd822d169602442a4802d00d507b65a8806a81132b7c53981b100ba073403b825900ae2fbc2a0854316da2ee42a78561173e2e6c11082c516b6291407d80310a5e0cf40448a1f03022c2408e808b15620d5c5708169809e0d82044c07700ae01f4071808915ca038424c85e115da066c1748aea811303ec03b838707060df45748ae715c2269c20685e102ce0472022c03b008a2a7456580ab011203740f640e187760f34331408995722a2c54e80e1143e05f412c808881c301f40708211031e2ae40e6807704b2015c558839507360e741c58ae115ce2ba4572803f08ea269c19f85550bc22e74299857f044205a40de4045807601145bf8a1f01a607b61cd8ae6823708dc10f404580762b2c55c8a8b15be29cc5bf8a1f039a096408d82c5173e163c5ce821d046e011208fc3bf07822b9421a8aea823709645ad8a4503020226584804584222ac201ec03d056e046a01dc59900762a2405580891536063c02289cd023e286c0f1c02f02fa2f6208fc05704a601dc06d818f186a29b42c68a41023e2b5c0688ac4823f04045a48ad902a22f8c56d83c116b9011654d8a89008a05f411d8bde811b16fc17e4045808a176450d40459436038403e8253011a2f7453681b100b6063c06d80771356015c18e82c5058e01140a78a4101f605ec0dd85830b02161c2bf8bb516d616bc2f0859104fa0eec18982fd0192170413b85a715ba08fc01e811e808b038403e81b100b6063c03b8143020229040bd81bb0afe01142f0408d831e036c2b585630b5e15fc13e81bb045a05f45de8a1a811300ec04480d716fa2732044c0ab034e166401d8a8900ee094c04689cd186a29b40f88a1b005e2f0c2a085430baa2db42a78561059e029c0cd8adb04fe05540a68ad9148203ec0c0811b023a022415582b7081a08b45578ad1009e078c0fa81c703d9078e129837d15aa078c0fb834d80260db20f1c1e315ba0d161f1856884ff27340178bc30a822db42ea8253186a29b413f801b028a050c20b8435058a2b540fa801306d509fe4e6802f1786150c2b0854f0a822db42ea8253186a29b413f81f5038e004c00781c9155e0d145208101028a105c21a836b15a90d164e6802f0302046c6228088859f27340178bc30a8230b41298c3514da069c03b80570bc20d341a2801b059e05121a6c14d148205be07d816e868b015c1298077139a00bc5e185410bc22db46168c3514da069c13f81f5001e0b3c0a28101148205be0c0816e859f0b3c56d83c107962de2167c3bb086a2b541e6856915b909fe4e6802f178615242d785430ac20b140a18b5b01ee29040c0811b056e09fc55741f180761664544808d0699078e02b81f1093214cc56a833d07be2b0a08fc2c7059e16242b0805703920adc0f181f70a66047c240835909320ff41a284f2869b27340688c3c85d309dc524427f85560b145b98bc881a301dc02b802d008e01240258bc314822abc568854301f6072415b85610b1214cc08f835903c502362cc803b15122dfc50d808d032e29b413f80d0811b00ec5bf8a1b0b322a24068808d04ff2d6c16285a8811b01dc1298a6d01fa0232068c2111512286c520818104762aba046c2cd011901161dd856f01922b5c13b8add070a0f3456a403b8b32073401d823301a209fa01dc5990076284c0e68079008a036c1a68667150a08b4140c049012d011601d8a1315062c6401d8a13150616645bf89c3158e2a1402480e3039a094c51c8c430a822ee45d5821c80771664055803b05d2036c03c818f04a6) (ReplayFast.packedGroup 6 0x1542118645162a04e2092c255064903ee01a80e581ae2f0a068cbcd0b9a0c92067cc1b178502660848c28812b0b2c098406b833a0b4409840658286052c2168162809701dc02b825f03322d32024c60708cd01162468c3e80870b445d4403b86a60d4427f40398bbe0daa01bc07904b60be45b3402f80760194017809d006e01144e680d501b2033454d8ad71436012401c8bd3155d00e619981c9148200c456682c903da07d201bc02f00ca00ec01b80d501b2033401c8a831522284c0218a390093011c562404386662a3401882c903da2e7a01cc02f006e033406a809d00ca00ec01c8a150b360ccc5114039805e00dc06c80d5007600e4023804306662b145524043807200bc01b80d500ca073404e804306ce2a7a021c1cd178208b410e859d170e2ed45cf82c516b630c42b74039805e00dc032803b007209a403e80d901aa073404c809d0196015c1998a3b154a03ec0188bb7036208ec31d8aa9154612645cd86290b1e08b4299833f1542012c048403d806601aa01cc02f006e02740658065007600e42cd8031007a0124559821f045a025201ec031041e2acc5d5821e807307341b38a46806f00ec092802f00ca00ec0688037007a00e40218333019e056201ec037007a011c19989c701ba2b144ed403d808e00f4067c1b10202053c106814305aa0afc094403d8666011c5db80dd158a154201bc03d006e00e64d880cf0666271a01bc09b013a0ccc5eb80e501f6083401b80cf142e00e45c1855e806f285401b8a9682b32fcc0678bb6807b09a404d809d019601f42b889b501f60ccc01e89c701ba276c56f89bd036208ec31d89e113aa12642ca8b9a81a300ec03281cd005e027410980d081cb28ec06789fe81a30d9c4e8403d936a05ec4e3402f805e00ec032803d02b22a240688a1b06662a6c0c781e281a32a2407280d10125056601e802f00ca00ec566825f059205641078aae82b307245f38b5103e9022e14c82be807b00bc02289cc807303ec01e402f80ca00ec01c808b02b2059c509802f13520c7412c81cd178615045b68bb9173e088410e8313052e16fc17f416782b205ac0b380e500fa09a412c8b6d173e2e6c19982cd150629440ca811d15260f8c1ef8a9509322a3a0b5c0e500fa09a4073825900f2015c5b685e1173e0eec166811d14a105660b5818f031a09a412c81cd02b20ccc50a802f02d905be1ef837682b305ac19980e500fa066c0c780a7031a09a412c8159154e017408e82e907be2aa455184990a762e6a0b5c16f066605aa0b6cb5904420bd45e1854116da05b20b5c1cd04b22d6411082f504d22fbc2a08b6d173e0b140b581b1066105c62d882ba82d709645f981e302d505be199826900fa039412c805700f22fbc2a085e1077604740e68bb9043a08b42b1816b02de2dbc0b8416f81ca2dea0b5cc3514ad047602e81b10191022e01c808b0076019408e8a8d142600bc5e1854102d32db42c341678a822f9c5e98a84823b2a340728259039a0b245cf858f16962e742a4821d178608b40168090811700e4032825900f2015c01d808b01ca03bc079854503c2288c54f8af1005e05f456f8b6f0b762f0c53a8a4715e61504080815117c617841e08af48157152c2f983f6811700e40328259039a01e402b803b037a05bc0cc85450156288c0178bc30a82150c5b68bb90a9e15845cf8221043a0b140b3816b046e2d6c045852f1566291c19e811d06ae05a457740ab833226b42a28259039a01e402b8279010a02ac5e08a4701f600c45e185410a862db45dc852f0ac22e7c5cd8221043a122428d82fb05ee059c08e83fd0a7a168c01e824082df00ec0328039037a05bc1228abf1446078c54f424584b2078454f8b6f148e011c055809083c309640e682f916b208820b7c1e1157e288c0178bc30a8230b45b68b9f058a2d6c0b78a4683c3069402e8259039a015c03e8079050e0a145e080c907762f345cc85a1176208845e182f90062291a0dec259039a078453a82f9044216745d88be71786296c01781bc83c3096461a41bd97a6283a055c22d048a2d94559403980ca00ec01c80ab024b084c4e140ab84d2049405880eb01ca03bc4d889c702fa063c055412584260ccc4e38adf137a06c402e8269024a26c40be818f036202ae12c80ab03760bd42c18bb502db300c5cf4125831e09640e6807900ae01f40b680c9024a13ca0b8cbdd146905b612c807900ae2d820acc18f032e295a092c22d07762eea01cc06504b2073403c8057007600e407580e501de03cc4e189d1138e26c42a289db05f205f42ad8575044205b40de8003173a15342aa83e7011500e6032803b00722a344e18259039a0494509820d150a08dc2c4412584b207345de822d0b1100e60328259039a00ec13f81590a8a00e40b8825916120fac12c8b09041a0b3c54b4039810a09640e6817d17ae271c54f804305f208842ce8b870b160e6452b8bdb029e08340928a97055600e411b81e082b309640e6815905da274417c85c70b1a0882176c25916120fac12c81cd05f216ac11080f70b3a2ed42c88581185105660428259039a06040ac89d1188e0be4110832b0b3d056660f8a470086056456f8a75034a0bb22c8cc31173d05c64e882f90442167c5ba81708b1b167c4da832b8b960caa2c0c2c5173d0fae1068ab284ff00ec0328259039a)))) (q (q (ReplayFast.packedGroup 6 0x9c425984d282b3056429d46e5839a1b92213c04d02550c061fd842708920c02213c44907f6109a4f0c3190636215a187c55f0922120c4a14243861e090c58e49df88ea0fda4eec1c904be07d24edc50b167214a21d1c341075e0e8a32ec25f05921972268c0d51785133e26884ce93af088c12445518902157c26385508e53275c396844b0e51275e22684490e7d1c1e24c870693ab067c4e8c4230265273e168862e8c0b181423349cd839207d24e5c4c70939272627e84f90885271e0e6865e9387178c2c749bf8902123a4dec25f181526d6285852893570d0c1d14607832e181a3aac1df09290566009800502b11d4e08a8737836e057238fc3fb081d1c4e06080bd00c20174389846c8e3b018402e805b13ca26fc20f89d68e270ffc21f466f83fa2d5c09c4391872219ba388c05f00ba0a6417345db8a8e176c5fe836a824b064c092453b8a7607da386c1c90e0f09840fb46fd87e614c629885f081fb065c07e81388de705340a246e584b207f2355c05d028a008406446978a1a148a333c483091d102e276840b09250ee631f85eb077117fe28f84388763120c30b860b094d091e2618487094d08de30d863680fb01f4040828703ce091a017c02f0de61b0438e85110e2208dc34b831b03d90d8618d8614846f113438942338bfe109205bca79059229a2046c505052e1aaa017c0bb015a0fe405b86670dca1b5c3ae82330eee1c9c39e8505010601f40118019010201fc1f6808d005e1d9c1b0835b0761023614b808c84671c9c39e802300321ddc1f683610465023610c808d059629ba119c23306b61d9a119c07d010228945698233046e2b8c1018ab487630ec41668ac08def12042818b0487630ec450883af14150ec61d883b314f51b96333870c8b47168c23c469387fa156a333c6670d261bf2365c9710a55164618f85908d570c7c04646938d26199c35546c586b6123a355c72f0d560a5c1898501016e01f4040871f010e0bac37286c50eaa086450482cb01191b160418081097a1d3c27d835b057e077458646bf8bfa103a333c6670dee199c34983130a02185432486bf08961cac041807f07fe1d4c22c46bf8a22148a25fc4d7097d199e3498667089a1dba349c6bf0a221b1434986cb062a1c1622681ec8db7192429146b180e605822d9c61d0b65199e288850d0e0910b6241849086032c9420840b78cce0c0421686b9004202dc35883150e1a052c041807f07fe116422d8517174d1ac6282873c885b199c180842c8d2b18fc29f84dc8c7318e431f442d863e1c32180c6670d621a544d48301063a1da421643018d2a0c5418045bd8c7e18742474301863a140405d80b90106020426b84bb0ed216f436d85250b860c0410c831f0d7d10b605b80210296020c03f842c8b7b0c7c383442d8e6e16f41ff842d08b11cde18f87369353020403e89aa8d2b0c7c34a46b18cce26a4280807d01021ac44d586928d631a5414b80bb0172020c040808d0d6226c626b84ba935b2e8c295408d862602324d4c9a90ccd26ae143824a93530c542808021016e052c041807f0c2a19a41ff845908b62cc24d3c20f05851b6e146829705220b0436d45bd80fa020417c8a1d0302290a2a4c5bd0a911dbe18981ec8ed32d6c19c475388b60c7c5d247378dee113437e46678d2e02dc05c83310ccd1c8613c84e0859f0b3c2e9467b87fa103a0f6c50103d9199e379871d0a22140419b82870d821c4c18d8711089a07b20edc4cd0c2a19a42ec408d843202320ecc1d903b613fa332c3c506860dcc2eb83a68cc703cc1fc462987920d0c24c837286e312641b8460781fa155a2fac07b078e17822f4c25f03422e62091c123058517760d6830702f11766289852a8b9703bc0d380c88b9303bc0d480c88b8f099412181d183a208922e0c6650c8d16a602e85a88b7f0ec41d789fa8b77137c2d5c53f0c9d033e067836a8b53018421d40e381e2038c50045a7877e033c1b845a38c2619622d0c08104de03222cfc0f901fa27b22abc0550aad013e027802a86cb02d405984d48437094413e83650435087612881cb045e08722cec1ab0212052a2cdc307164116662548595863a085c184459184321314567458d864e0a84184458b95fa14b22c4c269066116062ad845d0bea15d64b885288ae311742978571063a2f422b8c447165515be1d584588ac30b2c532455f890212422adc3fb088e10422a8c49f0a9f182430b452f87f614ba2a6c6190921151623c85438c2619ba297c447178e10442fc866a89e7079c15f44ad820605e2122c2450edd12ae262852a891b186c31644898c7e14fc27143fd8bfa19621f5c64904810f9e14d830e873317dc30c848f09da103a1b3c29b05810d4628f8442867b0a6419542e58a3e0b92195c51f027e0b92122c2450ea50b5616a841084ff1314255424584fe01ec03a82450c9217a41db8720848b091439b42ff88a610f2176c6110c96148a174c50b05ab17f43288522859f17e4208427f8e420fb43b44245889a090628585228443079c588421f83ce022a106c223097107b65e7852283c70744113417b80f601e40bd41e18a46192c31641bd850e0cda0bec3ed076d05ee24184ac82db09bc1838bc482d7015c2ee8b9716962e6400581f682cf01ec1e485e0819b036406680d714410566067836c829f06a40788c208253) (ReplayFast.packedGroup 6 0x1874304864f0942107c34b40318d061d6402f805d00a2024437182eb0df60b8418e8369088a00c43ac8b3b09321d42048c05106d200c4048815b165e1bec16382c30e9a07743a880310eb2143c28084970abe185c29e83fb0e5902461b484450eb2143c02e805b02ba045439683fb082217f432885230eb101461b4875900ba016c02882eb0dc602440ae81150601024605e80af00c2017400f801702b628cc1b382c30d4e05e40f38a4f01220604506405180c2017402d89bb0062105c33880c1017a017c02886fb05c2171c0ae8a33066611b45388a7d01ae094c621846308ca2d0a2e3c05f00ba1bec170836900c2056c2e38a5486030c0439645c780c2017402d89bb01aa1bec01884170ce2030405e8051064e11b453e819508c606fc2c1857f17622ed42f08be7173e094c52c8a6b0b8e29c21b4c6830eb2143c20b805d00b6057c08a872d0e520fec16a4031882e030405e806100be017452f803114ca106c2368a668063017c02e803114621a0c0308a5f00b626e40ad872d14a603545f7854b0be60e5c1c987510e9a298c52e836906b6195a018c68300ba016c08a815f0e5a017c4dc803100c2297c1cb83930ea21d345318a5d06d20d6c37e4b558c3218ac2af8b5195ce077410b8248969f08341118ab2945b105c394873b088e1d622a8c5130aa1289612b8a2c8de70b34512463182021bca2edc0551701159e16489dc819f12642b387068023176c58986310022000c067454388ee150c2964b4d8a061852141c2890506032214fc29f05812d260788bbe967b0c5430a4b3980e604fc229815e8b83170412042a3854629ba551c13b05cd0b9609f8aa309fa0b92582c50b1609100628f8400966711745304b2b84ca0892594c1ab02892bd62968b2915e929262838a48960b14545824b258e2616a2303c4230c0d2c7e173810d09fd29be28f8a6e962b0a7414f802a8b17142c120831d0b150a8e15182a500552c2609f82e095eb144c48a4a1380b2284a194c50b15e904b6194812c958f0c5c5634b058a2625f2581c89903be23a2580c1df117d2bfe24184a695d72bac15f45bb898a16ec1204afd9136077c4774a7b8c3229ea57ac5150a2e2422579cb4f0abd2bc626182309487290c46b4aef88961f0a3d4c7a905d61e7a4a5c44b129508d611a82408d971b2c3db4aed9796109243bc44b089a21da119c2330c8d2bae0f281eb00552ba628f8b328bff13141184235955a1922118c5030462185432185ff0c6a182c26f822f15cd08c611886350c3218ac216823515cd2a365468ae68f83148c580842c8d9711243e045458d9618ca024c0490ab112362a2852c8473077415f42318906137c1188239091a2b9a52bca5715cf120c254403b80760dda572c5030bfd2b8e2638b3d14f1100620084fe95c3117453c463d8c2618f256fc4c50a2e14a256ecacd0b561a5a56dc5170a552b66175867895af017402d815e95ab0bac37d4ad3890e130c25442a9863a0cd2153c2a7055200aa113c265044d26d626289b48b33121c26685990bb12b465d18528959f117422583911369285e1938a16959b131c26e4acb88ba112c4ed43b787da021c1db4ac783be2c32562c4810abe185c30e89710c12193c53c89cb08361a5a560c15b067115d63218513098e11742ba4abf890e265a55dcb2309de0aea55cc3170fd92ade18c83170fc92ad622281ec956713ec18446bf963e090230fc6bf0c3d2ac618b8658955f13342898528955b0d6c1cc42b185622c12554c44d12152a6654c861e954f11742944aa5889a236233dc5050cf52a1654282ba9547147c09f843c954316542954a9f889211344b74a9d851e0aea54dc2a1064e0c2a11fc087047d16ce2d982ba89e30aec2788412953317f420a4a9787fa105238fc35b0e3d2a5622e85a295270d241cf4a91889220c2547c50b0a26265a2ffc48308772c2c24842478bfe10ea0f0c1e1048d0bb61768478951b18b430d8666951710040154a898bfa187a543c4c716752a1627884109507037c12a8b448b7b12042de4a7b8c6a137253cc513098e14a253ac969098e258a4c6c4c5099a26324b2c4c5099a2592539c02b055229be20184fe86a3100c0a0835094db113420a41f183e20582534c971148d296e2628b3a94af189c336852a94a3212c08c896c9493140428288cc948f131c2ec4a4586220c644064a4385d6242a51dc44b147522c626389da83c3142c0f043eb8c2a0faa3fdc7fb062a22c2246c48d09212906143824c947f074c136822a8f6b112c3da4a3d86220c644054a3b898e11744ed48af915e0c543fb4a39889a1e8237ec0d90df901960d98064945306545144037833200da51ac0d916910c0628783009397144c4e545db81b2176a516c0df183117a602b85e88b0314542c045a781b2169a094c19f025128961298b54944700c45e14a21833605ca1b8c3cd06e1172e13485ca8cab06a42364095833a0252326c3c50ca9097612e864c8c8b016432243a3877a0e8a379c1a50de5287e13a8200943b09b45814a1b8932056250cc3ed08ed08fe57f823e942f0a8417145ff8bfe2d6a50ac4530875284e0338001001a033a508c2e10e15283e16680f90062283c09880a501362d040fd4a0f806215ac5898b4b0a8e07ec04e8bc2941713f41734a0985360c2a0f8c14903e2058a4f2c3dd0a77)) (q (ReplayFast.packedGroup 6 0x36429885a493bf064420f81368e830efc4ef40f981f2176a2d2c3af0b491b7606c83f78a620fda360c10f02f11aee36086dd06261aea397c11908251cae3958449089a1d02395c72b08961cba519c3ed08f928c618b80870232062a513c3fb08921042360c311062e1b0203ec0df039500be1f3807d005d28461b08668941f02042c644bf817602e40418081097d0f9e040807f07cd28361ff845893b70d6c33349bb88e606540df483b907623324dcc55f093e07740f7821491632fac512483d870e110a41dc35b117d07e60e481f89073116c53c427d81be09f2406c2b5101920c6111858c901b120415b843a8fc720fc08c89588e931ca43a44791889a1f223c7c44d0f951d660a18757804a08023a8c44d10591d3628b831f062a26b23a3c4ab174210b23a2c27909050e661cc86da85470a8c015473f80a6015402c89ba8ddb1bb45f3452d8a2a2bb429642fd863e0a5c17e472d827e057a254c4c509511c761e68a1a8e3709c411546fd842e059417c830d12311bee28286148df3076411246ed97d609f210dc2d90669072e0e5822f04351b8e0c88c1702611b860848b288db3260c4ad844d132d1b261ec834f06ed1af614c804d05811aa60b5836d001b0034009865e89970f3c1e1847688bf132c22f85288d4b04040a34641827e05822d2c3bd07e9164e58a802b02420b02174c3fb08920ba420844198a0607b4273843a88131e44226878e85df131453d842c85c70b242b3859305dd08f611e84090fea20f40ee8837107e20e42a88671158a07bc18e82c91062200c28f829905c5102611e883d107e0bac40187851072077420486690c32157c41b4409840a0774523831d161220c45628836847b20fc2808837083220f42048279050e0a143f186411006022c3fa81df0d4a0c5c2c68217047a169430d855f10711a963f1883d101a1a9431a84df098e20e2352c3130c2919063f1883f0a16140417587f5057e2c4414e880d044a0c7c18986150c6a19a426f84ab098212e441d4409906e20f420486bd107e142c35486a503de190441c8481098e154424f86210c4a19b431b8a79148e2b3426f81a104aa195c0ef808b0fe9190641f880305d61fd415f829d0401102641f883d0a16140435e81ef03fe200c41c82eb0902131c3fa849f057e188c310828d0c3219043278825091e102434b46bd842a01cc3c24419907e13ec27a82bf0fea0bac40187850d7a0b8c193880d052220f427d8ae9106213d4171831d08fe20e42858501148e2a1c334866b0c82189420c89ca8d7b20fc27d82bf0fea11fc41b850b0d521a940f78839107a154426381df093e1884312866d0c6e29e45238acd09be1a9e1e081a115050cbe19783348d270a1c4eb467f83420c8432b4671948e2e842af465781be0f045a24483890618743138b5109210ae630c85f70c2a125415c84128c1b037c60e45c780a62dda2c5c2cd173d13ce076805b036a3082250c08104da0322232c3c506860daa1b4c19702650b1e0cf8a2682bb151c5e140bd89420da41638445018202f4236803109e6171c2878031088a017c02e815d05c20c742c5803082bb0bac02e805b08ca2b640ae81b705d9171e22e867089e712841b482c7018202f4236803109e611742e3858b888a162a2e3c05f00ba195a2c5c45d0b8113ce01882eb022a14042798ad902b6162c18e8335050e1af418b86930de9162e29786f489e71174222858a89430da416384450dc20bac37c86a70e8e0c74543874486d31d2406080bd08da00c402f805d09e6045425083690e160b8418e852f0e750da608a873b06d214ba250c4a1006113ce34782c7088a030405e846d0062017c02e805b02ba06dc25084790c1a25c45e3831d06d22842163c0c1017a11b4018805d00b60b1c0af868f00ba016c0af867f00ba016c0af806100be112c29e871d15ee2b245408a370b8e283a180c25f0649033e1e681c9019d06063648181060213cc290858b8b161a9a364c4f303021ca2353c05f00ba0b8233cc1df0abd03fe07f80f908210c060c0830108ba00c2180c67909e600c402e805b003e005c17586f90a7a0c0402f805d05c20c740c0874509e6111454387468d07128c269467980620604370845d018202f423684f3089619c602f805d0b82195e18e836905c21b622e3c49913b513ce27986ec8a7b117433f44f38302141c018805f00ba1284279870b05c20c74193871b062214245d344f3858a1482250c45d0e91119622e86f886d3017c02e82cb0592299a0c0c18106d219d402e846380b6007c00b830086d306041b4851f00ba016c00f801706022b621b4c181058e2b5c34742c7803e005c09541818302114c34741818302114c33a41818a3e0bac229867880631d64018873f03021b8c163851f15a90b1e3ac82c703021b8c27e805f00ba0b9c56a43018256057a163c7590eae1d44018873f00c2017421f8443088a116c458418180621cfc030805d0d060b1c0c084fd165906063ac87510a020602163c7590ea2140427c818189e60afc3a686c903ba1a9c2af809186362c2a028c51f0e2100c63a880510df6017c02e82e1063a00c43ac8417018202f42368757018202fc03084c7150e135c20e841f15f1014602887590a1e105c02f805b042a0a1c35386c906361ca40f6405183ba00c43ac850f059a1d3424084910c2e) (q (ReplayFast.packedGroup 6 0x15fc3764ad5807a27cc02b818d0bc20f2c564c38313f91bb60df8471072e280a2f4c03d13e60b4412f818d0bd21bb44f780d5186517a62b58b4b007a27cc168818d137a277406b89f1041e27da1b4c03d13e62b145028bef0a822ec42b185e913f206c40d689eb13da10742cf83688f2b00f44f98057031a2ddc03b89ed035606b43ca41d983b208aa562c03d13e606340d981b5143b27ac4de89f88f2b1e544fc49d185a227e201ec213007a036e06d80d7040f27bc00a89ae807b081c2d68bb1007a0cbe10589ae840f081c10289f115f627d41288bf48407012c502406d831a06c40d681b513d6167c4e88a04807b01b44fb8203007a27c2103c207135e287410189f701ae039c50e8203058a158c376832e943b27c450e82128ddb06940d186ec943b081c4d78033058a063406b8bc30a8217142b189cd045e27e24e6c1b1035a1bb64e689ea845f035c12a86ed064a08b41178a1c840f0054103832e943b27d417a8a1c95072c4c2a38bee950308144f84a7f8782171a4e6cb7113d9149e2938a0486f30de44fd49bb87c20dda2fac1b10295136606c89ba886309d41f2820b041208144d789f7019a27c4019815313fa297c2a38585071203142fa83e313de26ec502438984ea135a0a9c03307ca0df40a989fb0946297c2a08bb90ba208744fa89e513fe0ebc1de83410749084e10489f682a709d426c414993ca27d204cc34306d9022616589ea8097149c503403f871227f200ac38b13fa00544fc80e90d56082c4f98431140e08444f8839b072a0b244e68a0113f6165c1df833f0bbe012c1b540158416069c109821113e627c40e4801513ee094c4e685970bbe10c4503827709e6012c044839513f500e61c48a02802b27c416289f300ae0b344f580991852054c4f680f702920e541c5839b00ee105c4fd89fd140200fc1df833f0072005253ec19d00aa0b443378b99175e2ed400781fc8cdf0024005866e94f706440c989eb05b227e232dc0530cb617844f5818f032627b44fc82d90b3929c61a28a0694cb09441b2c22f0dd90d4620b842314c901c61398025021e01c4537820080e303dc012807f082e09cc02f8201058a04d42b68b130bbe151c03889fd06a2046c1b284af08ca27fa038c1ad00fe0f8406480710196292a51bc39d135d0e362b18afb058a0b6409b89ea82f310d4502413d836a11b209dcc3313e503ae251822a8163020c4ff839b14020e2c07089fc815f016c07580c880c72814031841b140605544f7819516da008c1628053019604ec4fc82d913e62fbc2a38585015e178400581f4815f065406580b5016202bc1c2834b140104ee0ca85c5004604ec1628053019602c40bc813d13ee03cc5008473172a06fa0bcc077014227b419282f502f1018e50280230baa070c4f7806302c6032c1b58007067e2f0c4fd85470b0a26ec1c68a00869711cc0df415781e6280406589fb171a15042e883a2827b064c12a85e080df01e412d8b98804704f402e82c50776055c4d7834b00de008c4fe83c5079a28dc4ff8a0713e6020c13a80c88047017409f8157069601bc4d7809f077604f416286c900820ddc4ff89fb00460f245c680c9140e150413a827116da27cc535cb9f13e90d2e09f834b14d628021a5c3bb027e04f41c089fd079611b4502415782ae0d2a1c2c25304b227dc60989f48697054c5388a01069627e41c289fd079a13cc13b8a0694e304fc535406f827e29c4037816294e3038c535c3bf077a27f4533c6c913fd0d2e1a580ed02c50d2e1a58162946f027c05483bb078a0f344ff8a070106032413889f5039a1d6653f81f4869704f402e82c507760e144fe83c507960f344ff8a05140e020c064827504e227cc4fa8bed0f09013e1a5804e8e83017c5f38bc313e200b40e7803500560d2c4fd40e181ba0d0c02c83bd00f6016c10989f70d5603842f285f11732064c0ca8191031e27e450289eb13da04243ac87411406055c5f1475980fe0ef426d8a0702360d9425183a68dc30b644f940e18d562e5c2328417176a03840c98191031e27e44f589ed0b3a0b1416c89f3139a08444f840e18d56016403d83bd01ba17842f7839d01ba0ef450186e101c11aae12986aa8dc30e542df45f580b227dc06f8033178615042ea8b6d0dc227cc12981c9149e07d450382c507c60f7450289ff0bea11940cf819b082e27ac2ce89ec8dc327dc06f8033178615042ea83bb0866281c1f183dd140a27fc03d8465082e108c20d89eb140605543ac86e105b227b44fc8199146d29960a589ea89e70f2c2798a048d57082c4f9443188620e5419f89fa81d3084c4fb404b882e299407489eb034a012a074c41f14c5012e07481530dc2052435589ed058a09ac13b827104ea0e6c4fb89f913ea27cc50080df039a012a532c3e3140a106c531c39d1405297e06c8bc294bb0ccc4fc49c780f2271a52cc39b1401289652a85ad1449295624c83cd172e2ed41b68a5380261c1a527c0df04c21c72279c3c5077e27fc500808309e5292e5f789ae8f2b302c4f5478588ae27b2358c1c3028510ce4fb825701be1c744f984db040a27c40198bf1178510c6105821113e6033c4f840ab8786036426d80ab17dd10263c18785089a1e221dac4530d610756218843303a90ece2048794875f0ebc52583b314010ebe1da83af13fd28de12a85c68a63) (ReplayFast.packedGroup 6 0x28144ff8a21068601a20b7c0a313e6015c08489ed00ee042c00380f7004a0c740cc816f031a06cc5ba81d707760f841f183dd0aba27f450289ff0bce28841a182f9034a0e9a0ebc4d702dd06ce0b7810913da066403b8007014627cc02b818d0ab206be1dd84d6831b007c010800f0196031406483d7140105be00f8021001e281c0b780cb018a063406441a5894606944fa416f940e04244f68199014627cc02b8077000e06a45e68b9916962e5c0b78417035e27f424c83730026154a0d7c4350a4d05be29380a313e6015c08489ed00ee001c0cc81a917322e5c5e68b4b004e05bc4fe8499059206ae1a681fc8353042c08483cf079a0f2450289fd13fe2c6c36441a5861608aa0bfcbcd0b9a2ea2051c75705b227e400f8021001e028c06580c5019228041eb83d50405028e05189fd00b204244f6875705b227e40cc810b021a0b7c27f82c500ee001c0bf8a07034a28041df8bcd0b9a0664003802517520c944fa82f509621c6a0d2c10913da1d5c16282d913f2028c4fe817f140e007c010800f16920f5c06480f3043505fe02c819900ee001c00f8021004a003c1e68bcd0b9a16bc0bf8a01031a032407180f313de27dc5a38125045a2ea417a822513e9063650083d50a4d05fe10589af01d7082421940a38eae0b644fc8141004e26ec1bb8a0707be149a034c3a705ea03aa003c025049e001c0348200813b28040768a4a80d30b1400380a5013a03dc10489f704aa27e416c89eb00d20cba00dc027004a287c25782a5003502865a98130803729bc4dd4007849e27cc1308a07014213544f9825913ea097c4fc80a3060e009c010801f00360a9c0508261140e00942588007140a04f42018a73086e044a003c9f304b227d41308a07096627fc251825f13f2028c18389ed05ea094c4fb800f0042093c05080af135e007c2e589ef015203dc51085730af22ec42f383a7000e1342051c9f304a627dc0078021049e028412f89f9003e032412c89f5004a0a2459040a1803e27cc0bf8a0104b227d412989f704be27e41308a07013a093c07b8025001e0f8c50280a106620ccc11582c5054a27bc2588473163e0b7437189ea8143098450383dd13fe0f844fe834307c6281400f817f140209644fa825313ee097c4fc80a90146028407b80270036008417a82a7060e27b451085730af2179c1d383a3094627ec12189f1039214d40198395135d05fe1308a07001e0f5c1c240d988de0f042e7837d13f600f423340d5935e11bc1e080c506fa27ec5c6803d0c0a150201ec06108de03140cd8195034227b44f789f900fe2e342a585f3007a0f642e589f707b200d423783c10dba136c2b48a068163014c23783c1018a17842f7803d069e0f645ea804880db015402b86e113d501ae1e183cd079228044fe89ff010618ea034ca83026100fe1e18263173100de24c8036807b03141f289ff075e0ef41f94011802200de10489f2802300444d783bf018a01640078499140e0f8c13584d3068a128c4fc803d170a03244fa807f039a00dc4f6403d84be017401cc9eb033a30ca008c00f002a27bc05880e113fe0f6c60880af13e609ac24c8a06801f035450080c5001e0f045028011158a26ba008c01113fa00e401e89f301aa280400783c1140a06d44fc81b313d60b440d489ef035e167c06284750dc5003e06a8a01018a00f44f9818d00da03644f78069135e01ac00789f9036206b40da89eb13da167c5028473007e280c20e8a290aae04cc0bf82610ada180c228844f0df6142c0eb403f80d226bc008803e801f035450080c500da01a44d7806b01b227bc01e89f300ae063412f85590b0a003c4f581b306962812007c03d13e6015c06a8a01018a01ac0c6825f17322ed416881fd001e176a035c0d51402031400889fd007a27cc03b80a113da06ac0d681af13d627e45028a7d083a00e2034c0d51402031401e89f300d201dc000800913da06ac0d689eb13f22d4c035406981aa2804062806d007a27cc0c6806904be27e40d881ad13d627b45f785410ac62f720d1c37d13f5036606a8a01018a00f44f9818d002a06940d38a1d135d031606c80dd040d01b600889fd00da030e1c589ae80db01b401e89f304be07cc4fc8a83139901b60368a0306d200043ca406d80220e1c4fe401181aa280401e89f3031a0efc00889eb036206ac0d981a513f227b450289ef04be01dc06e81a3135e01b420d8a0307262fdc4fd406d807a27cc00889eb036227e412f818d035627b403b80d5140206944f780dd00ae0efc5cc8b97018a030c03641a381aa28041df801113d606ac4f68077031a00f44f98057034a27bc06e81b113f2097c5cc8b970366281406280c3073a280c20d806d86e2135c503401181aa28041df803d13e606340d189ef01ba00442118a05036a06bc4fc89ed0b3e097c16880770bb5004606a8a01034627bc1df80dd002226bc0368a628347035450083bf007a27cc00a81a30352069c4d789ed140a27e406c84230ca501b606a8a01077e00f44f9841f00da27bc00a81a3034e26bc4f689f901b2194a036c0d51402063406e8475182e00f44f989df00da274206ac0d5073626ba06ac5e913f206d450281b113d606b42cf81a713de03541c7838313f627f401a8b5313a917a601e89f3031a097c2f489eb035606cc0d289ed140a27bc03b80d515aa))))) (q (q (q (ReplayFast.packedGroup 6 0x63406880af186626ba068c0e5140e01a44f5819700ee006c4fe8055000e0eec1ee83e30aba27fc50285df0686108c1b5404380d227ac08989f3059a27dc021811313e6006c4fe806913d6007c010800f01a227e408583bb077e13cc06480e3135e18bc4f7410b93ee03444fc80db01ca281c03489eb032e01dc00d89fd000e03dc5d7842301db0d1450240d18086036c0728a07022627cc03489eb032e01dc00d89fd00aa001c01280ed0aaa057406885e313ea0bd411584a3096627fc1a183a681db006c4fe806913d6007c010800f07760efc0648a0101da038c4d789cf13dd010e0728a07022627cc03489eb032e03dc13b827113f227d417c804302e5039608989f300d227ac0cb801b13fa001c24c83cd0336042c4fb80db02fe0b4407289f88217066c00d89fd022627cc03489eb032e03dc132826913ea27e417c82d1021609720cdc01b13fa044c4f9849900d227ac0cd82cd0251066e03489eb022627cc166817f803627f41e6806913d6065c003807700aa15742ef8bcd1696044c4f98499035504a600d89fd00d227ac07b801f0042003c06580c5019228041ea83d1140a04a44ff41138226059e06d8212822705940b3806913d6044c136827313ea27e4165815c822701a40b280250225059e00d89fd00d200941e68a0704ea044e10082a5080e044a068c06913d601dc0cb800700aa03420aec06913d601dc0cb800700aa05fa08fc069059a27aa072c26904de27dc4fa80db138d030e03489eb003e0084007811f01e627e460882d113e5006e098801b00d227ac00f802107ca03140618a05071626bc07280a7032206740cb89ef13f227b42e589f706fa27ec5c6854b0be604cc1fa8457075d04ce26d8a70821300d429880fd88ae27fa072c02700360ddc034838b135e031420b89eb01ee2a0c09940c3818a01a44f5819f0782030c013801b06ee105c03489eb000e03dc09980fd0aad006e00d82c500d227ac01280c704020b344f9401b80d227ac00380f700360eec1ef83d907a628144ff8a01033e01ec0628baf083a028e1c38a02803704245898547071626bc07289f3003627dc035c0db17dd006e010800f0146099c31d806b00362802072c38b135e042458985470ad62d2c00380e502ba27dc04f80a282bb001c09ac135178503960728135800a07d2084c02706ee01a44f580f7082e04d2051c06913d6015400380f7004e0424134826513f227d40ce807901462e64062813187062802086cb570dc9042603489eb000e03dc00f8021001e032405780cb01de26bc4f781910262176c07ecb130002057200dc3bd140e27fc00d84d2811301a404440a3970e2f5409c409984020ddc162841701f9010e2bb85cd008501a603480a3140e09d44f9827713f209c44fa858700d2028c503810913da09dc4fc827113ea0be404c80f7021704342c740a382ce163c03480a313ee099c4f9826913f209944fa810b13fa0b2412e410b80d2028c4fb810904d227e408580c7004e0ddc58d852682cf04244f68069014627dc13489f904ca27d417c809901ee04365b581728147028c4f9810913da01a413989f904da27d417c80db03962a02051c0db014628141e7810d135e059c0b7c38b13f9059e5128a58821b026402b810913da01dc0038bcd169604344fe8707000a2dda086c099021227b403b80070b8e00d40d140a38352015c06d809900d204244f68077000e009c5e68b4b014627e404c810913da01dc03480c7004e2b0c4fe84990cb9028e063826f13ea07343838ac313f9026603480c7016604244f68007004e007c010809b0336063c0cc8a0513de27e408d801504e6281c4d789f315861c744fe4069821227b40138069014627f404c819b1586281204cc0a313fa02644ff810913da01dc08580070d9210bc58d837d07060e2c5018a0513f6280405889ae814704345038021003e003c03480c90196028c4f9810913da001c24c83cd02ce27bc0c786a882cf032c0a0c0150e3a26ba04cc10d140e0f24010801f001e01a406480cb02de27e405189f300ae04244f680770216001c07b809913fa059c0a08b1b0662281417a819b16d228820b3c09913fa01a401383768133043450380a313e6126404c410d80d2135a04cc021003e003c03480c90196028c4f9810913da001c1e286a9031e27bc00a8159135d01a605189f3013201a44fa83bb00ae04244f68077000e04344fe83df07b20f8450289ff140e066c0b384a50aba15042f381a4821b028c4f9809900d227d40e683bb00ae04244f68077000e03dc4d2810d140e0f8c1ee8a0513fe066c2ac8b990cbe2dd45cb84970936288423282f705f61082086c1cd077604244f680070e0e12642cb89c70bbe066c0d98a0506860f6c4ff4099821204340628a0107aa0f4422c40698776028c4f9810913da001c034819b031e28144f783e307be005450389fd143626ba034c3bb014627cc02b810913da01dc0038559179a2e642ae8b7516962e5c2f38069140e02641ec89fd0932294c0d9c3bb06d9026608489ed00ee001c1dd80a313e6015c2ac8b750aba179c0348a0717322e5c07b802513fe06cc11582f5144202620d9c9ff077601dc00380570aba179c5cc8bb10946069204cca0507be27f424c8098834b0eec1d38343068227f44fd837f149501a61dd80f7004a0f841f183dd13fa) (ReplayFast.packedGroup 6 0x544d78033000e003c02a83e31402281406285a706a20b140544011816200444fe40b1826200f610489f3007a0f845038261016102be1f283af0a620d0452f84c30a8217441d2403d80c200544d7820f13e200cc10489f30392001c0078b8513ea01e412c8a5f0a822db40fa858b058a27ac0a58435007a2812008c20913e602bc5008015135e083c4f880330022297c50285410a8e2db42c2856709b2042a061c46f07ed02c61ef83d9140a27fc03d803d86fa27ec1c38a03002a26bc01e80b0815f01545038499159102a60fc80331681027e0bc89ea813300ac1a3834f13f616944ff405981b606fa00ac01513de0e2c1cd89fd140203844ff809900b203a204cc9ef032a063c3c28a0480b305bc1ce801513de03844ff83bf00b21aac0628a0308ea082c0df89f30b0615fc52a85e1140e01e40a4406d93fa27cc1298059018a0eec003800f144a281c1ee83e313fe281403d834300da2f342f08b99169615045cb836b06a2106c16280e5140501b60ca819f13de27ac00a804b135e11942ef854b17dd00fe10483df00a627dc0368377082e10d40ea89eb00d615045d88563007e080404c82c513da04dc0ce89f9026604240d1403f818a09cc136827513f227d4503819d00f200fa036c34713f600d41a789ff07be03145e1853109b6281c13a806c80cb0194502409d94ca27d204dc0b50711022606d8b9280e327ec01a81330a6227fc037c54b04a6036c364837d082e27ec06c8a05086a27ac01c89f902661bcc0cb810913d901b62a585f30a8217441de837d13f616fc1a0860d074a1a0c50340698066095c06d871d178627cc2a0805f1772003c12b821d0e3a27d425089f280cf27d42ee89ec80ab01544fb806707ae135a033c0db04ee09c413a89f913ea27cc1648b9f16da15041cd8a4a80ab0f5c220404b800e003c20b841b028a055450140379772012c01b89f480970f2410981d300f609e406d820515f60b6403689eb0bc2065c4f6824d0b3500de2528213043a2a0200dc343079217541b6849913e6119420b805900f600dc10289f7086627c406d8a010bc2196c4f783e501c6174402f800f034228141ea84a10c9a27d2006c9af013e029c054801b0086003c006826b1845010e04189ff078a2b2200dc05f027500364fb89ef135e06bc13a827713e6273c4fc4007803627f402189ed000e0f2c1e280fd1409001e044804b140a003450380d100de027403489eb000e03dc02a89ef0322155a02ac01b13fa0034503804b140a00544d7806913d6001c02a809d011201bc0688067033a0d144fc400d8112012c502801b13fa01c44f9849900de027403489eb000e00340c8814113dd022604e807113e6012c502804313da01a44f5800701ee115c4ff807b0112026c503827713f20674603409b8112010c4f6804b140a115c4ff809d00e227cc00d89fd00d227ac003849914fa19944fc84a504de27d2044c0c7013a012c502806913d603dc04d80c501b628044fb80c304d6099409c8a0713ea15942f18088813b01c44f9804b140a006c4fe809d018a036c0378a0113ee031c061826b04ca281c4fa84990dca270c044409d803627f403489eb082e01c44f9804b140a001c04e819113de005408689af0e3a281a04ec06913d601c44f982cd00d227ac00380f7013a02bc50380d10bb5039609a8a36815f01c44f9801b13fa01a44f58055000e12640728b99172e2ed40d5409d8096281402189ed015e01c44f9806913d601540038b99176a0274503827114d5027600d89fd000e12640fd407180962814038826d13ea09d45038079000e099c4fb80db00d227ac02a827313f206742ae85e70113010c4f6801b13fa115c32689fe80e3012c502804313da01a44f5800701ee0094007806f0112027450380d107c608041628baf033a27e4038846c813b027410589af003603ac4fe4089865e006c4fe806913d6105c04e804b140a01bc00380f7004a03940448191033a27bc4fc810d140e0ccc219410d87c61952072c04b140a010c4f680af80f603f2044c0890bb502760258a0500de010c4f6806913d60154003801f0042003c500814f07aa27bc064819108ae27fc03d85e10a820272037c01f0042003c06580c501920f54500404b804a02bc4f9804b04e601bc044c2c5040101be05789f3009609cc03489eb033e006c4fe8423008627b4088810f000e03dc0128167175e01e403d89f513fe0c1c51f8201096a0b6c27f404b815e27cc0b389f9003627f407b806913d602241638b87015e27cc0cf842300aa001c5d7806f13ea09b4068804a815f047c05789f7003627f40728a070932043403489eb033e108c00380f7025219bc5d7410d803627f403489eb01ee099413489f513f20b4408682c681cb02bc4fb826b01a20392085ca5d13dd034602189ed004a01e403d89f501a227fa072c0af13ee09ac0c6806913d6067c00d89fd0846001c07b8556815f01a44f5819f003627f4211800701ee036c05789af002a27bc0858a070aae009403c807b13ea27fc07284b30e35042e06d806913d6067c00d89fd0846001c24c800c81cb010c4f6801b13fa01a44f580f705ea0c1c4fc82d1058e30e409240af81b602ba068c4b302ee08aa057c06913d6001c0cf8c32801b05ac00683728087010c0728a07022627cc03489eb032e001c010800f04d6)) (q (ReplayFast.packedGroup 6 0x26bc000803313e200260e7800501660802000c00b13d627e40ce8015135e014c00280cb16ee27e400589eb0002002400885410ac60252008c005019600545e189ae801f27e400789f30022002400082c5001627ac0ce80050196005405089ae8023002c4f5819d002a26bc16282090a6e27da007c00b03de0b82005c02d13e6004c5b6800f058a2e7c4fa800b0a3e001400880ef13de03cc50080b3002a26bc144802316561be40e3842903ea280c0528a34804700b44f9800f058a004c2e28005002203bc4f782f5064e27e40c98300801f003c01689f2801f003c0038143000a0044077800b002a008c00985d5000a004407789ef01e628040058417019600544d78007077e0dc42328a0713fe27944fa825914260654032402d84120042011c163085e27f2009c54100350046005801313fa10d4502842f140600544d789f7002227cc00280cb0112160c2f8802314020f0423783f306fa16fc4fd89ff00de010a011c00b002627f421a8a05085e280c4fb800501e227bc0ca847100b1004e4fb801113e6094c0058417003615042ea8b6d004601540fb801306dd008e0058417003615042ea89f7002227cc1298015000a2db4003800f140203d41df836b002607d416286b0803700544d78a2b000900460058005019602b400a89af000e003c00881430a3e0b5c00d85410e81006e4fb80110b8a003c003814305b227e410289f1002a26bc01982c5000a026c1178a0714f600b407189ee8023002c09f8015135e27dc00280cb040a2bec04e89f08017002c4fe8007001e052c0a28005019602d400a89af17de150423680628017001c0078005002a26bc005806906f6004407a815714cd00461c0800b800e003c0a28005002a002c07181628017001c0078145000a0054008800b13ed004600a83e5000e003c0a2800504f2070c07a400b81de058a002c015135e001c0078011006e27f401c8a01001600141ef83e1140a281c0ca819f13de27ac01a8069140611bc0554005806e27f400d89f3001600144f5819d13f2003c03085a113ea01ac2a08b6d0b15001601a80391402008c01b89fd00c2004400d89f304a600544d78007001e052c162806b0a822db45cf81f503f627d400280810d92010406489ff13f609c40578a0680d700544d7806b002100d601a89f9001600e4500803713fa00544d78011003627cc06d806d13d6067c502842b14062fbc1be807080db105c01c8a01006e27f400a842f086a280c06a8a04806b002c01b89fd033a068404f400b80722804011803713fa0184008801b13e6094c00a89af01b6003c03689f5013227ec01a80430b8e150403d800b16da27fc0fa83d90b420b244fc4099806e0df44fe406d8046004400d89f304a600544d780db00a601e45cc8015135e02240084043806a297a01cc0371591008e01b89fd0262010c5028011003627cc12980db002a26bc011803913f200dc4fe806107860ef450389ff0106046a021c011003627cc12980db002a26bc011803913f200dc4fe8061001e0f041e783c71402281c4ff82771711008e01b89fd00c200544d78011003627cc003800f0046050c0a282c5086a28141e083cf078e280450389ff171209c44fa8b9f16da150407d8378804700dc4fe8061002a26bc008801b13e6036c003800f0046052c21a8a0507820f3c1e38a01140e27fc0218b8917de08ec138854113f205a44fa406982aa051202ac499009500de01b8a010022006c4f98253002a26bc06d871d00970154503403786c6004400d89f304a600544d780db001e293c03683bf140e00dc4fa808104e2032402e89eb009600fc03d89e513fd012e0ce806913f100de00d89f3002a26bc00883bf149e281c1b1806d006e27e413b804b00d227ac08e808313fe0d0c5ff8089094617941d34069833e03b2025c01b13e601e41df8015135e004412980db007f014c5f44037803627cc0e68015135e004400d89f304a6036c3ac801b059227ca016c015007e26ba00dc03704ea281c008801b1402136c1e1826d13ea01e413989f9049e02e402f80db002a26bc1b289f1039e012c4fe803d002a26bc0298007034229fc2f0802d0bde0262025c279002a10cc4d7403f9162297a01ec03f1409006e01b801104da27d403c827313f209d4503824f01b600544d78383071e27f44fd83cd006a2f0c2e385410342066400d8a0501fa27b201bc05f001e00f45008b8913fe012c01b89fc809700f40984037807a280402f8011002a26bc0078037140a0f5425089f500aa281c2528069150100de1e2807b007a280400880db002a26bc02a8a0704ae00dc2e38033150100de00a89af034227e401b80e6807b00f44fe801104f200544d784330862281a01ec01101b600544d78205007e27c45028033078200f450384db0186028a01ec011002a26bc102815313e100460258a0113ee00f4008404b93ee0e0c008c9fd00220154503820913e60e3c4fd833f019e083c4f8401193fa0044500804b13fe00544d78b910bbe152c0628bee80972804025800f010630444f989fd002202a450380b10a7627d2058c3bf002a26bc062825902b102a61308015135e031438e404b802227f406380c1017600544d7800f041e08244f889f3006602a4503870d0b2e2db42ef854109a227bc52f8a0118460f4450289ff0c8a18a402589ea8153) (q (ReplayFast.packedGroup 6 0x302073c1490062017402d815f02c204540db80e7089a29b42fd85fd0c3a1944291869709ce124c3af40e78e621b0c39a869f0636106428680fb08b600c4176844d01d61cc439a869f063604e200ac445000a02dc02f805b02aa114c0a4821503ba039c3518743002a1b1a073c1dd08a6111402f805d0a1e148c32486190bee04d40b380e7165e0b8408a831d144e052a0b3c4450a1e148c32485f706ce04540ad8a27066a0c740a541358d5a157c35740e78a46192430c81dd01ce1c642af871481cf039c09a4155888a115405b800500a20304291864712e200c40aa82ed036e0cd418e80c282ab116c0aa801f002e049c16040c18a2214343814005800a053c33a4005816e00140a78ad8800b017c02e82e1063a00140a7844502b102de02f805d00b608540ee87730eca1db405b870b05c202fe18e8670816f1db43b9805b00be08540ee80c1017e01740b3831d09ae131c2a882d1016d059e02f805b042a0774338415d80ba114c23141598d1e1a2c543868882af28b43a4415580c201744e44153898e1db20a4c05f00b60a1c0a4414f8302018402e80bd08a61c4c50a414b83ba1cd439886710e7105260f38214828b017402d845302c1050e18f874682830b2c05b413b8986137209cc5030b7904de55b885506361fda09ac6ff0d9a1d0c28e876e82670c4c18a87ec826312dc25e82710df1036613780d8825321dc441844910f10496281850512c1047e1ad83b8818b1004151407780ee031208ec4ff0237101c202802a822700241ee820c8223237c037891e821f0c5418887fc821b253c4ca8981088e25b2085c98708ba25da084c2230495041e0f382c281fb26344c840fb888a16a439440f7835a0c1436040f586221f72079c3ff087903c6175879a81df225c44d8671113103b618d886081d721e4003887e8197032c2eb846481d30d6c54c86c481cf140c59e40e5827e0ed2071c115167103863df878902321e8206dc4c7006d036627c84fd03b1035e3fd83110632205206ac319062a22aa068ca450fea291418a88ac812b0c6404a40898a260222067c515154d032e1e289aa818b0f2c30340c396622bd2058c5050b6102be28083ea815b13dc50540ab86b611341cc40a988ba150a053c8c9014e236c22688ec814f236c47588ed11760fb456e88e6814b116c17640a384f20aa2050c505059d027e1198522813b0d6c38f8a89091d026e18d85d2813301ac57d8308812b04640c240938126268426689a281271314263899e8113121c266849e80f306540c985c080e3151426e400f898e003a037c29106220aea036c21500d709cc100406794d2185a02ac18308f1014e18e845b05c9001e02a844d000e2164029806708de2b8c43e400780aa113443b83b3005a2144003831110c201a619382a10655001e02a844d0a02014c003887c80cf140424484e30c6a1864175885110f621f42af81dd1622218418a87e080ab226402a88810a0a014c035800680ab220422388870a0a0ecc029802d10be226428d84c700e6225c26f863500aa18541078b1100961fb2031c31f10d9014e031844d088e0ecc443805310be019c016c08b040a00b2033c063089a215c44c87ed0632019a029c063089a111c44383b30a0a09e444b88990a3601a4029405589020152029c44d1132225c0398447110e1b4436a8279088a131c0298a7908be14ac22d846108de0c7412a83ff001e0cd45a282ff0872103406b814d070626da029c48100a5019e263850500cd01a61d98445098e019c27c84f70dae1b4c034806b93c21fb2034c2bf058207740f581e50abe19c42c98617063a0dd44b883351072091a033c6150d2a19a4032c46f14f1018e13c8881076621ec43e80730a1a1204263805908de29e4029c66900a619aa02cc4810a1a137402ac6350c6e014e30c86251371012e18d831510d9011e2828a9680872b7c5d0866680831314573403f84322b4a01ec107151500ee0ff832d161100e60238092806f0fb426e40358d7a022a019c4e9059d00b614c8ae88047226c44783ed10e9006e3c887ba802b0c6c20c401380261f343df84470f89004e365844d0f6900463d687af089a1eca007c48109ba08dc247400d863608fa005c50107d60ad41744009844612f2003c4c70c71001605e81811649000e26784d707ba12f2000c005051600540018001000a27dc07a82570095000e000800501de27dc12a89f904a227d412b8a0704a627cc052800b13d6000c4fe801b0a820e3420b8423021a2812001c00104aa27e412889f504a627cc0528005019602d40568015135e001c57d82d305b600ec20b8741071a1502000c00b13d600140658015135e000405380030012038a001c001002a003400280f500062b22006c001014e002c4f58005019600544d780f31402002609d800313fa00544d783c10079000e00589eb000a00541df83cd079628040718a07001a2812000c0050006002c4f5819713da000400889f30026003c4fb80cb002a26bc00385dd13ea29945404003800200444f98013001627ac00280cb002a26bc0298b77000600cc2ed89f1058a0022009c00700f201dc03340118002006c2a08b6d0ac6002c4f580070b162f74033400f801627ac00280ef13de06440658015007e26ba000c00b13d600140658015135e27e40ce8001137a27ca000c00f002a) (ReplayFast.packedGroup 6 0xcd20a3c103003a0af428f804d040a0b9a093c48b024d04ce1188147026502f605e8946835f18643e0830f155a075a0a3c3131245049e25b84bd04e20742081c147003a079c0f580cd024e040c504831d024a07740d780ef0fb206d43eb41af824a07740d7816902aa19c400d41b5948e19c40da40e9929226744d080e912d906be28582410c92194430c861300be04540ee81ed150e0cec0db81af05aa13b4248893d1466260a0d7c829063621f202fc1ed035a06bc02f889506c2210a0daca11108903360668147841e0072082c64f0c7e090402540f786a6148427f401d803a022c58880cc817b25ac4cf80e91335023644d89a31252245c046896c803b0afc00e82c3011600bc1428b17017a0a745ad80f708aa08041998013050e022c0f881f481ef13e427e820a803b0a1c58882bf053a0a14112808b041206d40a38105003a004c22a84fd03c207d40f880f7027a031c1d6845883c313ec001418382e606940df81e10305076e1438501048205cc324864f03b606fa0dac2bf09f213f4161808b0672274c0fd81b5041720f421e4207834a06a40df8af10305041608282c2808724344ca8993008626220f1c1e31129080e485891d130a164444441e39222257c4cc808d1241076e29f81e28267076c4cb404b8266012c40b41ff8a1607e60fc81ec82a3054422141fd87da2b720a8c151087107ee0458b11066107e60df87c1035107460e884bc83ef039c59084bc8007000c25c4045897212ec041804483eb1eac3be878d063602ba0f9c2bf053a01b20f8c1f1059a0b2453b41f18ac22af20b9c17303d905864bf896b0ae2264a0a5c161067100d6597803502962a6a0f1c279050e18540c181a50986137a0d8c1a5036100161f3829b000905162a482f281a70ec4216400185e615240004077936627044e289e313b227a4069807680db01b419b40cd8676051419b4001819a1324511800083b3131403840c7818e2eb209ec1b50a7204f2026c2bf0582013458341d78ce2258a074c48101d100ce01981ec83ab143c22581ec838f2aa447f40ab8156071a0cac3ed006e28cc50c84e30996095c0ca8b5e83a7120c33641998332230422588c2839f1e6c226879c839b24ac1f68952839713142dd8a5b136a1a9c26e41b383662102018c29b00610726283816a80c31134030416f862605ba092c5010249036618180d8838f141c15c41c58a0e2032019c4e50065070e18e86fc82bb0574226844b104503b60e1831501d9070e40583130fc1051e352829f028d06fe0df831b0626204a0dfc869062a1fa20d9c81d00be20aa0d8c50b129e07b2064c47f09f608e4248401f8192007a0d7c81f063621ca0d6c82d063621fa0d5c837063622220d4c1a9101e0c6c43241a986260c543f241a790f60c6c41341a5834a205418987ea834b0c5418d886a81f72bbc3e340a381461382012c44d1119007e07d8025003d068e0da8588806300c41b3416183e206c40b0412383d6048a0bbc1770fb60c4c3f7419f8f4e11343d2419d889a262a0cdc8a1089a227a0ccc44d0892233a0cbc829089a08f20c8c827144e20ca080c163020205820c7c8d7089a23120c6cafb0491054e54f815282e714340b9418383061f9c18a886683070c6c189881083032a94463417f81ee06b425682c082f30a6c58881e3061105de18d8315109905ce2878511120d05660ac824882df0c6c18b87ee82d70c6430a41698f1e1ef20b3c0b3018e0fe20afc663164e0fe20aeca9110490566330824a81430c6408c80a082af0fec22e852d0a5e123408a812f0e6d05563e3844d0f71054e4a58952829f0a94551414b8206049a0a4c4c5006d05160d38b3f038904e618d8b4c80b7131402d413585160a1405b411d8c2e182c5734005800a047208dc0050235031600280c4807b001401e404f800a013a096c005050503ee002859281cf001409640c9800a2c52060c005054d02f600285c8816f0014064402b800a00aa058c3a108b102b6240851915e502ae27686c480c30d6c05584e709d2187c247405f955a1b6a02ec287020e056c19d405b8a7e1d1426f405181620aea004c22315660022022c005008900c6090801f800a2baa00bc63d006d0016002820f00a200c400f8017024e0b0a028c05100b600c4030805f00ba19d456c80ad0a3e02dc222843e80b7016c05e40b780be0174170831d0062056202dc00500b6269a052c20f0115016e018801f002e049a028c68f0063014402d8005041e00c406080a5016d03060288156814b09043248501003e005c34f812b16222cf43874031800a083c143805100b600c422682410c9217dc32580a5022a02de16180bc814b14042ad86c701361a8a028c05b000a0294143820f0d860574030805d00a20afc34f86f509fa13e418d8511156a10fa052c03100b6018402e844d029e02dc0a28a15036e029205bc0510181016e0a780050ee60a1c107827916221ad439d804b0df618d40a984de802b0fec0504005800a005405b803100b6017c10a81dd07ca01741cb813501ce03ec23b847d08b606dc2d481610a7903ee018805d00b6113407d867d08b605840db847a81cf183c30886190c96148c22687310abe1cd200ac005016e018402f805b002a0e7c1aa821503ba04d401880e70cfa113429186490c3217dc20784ed09261a1a09ac5090e22)))) (q (q (ReplayFast.packedGroup 6 0x154200ec63f008e19ec30e840a801b02cc05a84d6800f12040014005931e11744be40038a0610ea000c01d00020a6c588836700060c9c19581b480070014003800300020074110812307ce00c404b8029023601cc58881dd004e00a41b3829b07ce0aac07b852101260034027802b003e11141cf832907ca059c038831d02f1007e08a801f017a0ca40ad8025063a03bc3a3831b108900961848227066900360168024800b001c00e80010442048c1f38031005214042908005001a05740a9812901220322006c01d000600041108b1102460f9c018836705362c74003850b00e600340148521000a167408d80f70e7e045429186490c9e191c30c85f70a7e25c4064819102e60c6c44986cf03950036280810d00be1b6a003c0010006088458881dd001a024c015802d000e0c74077831b109208c442240078006000400e822100e6048c1f3803116220d9c14d800d03ba024c015802d0556025c229801f00520dd408d830902f2085c1138167066a0134123835508b6010c003831b10922a34422402d91360c6c425402b824a18fc30e853f004a01dc4c48037128100964d18ae51339007e04984cf13ce049c517400d803a0004285812507ce00c41ba845316220774110800300e6007c016800d063a009401581ab089a069a015c6710e8e00aa012c133035a0c6c012400d803a000c000822100e6114c1f3803106ea0494285801f099e00a414d809902462c4408d81dd06ce0c240bc8217044e059c19a804d028a05341238355001a116c01a814b098e19a430c84950282071a016c01d00e6000c000822108a60f9c0188375024a142c00f829b16222c740b28367022a077431f86150a4a1874334857d005a0c74017807700b900be2858133030a030c295847101f900b600e80010442000c292857d0c7e189c30e829b16222c740b28367022a07741f3803100520c2410b8227066a05140db8077001a06145698840803f0d9c08a8b1103ba041c29183550c92193c1cf805f0a7e0f940b384dd02f20c740d784c503da06cc18d88928003000410f808b165e000c00f802d009604540ee8093007e043401f80e8805b007c000808b03ba000c10f850b024a07e40ae815302520c6c0488076803f0074016800180020a1c0f3806c80030074001802f0246007c0148229008a0004001812500da09e401e82790362076c0ae81530252081c09c85ff0cd201ac01a406d805e0074091801f005201cc036406b8c7e14fc24484df08de131c4c5400180060074091802f003e00a41148001008b0774022804b011a024c01fc1250c7e1874321860b0d2a01dc0118923132e00fc4cd4045899e142c0fc806b018e011418e80c4818f142c0d480ed040e06fc22688630286216a062c1250c8618fc02286090c3a01dc36c81c704060b24226808912b901de5728b0d061e157c1ad896280d7078c0d2813115ca2c341ad896880030074091802f003e0dd403980010052046c16182bf09f210e421f876900d6068c10a4045824a190c31f89710c3a011402eca470db1011657281d70abe067201ec04b011a024c31c4035936a29e4015c98b089a258a000c01d024600bc00f80270052000c03982ab088a114c092811b006a07740f3828103fe012c046863f0a7e00f418e813d02fe031c5ff85f508b20e841a7815f041e024c077802b09be09ec08a800100ed00f6001803503ce049422281dd020500d6017801d0246007c014811b024a114c22280030586045401a813d02fe11641d0805d005500d60ad8453088a0cd413c8287020a076c29f808d0126137a015c125020a189c0c18093019a0582001c01d024600ac1f3829b00622c441b380290916000c19380c50369000e01583e7003a00c42458029024600d4022802b07ce0074018848b00520d9c0918073007a0eac0908003060e11641a284b6829705140068671098e291c0388669039a185422681aa801b065c006800711150036006831b12721c144964145826204cc006802501d504ce3a8823c826324ec226892e824f0514264412182662c42083c523015e192430c85f7092a10540d3404580560f9c00e8031091600a40918453006b1484002402b803a041c59781210116079409180450056020405c8035097d0296395873d0eba111c3a54045808a041c04581e5165e087c0528b210369029600e80a500e6000e24584bd00060d3c1a48167073d029600e8107165e056c19d80a5020d011600e8107165e048404581e50532087c091833d00762c8401a8044820f04c400e802f0586041c0918127003d04c600e8123005e007c245802900e604c40f38b37041e0cdc19d80c702b6057c0fb834f152504c600e80730262051e143818d042904c615f84f909fa0074091802f003e122c0398b37028e0a140a881d10296070405b83a90261074600e8123005e007c15f8073028e054427e8ac1027a05fc2b7415189f213f41ba845302a210fc0d18768828f022c0f940cd95fe2afc253401d803a0d9c59780cc824f0eac0934133841e0cda081c1ff011a024c082853f09be09e419b404d84220e7a022c4bf018900d62458045161e135a00ec103003a0af408a81e703ca077401a804d028e004c0e8831d065a2c8410282e709ea1424001812503f203a404980ef026605820e8c1d1003906d60da81d1840a0b820dac631041e) (ReplayFast.packedGroup 6 0x140c00e803d0902010a032c4c70d29016e2408064804b077c15b802480b30fec158801480732e844df402380460fb458040258ab6221a00dc5030c7e18742af803911d1004e00d800100b219dc009801b00b20004339807f15361aec01280ae80b3006c00c80010042016401a872a80b3006c009807f1536000435d80ae806b04ac59c40258a0618fc30e81df158e00e42af840d0f75006e0008025002600d40e783b3062e077c01c81c5003500d6012801301f900960008013006a1114162803b025205740cc831b03be009201dc51f027e00ec0798b3508d211ac05b4035802600d40348098806b090432886130c92186432580350abe077400840398a0601da01ac5f70a06174c01a803880ab188c3348106806b0acc01a403991b2234c46387f908ba01542ad40358bee18642af8491169a13b418c82b5082220a2009c22d00220814009851f0116285c01a800100b100d600881dd000210645a6801b02d2073c02e80388027142c00881dd00fa004c01a84191062016a03ec50b0022077400082c5004a016c418803502ba0c640cc405b8002035c046805b147a0ad403e4025800210640cc802500062c34240835b12aa07544a6408d81a2057422580d48117147c0008b39029e109a03ec50b048207b416a8649056613b42a640778ba62aec001406b836e02140c3406580ca1bda030c073028d013e22e8a18803f000400f804f05d600440ee88f30ffe0c6447c8419169a017447b401f809e227400881dd1172157c30b8971003e22f2027c04f00220774030831905d62c34001835b09022402030c01103ba01ac46c8061118d01ae2af86170c3a25c432782410336030c00fc01f148d013e02782eb10020184401404f809e1fd2032c2af00050176334863500ca2b3202cc0cd01dd013e3f980610fe1013641b831911ad00e611e83190a02190c30a89710c6a1f243e586850d02131c5668a4714f21a9c02e40258a02174c0018b2309de120415d88f701c602ca008c0250022000401c844502a6063c03982eb038e1cb43208b19148204dc01c802500d600440398001031e054c22285010a4a18fc175857d0a7e071c32081b70db2013c226804d126d013e4af81cd159901362268a31106d00e60128001007202bc18c813701d2206c14389d7048216ac05e4039804a000446b88e3116e0fb456e88e0804b0134008808d009e0a1c01c8319047a113451e8819105a01cc4eb83ed1052009402c4039811a013c143804d00221404285863f0cb20bac31085fd007204c403b8073042a01f449640778a161134039821500fa24e201cc53f0c3a02340278287009a004403b808b089600e401b84c71202253452080e516322ce201cc4451206253c09f8b39166a00e4520408b8c42142c4ab8073042a01f44aa4077889a0d6c362823d09da1cba027c08d0002013c045844d00ed013e02682eb011a0044280863f0c3a013c048886f03be157c4964091889a21c40ef855f1271013e280863f0c3a14942da804f01d6077c2af849112022554277844b0576038c4a6404f8a0211341ad804f0eaa222a046c04d0002023414380af06220c6411e822d0a16090432786470a7e25c4048881f10121a6c34c89d7039606ca048c6510c26193c29f8649015620b4350869d032902360578319062e022c11a87de809b000400880c30a16013404682870122060431186210c4a131c30c866d0c6e137429480c908de22d2046c0010186140404686150c4618d4048827909be131c0c04091800201cc2858215030201f60f78481098e127a026c50b0002030c12080af01221924327864702061864315853f12e208b414389d7014e03140bd86df0395004603e8011009a0c643c3404d82aa02ba008c07d00220c642048781046a1e0a008c501015e18fc0b480110a7e006c263804f009901f6000879f000201f406180ed039e016e00081030a160904048864f1062016a076c00101d9016e02d80a680fb01f400087a905d6067c07882350f4501f600080ed00fa0a1c0e787a90a16148c04886490c9e275c30c853f014e03143cc40ed839e02ba048c5010a4619240488aad01d9041e53c841b1395040e081808a820b03a44574103846a01c2078c0f10f4903f603e80ae81ef14540ab40ad8a0602b207ac505023d02a628a80a880ef01dc11e40ef8ef60c543cb40c3818622f2076c7f1167a229a055c619015503a618c8311101d033618c83110efd03262408acd0d8a0fb446140c789822d3a062c9db0186052446140c391ba018446540bd906e210c0a4884081570d6c055406b80d6222205ac12f00d902ce49a844b1271027e0958162813302bc04bc17702de0c6407a40918fe62cf4454408d8116113403b87f48117022c18c83170fc1022e428831b0fe501c603887f080fb01f418c83170ef101f63c5831b0ef501de18d831910a501c618d8319109d01b6287809e80d7113443d405f823a10b202ec5010c71012e482804b1211013e1ad85bc809b00dc3db404b888e2432023c83f105e111c41a4017802e28ca022c0290fb1010e2818b8a807f25e44b0855b131100f64be8967088e263a01ac5230c9217dc30c87c10abe25ec4a1871f12c500c6287850d12e900be240849e805b2abc2668b550cd100ae03e84de8053131c3eb4027890212742a78490804b259453a401f8592)) (q (ReplayFast.packedGroup 6 0x131c3a6408b811623fa02cc02715f9011602c8044805f131c28985d3135a2d3434a8ad10c4a18d40d0802f09be097c03d402b8a2600aa046c4c50c5a19ac55080408107248c0ef88b280eb040404f401580ea005200dc0750035012603a804880f701d432b407780ea14ca031c075168901163ea800100be011418c8788808b01ec03a87d90002017c283868d169a18d43348021008a29e4523806500ee018a03dc0030f5501d603a8003003e1c0403a800105d61b9a03ac6b700ea000437740758632141c2f6875b00f601d43ba817d0e4902060408083017202ec4d8405b80b60cd203bc31700ed022e4518119100901fe486801f121501f642e801f10bd01e618f8ada80a7014c477406d91ae009c46f40678a0e2ac2031c67f09bd00f6262803c80bf01643d0405586b612044df809d0c32015202ec043114900ae262802a80b705b412540598006007c3d440158a2a11741fd84470a0a2a5400a8b330cb22b445d3819301ba18041e1826301f21092029c02711c501364ac800311fa0bac00088c2808f29444774021800223a4010892500b226840238847009a0f9400681c90c6a024c26e404d80b200844928047001a267c4d08945000223a442383190a0e263c1f6863f0c4e014c0db804d149a0c2c186845b09fa085c058827e80a726844a2800111d2141c42383190c8625c431f853f131e0fb402c8021124a011c006899f045a000c48a876b048a024c26785170956117c2708aab06420c8c0dc8b44801b088c5a7800907ba0034027c44102b101360b2800111d2211c18c85070cb215ec0db809512cd011e010892500b2013411180470006245400088e9051e141c423831900a501364d08003122a145c18e899f095619a400088e90392211a015c4ab0cda14fc52b874700560762010c04f132e0c442818003122a0a5c02c80210a4a16d42e182bb009a0bf202cc001132e2c0c44c8003122a23a41478507108e0c6c029c02102e1013e00088e8809b085c023c1dd050e0922021c8070232241201ec45d0722033a009c01310ad006600c89e10ff900ee21282cb178d00e6263851712e2182452382c9005d00b60ae80468053018c42f40278006007a012c03914f1002e28383190c7d000e000800b00fe2a6c00186e90e2e0c4400580030ece1d3c3b0850d0e0a1cca005c001001600ec0128003004e1f4c3e382870a161ec41f680290fa2076418e83368053000c3e380271062041401887ce804b002c01d80288017000c162800b130e25dc3b1893f133a04344af850b0a460fec0858acb0b82192435f82ed00da098c1e185f707de01e407f85da801700b4001800b12f225bc499897502a607f2005c003004a235c4c4895302a6002a012c00300e600940a9844712c100960018043004a00f44ad40439476009201ec3fb007a117405a4025931223944228961132e0464012402d80061f5400187d301f61f0c12086510c2602bc026804f0f61009e01680030f8e00ec0168003004e235c44483170006054c057403d8a161174174875305d900c628080af0c2a0172016c027005a00ec00187930f3e142c18b87050f7100b60138003005a00f418b8030807b238c4688a3b11c100c6018850103da18540ea897700ba25d2016c895110a28ec448402780062624013800311c9009e0138003133a000c44b83170a0e265c54784c70052114c5688053135900a600187d4804f000c52488e5133a000c44b8317000625e42ba899680470524393402192ce0464423401993c22ae2009c88102321fb2001c01300061a4400c401b8abe131c33885510c2e186412f89710c6a29e426e84df08c2195a00cc0010026006c010801911be029c0008013050e23bc26288e916aa008c311866901120b8c52340198032006c01083110566004c013858d042e024c0214027850e247c4948927124a008e2628513005a0bbc069802708ba0fb406540218036006400080131062007200dc0190002004c4f087fd00262ae200cc0030026006418e85030c2a19a43ec87d70052176200cc1bd00360c9c54d81750031006e00080e10002140c2e98b230042006c5818afd0046019201ac5b30abd008646f888f03be044200cc33706722c5c09a400580ce26fa001c0010006001450789a90d75001600180130ee200043788021003200d43a585190902140c39e80a500b1000e0008013000600ec002858d042e00f414388310126010c46f88d5014e074c067404385660c6402f8848807b004c4f080430ffa0c5c15a8899111e221c44d8025898e1602002c00100260014012810f116500961598311055a249448d83fb0159007608788b30632205a002c8cd06222462001c03b0026000403e800311be25cc4c783fb0a32016a001c00100260b1417885b7003a01cc00080130a0600941438013058a0bc42dc85830a06001428185d30bf2190c30484810006077415b82150ab607bc4c084c7160a127a002c97d007a00141fd80f7152a028453080dd032606ea03ec0130a06259c4b689510aea256201dc45300750076009801c80ef077c003401d8a06174c30d801d11be223c33c898e803b140c00e802591de23542ba88e8803b140c2e985f90086009400e835906be140c2e9861b003612442af8117090a09143b585328087259c4b68951119a2564440848115c2077c5d08490803b) (q (ReplayFast.packedGroup 6 0xc01f8005004a003c04c4005800600040024003802a001c0018071050e005c01e805b0556007428380290c2a14940ee86690afa2904042818b036e02fc19a400380060c64009801b002d000e00980030a0e14942da8009002202ec03f828f004d002628386150c6a004c00180170016007c02180930a2e26b418e806500120fb43908108803f002c28385d30bf2004c00182870042275a005c5070a4a16d42be863f0c4e185433486350026000c00b801f00aa006c011800b03ba0aec08c80430056145c10b84ab050e0c74064824b00d60cd2013c2bb03ba002a010c1dd00b9004e00a850705560064039802507fa004a00ac0d1004e08b401283170a0e005c00a804d016a15d40104015845a009c012802f00660fec016823d062e141c03386150c0219a428a845d00760052017c027045a009418b85070232019c04d85fd1646000c54282bb051e012a013c317004e00a6003805b0a0e174c591800300bd009e00382ab0105001e28380070006005c11e802f00fd001e28383110c2a19a40038003004d001e0018017000e0c442838031063e0102003c01700060464003850706220bd40348029008201f2017c0910041001e188803f005e07740038020805f00fc11680170622141c01a80a5005e008201ac017050e00fc28383110c2a19a41f68003049a009c04280f480270aac03a80130ab600da013c01700f2021a00bc0170002014c18c809e802f000c000802700a600d414385050a4a170c05c80450072018400581dd002d00e617e82170492092c5c7833a806b009c28280a70cb217f429285b50002014c01a803900c200fc02c804700dd00e6012809f007202ca020c517012626b201cc119009100d61ad803e803708f401f80c3017a08b400d800a8057010401f4017813e0114013804706320a3c028400b80160a1c27d8017049203640de400b96221a4c0158005013e007c00581c90c4e19a42cc802080571a4c00f822d007e00842438513006a131417a808d0c3618940158089085a04ec26f89cb00ae094c13e80df077e16b40318bb506462772004c0810072088c5a7800907ba013a01cc2230612002404783ab018100d631a86330c5625c40694025806a009400180cd0556006428385d3164601ea01ac003006a00e401280698556006403385fd01a2017628385d316460aec1478293052a031404380b7015a13c42db835d06ae01da01ac039004a01cc1558034807300941558019055601742838643004200e401f4065815e0464050405589de0a3427580d2804b0004012805300322924321897100da027403480950a2e035c524863f0a7e190c4b881b700a611cc00680a30a55009600c806d004a292432c861300ca015423e40659492014c2378065004100960458a490b4628e401280690a2e025203dc019007e01640298a9d008900d6010803f0032292431f853f01b600d2007c2f5012e140c30a86690006025418f800e80f3024c03c405b807a046402d405580da0354029404987f6104a01ac0ab019e02a418b8003006a0a3c0564025801a2b42007c5170a5600360498052800b014c03d801d0042131c01f80a9018e003404580cb003e01540078025000a2a341f683e907e2068412d804880f7292430a86690c6a00fc2e98625045a031c01085130902131c032849f148e29e426f825f034201ea06bca79004103561f680a8817f0c745238020801b014c14389d703ba00fc01080bf0019006e0ee801b0041005e11189d70226005a069c4a90b2a12aa068c1df007d017e15d8291051e017a067c0a903be02aa008c0110fc500fe008803e8127004404940838022020a025c01100950176008805c8027004400940438022010a014c0110051011e00880468043004401040238022008a00cc01100310076008801c819b004452840cb802220ea064c0110385031e00886ea818b004438440c380221aca05ec0110d7102ee008875c817300443bb40b780220bc205ac01112a102ce00889808163004446a40af802224c2056c01111f502ae00888748153004445f40a780222522052c0110e4502860088820813f00444254099802222ca04ac0111149022e00888cc810f0044482407580222202039c011111d01c6008886c80c30044494405f802223c202dc011123101160088916807b004440b40378022221a019c011106900c60088806804f00444b6401f802225ac01f894706b6264c4d183ed0129005e144812d01ce05d418640118002007c175806d0062007c1758053004e22dc1f6801111a2112c05481d5007a2b3c18e8105018e029a008c011006207a4001801f05d6017c0398453002e01d2018c01f05d6014c0138501026e185431a806d11c2131c018803700e1007e001801f004e290c48888a311ea0fb4005853f159a243a00fc003003e009c402401f85d6009c3fb40178002007c5218001003e06dc00b81c711fe2014451808b063200ca00bc2eb118a113447088e3098e005c45b403f8006244c4228021007e248c04c85070122267201fc001008a21144728319149225044c48961023214940b5800b0cb215f42da86690bd617f401f80691226016c14782bb03ba26740308897076e0e8450688390041016e18c8165031206140428087036e225c143805a813b000402240998002239204ac00f0041024e26380208123) (ReplayFast.packedGroup 1 0x2001400c8001000e000c0588515149201b430a845d0cd2003429440078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21737 : (runProg 6 (evenMask 217) (s21737,get4 s21737 0) p21737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h63 h64 h84 h94 h96 h100 h109 h110 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u112 := (R u126 (R u110 (R u109 Z2377 109) 110) 126)
  have u106 := (R u126 (R u110 (R u109 Z2380 109) 110) 126)
  have u102 := (R u126 (R u110 (R u109 Z2382 109) 110) 126)
  have u78 := (R u126 (R u110 (R u109 Z2384 109) 110) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21737 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4956 u78 78) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u115 115),Z6896,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u121 Z2123 121),Z3722⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5275 u106 106) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z7287,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,(R u57 Z2509 57),(R (R Z4021 u12 12) u112 112)⟩,⟨⟨(R u65 Z415 65),(R (R Z5468 u106 106) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1472 u61 61),(R u62 (R u57 Z2966 57) 62),(R Z4347 u114 114)⟩,⟨⟨Z657,(R (R Z5814 u120 120) u124 124),Z657,Z657⟩,(R u100 Z1849 100),Z3470,(R (R (R Z4740 u12 12) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5010 u78 78) u102 102) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,Z6987,Z1049,Z1049⟩,Z2200,Z3784⟩,⟨⟨(R u7 Z309 7),(R Z5320 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1274 121),Z7462,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2637 u52 52),(R (R Z4083 u78 78) u106 106)⟩,⟨⟨Z469,(R (R Z5574 u114 114) u120 120),Z469,Z469⟩,(R u63 Z1571 63),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z4535 u102 102) u115 115)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1871,Z3524,(R (R Z4797 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5043 u78 78) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u54 54),Z7112,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2240,Z3835⟩,⟨⟨(R u71 Z329 71),(R Z5373 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7607,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2825,Z4200⟩,⟨⟨Z535,(R (R (R Z5741 u102 102) u114 114) u124 124),Z535,Z535⟩,(R u1 Z1666 1),Z3351,(R Z4596 u112 112)⟩,⟨⟨(R u96 Z790 96),Z6763,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u7 Z1986 7),Z3594,(R (R Z4869 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5225 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),Z7221,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u63 Z2411 63),Z3878⟩,⟨⟨(R u71 Z361 71),(R (R Z5403 u114 114) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1388 u92 92),Z7706,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2902 u54 54) u64 64),Z4278⟩,⟨⟨(R Z597 u92 92),(R (R (R Z5777 u106 106) u114 114) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1763 u102 102) u106 106) u114 114),Z3413,(R (R Z4676 u114 114) u115 115)⟩,⟨⟨(R Z885 u20 20),Z6873,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2022 71),Z3661,(R (R Z4927 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4968 u78 78) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6905,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z2138,Z3756⟩,⟨⟨Z268,(R (R Z5292 u112 112) u114 114),Z268,Z268⟩,⟨(R u96 Z1222 96),Z7337,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u57 Z2521 57),(R (R Z4030 u12 12) u115 115)⟩,⟨⟨(R u65 Z424 65),(R Z5479 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1495 u94 94) u125 125),Z3018,(R Z4361 u124 124)⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5841 u112 112) u114 114) u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,(R u100 Z1853 100),Z3489,(R (R (R Z4749 u12 12) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5016 u78 78) u106 106) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,Z7022,Z1074,Z1074⟩,Z2219,Z3801⟩,⟨⟨(R u7 Z316 7),(R Z5330 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1280 121),Z7478,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4095 u78 78) u112 112)⟩,⟨⟨(R Z490 u106 106),(R (R Z5584 u120 120) u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u96 Z1581 96),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4554 u106 106)⟩,⟨⟨(R u71 Z740 71),Z6269,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1909,Z3545,(R (R Z4807 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5052 u78 78) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7155,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2245,Z3859⟩,⟨⟨(R u71 Z333 71),(R Z5378 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1346 28),Z7627,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2831,(R Z4226 u112 112)⟩,⟨⟨Z544,(R (R (R Z5750 u102 102) u120 120) u124 124),Z544,Z544⟩,(R u65 Z1692 65),Z3357,(R Z4614 u124 124)⟩,⟨⟨(R u1 Z814 1),Z6800,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1993 7),Z3609,(R (R (R Z4884 u12 12) u112 112) u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5231,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1163 71),Z7226,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u109 Z2438 109),Z3882⟩,⟨⟨(R u71 Z365 71),(R (R Z5410 u115 115) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1392 u92 92),Z7719,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u57 Z2940 57),(R Z4292 u114 114)⟩,⟨⟨Z605,(R (R Z5783 u106 106) u120 120),Z605,Z605⟩,Z1782,Z3427,(R (R Z4699 u115 115) u120 120)⟩,⟨⟨(R u84 Z902 84),Z6882,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2033,Z3672,(R Z4933 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4974 u78 78) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6912,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R Z2159 u46 46),Z3760⟩,⟨⟨(R Z294 u78 78),(R (R Z5298 u114 114) u115 115),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1242 57),Z7383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2582 u52 52) u54 54),(R (R Z4044 u12 12) u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z5496 u114 114) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u62 Z1507 62),(R u57 Z3022 57),(R Z4384 u106 106)⟩,⟨⟨(R u7 Z710 7),(R (R Z5847 u112 112) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1857 100),Z3501,(R (R Z4777 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5022 u78 78) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1078,Z7040,Z1078,Z1078⟩,Z2226,Z3823⟩,⟨⟨(R u71 Z320 71),(R Z5337 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1291 28),Z7516,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2758,(R Z4108 u78 78)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5715 u102 102) u106 106) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1605 u127 127),Z3318,(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R u71 Z748 71),Z6725,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1928,Z3566,(R (R (R Z4853 u12 12) u102 102) u114 114)⟩⟩,⟨⟨⟨Z88,(R Z5198 u106 106),Z88,Z88⟩,⟨(R u7 Z1132 7),Z7182,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2267 u12 12) u36 36),Z3863⟩,⟨⟨(R u7 Z337 7),(R Z5384 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z7661,Z1358,Z1358⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4245 u124 124)⟩,⟨⟨Z576,(R (R Z5759 u106 106) u124 124),Z576,Z576⟩,(R u65 Z1700 65),Z3378,(R (R Z4654 u112 112) u115 115)⟩,⟨⟨(R u65 Z843 65),Z6850,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2007 71),Z3620,(R (R Z4890 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z5261 u102 102) u112 112),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u71 Z1171 71),Z7241,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2461,(R Z3947 u112 112)⟩,⟨⟨(R u71 Z369 71),(R Z5429 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),Z7782,(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,(R u57 Z2947 57),(R Z4308 u124 124)⟩,⟨⟨(R Z623 u45 45),(R (R Z5799 u112 112) u120 120),(R Z623 u45 45),(R Z623 u45 45)⟩,(R Z1790 u36 36),Z3443,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z932,Z6887,Z932,Z932⟩,Z2046,Z3691,(R (R Z4941 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z6965,Z1032,Z1032⟩,Z2191,Z3776⟩,⟨⟨(R u7 Z302 7),(R (R Z5305 u115 115) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1265 121),Z7417,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2632,(R (R Z4077 u78 78) u102 102)⟩,⟨⟨Z459,(R (R Z5549 u106 106) u124 124),Z459,Z459⟩,(R u62 Z1519 62),(R u57 Z3032 57),(R Z4402 u115 115)⟩,⟨⟨(R u7 Z719 7),(R (R Z5857 u114 114) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1862 100),Z3517,(R (R Z4788 u12 12) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5037 u78 78) u112 112) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1087,Z7062,Z1087,Z1087⟩,Z2236,Z3829⟩,⟨⟨(R u71 Z325 71),(R (R Z5368 u102 102) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1305,Z7582,Z1305,Z1305⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4116 u78 78) u124 124)⟩,⟨⟨Z519,(R (R (R Z5733 u102 102) u112 112) u115 115),Z519,Z519⟩,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z3325,(R (R Z4578 u106 106) u120 120)⟩,⟨⟨Z773,Z6751,Z773,Z773⟩,(R (R Z1950 u46 46) u54 54),Z3583,(R (R (R Z4862 u12 12) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5212 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z7208,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R u109 Z2347 109) u125 125),Z3874⟩,⟨⟨(R u7 Z341 7),(R (R Z5398 u112 112) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z7674,Z1384,Z1384⟩,(R (R Z2877 u115 115) u127 127),Z4254⟩,⟨⟨Z583,(R (R (R Z5772 u106 106) u112 112) u124 124),Z583,Z583⟩,Z1720,Z3386,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u65 Z854 65),Z6868,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2016 71),Z3645,(R (R (R Z4901 u12 12) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5270 u106 106) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z7264,Z1182,Z1182⟩,(R (R Z2477 u46 46) u64 64),(R Z3990 u12 12)⟩,⟨⟨(R u1 Z389 1),(R (R Z5461 u102 102) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z7831,Z1461,Z1461⟩,(R u121 Z2957 121),Z4334⟩,⟨⟨(R Z646 u78 78),(R (R Z5805 u114 114) u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,(R u100 Z1845 100),Z3449,(R (R Z4734 u12 12) u78 78)⟩,⟨⟨(R Z941 u20 20),Z6892,(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R (R Z2080 u102 102) u112 112) u120 120),Z3710,(R (R Z4947 u78 78) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4959 u78 78) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),Z6897,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2125 121),Z3732⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5278 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1210 96),Z7301,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u57 Z2512 57),(R (R Z4022 u12 12) u112 112)⟩,⟨⟨(R u65 Z418 65),(R (R Z5470 u106 106) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1484,(R u62 (R u57 Z2970 57) 62),(R Z4350 u115 115)⟩,⟨⟨Z664,(R (R (R Z5838 u112 112) u114 114) u115 115),Z664,Z664⟩,(R u116 (R u100 Z1850 100) 116),Z3471,(R (R (R Z4741 u12 12) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5012 u78 78) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,Z7003,Z1058,Z1058⟩,Z2207,Z3786⟩,⟨⟨(R u7 Z312 7),(R Z5321 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1276 121),Z7468,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2719,(R Z4086 u78 78)⟩,⟨⟨Z480,(R (R Z5575 u114 114) u124 124),Z480,Z480⟩,(R u63 Z1572 63),(R (R Z3092 u52 52) u64 64),(R (R Z4545 u102 102) u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5869 u120 120) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1893 u45 45),Z3527,(R (R Z4802 u12 12) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5044 u78 78) u114 114) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z7114,Z1103,Z1103⟩,Z2241,Z3839⟩,⟨⟨(R u71 Z330 71),(R (R Z5375 u106 106) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7612,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2826,(R Z4214 u106 106)⟩,⟨⟨Z540,(R (R Z5743 u102 102) u115 115),Z540,Z540⟩,(R u1 Z1672 1),Z3352,(R Z4598 u114 114)⟩,⟨⟨(R u96 Z801 96),Z6773,(R u96 Z801 96),(R u96 Z801 96)⟩,(R u7 Z1987 7),Z3596,(R (R Z4870 u12 12) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5228 u112 112),Z141,Z141⟩,⟨(R u7 Z1149 7),Z7222,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u63 Z2418 63),Z3879⟩,⟨⟨(R u71 Z362 71),(R (R Z5405 u114 114) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1389 u92 92),Z7707,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4286 u112 112)⟩,⟨⟨(R Z598 u92 92),(R (R Z5779 u106 106) u115 115),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1765,Z3422,(R (R Z4683 u114 114) u120 120)⟩,⟨⟨(R Z888 u20 20),Z6877,(R Z888 u20 20),(R Z888 u20 20)⟩,(R u71 Z2023 71),Z3663,(R (R Z4930 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4969 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6909,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2145,Z3757⟩,⟨⟨Z269,(R (R Z5293 u112 112) u115 115),Z269,Z269⟩,⟨(R u96 (R u84 Z1225 84) 96),Z7347,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R u121 Z2550 121),(R (R Z4038 u12 12) u120 120)⟩,⟨⟨(R u65 Z427 65),(R (R Z5488 u112 112) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1496 u94 94) u125 125),(R u63 (R u57 Z3019 57) 63),(R Z4362 u124 124)⟩,⟨⟨(R Z678 u46 46),(R (R Z5843 u112 112) u115 115),(R Z678 u46 46),(R Z678 u46 46)⟩,(R u116 (R u100 Z1854 100) 116),Z3491,(R Z4768 u12 12)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5017 u78 78) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,Z7024,Z1075,Z1075⟩,Z2220,Z3803⟩,⟨⟨(R u7 Z317 7),Z5331,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,Z7482,Z1288,Z1288⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5711 u102 102) u106 106) u114 114),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u96 Z1582 96),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4556 u106 106)⟩,⟨⟨(R u71 Z742 71),Z6469,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u109 Z1914 109),Z3546,(R (R Z4811 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5054 u78 78) u120 120) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7158,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2248,Z3860⟩,⟨⟨Z334,(R (R Z5379 u106 106) u120 120),Z334,Z334⟩,⟨(R u28 Z1347 28),Z7637,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u63 Z2833 63),(R Z4228 u112 112)⟩,⟨⟨Z545,(R (R Z5755 u106 106) u114 114),Z545,Z545⟩,(R u65 Z1694 65),Z3359,(R Z4616 u124 124)⟩,⟨⟨(R u1 Z817 1),Z6812,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1995 7),Z3610,(R (R (R Z4886 u12 12) u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5232 u120 120),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1165 71),Z7231,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u109 Z2440 109),Z3883⟩,⟨⟨(R u71 Z366 71),(R Z5412 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1398 28),Z7720,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u57 Z2941 57),(R Z4305 u124 124)⟩,⟨⟨Z611,(R (R Z5784 u106 106) u124 124),Z611,Z611⟩,(R Z1787 u36 36),Z3428,(R (R Z4701 u115 115) u124 124)⟩,⟨⟨(R u84 Z904 84),Z6884,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2038,Z3675,(R (R Z4934 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4975 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6926,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R Z2161 u46 46),Z3762⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z5299 u114 114),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u57 Z1244 57),Z7385,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2585 u54 54),(R Z4056 u78 78)⟩,⟨⟨Z436,(R (R Z5497 u114 114) u124 124),Z436,Z436⟩,(R u62 Z1509 62),(R u63 (R u57 Z3029 57) 63),(R Z4396 u112 112)⟩,⟨⟨(R u7 Z713 7),(R (R Z5848 u112 112) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u116 (R u100 Z1858 100) 116),Z3503,(R (R Z4778 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5023 u78 78) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,Z7046,Z1079,Z1079⟩,Z2232,Z3826⟩,⟨⟨(R u71 Z321 71),(R Z5338 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1299 28),Z7533,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2761,(R (R Z4113 u78 78) u124 124)⟩,⟨⟨(R Z515 u12 12),(R (R Z5719 u102 102) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u96 Z1640 96),Z3319,(R (R Z4568 u106 106) u114 114)⟩,⟨⟨(R u71 Z749 71),Z6730,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1931,Z3568,(R (R (R Z4857 u12 12) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5201 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z7189,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2277 100),Z3866⟩,⟨⟨(R u7 Z338 7),(R Z5385 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,Z7662,Z1378,Z1378⟩,(R (R Z2874 u115 115) u120 120),(R Z4246 u124 124)⟩,⟨⟨Z577,(R (R (R Z5768 u106 106) u112 112) u114 114),Z577,Z577⟩,(R u65 Z1701 65),Z3382,(R (R Z4655 u112 112) u115 115)⟩,⟨⟨(R u65 Z849 65),Z6857,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2010 71),Z3627,(R (R (R Z4891 u12 12) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z5265 u102 102) u120 120),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u71 Z1172 71),Z7242,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2463,(R Z3984 u12 12)⟩,⟨⟨(R u71 Z370 71),(R (R Z5457 u102 102) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),Z7783,(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32)⟩,(R (R u57 Z2948 57) u61 61),Z4316⟩,⟨⟨(R Z625 u45 45),(R (R Z5800 u112 112) u124 124),(R Z625 u45 45),(R Z625 u45 45)⟩,Z1791,Z3445,(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z935,Z6888,Z935,Z935⟩,(R Z2052 u36 36),Z3696,(R (R Z4942 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5006 u78 78) u102 102) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,Z6976,Z1044,Z1044⟩,Z2194,Z3778⟩,⟨⟨(R u7 Z304 7),(R (R Z5310 u120 120) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),Z7428,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2633,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨(R Z461 u12 12),(R Z5557 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,(R u62 Z1520 62),(R u57 Z3033 57),(R Z4414 u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5858 u114 114) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u116 (R u100 Z1863 100) 116),Z3519,(R (R Z4789 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5038 u78 78) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z7076,Z1088,Z1088⟩,Z2237,Z3830⟩,⟨⟨(R u71 Z326 71),(R Z5369 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1313,Z7599,Z1313,Z1313⟩,(R (R Z2769 u118 118) u125 125),Z4192⟩,⟨⟨Z522,(R (R (R Z5735 u102 102) u112 112) u120 120),Z522,Z522⟩,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z3326,(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z6757,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,Z1977,Z3585,(R (R (R Z4863 u12 12) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5215 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z7209,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2401,Z3875⟩,⟨⟨(R u7 Z342 7),(R Z5399 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1385,Z7675,Z1385,Z1385⟩,Z2888,Z4256⟩,⟨⟨Z585,(R (R (R Z5774 u106 106) u114 114) u115 115),Z585,Z585⟩,Z1729,Z3388,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u65 Z856 65),Z6869,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2018 71),Z3647,(R Z4921 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5271 u106 106) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1186,Z7267,Z1186,Z1186⟩,(R (R Z2478 u46 46) u64 64),(R Z3996 u12 12)⟩,⟨⟨(R u1 Z392 1),(R (R Z5462 u102 102) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1464,(R u121 Z2962 121),(R Z4342 u112 112)⟩,⟨⟨Z653,(R Z5807 u115 115),Z653,Z653⟩,(R u100 Z1846 100),Z3456,(R (R Z4735 u12 12) u78 78)⟩,⟨⟨(R Z942 u20 20),Z6893,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u57 Z2086 57),Z3712,(R (R Z4949 u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4960 u78 78) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6898,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u121 (R u109 Z2126 109) 121),Z3750⟩,⟨⟨Z247,(R Z5279 u114 114),Z247,Z247⟩,⟨(R u96 (R u84 Z1213 84) 96),Z7314,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,(R u57 Z2516 57),(R (R Z4023 u12 12) u112 112)⟩,⟨⟨(R u65 Z421 65),(R (R Z5471 u106 106) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1485,(R u62 (R u57 Z2971 57) 62),(R Z4352 u115 115)⟩,⟨⟨(R Z675 u46 46),(R (R Z5839 u112 112) u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,(R u100 Z1851 100),Z3472,(R (R (R Z4744 u12 12) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5014 u78 78) u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,Z7011,Z1070,Z1070⟩,Z2212,Z3787⟩,⟨⟨(R u7 Z314 7),(R Z5325 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),Z7474,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2735,(R (R Z4093 u78 78) u112 112)⟩,⟨⟨(R Z487 u78 78),(R (R Z5579 u115 115) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,(R Z1574 u32 32),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R u71 Z736 71),Z6029,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1894,Z3530,(R (R Z4803 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5045 u78 78) u114 114) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,Z7122,Z1114,Z1114⟩,Z2242,Z3854⟩,⟨⟨(R u71 Z331 71),(R (R Z5376 u106 106) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,Z7618,Z1341,Z1341⟩,(R u63 Z2827 63),(R Z4216 u106 106)⟩,⟨⟨Z541,(R (R (R Z5745 u102 102) u115 115) u124 124),Z541,Z541⟩,Z1680,Z3353,(R Z4602 u115 115)⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z6778,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R u7 Z1990 7),Z3606,(R (R Z4874 u12 12) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5229 u114 114),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1158 71),Z7223,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u63 Z2420 63),Z3880⟩,⟨⟨(R u71 Z363 71),(R (R Z5406 u114 114) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1390 u92 92),Z7712,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u57 Z2933 57),(R Z4288 u112 112)⟩,⟨⟨Z599,(R (R (R Z5780 u106 106) u115 115) u120 120),Z599,Z599⟩,Z1776,Z3424,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u84 Z892 84),Z6878,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2030,Z3665,(R (R Z4931 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4972 u78 78) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1008 84),Z6910,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2151,Z3758⟩,⟨⟨Z270,(R (R Z5295 u112 112) u120 120),Z270,Z270⟩,⟨Z1235,Z7364,Z1235,Z1235⟩,(R u121 Z2551 121),(R (R Z4041 u12 12) u124 124)⟩,⟨⟨(R u65 Z428 65),(R (R Z5492 u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z3020 57),(R Z4364 u124 124)⟩,⟨⟨Z705,(R (R (R Z5844 u112 112) u115 115) u120 120),Z705,Z705⟩,(R u100 Z1855 100),Z3498,(R Z4769 u12 12)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5018 u78 78) u106 106) u120 120),Z35,Z35⟩,⟨Z1076,Z7026,Z1076,Z1076⟩,Z2222,Z3805⟩,⟨⟨(R u71 Z318 71),(R Z5333 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1289 28),Z7495,(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4098 u78 78) u114 114)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5712 u102 102) u106 106) u115 115),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u96 Z1584 96),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u71 Z745 71),Z6577,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1920 u102 102),Z3547,(R (R (R Z4849 u12 12) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5194,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7167,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2254,Z3861⟩,⟨⟨(R u7 Z335 7),(R (R Z5380 u106 106) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1349 28),Z7654,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u63 Z2836 63),(R Z4230 u114 114)⟩,⟨⟨Z573,(R (R Z5756 u106 106) u115 115),Z573,Z573⟩,(R u65 Z1695 65),Z3372,(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R u1 Z823 1),Z6823,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1996 7),Z3611,(R (R (R Z4887 u12 12) u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z5233 u124 124),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1167 71),Z7232,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2452 u112 112) u127 127),Z3884⟩,⟨⟨(R u71 Z367 71),(R Z5413 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z7722,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,(R u57 Z2945 57),(R Z4306 u124 124)⟩,⟨⟨Z620,(R (R (R Z5786 u106 106) u120 120) u124 124),Z620,Z620⟩,(R Z1788 u36 36),Z3430,(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R Z915 u114 114),Z6885,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2044,Z3677,(R (R Z4935 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4976 u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6940,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R Z2162 u46 46),Z3763⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5300 u114 114) u120 120),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u57 Z1245 57),Z7387,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2586 u52 52) u54 54),(R Z4064 u78 78)⟩,⟨⟨Z440,(R (R Z5501 u115 115) u124 124),Z440,Z440⟩,(R u62 Z1510 62),(R u63 (R u57 Z3030 57) 63),(R Z4398 u114 114)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u116 (R u100 Z1860 100) 116),Z3505,(R (R Z4782 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5027 u78 78) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1081,Z7047,Z1081,Z1081⟩,Z2233,Z3827⟩,⟨⟨(R u71 Z322 71),(R (R Z5366 u102 102) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1300 28),Z7541,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2764,(R (R Z4114 u78 78) u124 124)⟩,⟨⟨(R Z517 u12 12),(R (R Z5720 u102 102) u115 115),(R Z517 u12 12),(R Z517 u12 12)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z3321,(R (R Z4570 u106 106) u115 115)⟩,⟨⟨(R u71 Z751 71),Z6742,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1937,Z3570,(R (R Z4859 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5202 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z7195,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3868⟩,⟨⟨(R u7 Z339 7),(R Z5388 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,Z7667,Z1379,Z1379⟩,(R (R Z2875 u120 120) u127 127),(R Z4247 u124 124)⟩,⟨⟨Z579,(R (R (R Z5769 u106 106) u112 112) u115 115),Z579,Z579⟩,Z1712,Z3384,(R Z4660 u112 112)⟩,⟨⟨(R u65 Z851 65),Z6863,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2012 71),Z3642,(R (R (R Z4892 u12 12) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5266 u102 102) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z7259,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2472,(R Z3986 u12 12)⟩,⟨⟨Z386,(R (R Z5458 u102 102) u114 114),Z386,Z386⟩,⟨Z1447,Z7784,Z1447,Z1447⟩,(R u121 Z2955 121),(R Z4330 u106 106)⟩,⟨⟨(R u109 Z641 109),(R (R Z5802 u114 114) u115 115),(R u109 Z641 109),(R u109 Z641 109)⟩,(R u100 Z1793 100),Z3446,(R (R Z4723 u120 120) u124 124)⟩,⟨⟨(R Z938 u20 20),Z6889,(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z2053 u36 36),Z3707,(R (R Z4945 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5008 u78 78) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,Z6978,Z1046,Z1046⟩,Z2196,Z3780⟩,⟨⟨(R u7 Z305 7),(R Z5316 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1270 121),Z7438,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2634 u52 52),(R (R Z4081 u78 78) u106 106)⟩,⟨⟨(R Z462 u12 12),(R (R Z5566 u112 112) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1553,(R u57 Z3034 57),(R Z4416 u124 124)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u116 (R u100 Z1864 100) 116),Z3521,(R (R Z4792 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5039 u78 78) u112 112) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1098 u54 54),Z7089,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2238,Z3831⟩,⟨⟨(R u71 Z327 71),(R (R Z5370 u102 102) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,Z7601,Z1322,Z1322⟩,(R (R Z2770 u118 118) u125 125),Z4194⟩,⟨⟨Z525,(R (R (R Z5738 u102 102) u114 114) u115 115),Z525,Z525⟩,Z1659,Z3327,(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R Z780 u12 12),Z6758,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u7 Z1981 7),Z3586,(R (R (R Z4865 u12 12) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5216 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z7219,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u63 Z2407 63),Z3876⟩,⟨⟨(R u7 Z343 7),(R (R Z5400 u112 112) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,Z7677,Z1386,Z1386⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4260⟩,⟨⟨(R Z593 u92 92),(R (R Z5775 u106 106) u114 114),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1730,Z3390,(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z864,Z6870,Z864,Z864⟩,(R u71 Z2019 71),Z3649,(R Z4923 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5272 u106 106) u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z7275,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4010 u12 12) u106 106)⟩,⟨⟨(R u1 Z398 1),(R (R Z5466 u106 106) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1469 u61 61),(R u121 Z2963 121),(R Z4344 u112 112)⟩,⟨⟨Z654,(R (R Z5809 u115 115) u124 124),Z654,Z654⟩,(R u116 (R u100 Z1847 100) 116),Z3458,(R (R Z4736 u12 12) u78 78)⟩,⟨⟨Z943,Z6894,Z943,Z943⟩,(R u57 Z2091 57),Z3713,(R (R Z4950 u78 78) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4964 u78 78) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1002 84),Z6900,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 (R u109 Z2128 109) 121),Z3754⟩,⟨⟨Z267,(R Z5283 u124 124),Z267,Z267⟩,⟨(R u96 (R u84 Z1219 84) 96),Z7326,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R u57 Z2518 57),(R (R Z4026 u12 12) u114 114)⟩,⟨⟨(R u65 Z422 65),(R Z5476 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1487,(R u62 (R u57 Z2972 57) 62),Z4356⟩,⟨⟨(R Z676 u46 46),(R (R (R Z5840 u112 112) u114 114) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,(R u116 (R u100 Z1852 100) 116),Z3473,(R (R (R Z4745 u12 12) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5015 u78 78) u106 106) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,Z7016,Z1072,Z1072⟩,Z2213,Z3789⟩,⟨⟨(R u7 Z315 7),(R Z5329 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1279 121),Z7476,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4094 u78 78) u112 112)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5582 u124 124),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u96 Z1580 96),(R u63 Z3231 63),(R (R Z4548 u102 102) u124 124)⟩,⟨⟨(R u71 Z739 71),Z6077,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1897 u45 45),Z3531,(R (R Z4806 u12 12) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5049 u78 78) u115 115) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),Z7139,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2243,Z3858⟩,⟨⟨(R u71 Z332 71),(R (R Z5377 u106 106) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1343 28),Z7619,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u63 Z2830 63),Z4218⟩,⟨⟨Z543,(R (R Z5748 u102 102) u124 124),Z543,Z543⟩,(R u65 Z1689 65),Z3355,(R Z4610 u120 120)⟩,⟨⟨Z811,Z6787,Z811,Z811⟩,(R u7 Z1992 7),Z3608,(R (R (R Z4883 u12 12) u112 112) u114 114)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5230 u115 115),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1161 71),Z7224,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2423 u45 45),Z3881⟩,⟨⟨(R u71 Z364 71),(R Z5408 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1391 u92 92),Z7718,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2939 57),(R Z4291 u114 114)⟩,⟨⟨Z602,(R (R (R Z5781 u106 106) u115 115) u124 124),Z602,Z602⟩,Z1777,Z3425,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u84 Z901 84),Z6880,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2032,Z3670,(R (R Z4932 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4973 u78 78) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6911,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R Z2157 u46 46),Z3759⟩,⟨⟨Z285,(R (R Z5296 u112 112) u124 124),Z285,Z285⟩,⟨(R u57 Z1239 57),Z7377,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4042 u12 12) u124 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z5494 u114 114) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z3021 57),(R Z4382 u106 106)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5845 u112 112) u115 115) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u116 (R u100 Z1856 100) 116),Z3500,(R (R Z4774 u12 12) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5019 u78 78) u106 106) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,Z7033,Z1077,Z1077⟩,Z2224,Z3806⟩,⟨⟨(R u71 Z319 71),(R Z5334 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1290 28),Z7506,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2757,(R (R Z4102 u78 78) u115 115)⟩,⟨⟨Z493,(R (R (R Z5714 u102 102) u106 106) u120 120),Z493,Z493⟩,(R u96 Z1585 96),Z3317,(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R u71 Z746 71),Z6713,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1925,Z3550,(R (R (R Z4852 u12 12) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5197 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,Z7181,Z1129,Z1129⟩,(R (R Z2264 u12 12) u36 36),Z3862⟩,⟨⟨(R u7 Z336 7),(R Z5383 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1350 28),Z7659,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z4231 u114 114)⟩,⟨⟨Z574,(R (R Z5758 u106 106) u120 120),Z574,Z574⟩,(R u65 Z1698 65),Z3373,(R (R Z4652 u112 112) u114 114)⟩,⟨⟨(R u65 Z840 65),Z6833,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1997 7),Z3613,(R (R (R Z4889 u12 12) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5258 u102 102) u106 106),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u71 Z1169 71),Z7233,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2459,Z3885⟩,⟨⟨(R u71 Z368 71),(R (R Z5415 u120 120) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z7770,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,(R u57 Z2946 57),(R Z4307 u124 124)⟩,⟨⟨(R Z621 u45 45),(R (R Z5796 u112 112) u114 114),(R Z621 u45 45),(R Z621 u45 45)⟩,(R Z1789 u36 36),Z3441,(R (R Z4703 u115 115) u124 124)⟩,⟨⟨Z917,Z6886,Z917,Z917⟩,Z2045,Z3689,(R Z4938 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4977 u78 78) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z6953,Z1023,Z1023⟩,Z2189,Z3775⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5301 u114 114) u124 124),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u57 Z1248 57),Z7405,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2629,(R Z4068 u78 78)⟩,⟨⟨Z450,(R (R Z5506 u120 120) u124 124),Z450,Z450⟩,(R u62 Z1518 62),(R u63 (R u57 Z3031 57) 63),(R Z4400 u114 114)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u116 (R u100 Z1861 100) 116),Z3506,(R Z4785 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5036 u78 78) u112 112) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,Z7050,Z1082,Z1082⟩,Z2234,Z3828⟩,⟨⟨(R u71 Z324 71),(R (R Z5367 u102 102) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1302 28),Z7572,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4115 u78 78) u124 124)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5732 u102 102) u112 112) u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z3322,(R (R Z4571 u106 106) u115 115)⟩,⟨⟨Z758,Z6743,Z758,Z758⟩,(R (R Z1948 u46 46) u54 54),Z3582,(R (R (R Z4861 u12 12) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5206 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z7196,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u109 Z2336 109),Z3873⟩,⟨⟨(R u7 Z340 7),(R (R Z5397 u112 112) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,Z7673,Z1381,Z1381⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4248 u124 124)⟩,⟨⟨Z581,(R (R (R Z5771 u106 106) u112 112) u120 120),Z581,Z581⟩,Z1717,Z3385,(R (R Z4662 u112 112) u120 120)⟩,⟨⟨(R u65 Z853 65),Z6866,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2013 71),Z3644,(R (R (R Z4896 u12 12) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5268 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z7261,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2475 u46 46) u64 64),(R Z3988 u12 12)⟩,⟨⟨Z387,(R (R Z5459 u102 102) u115 115),Z387,Z387⟩,⟨Z1455,Z7827,Z1455,Z1455⟩,(R u121 Z2956 121),(R Z4332 u106 106)⟩,⟨⟨(R u109 Z644 109),(R (R Z5804 u114 114) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,(R Z1817 u115 115),Z3447,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R Z940 u20 20),Z6890,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2055 u36 36),Z3708,(R (R Z4946 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5009 u78 78) u102 102) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1047,Z6986,Z1047,Z1047⟩,Z2198,Z3782⟩,⟨⟨(R u7 Z306 7),(R Z5317 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1271 121),Z7455,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2635 u52 52),(R (R Z4082 u78 78) u106 106)⟩,⟨⟨(R Z464 u12 12),(R (R Z5570 u112 112) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,(R u63 Z1566 63),(R u121 Z3060 121),(R (R Z4528 u102 102) u112 112)⟩,⟨⟨(R u7 Z723 7),(R (R Z5864 u115 115) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1866 100),Z3522,(R (R Z4793 u12 12) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5040 u78 78) u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u54 54),Z7101,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2239,Z3833⟩,⟨⟨(R u71 Z328 71),(R (R Z5371 u102 102) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z7606,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R Z2771 u125 125),Z4196⟩,⟨⟨Z529,(R (R (R Z5740 u102 102) u114 114) u120 120),Z529,Z529⟩,(R u1 Z1663 1),Z3335,(R Z4594 u112 112)⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z6761,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,(R u7 Z1984 7),Z3589,(R (R (R Z4866 u12 12) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5220 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z7220,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u63 Z2409 63),Z3877⟩,⟨⟨(R u7 Z344 7),(R (R Z5401 u112 112) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1387,Z7699,Z1387,Z1387⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4269 u102 102)⟩,⟨⟨(R Z596 u92 92),(R (R (R Z5776 u106 106) u114 114) u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1732,Z3412,(R (R Z4674 u114 114) u115 115)⟩,⟨⟨Z882,Z6871,Z882,Z882⟩,(R u71 Z2021 71),Z3651,(R (R Z4926 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5274 u106 106) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1205 u20 20),Z7278,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2507,(R Z4014 u12 12)⟩,⟨⟨(R u1 Z402 1),(R (R Z5467 u106 106) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1470 u61 61),(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4346 u114 114)⟩,⟨⟨Z655,(R Z5812 u124 124),Z655,Z655⟩,(R u100 Z1848 100),Z3469,(R (R Z4737 u12 12) u78 78)⟩,⟨⟨(R u84 Z948 84),Z6895,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u121 (R u109 Z2121 109) 121),Z3716,(R (R Z4955 u78 78) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21737 ok21737)
