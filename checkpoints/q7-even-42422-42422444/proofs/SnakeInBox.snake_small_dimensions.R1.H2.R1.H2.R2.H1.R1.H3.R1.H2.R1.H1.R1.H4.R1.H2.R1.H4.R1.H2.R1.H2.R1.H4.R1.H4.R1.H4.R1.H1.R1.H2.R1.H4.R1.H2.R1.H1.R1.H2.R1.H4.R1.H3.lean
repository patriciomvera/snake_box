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
private def s23348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116556286296071) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 116556286443604) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 7453376415266868084784) (lf 44535388921869) (lf 44535388921869)) (lf 16577642678)) (node (node (lf 1663115) (lf 8633913981795782049820) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 7453205256490795139080) (lf 792728653582860428) (lf 792728653582860428)) (lf 1728659) (lf 3195179)) (node (node (lf 12013707411) (lf 963864886311043116) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 7453376395475658784780) (lf 105015642841239) (lf 105015642841239)) (lf 15101305037) (lf 3408231)) (node (node (lf 10671579283) (lf 837769593765707830) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 7969885235038023893014) (lf 14161584323) (lf 14161584323)) (lf 131407411765419) (lf 94567060521004))) (node (node (node (lf 1204359) (lf 123154362990688) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 1053965466160939104) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707800064226900869260) (lf 8781623070961850581072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162371)) (node (node (lf 253969) (lf 1008892085149630492) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 7453277314084833198088) (lf 11879702695) (lf 11879702695)) (lf 48934106488855) (lf 3178809)) (node (node (lf 117110136283283) (lf 8633895980591412068404) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 7453223277486374420500) (lf 34638576050203) (lf 34638576050203)) (lf 14967038111) (lf 3252619)) (node (node (lf 86322065875085) (lf 1008906379606097974) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 8191264180520473935898) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584210991) (lf 1008905281906409524))) (node (node (node (lf 4630618117) (lf 6641602571436743295004) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1103492970520854566) (lf 1400875) (lf 1400875)) (lf 14027448519) (lf 3293453)) (node (node (lf 1695879) (lf 7822230229749414133804) (lf 1695879) (lf 1695879)) (node (lf 1450157) (lf 6124985642184786214924) (lf 1450157) (lf 1450157)) (lf 9076770979996205891734) (lf 3227975)) (node (node (lf 963857191810515078) (lf 918833286875807796) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124061) (lf 7674539171474529533974) (lf 4094124061) (lf 4094124061)) (lf 9445746397716005191888) (lf 3359103)) (node (node (lf 6375596059) (lf 1008908579166224442) (lf 6375596059) (lf 6375596059)) (node (lf 14027382921) (lf 7453250307880231714852) (lf 14027382921) (lf 14027382921)) (lf 974931) (lf 954863185621057590))) (node (node (node (lf 581639) (lf 810733701544968220) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 6051207670890045292552) (lf 1417261) (lf 1417261)) (lf 14027448525) (lf 3375389)) (node (node (lf 9731940489) (lf 8264979109117012951084) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7674521151578461880332) (lf 1482805) (lf 1482805)) (lf 15101272279) (lf 3162463)) (node (node (lf 270345) (lf 963869284357554228) (lf 270345) (lf 270345)) (node (lf 12819292319) (lf 8191102048734865047574) (lf 12819292319) (lf 12819292319)) (lf 13134604253569890156580) (lf 1008892087766876188)) (node (node (lf 6509830173) (lf 1053954470507790412) (lf 6509830173) (lf 6509830173)) (node (lf 12175202411205714526218) (lf 7969903258232626429990) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 991349) (lf 1008918476045942860)))) (node (node (node (node (lf 548869) (lf 1008923973335646294) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1008923970986836054) (lf 55528894341157) (lf 55528894341157)) (node (lf 12248998395249496195084) (lf 8781560002974881234992) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2105581)) (node (node (lf 80999653353768227677749252) (lf 8633995046589074866204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 7231862342004387381256) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12544308436063486623764) (lf 3457325)) (node (node (lf 14161207443) (lf 1053936877919043628) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 5903633724897170210836) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832738461) (lf 3391851)) (node (node (lf 1286173) (lf 8265096208204882935862) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 8191327228716233981974) (lf 15235375299) (lf 15235375299)) (lf 1071986469458493610) (lf 94567329103916))) (node (node (node (lf 1335435) (lf 8053882887) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 128650914381924) (lf 819750800901554310) (lf 819750800901554310)) (lf 1695823) (lf 3252619)) (node (node (lf 647215) (lf 85768752889884) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 8191246156226359771144) (lf 12819226795) (lf 12819226795)) (lf 122610110881991) (lf 3522875)) (node (node (lf 117110136283269) (lf 7822257255745224917044) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455803985946) (lf 7453277320681902964756) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53332689952801) (lf 3449251)) (node (node (lf 121506572181645) (lf 100063612010550) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 7453277327278972731424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407344681134) (lf 98965375451188))) (node (node (node (lf 9463472261) (lf 7822194192156302082076) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 5460866824533992112136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14966972619) (lf 3260687)) (node (node (lf 7600842271574581133446) (lf 810742497772208172) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691421747) (lf 7231790286609372577804) (lf 3691421747) (lf 3691421747)) (lf 53332287348821) (lf 3195211)) (node (node (lf 188437) (lf 7896161325630509187124) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 7305631311597431685142) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3473791)) (node (node (lf 10805829787) (lf 102262635282490) (lf 10805829787) (lf 10805829787)) (node (lf 14564335813) (lf 7453340379872779288612) (lf 14564335813) (lf 14564335813)) (lf 679987) (lf 1008906381149601846))) (node (node (node (lf 1630343) (lf 810733702887145500) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 7305586267904576503816) (lf 33538124898341) (lf 33538124898341)) (lf 15101206673) (lf 3522845)) (node (node (lf 10805715081) (lf 837764096207568940) (lf 10805715081) (lf 10805715081)) (node (lf 3557072917) (lf 6051252709085342334988) (lf 3557072917) (lf 3557072917)) (lf 14967005387) (lf 3408225)) (node (node (lf 10330573015638220111880) (lf 1008905280094470196) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 17248542881) (lf 7453250300183650320406) (lf 17248542881) (lf 17248542881)) (lf 65427854647335) (lf 1053928081825431559)) (node (node (lf 15100813471) (lf 963886875201421396) (lf 15100813471) (lf 15100813471)) (node (lf 13893214411) (lf 7453340383171314171946) (lf 13893214411) (lf 13893214411)) (lf 2007253) (lf 112158239719431)))) (node (node (node (node (lf 286739) (lf 117656804786262) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 117655798071382) (lf 12148056227) (lf 12148056227)) (node (lf 130306155323595) (lf 7969903271426765963326) (lf 130306155323595) (lf 130306155323595)) (lf 1941725)) (node (node (lf 112711552868493) (lf 954848889621086236) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 7010510420318724866056) (lf 4228259887) (lf 4228259887)) (lf 9003002018649834406084) (lf 3244337)) (node (node (lf 1220629) (lf 1053936878858616876) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 6051225691885624573972) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510338079) (lf 3285391)) (node (node (lf 18143888187405) (lf 954863184614424630) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918561476612) (lf 7453223280784909303834) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 15906726061) (lf 918833285130780683))) (node (node (node (lf 1597603) (lf 7517028363) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 128650914431082) (lf 11879637129) (lf 11879637129)) (lf 7449747535) (lf 3482023)) (node (node (lf 1302673) (lf 1053928081826037788) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 8191264170624869285896) (lf 16040583343) (lf 16040583343)) (lf 135804250415255) (lf 3309887)) (node (node (lf 954862087049461892) (lf 837768493582991412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911211163) (lf 7453367392674450538516) (lf 105015911211163) (lf 105015911211163)) (lf 1585320401054597152) (lf 3219847)) (node (node (lf 990878240020267148) (lf 100063612108854) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036163) (lf 7453376406470775062560) (lf 14430036163) (lf 14430036163)) (lf 62129856716849) (lf 1053941277911760948))) (node (node (node (lf 13221601413) (lf 774704905331245084) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 5903624711100845686792) (lf 129204227498147) (lf 129204227498147)) (lf 16040845519) (lf 3293463)) (node (node (lf 3288473613) (lf 7822239236948668891180) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 7969660049559096819724) (lf 12550840499) (lf 12550840499)) (lf 6510288983) (lf 3457357)) (node (node (lf 188425) (lf 8634031088580233429044) (lf 188425) (lf 188425)) (node (lf 4228341791) (lf 6125057705276382412822) (lf 4228341791) (lf 4228341791)) (lf 6778806307) (lf 774704900767711239)) (node (node (lf 10671579287) (lf 954875279242330188) (lf 10671579287) (lf 10671579287)) (node (lf 14564237449) (lf 7453250308979743342630) (lf 14564237449) (lf 14564237449)) (lf 2007219) (lf 100064887095350))) (node (node (node (lf 1138699) (lf 8633895967397272535068) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 8191029983444245594120) (lf 26941055082509) (lf 26941055082509)) (lf 14430150867) (lf 3227941)) (node (node (lf 14027071633) (lf 7896161321232462676012) (lf 14027071633) (lf 14027071633)) (node (lf 134152566751380) (lf 7453232280287582666764) (lf 134152566751380) (lf 134152566751380)) (lf 122060556288154) (lf 3539297)) (node (node (lf 85231410240267290920763402) (lf 98963563511860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17181425824) (lf 7231979443291280621590) (lf 17181425824) (lf 17181425824)) (lf 61030076604459) (lf 810742494416699399)) (node (node (lf 1008894837821505680) (lf 1008922871475208276) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15772262603) (lf 7453376411968333201450) (lf 15772262603) (lf 15772262603)) (lf 8121147495) (lf 963886877818667092)))) (node (node (node (node (lf 1138821) (lf 123154362843232) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 123153356193888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130306155323533) (lf 8781623065464292442182) (lf 130306155323533) (lf 130306155323533)) (lf 210014640652350)) (node (node (lf 112711552966797) (lf 954848890963263516) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468971) (lf 7674593206973476683784) (lf 7449468971) (lf 7449468971)) (lf 9003002018649834291348) (lf 3424565)) (node (node (lf 5704687637) (lf 7822239241346715402292) (lf 5704687637) (lf 5704687637)) (node (lf 991285) (lf 7969714097152671875092) (lf 991285) (lf 991285)) (lf 15101321375) (lf 3457393)) (node (node (lf 10478020865789331144716) (lf 963870383869182006) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14295867589) (lf 7453340374375221149722) (lf 14295867589) (lf 14295867589)) (lf 62129856929895) (lf 963869285364187188))) (node (node (node (lf 2483101701) (lf 128651921129578) (lf 2483101701) (lf 2483101701)) (node (lf 1450149) (lf 1103466580496564236) (lf 1450149) (lf 1450149)) (lf 6375989319) (lf 3227913)) (node (node (lf 1433739) (lf 85769960947740) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126800) (lf 5534689831825006821388) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 135804653068439) (lf 3195205)) (node (node (lf 84023517546408279781031942) (lf 7822338320538517733428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 8781623037976501747732) (lf 102816283967642) (lf 102816283967642)) (lf 123709890961569) (lf 3441021)) (node (node (lf 4228128799) (lf 8265105217603160948794) (lf 4228128799) (lf 4228128799)) (node (lf 14564253893) (lf 8781559994178788212768) (lf 14564253893) (lf 14564253893)) (lf 202317723467824) (lf 98964099989515))) (node (node (node (lf 7231862348606289805445) (lf 7527082315773431414812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 7674512142180183867400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 62128917192781) (lf 3244315)) (node (node (lf 5435957257) (lf 8633895976193365557292) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 6124994649384040972300) (lf 12282388643) (lf 12282388643)) (lf 8120901717) (lf 3342673)) (node (node (lf 270357) (lf 963869283015376948) (lf 270357) (lf 270357)) (node (lf 12819325111) (lf 7305658333195195957270) (lf 12819325111) (lf 12819325111)) (lf 128658095751330) (lf 837755296490422279)) (node (node (lf 14966579351) (lf 112157031956556) (lf 14966579351) (lf 14966579351)) (node (lf 1712265) (lf 7453367402570055188518) (lf 1712265) (lf 1712265)) (lf 1859795) (lf 102263641915450))) (node (node (node (lf 614411) (lf 7822257242551085383708) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 6125039683181291503624) (lf 97318390292645) (lf 97318390292645)) (lf 1761491) (lf 3260711)) (node (node (lf 1812111379) (lf 954857686519414828) (lf 1812111379) (lf 1812111379)) (node (lf 4228309031) (lf 7969786150348663422988) (lf 4228309031) (lf 4228309031)) (lf 1810645) (lf 3457381)) (node (node (lf 10671595675) (lf 98964100399156) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 7969849206241004863510) (lf 5033730115) (lf 5033730115)) (lf 1630361895557480490) (lf 819749699241558060)) (node (node (lf 11476967587) (lf 116555078467668) (lf 11476967587) (lf 11476967587)) (node (lf 15772246211) (lf 8781623050071129653290) (lf 15772246211) (lf 15772246211)) (lf 974935) (lf 116557561495636))))) (node (node (node (node (node (lf 90117) (lf 116557293224020) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 1053958868554301524) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 7674755358550294872112) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988264583256)) (node (node (lf 1155085) (lf 837755300114546716) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 7674566185375712411656) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1744981) (lf 3244331)) (node (node (lf 14161191059) (lf 1008900881242652716) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 7674755338759085572108) (lf 105015642742935) (lf 105015642742935)) (lf 15101304989) (lf 3424615)) (node (node (lf 12550660251) (lf 918834386387435574) (lf 12550660251) (lf 12550660251)) (node (lf 15235326147) (lf 8781541974282720559126) (lf 15235326147) (lf 15235326147)) (lf 129207851638955) (lf 94564845453323))) (node (node (node (lf 1335431) (lf 123154631426144) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 123153356292192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8707854109071898132620) (lf 3187075)) (node (node (lf 647185) (lf 1008892085283848220) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 7453340364479616499720) (lf 12819243183) (lf 12819243183)) (lf 52232641470535) (lf 3277113)) (node (node (lf 99516339626117) (lf 819754095744565300) (lf 99516339626117) (lf 99516339626117)) (node (lf 32439015923739) (lf 8781388850795878055956) (lf 32439015923739) (lf 32439015923739)) (lf 1008928926440472734) (lf 3375481)) (node (node (lf 88521223348365) (lf 1008906380142968886) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 7453223284083444187168) (lf 1630279) (lf 1630279)) (lf 7449960551) (lf 98962757812231))) (node (node (node (lf 2483200005) (lf 6715389547731715719196) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 1103492970789290026) (lf 58827831877675) (lf 58827831877675)) (lf 14966989007) (lf 3162383)) (node (node (lf 1433759) (lf 7896017206044386557996) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 6272559594774731063308) (lf 11879686289) (lf 11879686289)) (lf 9076798002144061472918) (lf 3293511)) (node (node (lf 963870385950048390) (lf 8633995059783214399540) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 6051252714582900473878) (lf 4094074925) (lf 4094074925)) (lf 9445746397716005191840) (lf 3383707)) (node (node (lf 4228112407) (lf 1053944574500438074) (lf 4228112407) (lf 4228112407)) (node (lf 1777863) (lf 7969759141945038684196) (lf 1777863) (lf 1777863)) (lf 974899) (lf 954863185889493046))) (node (node (node (lf 1122439) (lf 810733701679185948) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 6124994647185017716744) (lf 26941055131685) (lf 26941055131685)) (lf 15101206735) (lf 3391773)) (node (node (lf 10805715085) (lf 837764095402262572) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834789) (lf 7969669056758351577100) (lf 33538661834789) (lf 33538661834789)) (lf 15101272277) (lf 3277151)) (node (node (lf 5972959241) (lf 1008905279289163828) (lf 5972959241) (lf 5972959241)) (node (lf 860289795624386718) (lf 8781397859094644441110) (lf 860289795624386718) (lf 860289795624386718)) (lf 1603345245796859940) (lf 85770967482396)) (node (node (lf 6509830161) (lf 1053954471044661324) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 8191264187117543702566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958565) (lf 112159246549068)))) (node (node (node (node (lf 548871) (lf 117656804687958) (lf 548871) (lf 548871)) (node (lf 55528357404677) (lf 1008923972329013334) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495239061920104460) (lf 8781623053369664536624) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 2105565)) (node (node (lf 81000834017446539126980612) (lf 918820093407363100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7305649318299359805448) (lf 1433647) (lf 1433647)) (lf 12544308436063486509076) (lf 3522861)) (node (node (lf 12013756563) (lf 94565517000748) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 7453160227091591118868) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1826911) (lf 3441003)) (node (node (lf 18143888236565) (lf 954863183406465078) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 8781623039076013375510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1062978719843958954) (lf 819754097288069172))) (node (node (node (lf 1597579) (lf 9060679780) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 8053981284) (lf 11879637157) (lf 11879637157)) (lf 5436465227) (lf 3293443)) (node (node (lf 81605370723245044590002182) (lf 1053928081826021404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 8781541966586139164680) (lf 16040452267) (lf 16040452267)) (lf 135804653084887) (lf 3211583)) (node (node (lf 810733704834072708) (lf 7896044232040197341236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11584825526706189451290) (lf 8781442893991406600212) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1585320401457315920) (lf 3473785)) (node (node (lf 720662262378037388) (lf 1053942375477198902) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854511622) (lf 7453340377673756033056) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407344681134) (lf 98962892029959))) (node (node (node (lf 10000343173) (lf 774704904525938716) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 6124949611188743929864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 16040714443) (lf 3293455)) (node (node (lf 1187857) (lf 8633886968994110799916) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 7305577262904345001996) (lf 3959857203) (lf 3959857203)) (lf 66526426882133) (lf 3244363)) (node (node (lf 2214780937) (lf 8265096207105371308084) (lf 2214780937) (lf 2214780937)) (node (lf 34638576148511) (lf 7453205264187376533526) (lf 34638576148511) (lf 34638576148511)) (lf 6913040483) (lf 3506559)) (node (node (lf 10805829783) (lf 1053944575440011322) (lf 10805829783) (lf 10805829783)) (node (lf 1712325) (lf 7674728330355460833316) (lf 1712325) (lf 1712325)) (lf 13651122103079349665842) (lf 1008906381418037302))) (node (node (node (lf 1188959098322862084) (lf 6863008536317934354460) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 7453160220494521352200) (lf 24741897609229) (lf 24741897609229)) (lf 1008921229322190992) (lf 3211553)) (node (node (lf 11879456905) (lf 837764096744439852) (lf 11879456905) (lf 11879456905)) (node (lf 93091568025196665124454420) (lf 7453205258689818394636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14966939803) (lf 3440993)) (node (node (lf 1269787) (lf 1008905280631341108) (lf 1269787) (lf 1269787)) (node (lf 17248428193) (lf 7674611229068567592982) (lf 17248428193) (lf 17248428193)) (lf 13208400242012121219142) (lf 85770967580700)) (node (node (lf 10805813393) (lf 963886875335639124) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 8781505956480817807402) (lf 129206509478091) (lf 129206509478091)) (lf 2007221) (lf 112158239719435)))) (node (node (node (node (lf 548899) (lf 117656804851798) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 1053959968602800214) (lf 12148121765) (lf 12148121765)) (node (lf 130305886871749) (lf 8191264200311683235902) (lf 130305886871749) (lf 130305886871749)) (lf 140753864851676)) (node (node (lf 95118293049477) (lf 954848889755303964) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 7231871349203642138632) (lf 7449485359) (lf 7449485359)) (lf 9003002018649834406036) (lf 3309873)) (node (node (lf 3556941843) (lf 94566053969964) (lf 3556941843) (lf 3556941843)) (node (lf 450613) (lf 7453178241490100633620) (lf 450613) (lf 450613)) (lf 12913153249393488019486) (lf 3375473)) (node (node (lf 33537319477269) (lf 8265105215404137693238) (lf 33537319477269) (lf 33537319477269)) (node (lf 13758931139) (lf 7453232287984164061210) (lf 13758931139) (lf 13758931139)) (lf 15906480301) (lf 954862082686615559))) (node (node (node (lf 7158066364012550996100) (lf 9060679782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450151) (lf 1103492968507588616) (lf 1450151) (lf 1450151)) (lf 5302214727) (lf 3514795)) (node (node (lf 1433745) (lf 85769960865820) (lf 1433745) (lf 1433745)) (node (lf 8781505959783715651750) (lf 8781559980984648679432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122609976631495) (lf 3350935)) (node (node (lf 954862087519248516) (lf 8633913994989921583156) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104466155454634) (lf 8781541973183208931348) (lf 104466155454634) (lf 104466155454634)) (lf 123710025212065) (lf 3375485)) (node (node (lf 990879889489035404) (lf 918836586618650682) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14430101703) (lf 7674755349754201849888) (lf 14430101703) (lf 14430101703)) (lf 202317723713616) (lf 1053941278180196404))) (node (node (node (lf 11074183301) (lf 774704905868115996) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 6051198663690790535176) (lf 129205167038635) (lf 129205167038635)) (lf 1712209) (lf 3490073)) (node (node (lf 5435957261) (lf 7896026213243641315372) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 8191020978444014092300) (lf 12148170915) (lf 12148170915)) (lf 8120901719) (lf 3490125)) (node (node (lf 5972877321) (lf 954862084565925940) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 7010501420816051503126) (lf 4228309039) (lf 4228309039)) (lf 7181492323) (lf 774704900767711243)) (node (node (lf 12819095707) (lf 963882477154910284) (lf 12819095707) (lf 12819095707)) (node (lf 1613961) (lf 7453277330577507614758) (lf 1613961) (lf 1613961)) (lf 2023651) (lf 100064618741814))) (node (node (node (lf 106507) (lf 819740901605031964) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 8781325793804024987656) (lf 33538393350157) (lf 33538393350157)) (lf 1745107) (lf 3162407)) (node (node (lf 14027202705) (lf 8265096202707324796972) (lf 14027202705) (lf 14027202705)) (node (lf 1098977826827436180) (lf 7453250294686092181516) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 120960373571738) (lf 3375461)) (node (node (lf 10404098780955983101962) (lf 98964100382772) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140750240481440) (lf 7305766419586253045782) (lf 140750240481440) (lf 140750240481440)) (lf 1630363545429098570) (lf 810742499986800684)) (node (node (lf 2617548835) (lf 1008922871609426004) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 7674755355251759988778) (lf 13893198019) (lf 13893198019)) (lf 8121147479) (lf 1008922873824018516)))) (node (node (node (node (lf 1204357) (lf 123152148201483) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 123152819339360) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 8781650087062056714310) (lf 130305886822541) (lf 130305886822541)) (lf 210014640521278)) (node (node (lf 6346382602072256233604) (lf 8265105201110486532124) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 8781397851398063046664) (lf 4228243495) (lf 4228243495)) (lf 1761367) (lf 3473717)) (node (node (lf 46732801187861) (lf 8264961099116549947444) (lf 46732801187861) (lf 46732801187861)) (node (lf 171531867439156) (lf 6272631656766815633428) (lf 171531867439156) (lf 171531867439156)) (lf 123710025162959) (lf 3482023)) (node (node (lf 10478020867438799912972) (lf 1008906378800791606) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13758931077) (lf 7453376403172240179226) (lf 13758931077) (lf 13758931077)) (lf 7584211051) (lf 1008905279020367879))) (node (node (node (lf 4630585349) (lf 128652189565034) (lf 4630585349) (lf 4630585349)) (node (lf 1351817) (lf 1103492969312894996) (lf 1351817) (lf 1351817)) (lf 7449731143) (lf 3293449)) (node (node (lf 1695883) (lf 6715425585324827770924) (lf 1695883) (lf 1695883)) (node (lf 1369155862660497424) (lf 5682263784414951669772) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 9076798002144061571270) (lf 3227973)) (node (node (lf 118209782145171) (lf 7896125296833490157620) (lf 118209782145171) (lf 118209782145171)) (node (lf 855786745484361882) (lf 7231817313704694988822) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709890896033) (lf 3473789)) (node (node (lf 6375612447) (lf 1008908577824047162) (lf 6375612447) (lf 6375612447)) (node (lf 1630405) (lf 8191327234213792120864) (lf 1630405) (lf 1630405)) (lf 974965) (lf 98965375615028))) (node (node (node (lf 73735) (lf 7822230220953321111580) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 7969660047360073564168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12396644407632502292496) (lf 3277083)) (node (node (lf 3288604689) (lf 819749697698054188) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 6272568601973985820684) (lf 12282388627) (lf 12282388627)) (lf 8120967257) (lf 3391829)) (node (node (lf 172041) (lf 963869283149594676) (lf 172041) (lf 172041)) (node (lf 12819325103) (lf 7453232285785140805654) (lf 12819325103) (lf 12819325103)) (lf 55531981545509) (lf 918820090991050759)) (node (node (lf 14966841503) (lf 112158239916108) (lf 14966841503) (lf 14966841503)) (node (lf 1777801) (lf 7674728331454972461094) (lf 1777801) (lf 1777801)) (lf 1859763) (lf 102261426962443))) (node (node (node (lf 1155211) (lf 8264979100320919928860) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 6272613635771236352008) (lf 97318390243469) (lf 97318390243469)) (lf 14430134467) (lf 3309863)) (node (node (lf 1812127763) (lf 954857687056285740) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 7231979437793722482700) (lf 4228309015) (lf 4228309015)) (lf 1810637) (lf 3506533)) (node (node (lf 102814874558611) (lf 1053941276368257076) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 8781505945485701529622) (lf 5033746499) (lf 5033746499)) (lf 131407546245347) (lf 819749699509993516)) (node (node (lf 12013838499) (lf 116555749556308) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 7453340386469849055280) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 974903) (lf 116557293076564))))) (node (node (node (node (node (lf 155653) (lf 116556286296075) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1053958869091172436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 7969903263730184568880) (lf 44535388872717) (lf 44535388872717)) (lf 25502318652)) (node (node (lf 24740957888517) (lf 837755300651417628) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062946280693907596) (lf 7969714090555602108424) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 46734814781461) (lf 3260715)) (node (node (lf 10403111059) (lf 1008900882047959084) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 7969903243938975268876) (lf 135802505322647) (lf 135802505322647)) (lf 14832804045) (lf 3457383)) (node (node (lf 12550627475) (lf 918834387595395126) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 7674755344256643710998) (lf 13624729795) (lf 13624729795)) (lf 1071986469458690250) (lf 94567060602924))) (node (node (node (lf 1597575) (lf 6845923339) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 8053899364) (lf 12282290339) (lf 12282290339)) (lf 8707854107422429315212) (lf 3195139)) (node (node (lf 385035) (lf 1008892085954936860) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 7969849198544423469064) (lf 16040468655) (lf 16040468655)) (lf 52232641372183) (lf 3359035)) (node (node (lf 117108525670533) (lf 819754096281436212) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455804051498) (lf 7453232284685629177876) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1843297) (lf 3408249)) (node (node (lf 121506840682645) (lf 100062404050998) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990211) (lf 7453232291282698944544) (lf 47834057990211) (lf 47834057990211)) (lf 16040935630) (lf 98965107015732))) (node (node (node (lf 4630683653) (lf 6862963500321660567580) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1103492971191943216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16040730831) (lf 3211535)) (node (node (lf 1695903) (lf 8264952087519248678956) (lf 1695903) (lf 1695903)) (node (lf 1450129) (lf 6493920523659648335884) (lf 1450129) (lf 1450129)) (lf 9076798001593970114710) (lf 3342663)) (node (node (lf 963870386419851398) (lf 918833287546896436) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074909) (lf 6125039690877872898070) (lf 4094074909) (lf 4094074909)) (lf 9445746397716005126304) (lf 3408255)) (node (node (lf 6375596055) (lf 102262098395194) (lf 6375596055) (lf 6375596055)) (node (lf 14564253833) (lf 7453277329477995986980) (lf 14564253833) (lf 14564253833)) (lf 811091) (lf 963870384875814966))) (node (node (node (lf 1237127) (lf 8633886960198017777692) (lf 1237127) (lf 1237127)) (node (lf 33538393350187) (lf 7010438362724686807048) (lf 33538393350187) (lf 33538393350187)) (lf 15101206733) (lf 3473693)) (node (node (lf 11879456909) (lf 837764095536480300) (lf 11879456909) (lf 11879456909)) (node (lf 4094074917) (lf 6051225687487578062860) (lf 4094074917) (lf 4094074917)) (lf 123159866687700) (lf 3318163)) (node (node (lf 729121) (lf 1008905279423381556) (lf 729121) (lf 729121)) (node (lf 12819243169) (lf 7231889371298733047830) (lf 12819243169) (lf 12819243169)) (lf 56631493189671) (lf 85770967498780)) (node (node (lf 10625756950164884652048) (lf 112158240014412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175328513094859710474) (lf 7453277332776530870314) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 958549) (lf 112159246565452)))) (node (node (node (node (lf 286731) (lf 117656804704342) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 117655798054998) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495237412451287052) (lf 7453376422963449479230) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007277)) (node (node (lf 95118293082253) (lf 7896161312436369653788) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 7453223270889304653832) (lf 3288719403) (lf 3288719403)) (lf 121510599237781) (lf 3178801)) (node (node (lf 14161240211) (lf 94566053871660) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161174) (lf 7674521155976508391444) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6510338135) (lf 3457387)) (node (node (lf 18143888236557) (lf 8634031089679745056822) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 6051252716781923729434) (lf 1613893) (lf 1613893)) (lf 1071985919098699946) (lf 837768496066019380))) (node (node (node (lf 1335443) (lf 9329115236) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 128650914381926) (lf 11208532105) (lf 11208532105)) (lf 5436465223) (lf 3318163)) (node (node (lf 1187979) (lf 85769423978524) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 7674755336560062316552) (lf 12819226791) (lf 12819226791)) (lf 122610110881943) (lf 3244351)) (node (node (lf 954848892909928580) (lf 8264979113515059462196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276715) (lf 7453340371076686266388) (lf 105015911276715) (lf 105015911276715)) (lf 1585320401457315872) (lf 3506553)) (node (node (lf 990879889489084564) (lf 100063612026934) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 7453367399271520305184) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040706222) (lf 98965107032116))) (node (node (node (lf 10000375941) (lf 774704904660156444) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 7453115184498247565320) (lf 129204361732267) (lf 129204361732267)) (lf 14966972615) (lf 3326223)) (node (node (lf 1140957193) (lf 810742498443296812) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 7453151215494289850380) (lf 3959873587) (lf 3959873587)) (lf 5973401685) (lf 3342667)) (node (node (lf 270359) (lf 954862083760619572) (lf 270359) (lf 270359)) (node (lf 4228341815) (lf 7674566193072293806102) (lf 4228341815) (lf 4228341815)) (lf 7181475939) (lf 9060532235)) (node (node (lf 12819112095) (lf 102262635364410) (lf 12819112095) (lf 12819112095)) (node (lf 14027366537) (lf 7674755351953225105444) (lf 14027366537) (lf 14027366537)) (lf 2007267) (lf 100064618643510))) (node (node (node (lf 1122437) (lf 7822239228152575868956) (lf 1122437) (lf 1122437)) (node (lf 33538124898317) (lf 7674521149379438624776) (lf 33538124898317) (lf 33538124898317)) (lf 1728595) (lf 3277089)) (node (node (lf 14026940553) (lf 918828889500385324) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 7453223273088327909388) (lf 99517816152213) (lf 99517816152213)) (lf 122060556353738) (lf 3490145)) (node (node (lf 17044376608787) (lf 98962892423220) (lf 17044376608787) (lf 17044376608787)) (node (lf 12752126112) (lf 7453277321781414592534) (lf 12752126112) (lf 12752126112)) (lf 13208400242012121219110) (lf 85770967646236)) (node (node (lf 15100813469) (lf 963886876006727764) (lf 15100813469) (lf 15100813469)) (node (lf 13758980291) (lf 7453367404769078444074) (lf 13758980291) (lf 13758980291)) (lf 2023543) (lf 112159515148364)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362826848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 123152148234336) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 8781587035567761784900) (lf 112713566560397) (lf 112713566560397)) (lf 7449862207)) (node (node (lf 112710479093893) (lf 8634031075386093895708) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 7305658325498614562824) (lf 3154468903) (lf 3154468903)) (lf 9002984002601856041108) (lf 3375413)) (node (node (lf 3557007381) (lf 6863008549512073887796) (lf 3557007381) (lf 3557007381)) (node (lf 8120623157) (lf 6051252713483388846100) (lf 8120623157) (lf 8120623157)) (lf 15101321431) (lf 3408241)) (node (node (lf 10477894764999764770828) (lf 963870382527004726) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14295802051) (lf 7453250302382673575962) (lf 14295802051) (lf 14295802051)) (lf 130307833036972) (lf 954862086109429812))) (node (node (node (lf 872488965) (lf 8053899275) (lf 872488965) (lf 872488965)) (node (lf 1368201) (lf 666609718516678668) (lf 1368201) (lf 1368201)) (lf 6375989323) (lf 3178761)) (node (node (lf 1695889) (lf 1053928082228723740) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8191327221019652587528) (lf 1450033) (lf 1450033)) (lf 135804653068487) (lf 3547567)) (node (node (lf 3691241495) (lf 837768494254080052) (lf 3691241495) (lf 3691241495)) (node (lf 104466155454618) (lf 7674755343157132083220) (lf 104466155454618) (lf 104466155454618)) (lf 123710025179297) (lf 3391869)) (node (node (lf 1302559) (lf 954865383100809274) (lf 1302559) (lf 1302559)) (node (lf 963883583311200390) (lf 7969903254934091546656) (lf 963883583311200390) (lf 963883583311200390)) (lf 202317723713584) (lf 98964099989511))) (node (node (node (lf 13221666949) (lf 6715425576528734748700) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 6124985639985762959368) (lf 102816082649251) (lf 102816082649251)) (lf 62127843434573) (lf 3162395)) (node (node (lf 2214731785) (lf 8264961094718503436332) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 8781316788803793485836) (lf 12148170899) (lf 12148170899)) (lf 66526963769429) (lf 3178833)) (node (node (lf 729111) (lf 954862085102796852) (lf 729111) (lf 729111)) (node (lf 4228309023) (lf 6272640665065582018582) (lf 4228309023) (lf 4228309023)) (lf 15772442819) (lf 810733703893778460)) (node (node (lf 14966579355) (lf 963882478497087564) (lf 14966579355) (lf 14966579355)) (node (lf 1777873) (lf 7453340380972290916390) (lf 1777873) (lf 1777873)) (lf 2023635) (lf 100064618807350))) (node (node (node (lf 221195) (lf 819740902141902876) (lf 221195) (lf 221195)) (node (lf 33538124849165) (lf 7453178234893030866952) (lf 33538124849165) (lf 33538124849165)) (lf 14295916739) (lf 3211559)) (node (node (lf 7674638256168252833928) (lf 954857685714108460) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134152566636692) (lf 7969759128750899150860) (lf 134152566636692) (lf 134152566636692)) (lf 122059885199514) (lf 3391845)) (node (node (lf 10404224882845061103626) (lf 1053941275965571124) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17181311136) (lf 7453340372176197894166) (lf 17181311136) (lf 17181311136)) (lf 1630363545429098538) (lf 810742494416699403)) (node (node (lf 2885984291) (lf 1008922872280514644) (lf 2885984291) (lf 2885984291)) (node (lf 129206509461699) (lf 7969903260431649685546) (lf 129206509461699) (lf 129206509461699)) (lf 8121147447) (lf 1008922874092453972)))) (node (node (node (node (lf 1335429) (lf 1053965467436007520) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 123153356210272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898132676) (lf 8191327257303536304202) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 210014103650366)) (node (node (lf 7526974222789667537028) (lf 963856089681149980) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468967) (lf 7453250292487068925960) (lf 7449468967) (lf 7449468967)) (lf 52232775721031) (lf 3506485)) (node (node (lf 99516339626131) (lf 819754094939258932) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 6493992585651732906004) (lf 1531963) (lf 1531963)) (lf 123710025162911) (lf 3506545)) (node (node (lf 88521223397525) (lf 1008906378935009334) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295801989) (lf 7674755346455666966554) (lf 14295801989) (lf 14295801989)) (lf 7584211047) (lf 1008905281637974068))) (node (node (node (lf 1409392645) (lf 9060679792) (lf 1409392645) (lf 1409392645)) (node (lf 1450121) (lf 1103486372645683226) (lf 1450121) (lf 1450121)) (lf 7449862223) (lf 3326217)) (node (node (lf 1302663) (lf 6862999537914772619308) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 5903624713299868942348) (lf 11879702701) (lf 11879702701)) (lf 8191327264458147414166) (lf 3162439)) (node (node (lf 118209782210711) (lf 8265060178308352278580) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 7305604289999667413014) (lf 4094124085) (lf 4094124085)) (lf 123709622460577) (lf 3506557)) (node (node (lf 2080595991) (lf 8634085135074296856634) (lf 2080595991) (lf 2080595991)) (node (lf 14564335815) (lf 7010510435711887654948) (lf 14564335815) (lf 14564335815)) (lf 958563) (lf 837769595309211702))) (node (node (node (lf 188423) (lf 7896017197248293535772) (lf 188423) (lf 188423)) (node (lf 8633913990596238000266) (lf 8781316786604770230280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12396716465226540220432) (lf 3293467)) (node (node (lf 5436088337) (lf 819749698234925100) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 7231799293808627335180) (lf 12550824099) (lf 12550824099)) (lf 123709622509781) (lf 3424597)) (node (node (lf 5972860937) (lf 8634040095779488186420) (lf 5972860937) (lf 5972860937)) (node (lf 12819325087) (lf 7674593214670058078230) (lf 12819325087) (lf 12819325087)) (lf 1603345245797105732) (lf 918820090991050763)) (node (node (lf 1318945) (lf 1053954470105104460) (lf 1318945) (lf 1318945)) (node (lf 972891882010476680) (lf 7453376409769309945894) (lf 972891882010476680) (lf 972891882010476680)) (lf 1728691) (lf 102263642062906))) (node (node (node (lf 1269899) (lf 837755299309240348) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 7231844327605877866504) (lf 130304007577741) (lf 130304007577741)) (lf 14430134419) (lf 3326247)) (node (node (lf 10134659219) (lf 8265105209906579554348) (lf 10134659219) (lf 10134659219)) (node (lf 3691307031) (lf 7453340366678639755276) (lf 3691307031) (lf 3691307031)) (lf 1810589) (lf 3539301)) (node (node (lf 10537361555) (lf 1053941276905127988) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 7674728322658879438870) (lf 13356277955) (lf 13356277955)) (lf 130307900334283) (lf 837764098019508268)) (node (node (lf 15235063971) (lf 116556286427220) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 7453367408067613327408) (lf 1679437) (lf 1679437)) (lf 7986798647) (lf 116555078336523))))) (node (node (node (node (node (lf 286725) (lf 116557561659476) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 116556286525524) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 8191264192615101841456) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2105589)) (node (node (lf 42334217805837) (lf 918820092602056732) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 6125057697579801018376) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12544308436063486623812) (lf 3309867)) (node (node (lf 12013723795) (lf 1008900882584829996) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 8191264172823892541452) (lf 135801968320663) (lf 135801968320663)) (lf 14832803997) (lf 3359083)) (node (node (lf 6862900449933387776138) (lf 7896161326730020814902) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 7969903249436533407766) (lf 14161633475) (lf 14161633475)) (lf 1071986469458690218) (lf 94567060668460))) (node (node (node (lf 1204363) (lf 9060614244) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 128650377511012) (lf 12282355879) (lf 12282355879)) (lf 8707854109071898083468) (lf 3227907)) (node (node (lf 385031) (lf 1008892086491807772) (lf 385031) (lf 385031)) (node (lf 11745452199) (lf 7453376393276635529224) (lf 11745452199) (lf 11745452199)) (lf 119311441748119) (lf 3391803)) (node (node (lf 117110136348821) (lf 7527109350565335220276) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584834534455804051482) (lf 7453250299084138692628) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53332690018385) (lf 3424633)) (node (node (lf 121506840682637) (lf 100063075139638) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027664488512300269574) (lf 7453250305681208459296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040935598) (lf 98962757812235))) (node (node (node (lf 4630814725) (lf 7527046286976412385308) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1103492972131467326) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13893198023) (lf 3244303)) (node (node (lf 1695919) (lf 810742497637990444) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 7010429357724455305228) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 3162443)) (node (node (lf 7896026205551422750854) (lf 918833288083767348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 7231844335302459260950) (lf 4094009373) (lf 4094009373)) (lf 9445746396616225063072) (lf 3441023)) (node (node (lf 6375858207) (lf 102262635266106) (lf 6375858207) (lf 6375858207)) (node (lf 1630345) (lf 7969786163542802956324) (lf 1630345) (lf 1630345)) (lf 811059) (lf 963870385144250422))) (node (node (node (lf 1368199) (lf 810733702350274588) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 7231799291609604079624) (lf 26941055131661) (lf 26941055131661)) (lf 14027432081) (lf 3490077)) (node (node (lf 14026940557) (lf 8633913990591875072044) (lf 14026940557) (lf 14026940557)) (node (lf 4094074901) (lf 7453178237092054122508) (lf 4094074901) (lf 4094074901)) (lf 14967087259) (lf 3375457)) (node (node (lf 729097) (lf 8634085131775761973300) (lf 729097) (lf 729097)) (node (lf 17248542897) (lf 7305676347593705472022) (lf 17248542897) (lf 17248542897)) (lf 61029808136231) (lf 85768752300043)) (node (node (lf 10805829789) (lf 8265105231896812109908) (lf 10805829789) (lf 10805829789)) (node (lf 12175328513094792527882) (lf 7969786166841337839658) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 958517) (lf 112157031759883)))) (node (node (node (node (lf 548875) (lf 117654589980683) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 1053959967663243350) (lf 11611185315) (lf 11611185315)) (node (lf 1495239061920055308) (lf 7674755366246876266558) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007261)) (node (node (lf 112710479126669) (lf 8265096193911231774748) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 6272640657369000624136) (lf 3288719399) (lf 3288719399)) (lf 119311307415701) (lf 3211569)) (node (node (lf 7748434236364146507923) (lf 94566053888044) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 7969669061156398088212) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510338127) (lf 3506539)) (node (node (lf 15944730714125) (lf 954863184077553718) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 7453205266386399789082) (lf 55531042086981) (lf 55531042086981)) (lf 15906726093) (lf 918833285130780679))) (node (node (node (lf 1597587) (lf 128649974824971) (lf 1597587) (lf 1597587)) (node (lf 1368229) (lf 8053981286) (lf 1368229) (lf 1368229)) (lf 6376005711) (lf 3326211)) (node (node (lf 1187975) (lf 85769960849436) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 7969903241739952013320) (lf 16040452263) (lf 16040452263)) (lf 119311441649815) (lf 3277119)) (node (node (lf 954862087519248530) (lf 837768493448773684) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015911276699) (lf 8781505944386189901844) (lf 105015911276699) (lf 105015911276699)) (lf 1585320401457250336) (lf 3187075)) (node (node (lf 990879889489084556) (lf 1053942376416755766) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13893165251) (lf 8781532972581023940640) (lf 13893165251) (lf 13893165251)) (lf 131407344681134) (lf 98962892029963))) (node (node (node (lf 11074117765) (lf 8633850931400998748188) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 5534689829625983565832) (lf 102815948431523) (lf 102815948431523)) (lf 16040714439) (lf 3227927)) (node (node (lf 2214731789) (lf 810742498980167724) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 7674512144379207122956) (lf 12282405043) (lf 12282405043)) (lf 66526963769431) (lf 3391821)) (node (node (lf 5972959255) (lf 954862083894837300) (lf 5972959255) (lf 5972959255)) (node (lf 4228341807) (lf 7969714098252183502870) (lf 4228341807) (lf 4228341807)) (lf 6778806339) (lf 9329115143)) (node (node (lf 14966595743) (lf 8265096220299510841420) (lf 14966595743) (lf 14966595743)) (node (lf 1777861) (lf 7969903257133114802212) (lf 1777861) (lf 1777861)) (lf 2007251) (lf 100064618659894))) (node (node (node (lf 1187977) (lf 8264961085922410414108) (lf 1187977) (lf 1187977)) (node (lf 33538393350181) (lf 7969669054559328321544) (lf 33538393350181) (lf 33538393350181)) (lf 5839167571) (lf 3195173)) (node (node (lf 11879587985) (lf 918828890037256236) (lf 11879587985) (lf 11879587985)) (node (lf 134152566751396) (lf 7969732107153134878732) (lf 134152566751396) (lf 134152566751396)) (lf 122060556353690) (lf 3514795)) (node (node (lf 32437673631771) (lf 1053941275965554740) (lf 32437673631771) (lf 32437673631771)) (node (lf 17181425840) (lf 8781442895090918227990) (lf 17181425840) (lf 17181425840)) (lf 1925227) (lf 85771236081692)) (node (node (lf 15100813457) (lf 963886876543598676) (lf 15100813457) (lf 15100813457)) (node (lf 129206375243971) (lf 7674728333653995716650) (lf 129206375243971) (lf 129206375243971)) (lf 991351) (lf 963886877550231636)))) (node (node (node (node (lf 1106053) (lf 123154631262304) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 1053965465221365856) (lf 12148056197) (lf 12148056197)) (node (lf 121510062301325) (lf 8781650085962545086532) (lf 121510062301325) (lf 121510062301325)) (lf 210014640652382)) (node (node (lf 112711552835717) (lf 954848890426392604) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 7453232278088559411208) (lf 4228243499) (lf 4228243499)) (lf 9003002017000365523092) (lf 3391797)) (node (node (lf 5704491029) (lf 7527091336166825705524) (lf 5704491029) (lf 5704491029)) (node (lf 991287) (lf 7453205263087864905748) (lf 991287) (lf 991287)) (lf 15101321423) (lf 3441009)) (node (node (lf 10478020867438799962132) (lf 963870382661222454) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 117111747289283) (lf 7453277323980437848090) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 954862086377865268))) (node (node (node (lf 1409359877) (lf 9329115238) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 1103463281961631756) (lf 11879620745) (lf 11879620745)) (lf 7449731147) (lf 3211529)) (node (node (lf 1302667) (lf 1053928082765594652) (lf 1302667) (lf 1302667)) (node (lf 1369121227842879504) (lf 8781623031379431981064) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 122609976533143) (lf 3178821)) (node (node (lf 5838921751) (lf 837768494790950964) (lf 5838921751) (lf 5838921751)) (node (lf 104466155389082) (lf 8191327227616722354196) (lf 104466155389082) (lf 104466155389082)) (lf 123710025113761) (lf 3416479)) (node (node (lf 2214846491) (lf 954865383637680186) (lf 2214846491) (lf 2214846491)) (node (lf 14027382981) (lf 8191264183819008819232) (lf 14027382981) (lf 14027382981)) (lf 1657386792661942320) (lf 98965107179572))) (node (node (node (lf 13221798021) (lf 6862999529118679597084) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 7453151213295266594824) (lf 129205167055019) (lf 129205167055019)) (lf 62128917192783) (lf 3195163)) (node (node (lf 3288473609) (lf 819749696892747820) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 5903633720499123699724) (lf 12550856883) (lf 12550856883)) (lf 6510288981) (lf 3244369)) (node (node (lf 2214764553) (lf 8265105214304626065460) (lf 2214764553) (lf 2214764553)) (node (lf 11732412989545260630046) (lf 7231871356900223533078) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15772442787) (lf 819740903148535836)) (node (node (lf 12819095703) (lf 1008918474770874444) (lf 12819095703) (lf 12819095703)) (node (lf 14564335753) (lf 7969849215037097885734) (lf 14564335753) (lf 14564335753)) (lf 2023603) (lf 100064887242806))) (node (node (node (lf 352267) (lf 7527109337371195686940) (lf 352267) (lf 352267)) (node (lf 11068316684945203691532) (lf 6051252706886319079432) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 14295916691) (lf 3227943)) (node (node (lf 1204243) (lf 954857685848326188) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 7453277316283856453644) (lf 1499191) (lf 1499191)) (lf 1843421) (lf 3424613)) (node (node (lf 102815008792731) (lf 98963563528244) (lf 102815008792731) (lf 102815008792731)) (node (lf 4765294659) (lf 7674701301061115166742) (lf 4765294659) (lf 4765294659)) (lf 1630363545428901930) (lf 810742500255236140)) (node (node (lf 2886000675) (lf 1008922872817385556) (lf 2886000675) (lf 2886000675)) (node (lf 15772278987) (lf 8191264189316566958122) (lf 15772278987) (lf 15772278987)) (lf 974951) (lf 116557293060180)))) (node (node (node (node (lf 1597573) (lf 123154362925152) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1053965465624068192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 8781623067663315697738) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105569)) (node (node (lf 7527046280383705464964) (lf 963856090218020892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 7674611221371986198536) (lf 11879702699) (lf 11879702699)) (lf 52232775720983) (lf 3522869)) (node (node (lf 117108525670547) (lf 819754095073476660) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064422427) (lf 7010501419716539875348) (lf 33539064422427) (lf 33539064422427)) (lf 14967038159) (lf 3359091)) (node (node (lf 88521223397517) (lf 8634085132875273601078) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 7969903251635556663322) (lf 117111747289221) (lf 117111747289221)) (lf 7584211023) (lf 1008905279020367883))) (node (node (node (lf 2483134469) (lf 9329115248) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 1103492969715548186) (lf 96768164659336) (lf 96768164659336)) (lf 14027448523) (lf 3195149)) (node (node (lf 1433735) (lf 7527082324569524437036) (lf 1433735) (lf 1433735)) (node (lf 1450159) (lf 6051198665889813790732) (lf 1450159) (lf 1450159)) (lf 9076798002144061571222) (lf 3211591)) (node (node (lf 819742003734659206) (lf 918833286741590068) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124077) (lf 7453178242589612261398) (lf 4094124077) (lf 4094124077)) (lf 141302345375905) (lf 3539325)) (node (node (lf 4228112411) (lf 1008908578629353530) (lf 4228112411) (lf 4228112411)) (node (lf 1712327) (lf 7453232293481722200100) (lf 1712327) (lf 1712327)) (lf 974947) (lf 837769595577647158))) (node (node (node (lf 319495) (lf 8264952078723155656732) (lf 319495) (lf 319495)) (node (lf 8633913991695749628042) (lf 5903633718300100444168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12396716473473078771728) (lf 3326235)) (node (node (lf 5436219409) (lf 7822257251347178405932) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 7453160222693544607756) (lf 12550824083) (lf 12550824083)) (lf 14564384981) (lf 3490133)) (node (node (lf 729109) (lf 963869283820683316) (lf 729109) (lf 729109)) (node (lf 12819292335) (lf 7969741119849947774998) (lf 12819292335) (lf 12819292335)) (lf 1603345245797105700) (lf 954848891969896476)) (node (node (lf 6509830175) (lf 112158239932492) (lf 6509830175) (lf 6509830175)) (node (lf 1663051) (lf 7674755353052736733222) (lf 1663051) (lf 1663051)) (lf 1108019663920054450) (lf 102263910498362))) (node (node (node (lf 1400971) (lf 837755299443458076) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 7305631303900850290696) (lf 130303739076749) (lf 130303739076749)) (lf 1728707) (lf 3162411)) (node (node (lf 10403094675) (lf 963864884968865836) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 7674728317161321299980) (lf 34638307581975) (lf 34638307581975)) (lf 15101305045) (lf 3359079)) (node (node (lf 12550643867) (lf 98964100481076) (lf 12550643867) (lf 12550643867)) (node (lf 13624713411) (lf 7969876227838769135638) (lf 13624713411) (lf 13624713411)) (lf 131407411962027) (lf 94567060504620)) (node (node (lf 11476983971) (lf 1053958868151615572) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921925) (lf 7674728336952530599984) (lf 44535388921925) (lf 44535388921925)) (lf 16577650871) (lf 1053958870366240852))))))
set_option maxRecDepth 524288 in
private def p23348 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7dc147805f05fa320433b87210d0605241238b2d04c2334a09cc139172e2f4c5f28b6d00ea06fc190829b03ee0bfc690413985221b0462983cd172a2da45798075037e03ec17f8bd901a2017c0f98271007e087433d86730dca1cbc325862b0c82194434680ab002a022c09c82b9074a11545f883c117e50f36148807703ee33741e68b3e800b0224002817099bb07dc03b805f05220bfc69c82ff03ee01dc02f8291064233741254d3995ce099c1238cdd99ba1a0a629c29117a22e4c57880770642034413386238c460922360c05d0d822da4629814d174d314e02480e100f605240aa8b2717ea068c66983d107ae02746298d378b26107264ec1f317b308ec5e046c185221b0459f82ff03ee01dc02f80e1190219dc3908683048e09840a68149171e327458946c183ee01dc14883cd8642092c34187210cee017c1488d2d190101765e88b9316b6017469b80a301be2f7c1eb8be11a721a0c39086c1079a0f045ec8bdd09420ddc1d34d3996b603ec19080e1052234e465b4d3796b603ec5e88321052234dc69cc1891a5a33ba69bc0e10522328465b82610c4532de03b807b049609240fa8261196e2efa690c24b0d021cc46904d35839e14d40f843b580d20ed2699cceb049534be2918d2b88f213ca675cceb0cb5328e6958d2f1a5a328c54b815116b51ac637286b099471ab45b4815115391ab614d805f037e1ab46514d318c160dba697caa302a22dd2696c2f905f62d6a695ca7502a22cfa366c6b30d99195639786549a5300bc1d04d2783960322322c6450495191e02f86469a4b037c21780aa8c9319240554d2385f2328a690c6ab1945347e0798d1d88860322356ccdd0d59346e2d8845c9a3314d42604d178d7a18d268ac2bf0191313602d8c4c9a2716c415d45a7818e169a110c2210155344614a8c809a1703cc6854d0f8d7e1b2639886c89a1701fc14f80c88c8f0be411146438156190c323872f0e4218d43608d0b074d343618183628c9f06fc03a864e9a1700240354d0985f23202327c0fb05fe193a683c24b002205c2682c4670191340e0358cc70d05313615d8c4d1901340621c8cf699ff0ac42d54cfd855616aa67dccc700d5193632680aa99af016c05586430e5e18d402d8cd699f3190c05546398c721c8434882ba99ef02ac321872f0c6a01aa251c4a31865320e641821e99470c841ab422199460882357c7110d5d33d6372868699e701940ec84ad028133be0df807519dd1aee39086ba99e307e414246c58d661b12677c35702e21ac4372865c99db10b466f424580ee0912353c7370d4d33ae388868499d3091c673c08919cb1a1c3728640912b045408c889499c707741b84ce18c0a1c9439b87348e4f1ca43934cdf8c9602aa36dc7370db5337639086771901336e2fc850d0c3533660e9836299af00ec0354cd599a60dd2193c2cd069a0c9a669c0e319391d063a1874118d916be22785ae99a311140644ccf81c2328263ec0b1016e31f2322c0ab0c8a1a02666c72f0cfd332e0fb8567044533263908676998f1c8431c464f80ba02ac32781388d4b1d0c3524cc5818a0d8a661c2470c4719fc3118c988c7f1cc431f4c338b961814619871e998332f430d4cbf8bc231b465ec60518661d0265dcc6d1973309c3794cb7809e026a65ac7310d01328e6518676996707b41ba4ca180f6012404d462d8ce619ec311862d0c6a1b0c6504cb18c8e02aa650cca100d532be39086c0995b19ec37286c29957022415b863f19531cc43474ca78102329621f80c88c9f193c651c7210c8d1a4e3168692994300241d44c9f85e2086264ec07b034631f264dc7110cb518a6314867705fa3202647cc8f0ce5326634682b6992f1cbc3394c958e62195a35ec72f0d79324e05586570c8b1cc43224c8b8156322c3254c9181fa04fa647c72f0c69323606d8c7e99170874644c62d0cf5321e156830e990b1d14384c7370e11320e33d80ab0c5a192a640c1f7043931fe15b80ab0d1a1cbc3214c7d809a026a63dc0b306c51c662da86318c621c6263cc5ef0c3231de614860298eb114c20e4c738bd20e64282849098bf142462f4c71858a0dd2637c1e10a5931b62f7861a8d2f1cdc34b46998bd60b3c178452f8c0a14bc34c873498d714b42f2846f0dd6194c2444c698bf6186a36ec6db0d331cdc37441fd8c0a07f434c46538e521b72319c6330ca5319e0f6854698cb0cd419b82dd04b5318e394869898c300b4017855898bf07ac04781ae98bb0aa412c46b7854e096a310c391002a1adc397862098b7163c27d83f10839316630b85b30e821d0c3894c578a561c9c39486ea98ab0cd419c807f03f20aa412d44b3896e12cc0874c538c1614040f881cd06dd3146176810102550bbe2f582ee989f03f40954c4d8ce61cbc3464c4b816a03140f84c4985a20bba623c0bb018200ca622c5e30ac6310e30286f703fb1ca439c41fb83f607f42ef4c4188a2032261fc501084530f607481cb03e11b8639786e0987703f40964c398a02109a261c2a50b5912f626185d5097914fe29f853b0c2530de0e781f10c3e14cc3094c35876e12f22e7c5cf0a12184a619c7430e6530c639286f58e6e1bd2617c6050d121c6c39d4c2d8b9e30ae2c985010c2511a62318469019130a63918c278e861d02612c47508ee00ca611c1ff054e08a2301c5e10c05) (q (ReplayFast.packedGroup 6 0xc840fb824b06231a0c664821c86130c242eb83108c5318a45f4872f0d811cd665683a88e5f290c0e583c1878219de59383db0ced18a602e828f000a0bdc0fb88950cea32d4125824704c61cbc19086288e5f07dc14788950cea32d4123824984c608ec5e4405d800a0bdc5c98bd517a22f4c190829700ba2bc413382490d0a1abc523405d97aa2f4400282f700ba2a5c397873182c22e92397cb93037e0c84398872f03462c92397cb93064206fc3988189052e1cba398c0e3052e32dc22ac6850d5e0d5a15cccc700d501765c98bd517a20a5c1908bd31482001417b805d08aa2e940e582b907820624592872f81f233ba394c28d19851c860398caa8e37017c641422180be0882388c28f189918b6030862c8c470a5c31142bb85220aea327c29b0c9d1c360308cca80d7016c03545618bc6158210ec05f0439022e039808a848f01dc123417380ea05ca0bac07502e90ea603083a8811301cc04443e380f20f8a1d3c061074d0eb603083ac875701841d5422380be088a10fc05f043d0f8603c83e087cb01e41f2440788b2101a175c5e705d5122e2f2848a89131794244424b80ee092a1f3c07907cd121e2f28486849301dc12445638bc6158a2aec5e30ab9157e2f1855e8e071ca438146f78e521bda377c7370e691b3e39b86ce8cc71cdc33146278e42189a338c7210ce11b1e3978cf88d6b1cbc36346a98d6a1aa234fc6b50d3d1a2e35a868a8cd31ad433446ed8dde1bb236fc6ef0dbd1b4e37786d28ccf1bbc33347078e361c32382c71b0e091b4638d86d08df31c6c37c45cb8e86172a37fc7430e0d1b663a186fe8d671acc36c46e38e221b8a351c7110d4519b6388866c8c4b1cc431246b98e621ae2337c7310cdd181639f86048e731cf430247358e6a1812399c7330c091c7e39d86048c5f1ce430245cb8e3e172a00ac62f002918ae31580148c4f189c00a46258c4a0052523c321037e0a5c1ab489580be344235bc07f0d6d1b9603f8c5c8d0f014c628409f80f6027a179c5eb05e50fee04083fa8453019c114425f80fe097a12cc07f04b1096e03f825a84bb01fc12e44938bd2124a09fc065027d05160328144828f01940a3409d80f6027204dc07b0135050e0328142828301940a044998bd2126224ac5e9092912462f48490892f17a424b42f18bd60bc217ac5eb05e9061e03e81868cd717ac624465d80ce308a1e0c0490677068c1d2417184762efa0aec2b119a104e614680771985001609c800517aa0db45f481f7173201d45fd828f0d5a2cb40ae8afd01a2099c01e818f19d105763568b2d173205c45518bfb039601940a2833b0382304c256815d18210cee01b80d700ea0a3c02f815d182212bc2568c0d1a02304a0b8c07517d22fec0b880df07b2303a0b8c681020e00b43568a4705e201240b8826104c608645e4417183ee0a3c66140058272001419d8687052205c41e08b9315ce2e545c7807304ce07dc12383cd0cd50f061e0865d153a19fe0b08ba68cbb01d414883210cb90f0603a829117a22a5c5d28af10642035c0c6803504ce0f020b8c171172a2f4433f8a9c82e31ab4148807702e22c4c5c98a7515ce00dc0fb80d704ce1b94123417180ee1ab414881bf064205c432ec1f70cba092a0b8c07715e22c9413380f9031e092467581708d5b072c344c06519210cee343800502720cec5ca8a9d0d120db2355c55500651a265e8867f8396019409f80fd164e00dc0a2805f037e01d4148867f02ba2fd233fc0d7095e12b45f88d0117ed19ce38d868886770db400281390d5607dc0e580770522019409f802d003603dc08380fd06761ab451f8a751626035c01b86e5048e0bc4130826304322e421a5c1f700be01dc03586350e5e19cc33f8c810696092a372c05f1a051ab6071807b0642188c0c4809d013607c42c9861f0a02184c2f585e90b9a28ec2c5889512651aae0028139152e2e4c0e58065027e03f4592803701ee006c19081bf01ae016c5208077074a06240b88cfb0cb10e96071807b013a026c1d281f0800b0014343cb970cf62f4a340c065039604fa33dcbe50c830a6c055c07503ee0c8412586810e621aac0df8d22800b04e40028641172a02ac1b6464b8b260a0a055c1bf00ea327403281cb027e03f40a2805f05220be410e867b0dca192c3438bf301be34940558bf7085a12dc5f84687964e0f5c33bc15f17e91906320836c8cd70a4432d465d8d061c8433b805f0522342232dc0db056d195e1338cc28ca30be4356464180ca072c09f80f703ee0a4415c81890c4607dc03b805f05220be464086770e421a0c12382630c5308ec5c8462380ee06fc1908d3302e10ae661e861f06dd00161488bd1172601dc0df832105722e9406d845515e2099c0c682490d0e1b94320865d0009115606d8321037e0a44070845504c232840c4862303ca05940ac8be1164a0f5c07e8bdf19e614a45f1462380ee19b433587110e621a1432b8d0688ab0a4419080db00ee188a1e6cca90d010ae603b8065039604fc0168027003603dc08380fd164a0ae457880d104ce00f40c783c199ce092215cc0e914820ae461e8ca1013a0e9630f8c2a857301dc520818902e2196c3888685049609240fa8261193e2efa09ccca302722f545fd8b9917d22dd415c814d17550ae60fb8075051e017c15c8afd04ce091c31486828573) (ReplayFast.packedGroup 6 0xaec5e98075011207dc14a805f19be33d40b842bb86220aec39f80270281290e03a829500be06f40aa82fd180a22541eb83c51912300c6768c00947f19dc51dcba902ca28ea33bc67716da075c522833b1652057c51dc3db180919de522814d02922ea459481cd067505760eb806502b918ae06e831087832bdc069831187b2300a0b6c26b0021022611d8bd303ee01d414a805f178a00fc1358089078e0f4c123816d18022ff467a83770c5505c6123826b02e10aee216842f180212dc603417184762f1209cc00502e2017c147813914862e5403a82bb153a035c0b0816702a2056c5d38bf516d22c9c0e6833b01fa2bcc0a08cf3006a12bc5fb8bf10382340215dc2bb07822bcc51d8b6906220bdc3568676947705541ed8bf48783073452183c0946728ec192472980260ea2351c4510d190e0e1588c4082e732b41d5413982e207dc0b9826701a204e20b9c00502e62b9c3518a3302c205941c146a3947e073419d8b1302b6057c1c1ca7507b62e7a0f2c4430a4505ce03b8171051e017c002817301b606dc0f28165029a05645828adf159a075c07e813f028233cc17b84af160e22541c18b0083cb05cc0b8800503ca05840db80db00ee0a3c02f8165029a05645578a6b14ae19b60eb80fd027e050467982f7095e2ac444a8383154d195e351867883cb01ec0b981b701b605c40fb8077051e017c002806301c2195c0a681650e520984667818903522acc0eb80fd027e0bdc44a8679191219b466f81e50852149406482b11a5e0f6c60f843d18392ace1ed8b86811309ac0444a8d85960c920b8c17117a11cfe39f842d00d2300220bc0e70352105c04e4a3b8d4a1cca519c173171d1cfe217873f03b6301a39fc429086203241588c088d1b0ac42d646838c120dd232bc17301b607740b881f70d05069e130809e82e705c4146800502e6035c31d81a702e605c4002868d039a035c0fb805f051a01dc32b816702a22c1456f86ad01fa0bdc0a08cf3112a12bc5838c890e7e2c02360c4b707691a360b881f702e6195c0d3868c8caf035c14680770cad1a360ad8acc834f05cc06b8171051a00140d3863b80ee056c58b805f02ce05445da8b4b03ae03f409f814119e60bdc2578bb7112a2ec41d2c1c10707322439b427f89360ed20d3c17301ae05c40fb8077000a2e440ad81a6849307ec10c41a781ae0e0c0a88b211616073451d804f074a069c07180d703ee01dc1b487290c26098431d8b3100761b0417b806b191e22520b9c17102e6092406f80d1184509260fb807715da2934133872882e705cc5408bbf01be2fea0b9c005039a038c12480df0d1a28cc556833b14ae05cc546804f074a069c1b4827f0c251a3611d80df17b2334c0d18ba48493038c00281cd00f605c45e78a330676295c0b98a8d009e0e940d3824904c2027c0a48a6b17e601940e6805f051a01dc55686c105ee22546448c970d1a30ac6898ab298570ac4064842908a2337c0e08ab08d831b0409f4bcf82e208ec1ed824904c2098c6698b2102be2f3a611cb0307b229325fdc3d917652fce20c805c84ff09fc20c809e97d3031c1b14bd987b22cd40b98bcc97831644141468983ae1a22576c23b03ee01dc1c1872904ce2bb25dfc38304762e8a5d2c0e1009a192c04e4b9199a6098439446838092038403b86830e511d0e2c786128e7f070439bc43919bd1b06016810705e20862124c1f7027105c61248ba502e2058454b4171849205c2343c5910509022601f81f501123394123417182e22e92341c261199e19ee04f8509035905c606d838302e119561308189199d0e0e03b8263070509261248af10caa2a5c01a80d104ce0a3415b82b90d2119c607881f08cab05c4068826700ee0e0e0fa872884930924002438187060e042ef463b809e09fc20d809e849307341248b250c76056c54b463b839a0924592817302e10926520833a82e70a341318043002101761b48612802307d41748247041a19c43414005800a0bdc02e86c100220db20abc7390dda14aa008c00500ba09245ca815715e6034417b8311153a00d431d8be915e60c2454e828f05ee087400881f3178205cc0e58189031e2c9c07e868682e700d406881bf02e601aa188cbd901a20a3c0f98271043a325c64c424980ba0a3c0ab800505ee07dc1248ae704ce0c44123424983ee0a3c188824b048e0c841338afc82af01740ab8bfb0cf62e5a0abc249000a055c54e867f0612072c521833b02b62c9a0b9c6350caa05ca31dcc890c7601aa19dc04d0675055e02e8249000a1cdc0ab8aa302c22eaa0abc1f700ee0a3c02f82f7112a19d433c8c89196a19b41258247064209841318a75171e2e4406b8157029606e45898b3f19be03f439f818903ca058c2878b9f19e62e8239fc0fd18fa1a1e343873d828217fc185473783ee0a3c17b87371546225433a8cb5048e0984669873b82b62cb239bc2f703ee0a3c44a8675196a092c123832104c229d4669862982b62c4a124c05d000a0bdc12486c088ab115412542498c52017400282f704920aee5d383db02ca2fd2124c28f00be01dc0fb824917322e3c0dc80db0e52225413086791912325c667866d19be1a340c481e50576059422b8b9f07ae2e72397c0f90c4509260fb828f112a19d465a824b048e0c84124462980ba001417b86290d832fec5cb8be5052e))) (q (ReplayFast.packedGroup 6 0x1ba436d848908de203c245838d0b8a1c2436786630cca17843a6807100f201cc03b86ef081615e43f3882f09f60fc462d858f09da08dc06a842501ce075407f81a10192061c3b3835b08a919a60888663032a1ff426a866500f201cc03b852b0a1619a439286cf0db61c2424485c5081615e43f3882f0de313ec1f884ec8dc713f42044669832a1b8c3fe466588da11e4244880f0db61434332419588e60652332c6e90a5506560ca8a4503c21d9a204c17f09dd0656331811100ea01cc0ca807900e6199433486d10de214c426384f918e612443f3838d0811198e26d872f0ffa17bc30187250e5a1bb43318c6f1499198e39787fd0cc6044403a80730a5206560ca8a4d8ece291609383190f5d290e37587270c0529062f7873b8dbe1cb430147318ca61222397c4d508a604442f7807900ee180c39286db0e12122424585c5071a15e44178c5b0fce116441846e389aa1aae2f786028cff19a4302467b871a157233cc125092d19b637f87328cc306cc21381dd08a614c2322c47309d91906229863f89c6150231dc6a50cc118ae12985868c5313ec3f383d71061189667086028c47094c1994455868e0d143c187af04a611061688332882f163c41783c510490f5e03c807307050f1603c807706010f0630187270e150e96160836e8707116420543018a9a15e214bc61f0c2509f6154833119b109ee02f86c3195e3224658800d043d092e03d80e3019108de27d84f2835718fc35f41738752345c035415d85220d5a086c03b01f7035c03540498092027207cc1050d01035628f847909d9033e0e88105030d02ae2c98424814711e427b851509d9022e07f81c9033a061a021c0d3008210140454011830e04342764005800a004411e8a9d0cfe08f454e816702a2056c5fa8b69164e072c07e814119e6126c2578bf717e210e413d8af3006a033403586350d7a0e9c1bb83cf17d900f603a805f053606fc6454011800a0a5c00880cb014600f406a80d9019a010c5c78bb315d601ec13e81510c822d2c5d580fd0546057439f81d71772110409f814117620bdc24d856702e62252021c04315ce09ec3144043815609ec3208454807b0044125803d14ea2e3c06e80f9173900f612580110146028414b8005007a03ec0218a81082e033c0f1814d149a29ac03d806501fa075c15d813f02822ac417b849b112a19e40d3c6e30a2503ee1ec81aa807b092c0088297000a03ec01e81a706022a020d3caa1009a03f4065829503ee08dc1c181d7027e069c0a04383874a03741c143a58c82303a180c0dd155900f655080cb0356012401e862b1541092e002824b078103ee00880fb01ba05345c240fb852e07dc02f8077000a0c041258a81169608dc07d8ba305fa0f141e8889517622eb433a8377008e1892125c29704960012180c297000a092c5a581551769092e1b2823d082d0046008824b060205845c743018496004414b8301052e00441258161070719045d5434b8aae1aaa180c29502c218ea13ec15b02c22c5a125c011052e0014125815b16260a5402f807706ca09ec5cc8ae702ce054417c8035173e2cfc44a80fd03963224679814117420d2c2578cdf08722e6a125c00500220a5c055829503ee017c03b83650496059c0a88c1116ea03f40e586ad028233cc17b84af182622541d28c0c84f703bc66981a3009a09f413d809d02da14142f486ae81570d9414a80ab0e75004614b829500be01dc008804314ea2a040db81ab082e05940a68aaf0cda29aa0d5ca8102b2295a07cc3d702ca2e7a01ec1ab058219ea008c297052a07dc0028011007a0f641c1403d807a29d41b28416807b00f458983d702be2e7a01ec03d03120d9414a81f707ae0c0407c862302be3042008c005052e0a540fb801100860e0e1c18a74882f0a54521438386ca092c5514011800a0a5c0fb805f0022010c53a8a5702be2abc1c1818906ca1cba1c1c0ef1a6a2ac41b281c1085e1914551403d846e18ac1b282951489004614a8aad173a2cd411b8bcd007a2c0c0088365181d0a5e0218a970e62010c54b8a41000a0a5c06c80cd17be2bc40ad8b2519a6013413e8416852f010c54b816717c205445ad800502b62c9407e8cf317c6072c0a084af17ba10e45c981c10936016c1c18077052e19143268013154f1b141d3464580ee0a5c1908644882f105c357445586ca2bf2180c1f708aa2cb20d3c2f7060222541778675026232d423884df048e31cc0d34aa19542033c06e8b0295432bac0698bb2948b02ac5968afd007a2f22397caa30e5e295a521c1f708aa2a8a51fc2cf05dd28ee22683b483fb07f4175473f80ca075c064445f8c7a1acc22f473783b204fa357c36b0c251a162c7858a878308f453a424b8642092c34286af078119de17c88948cab0194693462b8582333a22ac321037e0be422a43c1948e0bdc3568d2c87070d945ea431186ba032215dc2a303b6347a0b8c1db070505b6096813302020bba09cc4df08e231ca044c377074d00f601e816c808708f4002401183ea0a5c07c80430c4619540084005800a04e45e98b9717ca291402f829500ea0224550816102ce05440ad8ba9180a2db459481cd06761ab407e8af705ee33cc0a080cd112a301c2578c8903821cdc6004089811205c43158ba882e319dc1e0408997ca28fc57b8a3b17a607340748a4316da) (q (ReplayFast.packedGroup 6 0xb041098280800b00143df83170fbd1fb61a38b4a8fc30d1c377477b85f62ef2312cb7b05f22d8a2fec117173d00160028ba10ef6189405d80b9016e01fc3c4876f0bfa140441f881706c616ac3fa883a8fa3140440b45fd8fda021c41687ed017202dc03d802b00322e7440383a106c60e3c1a68afa800b2e743128789067e1dec16688070bca00143e885fd080220ea2fec08100fe163c2c58549186617f441b47d1810201f423682368803179416687e0800b02ec056846b16ea18943bd878910461f4441f87ed100e1794040807b0056006403f807d08b22abc002882d07420e3c2004aaf859a2aba3e8c7ed100e00ac00c883f08b20e843e84aaf84862cc417d8b6a8fa31f441c7882c8fa301ec03f8aff17de099c1358bff04562f2a200c40105fa2f6a3e5c1a50d5d10062008ae107fe2b72200c40108062df23e3c3d309211f0e22c81568ef718943eb476195da14b2312c0810bc21dec19f87d10ec21f2c5ce87c301461f1c2f984cb0c491d865ce877b0ec20cfc040807d170e13c240ecc270c31205e040807b0b1e2ea23fac34d155d1f861a68b308ec31dec3e88bb709ee1d823d0c38f0ab91d8627d87f50ec20b3419f85e116ea01ec03f87e1010e0c543d08817103a090c56d82fb1661205e308808100fe162c40b85db071e0bbc1038c44976f2e8418b87ca976b1b7c2434bb38a12108a5d8c4fd0fe3020403e84f08fa31f443f88b9d0f851fc63e8877b067e17843778725173a2ec426787f1010201f423c8b8709e92ec62fa8602971f16b42c647d18ef61f4426a8b8e975b13545a54bab8e4a180a3bdc3170ef52ea623284228d371be434d4ba180f601f45d04ba7822206c25d2c4ff09ba19a20c6cb15031a2afa3e8c5f50be21f425d1c54d0abd2e8628181ed035d2e76040807d09f22e725cfc46f099a12225cec47309e52e6e38f86310b652e6638c871e972f1c7c37c855c972b1c1c2ba466d8cda15d25c9ccbd0c312cc619f8b30972308e417a4b8f867e2d2a5c3c50b069a32fa5c2c08100fa34aa5bac027016e04fa5b6cd2f09e12da616083748e631cc43174b5b832a121a5a5c5e10c492cfe2d186ef0e8a2c9a598c2431465080610082030bbd2cb6058846a8757159c1d54b2980f210d43634b278bee1862592c0ef164307340644b1781de2c4e0e780c8961707e412c47418e821c8a583c3b100652bde0328af6881311e42044b058a9a1582581c40107fe2b22580c5b515fb18c4395415395a2054c55c4af780d212f2579c0f101c62b3a578c05302612bb6376873895d701fc15480c895cf163c2c34adf816a02cc2d543cd8586164c0488284848b0a3415b83cd0489091e14681f504c6091a559c1d1020a051a558c575069209041994aaf8486166c5f54aad86e206943094aa386b20b5c1994aa19852186a54ec509013206ca54bc2a306c529d653a83749503309c30b4a6b8a1a203c535834919c529d615d854694d713246354a5785f62d7a526c54b0abd291623784c9091128f62b688358db21bca407c46f101d20c637a855e905f13242868cdb104b14b440dc6ed0e95203e2648cdb0912194c3a347fd872a00ca3f3c4ff052d1ebe27f84908f0711e4277413381fe061a097c133003604ba039c07310691d9e2cd86188ccb11cc639466188e61242203c6f70e15065636f873880e7065420387fd00e6131c20b407380e618a639286aa882f13e42398492880f01cc39285ef09b2180a1e2c505080d01ce412870900e60f1441744078732125a0ccc2d1067101ce367807309ee18a440d407390621b3c0ca807900e6206c20b87fd08e6125c1c684070331105e41287090d9e06542f785e109aa1bbc1eb86030f5e1f9c39683f10f06105c3768577071a316c33084530ece14ac298850b0326199427645778db61bd42ae85c5090d01ce41286cf032a01e403985770fce203c3fe838f0819203e23984e3092515de41287090dea065420b85770ffa11cc24b838d0aba15241f8858b0b0a13b415585170b5915de1f8880f071a15da407c0a3101e132c23786db090d1f6e23984968cc3026433047af86860cfc3d787db14730b44178474d8bfe0c3224ac47109291cee30f85408e5f1c7c38385788cd311c4249457788ca316a22ac4e3092106661cc87e6832b06542bb8830832b19a40ca881b09ee04440cc82970e5e1f6c27b874d00e201d403985eb0f5e0d141a187670f0611540bf8a3d09de28e41ae835b0a2e0234064472f89ee0cf43d786d18c3e17ac309432984a60ce20ccc5e10e72199c27b85e100ea01cc39981990d4a1d9c19487db08aa05fc65f850b09dd15de08885e100ea01e403980770e5e1ccc38f87390dfe1b443338577033220bc3b3858f0fce2094206838f148a1ff2397c6090cd2065440d84f70bde01e403b872f0da61cec417859b0aee1c2c38387090e4e1d2438a86170a1616cc3018453098e150239dc07900e6163c2c887e7104a1e0c206834706860e3c3b387af024e1ff2397c60909ee17bc3a6807100f201dc396870f0aee20bc2c88783067e0d1c1a186030fb61d9c3d784c702fe07b4168854709de0cd415d83748cd304442f7846d08e611e43fe880f0996198e39d84888aef166c2bb4455869213dc0bf83350ba20a5a194c07500ee0ca41a4840b8c3e07b41b84195832a1ff426a81110cd2) (ReplayFast.packedGroup 6 0x348e69184c49b23090419b4d8f8626268a5fdc59b17f53176238850718b936362388c5c9563154c2d18ab1164d362e65e86169b13167462c4c7d86b231f26b8c59d0b65319606181db18c9353e16b8d70974f166c2b985bf0c3119ce1ac8aa30bfe353a13bc5e70c5e1c7c631867305d609dc0418ba69b0f04446c2c1dd0359360e1048c449b0314346374d7f8a96293437986f9184e1b643958d0d180e12745e24d7d86b20dc26bdc1e10ec12a0639985f70b3a14345404d79852631fa2b0c343041215826bbcc631aeb171c1754d738686214a6b8cd4f066535be0268d6d81ca026a6b5c1a1092d35a619c83350552096a6b3c3450686212a6b2cc310c05358e16b8b249abf176c19945618c5e318c37b82eb1abe15826b0c3131309357e1c68111092d357627c847300ae014c24b4c5798ae1aaa5dacd49190a350237dcbb50df52d6e1c78b5a9a83168c2fb8616960b0e3c2bb470b86861c2a387c08703351c2e1048d328da71bdc526440d9a821bea13ac38f0e161c3c37b86d3160a09d42064d5b8a1a185a6acc4d512c9355e2868cc09aab11e45b14b5b8bca2d6a63bc5e518ee1ce26a9caa306b2353a0fec1fd135d31de36f8c769aa3168c4bc4d4f8d6e31f25bac40d16ea15826a6c38f0bca1ce4317872f0da61bdc206826b16092f3e18a88d8870f0e1c5e74d4b899613545044d498aa6168c2b941fd859207f26a3c2d706b20cd2617c087185d013e027809c9a8b10fc2a04d4398621aaa6a0c6df091534fe1c48558832b06542454beb871e2faa69ec385088e0fea69dc4cb113534e62f785f7144934ce2a68d2d9886157a448c54d11212bee0408c250922124c1bf811f00650f061e08afa9487290c296439f8a0a0e7c33c4d2981fe04aa693c5e10bc625ca692c505073204ac24b4d23818a04fa243c47b00651216245848705d21212672c4530b652f666728bd88e77119439d4d218bb2174c25d4d1f8b3a31e268bc0df052231fa689c65305ce122233fc67f03352e5e2a58b969a231c542d94d0d8bee167430b4d09826e189250dc59b0b46286a683c03305be340e23e85de9a030b0c1444cfb8b363072519c2cb146533e62cd8c7899eb1c1c3a4861888cf119c07a4cef8b3a2c9a676c1c9019121ee19e834510f533ae18a899a99d3288418a899e9997133c6654ce78b3a30721e0c5ef0781339619e8345110118a6377862899c7219c1a08934880f101c2af4ce185820a220ffc1ff054e097a66ec3151319336619e834510f1333e1a483728e5f15343974ccb8b3a143460e4cc3925e0d044304cb789aa13244b04bd992660d04432472181b22f62068c0d10e41301e2fb8c06996b037c689471181ae1c42608c59118212efe0e0817496f713ec5bd4b258bd22efa1d5c43b07551c361518b2485330a643864cab89fe115264fc4fd193d320627c8c8087c310ac1f04bf58a122fd2654c1cb02812f560eb8bd4881313f42044ca387f611cc1bf84969943159c0b94c9f82fe13c264ec4ef0bba0ce264cc45105560322648c4590a55323e2f3833d0e3d322e1048276990707b45db4c8182fe30a2617cc2f04ed31f616b830a98ef04645cf4c6b8dee157a62ec4df0921314e2f1873296d70bf46044a9f80ca2dac0318151153d31462ee830e989b0b4419a421f88960aac2c085a882e705cc10f4b05871e2c12624c345068e233a620c4ff0925293e0af8a4e986729342af854d13b909e619c827918a930ae500838f13bd03860f9829b043901260708048985311cc2774c2383aa04ca60ec5ef18ee185a1f0c37907fe0f8235bc1ff0d6d304e14d82f90441169e2c7855507de16122d2c5a70b4930461298282947b152c526859d14792c3e028809a94b7296c0a88b0e981f133426884d313ed1fce60787f3099e1fba607c4d509962022606c0c1015e01a40318025002e0e8423583dc97b7159c5ed4aed95da14c2370c4fb0845144e3708512981307cc10e4c078b3a15aa602c5dd0bae1312601c1f70e35300601080170bd617a40984bdd82fe2f725ffc5d90ba613025fec54b0ab92fee2f7861697ef0fc42c24bf58b2602642134bf386f60f825f8c7870f6e08244154bef8412158a0b9c013000e05ca5a6c06500c62d325f6c6350d7a0e9a5f5c46f090d2f8e06080bd00d201945f1852297cb01a4032847109812aa6034806500c62ad453884a115512f8e23c84c097c3055452f4b4d96122d340ac8bdf829a293a5a6c0651612018c528ca5f02922942584c16102b6054458446e795021b9a541c06700ca0b3c187462d80ca018c3168a6d029a2a0a316c16102a22d320aec1b902b9087e316821e97bb0b5c19a4bdb853a087a5ecc45b05730ae436b46bb87c20e4435d86ca97ab0ab46864bd381c6067c04d4bd188f62f3e1c485de979b13ec1f480d4979713842a08af708d1224638f87070ae51e563ca8115023222423cac861022e25323afc7950eaa04643af4795822e04543ca4bc980ca050401380c8978b17c43014bbf88e22ef62ff85de977315342ae4bb78a0615125d4c1cd15d512162e284850ac12e1e3088b7d835e06b4026809e96f70fc42124b758da61bea5b1c5ff09752cc6305860907d6108a57fc54d0de61bfc2b94afb8b32154c2b94ae18b2602641424add803634a256dc36f155f0ad42da48178dee1c5a3dfc07b00fe)))) (q (q (ReplayFast.packedGroup 6 0x320627e8bcf82f213ca580c1010206177a16ec5ef05b92bee16d830a815714240554a0989fa13b24cac08d035d0d6e24084ee86230d6c188491d8a060a5a488c3431b051586013856091e3136426988f091ff23ec26689008e6f130439b84ba91eb05fc27948398bee2842407c90f041225e23fec209128d1cbe2a685728ce709dc17745758b362c043554561803204c46c94415922608244bf42df8dea344216ec5f90bf62662134c59904d9080e283849283fb134c504417783fa080c50c826903fa080c50b8903143217840bb896306861bbc38f87450e0e2ac450a426985a20b5c675896282ef07f41018a1902ee0c5c4cd425582fe351a101c20305ae0b4412a81fd0591080e2ba820304d10b2618b8319123909a60fe825504d205fc27e8ddd066a351c23683491b960b7416f834311ea23fc68982c885bf32fc18a850d13290b764a6880f12b109a66a584cf13d109560fe825512e61cbc16b81fd062626a212ac2d1190907f613482d105ae07f42b08ce912cd07f613482df05ba17742b082550a0e07f426384930922049426d883b10721ff20fec2690ac219cc0fe82d7179d07f6339856112220d0c10482550a0e09a416b85dd0bc605fc6ee86e309e6147c20a811103f919ce13482d10ac225f42ee86731bb909562b0826905ae0b4412a8afb09aa33744a84bcf98d62f3a57dc2690ac2095457d82d7179e17bc1a18b4a95f709a42b082550bba2bec6ee427584ea1aaa57dc2d10ce520be16280c88ac320bc2b0826906321774204817f09fa13cc1ef850b176a0c5c16b82d1123d158641782550a0e09a416882dd058e1774640817f09e6147c20a8125196e141c2b0878715f515862a685e30ac132de28387b715f7137c57d4c9d813e06ba417c2690bba377220ac507092e06c420a8ca284d315d4134831904a909a61348575840615d2134cc9d105e09a44b38177062e267a134c269105e2314385896884d33274417826905de081c5d186f3184e1bfc55884d913e523ce26c88f284d309a464ec82f12d632166cf825498d7178c1a1862898cb0c5c4684673862e19cc4904c5f978a25d2417c2030aea20ba618c54b178a30c42af482f8e5e37240bf8d47066a0ce4632882f099e13546dc482f82fe351c4178bcf09fa09041a4817f18be1aaa417c241105d31960bf84fd04820d246c38c5f0d56133c65b894898bf1c943918709184e0c0463683df0a1613c2417c343041213f40bf85e31bc218bc2e38c6a8e5f1cbc101cda702fe31546b483390d6e080a397c2550aeb11cc6ee435d89be19a213bc211042e00ca134c5ef1bc6379a12ac255121a27f42f282690bba0b444b983430dde1d1451486e30a163504512426984aa28644fe85e5121a20b40bf8dcb1a8e0cd419c8c551ad225cc4d483490d6e080c1a185fb1aae283212acdcb04aa25ac13482d71b1d09a612a89071b9625ac1a18a210bc61bbc39987450dfe2ac450e42558aea09a412a85dd122205fc27e86e309e6142c1ef8bb5121d09563c4817f09fa0cd419c8c551ad20d2435b8277040705fc19c820300620cd41ae84fd081211e428f84f304aa317c1fd42779baa24040888d85105d09a62ba8dcb04ee0b5c16385dd0bc609a41a182090b87181434f811905d509a6492897d0a9a05fc27e8ddd0dc613cc2858c650a3e0f7c2e18947071e09a46a645c38f6e1eec62f80c912fe0d6c6c8840684ef372c2f1817f1a8e0cd41a485c312fa26bc10482768b8705fc19c8241066a0d2427e85e30a9a32141a186ef1bc21cbc3a285c307be36dc30d4c8582fe0ce435b8d6918aa13f46d38dc502fe351c49283390406090419a835d18be09541f48c9f0a16101c4bf417785a2365c0bb470b8b3609b22bac8fb1b9625543858a0485931d1c66d427789fa05fc2fd82c9068609dc66082410a1632720bbcaa306b21adc6a785ff02ed101e2cd8dbd190a15d213acb050e4909b62f184070dde1ccc69987150dfe16d41318dde84d309d42bc826904d9101e20387150dea1c245d182691bbd379e3018c3117450bce37a86db17460bcc2444b75903a1c4a0d3c1a70c9109b61368b749b2f00b46cb4825904a186a6c3c95d12a2203e4178d87101d0bce088820705e5379622c8aec9bc7081c17744078a9a16d4132826f080e377a373c5f90b361b9c2964de1841209da67accf51bbf15342ba4ddd89fa05fc37184f318ca36aa5cac71f0a9a2e526e4c17f1b91376e1d7838a9a0b1184682470b8bc61c2a6ecc5e31a65371600e802d1b89375e05a85229b9705fc6e54dd5901e24026e9c71d0a5531d61ef8c749ba311ec1d8838a9b9f11ec2ef4dcd87be0e3420e4dc79b8e12226e5c2d11b9331543354dc782220bc26e2c1310359370e2868d0c8e3b1bb438e4dc1869233ba6dfc6d90e2536f62cd85fb0c2d36ee22483fa9b730c544c34db78a16327a6dac2410ae936ce6b88afd178936c6229850b0a5506b60d681b101c6027a6d7c5f50be2262a61ac6ad1869319605b8c649b5b110c1f4841c9b5711242914da99b2a0cca12ac023040a09540644da780fa00a46b44da5862a1f220bbcd4706b205dc0a083089b470c5c48d4da18aa616642ba4d9f824e0bc26cec4db09a6255a19bc335066e01fc6ca4d9b89a224026ccc07d00fe0cda6cbc17b1ad1365616e82df0065364e03e807b0361) (q (ReplayFast.packedGroup 6 0x2c040194e298bd20c2c18781d71a262c940a04c23846e308c2764e278aee2eaa712c0e903e1340e6818032993f0fc464f4aef83aa2bba6f6c5071bd9388e5d284ff09ba388602a84909c3f0d3416683249c3b03fc08184ee9c37141c24b4e198b3a385e2fb8c589c2b01fc1558cd0997b28442668a00974f10ec6504707819a01aa2dec2ab04bd16ee2dd87070ae62e9c2de8cbc8b771d2438f85bb0c31384e28284989c23150407885429c1f17943774735887607cc1bb87349c1b20b43c482090f7529be0a6816102ca29ba705c02d0dc9382610082588023074c19880109c0f08043724e0589c631025efc1d5030d098e0ac81dd16122f7a122c30306d907d60fa826304890a3603b828d04c631fa701c2f916a1369e0828da693f328544fc84d5144938062238385076909ee167805305e1003e13d83a9001e004c38d4dff8c120a0a6fec3f1046d167e2cf850f0c2d37ee07e81429bf3075c0a24d458a2e3514276445d88561172520c46f099629042444dbf8bc62d2c2df8d2c9b4b17c42d186169aff23ec26b890691e7136c47948ff91e223fa16fc59b05be2e8a56dc3490e2a2b6a32bc2f901c2195c18d48a58e2a1d142da88030ecd228e1af836e913732946fc88038692200a10dcda51b7e217c45282071142229c4518a3d194a35fc10d834905f2226c43785ff059e0c2a6fcc59d149a205c2da4df7947a0be46524df5867e37a26f6cc25092136964538da5062e21ba6d2cda51b7f0c644534da5947e217a68bc42f038e345a68ec36106d9346e382874899ef0b046084ce787f213b2652ccef19722932614c0df085e31fa5ddc54d0df21c1c6f6855e972b015c57a4b898bc62e52554c1c900fa03c46524a718392061a40fc0df1a35206602d8cf6902310e404440ed81da018c0ed8d1c901b10cc1bd83a6901313e461447999b7e15aa163c799058e2aa406080bd0a46127c18c850d1012131c3ee480980ce019440447dd8a1a1d023ccc2c71552131c3cc83150f8a207c40883491a3e2032163c813018202f4291879d093e01940318819058e05240ad8a70858f1edc3e487b700ce01940318309061e0d2416382d719b61f743a2833d0d2e0bac103823f05822fc2554c49f00ca018c5548b891026134452d4b8980ca018c26d8a5a9553008400b8131018202f42918da51bee2aa423984f909de127c0328df91bea1db4673819d17762e226fccaa9099e11cc27c84ef00ca2e240108017025606745ddc14b177537de3cc8319102537d601080171be9369624f850d1b4a1e626fac1890255369618c881899cf134424f4b61887607cc39a481f80ce0194184479d8f3a0c6440f45a98ade16a2410c207056a08fa3cec49f0f3a1e6428680c1017a148c40f84cf00ce01943a0880986922024184878a903f1edc3ce85e7093e019c0328819103e1f54184834906b21f7419e85ed1981207e17b860090331434409480980ce019417d82f916c11e762ff879d0f6e1f2618987d48f3b17fc18c83170f15127e410849f10121f243ce88190bfe369240cc82110321f243ce85dd00ce01941878da49033208440f8819093e2024034806509821314263850b19cd37ce6138d0c8f93208424f880918360c5c3e44df189be2f9260dc5ff1505127e24f8818902b176c2e9830e893f37c43e4806700ca0c241a488151042126c06080bd0a46207c06080bf00d2167468f85ad093e128460d4df1826e2052618c2c70b9520566f884c710420c5c18c87c90f3a28fc1038815186220626f8c49b1042030405e80af00ce019403184d314b629bc18b816106321f245a7879d06120d6454181f10a46022c2ea81a509dd37be37a8709149a37b66ef82071bd709041414d27813a0a22401c2b506dd18ae2c8862a8993126c3f988030992208251ec5f7147932d61498cb48157026405548f589fa23d2641c61f19052dee2c78b7a978f13dc5e3435b89fa0d6a330c4f90cc132a62f38d26884303f4654441f8842184420f40e185f2038239ac5670e6a2f6a6f4c5e30ddd0af616182bd0191378608b87309bbb17cc26986029bab0b541784cd181e233426e7c3410ddd1d063a086aa811b02346804dcb80f602042124dc982760c3a681c4b11a05366e27e8d9a9b8b176c2e9830c9b7b08941024d9789fa365a41cc5ef1071366e50484f301aa07540644af183d60dd20d9c1b3035e03fc5784d97970a352c019447b88f60e2a5f3c5ff1b9d273e26d89ce978f14543c14bc39b36241a57cc07d00fe0ce257ac0811b2d2bbe0ed833484e309c45f38af904d62f1a138caef04c609c457a4aef95de099c5e14db989622ef21adc17d06b52ef623c8bbc9b6f0a7c12c4da783a2050252dca5b02b605245374d9f83a2041409f4d9786fe00ca470c343067a2382546c33d15193646154825e9b0f17741784c85861e0c2c0eb814098d3186c6348c84907317e441c4be397c62bda6c2c5db0ba62ffc17884bb03b2047409f4d839b5613ca6b4c2cf1779355e1f6841c8e7b1cf41844d4b89fa12040be8d4b1a9b36ec2794d4b89fa282427783fb02fa311a699c17909dd344e18781090bbd340e2ff8d029a2304740194ce985a60b540194aa18bde1aac1a48aa089630b6467444a78962129c2ef4ceb88f22822674c2db006533762838c250066047c2494cb781322eca642c5f71359) (ReplayFast.packedGroup 6 0xc7471a40a5805a0a2c0528229014a08cc5628291158e0c0c55c8151199902961458ac1053a2b5405285ab15820a54561829b158e029c198802f004e008400d8d95014a0a7456a802d146e15fc0548ad301d611f468384b9021d03ae2408e4a81532b0414a8ac3053a2b542c08acd0ade0a6c56380a706622aec18e828f158a052c013828b014a03ac52480210e1a2af40e88acf015203dc5df865f0d9a0f9c1f2837b16062b2c1dc816315a1029e560828f158a052c013828b014a0a6c563802101920a54561802d05861b92052cac1052a2b0c1478ac505362b1c14e8ad5051600b40a58a37014a0d8c1b2825f05b62af42bf8d13060a053a052c29d15aa112c566844f15960dec2288ad300420744567829515860a3c562829b158e02a405380a501ee00bc00d8027063a36541988abb177e196432f86cd07ce0f842b78ac904f22afc0f9862700720f4c52441d1853a2b540a584451a1506d60b38ad0834f016c293842f01b21b1c36a81b5070a111c13f81a6836b03642298acd080610ac22d414f829a2ae206ec3bb1591036606c80dd1cc1052e0a58acb0d020f1c524414b9cce2b3c1188ac1036a10b40a58ab903ae07440ec81cb158e2aec5698abd053601d406e83ab1492053c24e8ad1079e335c564414f84622b040a58ab903ae2b1c14d81b503a22aec03a8e67159e072c55e80dd00be10b46588caf018a030c0a743ab9cce2b3c216814b1572074455d8075036a08c4560805f03962af406e81d7158e0a6c6588caf03b22b4c06280c307b62b4424e814f875616b456a414b89422af40a58a49029e3952250ce67159e10b41188ac1002a07240e781cd14922aec5698ac701b21294327414f9cce2b3c2168231158212840a78abd002a07240e68a4915762b1c06c864e9ccf1a041ec8a489ccb0efc5654e638402097a118c231157a00540e58e57149108c60ee8161149208c40a68ab903ae0db206bc0db01ae398655e80151491333611a8a48807b00f45694c09845e2afa5b0c14d15791a060b08abd0396395a2d7c61515a511761db8ac8854b113c1da40df855e08d4119822f14922b1455f824715960a9406280de877b058455e42a5855e16b2123c03908a60eec1528ac90ade35fc31a8ccd0d6a091c561821f159a100c215837907c50a9615785ae81db0dec1d4403d8c2a2b5200ac3c71596005456382a508ba08d45608b6115aa08ec55f83d907a60be46048acf159219f421683770d8a00f41d34015846a073411e823b15822afc0f98015158a0a3c604867d0d8a2d8456a82b101da00f404483d3159103e61de8ace802b2afc17b8ac100be0bf455c80f90d022aec07b814507a60f1c1ec807509362b245658acf008e10b41bb8aa70029397e55c8303158d397609f8ab8828f126c25281469cb72ae40aa815115a239661ed8a489caf054455c4e4b83b616047254e358ade097a075c06301d6032256fc58115bd342e1478295158a342c5614bc988562b2c7008acc9567059c6798ad088bb0a3c5e440df80c22b1406f803900d618d435e8c9708ba2b0414781f317c2087456a82f708a2112c5698acd165220340e281c109362ae45598aba88bb2b1406f803900d618d435e84290c722b54228844b15a62b3403c880d0936129455c8e351b4e0c0c55d8ac7037e11720a3c147157103b621c80ed15a52f2611a8ac096c32d841e9837715910a9611e8ac4807b126c72b82a51572072c01e42a58942395201ec0e91b4e05145e48abb05ee0a9415882ab055e0f645628ac715862b0456780df03ee00f272bc45115a6127472ac3db15a135fe06c806a9a670d945634c0380ee300a65ac3d9159d1a466998691196934ce2b3843b195e33241d48d1980262f6a5f0c0df053a2e9a076c433085a2b34567808101d918e6562829301be2e9c56085b1045e2afc01c863900d52d8611a823b15822d8455f4b4f9a3213125a3c2ef0d32014c09649f189b2136c4f84a85968e2a140a88b4e968f059c5f048f391e635fa59ac4b10e9904f609e8b098bfe12fa528c4fd1a651e36115836c880b05840a88b468807101459a8403159d101620283ff1599117614888188573036415c83ff08b9042e085818684c72c241318a508efb049c6c947778efa1e3419f87769b27141c6c94e5388b214c2728c46f099612223bec33d06861df2727c0df03e9392605c80b706c639225c6c07b00fe1a1a5b6c38d1b192c76040807f00fa224427a86110bb2162a448c0bb016e020403e8b6c84cf09ac1338b1c8f7f178c448400583321efc0024b158fc21d120c6c18d16212ba65748b8d031e2c52726c1990009392e29184f709e52e3e05d80b9010201fc5c74e4980f601fc6cc800505820e943048284833301fc03e819894ff053453f4e47805e11fc11b8bdf97be13b26d4cd651771093e722824f1b5139160198185066d38fe1f4851709d903961298c11050e039404e4af99c7e2552306c5d10c1a01fc03d8af9050a0012721c365061539061e184c49c7f0e3c4a34e3985ce38e2369c6d30c5d38f60f685429c77094c5514bcb85d22932307c60f0c0e2f2c0644e398a960ba469647f38fe6204a5e5c51b179527ce26d89f29c6f226408c88689c6b04fc719c02d045138c608c897886570b2c121832a9c5f17ec1a68341172538b63b38cb917452eee15a8bba9c57))) (q (ReplayFast.packedGroup 6 0x126c10e81370151028601c8ac103ee01dc21680151492029414780d700b6003c0a580a11962190c664849b043a0bfc054c1411571028621680151492029401c8ac1051e003c0a581c31572028410e867d192e18d407d80090282126c55340a180720be45604039807201ae0798ace807300e456580a5056a0054524863901be2b5201cc0a501ae0054524822f00d62afc5698039085e036456a85b10152028206cc0a5002a29241178247157d02965628233158203cc5678015149208e455f80391afe18d464b80e102c20292054c52708be35fa030c0ed002b0f6c00a8abd02ca2b4202fcacb15820a3c03080d90852003c0a5869115aa112c2288acd15a601e41bd805f19be1b1c6588c890c6a32bc1d38147093a0bdc0548ad080bf003c0a581bb038a2af455c801501d6292440686c30d8a322431e810500bd03de0e281c71cbd01ae11983c3089a2b1403583b5096e054a035c37d159200ec1c28acd089a036403582b90b622b5415780f6820f0a3c007814b198e332403a8153020b0bdc09f40f78c7a1acc31a86b508560eec5648b0306f2207c1f185a915a903ce1ea8ad107b203b60b38a4881d7003c0a5849b028103762c882888153017c72c40a59a662af2007c00f15720294524801516c1029e3518ad2814b003c72b40a187862b4202fc05f00d501d607d805f800e087201ec4a902a5003e007805f15aa0abc56082b1158e0aac5618677001e017c56a810515760ac456382ab15860c8401e80f700ea19d202fc0a10cea003c02f8ac505422b041518ac7053e2b0c0528acb05f20a62052c00f00be2b1408282a3158e041c063802f076a12cc2d740a1820a2aec007805f158a0a8c563829f15860c8401e80f700eb32540ba405f80be2b040828abb001e0ab456382a715860c8406b81f51811017e06b80a115a610f402f8a4900ea0f1c56540758d2232d202fc03d00be041455d8075014a32c46578cdf1912052c0538acb0ace2f6c110801305ee0eb424d8144814f00f40828abb00ea029440c803b01b90286075805f01ae00f40078105157601d4052802f19be32240508ac7007a041455d8075001e031c01786c11596159c60940a1818e0aa456181f717b61b04565403d801e031c0598105157602940178021004e02840e081b7037e2b4c55e8ac702e200541568ad514922b043608ba71595003e0828abb005e029c0078acb007a07043608ad2807b003c56580a9159a041455d8075020e029470084af09660eec1df83c715a22b4c5648acf034e2922007c0f315aa009c010814b014e0324065803d1582041455d80a50ace10ec0768abd036e003a076c0cb002a2e9c52440a981e62b5421b80270042052c05380c9019602a4563803d1582017c0828abb00ea041c05280f701da2b2c084813b09660d8c569831d0382324c5df410981da2b2c053802f076903b60798ad5007a2b042b380ec81e7029c2d640ed804e00840a580a70192032c01e8ac1020a2aec0528433001e06dc55e801502e62922053c03d158203b40538ac30852017c0828abb00ea02940848acb089a111c2278ad3159a2b540e085710c9a1b340794109807a2b0407680a7158607dc214805f020a2aec03a80a501ee28d40848ad508a2112c5698acd03821924658871b193632bc2b28569177e203418f8323094504260fb8429020a2aec0528bdb0ace19f460186c50382043c569837b08922b32076c105021203645678443087e13d2053c429007a2b040828abb014a029c0e081b715a62af4228844d002a2b545658ca11491029e214803d1582017c0828abb00ea02943248cdf1962193464d8c89195e1b340538ad501da111c56585671a32043e21483a881db041455d8075014a10a401e8ac100be192464d864d0d9a029c56a8cb1195e03dc0168acd021e097c18e8bbf01d9043e566842900ea029402f864d0d9a15bc07940ed95a61134565856701d903ce21483e706f60de406e8aca814f10a407b802d089e11442258acb15a62b345df837b014d02a601e8ac100be041455d8075020e029407b802d069206fc079810f029e326c0ae8429089e1144225864d15962b4c56686cd177e0dec19080a907cd05762d680f2829f03cc0828abb037e01d4052803d1582017c0878649085216b2087c021004e052c06580d90192111456740f38042009c0a58ad501e6032c06c810f019102a62b780a9158503ce56a8105157606fc01e8ac100be01d405280eb19be32c46448caf01e6126c0a78acb0ace0eb40098646829f12dc2d740f38b5e00f4560805f020a2aec03a80a5037e03ac6588caf19be32240178a3b1596159c17c8729044503ae0838105087a10ec21b8ad315962b342598e0081530cd412f403d9c660c0c5638021004e052c05480cb01b203245678445088600f2054c0a9159601840828abb1c660c0c56381bf020e042451b83070bbe0bdc03a80a501d62b540798acf085a337c35881bf014a00b4523835715860c742bf85bc81e7041455d8e3305ee0c0c56380a9159603ac56a8021004e052c6688445019203cc12240eb80c206fc03a80a50042009c016814b0876337c358869301d62b3c08780c915e603cc55e8ac50cb605741308a47063a0964561410f959e110c2d740eb846a29241198638815338cc1818ac7027600bc15283b515aa11342d740a787ce) (q (ReplayFast.packedGroup 6 0x1ecc0ee81eb033e14c40648453044e109c00a839b1b7108d64ba897d03ee051c432897b0f621ecc68f834906e20dbc5e681e703d634520fbc94312fa08744b3897b08b2051c4328c5f0e5a1bb4295850b050d051e4bd8235043a259c4bd897d028e250c22c8db312e9051e2f781f30bc2180c392872b0e461c9c3188c2703ee1864465834908f213ec27683ed0b2606244bd87b10f6609fc2d98bd908a6093c1cd8097028d0a1e1fe8ceb1a7a1024499821d12ce11644be89750be20a1c6aa8921069a0a3e2ce81b4850f25f42638db283e7142c2f781f3043a259c143828b899e25f2143c97d12f608740f989670c061c8c6138dc312e90836160836c81af073c06b41f392de25ec4ba85e3043a259c686859d0a9638640de87450e8e1d2422b86f50e0618c4526855d0ada16d4023808903e61afc33786ef04de083213fcde912dd087610e897c84f7179439842798a92157210ec27904f607bc0f6821d039e14cc18b89210f621ecc26984d912ba254428d8ba508e236341ca80c91c460d7c6278b3484f7187c13d827909a6136427b895d12a2151c1e58d8c84f7131c13cc21d0a16091c4bd425f8c3e140c53a840a848f307411ac59d12e908c615f882e843b187c10e42238bca378210ec97d043a25ec27b89751b661364269895112de25745b681a6843f140c71e421d843a254427f8640843b114c241821d0a82140c432812f022e087c4bd89750b4a08862ce8b38843f13644be421d89c225f44ae821f043a07b4432421f88a62edc432821d822e29020c9c1930f5d07de1a3862e83eb07bc2a341d18abe1a6c0c741c7838e28bc2d18a30838f166c2ce8a2c838b154c2d1856c837306ec0dc87408387366c1fb80c90383148452841bf87e2308c240812d00aa01345bd41bd8a96343468d8c06836f162c2c282ab0b5906d65ba85b2834f167405341958a0a12420c9c541186a150a0c7c2cb067a0baa0bac23f02e70ab41144171832614b20b1c5271a19057610486f50d2e35d42af415b8bce135c08c815b0bce170a0adc5c90e61054e07c855918c20074095414f88e60fc4611849682972c245b1813b160d05261a3834111d501062f28194807f00d401f80411511051e27d8426828b166c6ef4135818a2cb2087cd7f085a2fb2086c103090d0276071804d013904262c78bf6806300c412c825d0556169a083c59104a60a1a082c4590b6503ee13d8a3e81f300bc00f812a81ef03dc08b811910cd03de44b811512a503ce489890708b223ba06ecc0f01ba136426d89e681df13644f940ed8102112458940eb8c120dba06ecc0f01ba282a06fc4651871037660784d713dd036606c8b0d02b629b206cc14902a2296206bcc4b0a4502a655a8ab70c2a2a92053c54b0b66205c2ae40a594de2a12050c2cb068a082419582431916063c1754079868e30ba03bc3991c2501d612182cd069a0cfc192406b89962faa030c33f1259017e37188f515de36aa02dc1db0a4500f62c882530b1500ee1f886848073164c65b40158bb6174c185401394b605540b38a4e801f0b1c3ce8be2801b0ac459040098b4a16b4225858a8007000c72d400781ba07fa001c007002a292400180ef0779000e035803b01e601ac24d80030c6a1af4562800d15820a3c64b800f02962b3c21683a70026041410e4003801e052c09f801514922b140068ac100d6126c17b800315a612b40da4003851e005452480070872000c0dd8abd15e635fc03a8009154e19f2001c00701960054524805b01e6000c567400d958a01ac24d800701960054524805b001e052c09f8303158e0a4401e8acb001a18d4559816115a62af421c80f715e6000e32180031afd003601e8acb158a0054524814b001e04fc1818ac70522001c065805b045e2afc0308ad119e62b4c21c80f7051a2ca45618acd0c2a2b7c56a4007801a001c5658039089a2b4c0e28ab9007b0054524800f0296059c0a084af15a100e600680a1159e001c565806900722b0405280151492052c01e8ab9038606f40e28ac715762b4c575807d02e22b0c56a85b100be1c4201ec03d00d7003c0a58140807b00340038acb002a29240358ab9038a00f4569406b800e00ee5658015149212bc0da400d81422b3c0358007159601a4052803915820a3c00a8a4901ae052c03b8ac301522b2401d80a7103218d403c800d192e2b3410e844715d60be456340a9800e0eec565407780d6029401c8ac1051e005452480d700b601dc65880151492029401c8ac101422b3c66380a71592001c56583b9020d029e01d8d7e8143001c732406b802a29240358153000e2b2c0508ad3085e03e2050c007159612a407c8007179101ae0038acb00d2005452480a500722b04007814b027e050417b84b715a610bc21e8435159e2b545668ca705562b0c44a8c970c6a043422e405f85ee003c0a581351cb9001e03583a3014a00e4560828f002a292406b814b17c2017c2168ad501422b0c03f82ab0192019455c80a7000e01e410f8acc800f016c65888190c86332400381370439029e0e180a7158d028601c8ac1002a2924052842d17c22b541d1805f001e028456382b10152029c55c873f00fa020455d8acd03820dec5698cf319fe041c2b786cb07cd029e0e280a6815300e456081f700ee10b400a8a49014a0a3c06b805b001e052c65886431992) (ReplayFast.packedGroup 6 0x19c032836503e2138c5bc82f916bd14de05e80af00d201945c08537169114ee05e80af00ca10145bf853789c607c2296c06700ca018c53182f90c6a0d940528a5f09c6078424f439186ee0e42201c36506110bfe237827a831b06343124247817a02bc29e81f0831b063403280630806187c1ba853d048e19d40094247831a100c30f83750a7a14dc57b853b0cb6018c033823f040e190c03282ff07961784248824708761c9437a866f0dde0d1c3bf8a4d0f0110ee18b8ddd0f89100e0c6840307aa0f2c3304403831a0bfc24f806300ce08fc103845300ca0f5433b8403087629bc298443b89b6127a201c6e90dd61bd4393860309aa1fdc52687fa831b14b431282ff0c3e01a4033806500c6190c11f865b0cee0dd4103843b0cea0bc451c85dd0bae2d3c31f86030e4a1bd436d866f031a100c52687d88cfb163c28086d0831b1fdc0c6880a8877187c1b783490cb61784034806309c618a41ee850b071a19f43bf843b0ec519f62858cbb0ac514b631282ff00d2019c031849f0a5a0f741c6823f040e19dc33e839909b6019403186030e4a1cb437a86ed0ac6209c3f18a6f1ca519f624f867d0fee136c340cd650ac519f6032806309aa180c39286db0916044400946778bda2a0c33b452d879e14b2337c763149a1d92296c4c70a5a018c24f862505fe02f40578067002e190c11f863d040e07c404d83750c12182c21385ef0c0619bc316872508b21bd43f18a4d0fc914b6263862505fe139460d852d062e1f02296c2ff0c4a306c33b86030e46309c24f852d08da19f452181dd06da0d2414d467d8a16196460d80bf017a008400b82f1025a13f4371878306c6022c1b646778bea17c43e7452d893e306c355852d0e4a142c36d86591b8d14b635587250e5a1b6c37684890a5a04440ee8a39017e02f41b1836c8c4b0bfc312806700ca018c0108017047e081c3d287ad149a17c437c872b0c06131c00984db0256196c24f462586320bfe033806500c608fc103883d105620cc17f87d506120d2465242ff906620f40318067047e081c06080bf00ca19dc1a485ad0b3a28f417f86248cef019c031823f040e329233ac021002e196c096466f8ed6190c3f687848cbf1d5c18a87548cb7187c65944c989921fca32cc06900ca3012327c5fb069a2092326c3170fa5190e03380630582190a324c4f90fb50dee1bd82c68c8f0e3433046458132164c1444643842608fa320c4df09c60b1a31fc4d909a61fba31ec1271b0e386a31cc151169118d6033806500c62a4417e8a64880b0194031840514ce053453e462b80ce018c392872b0dea18c42af88210b6918a627f863e8c4f16642d946198212176437843c588e60f1230ac1eb132917262f18b968b87359c463834710c1028637986fd0d4a1a2c34f80a08b7b21441a288cc8b7717cc2fa87c48b630cfc1a088528b1716142c582ab1c110c7e154831e8947128c2d9418d822e3942003c0070501062e0c5818c832301f4676418b95d206440c58ae48b5f166c2dd45ab8bc617944fe45a989c6169e27f84988b03309424b457d97ce340a2b9c5df0ae3120423f80328ad3135443640df8b26037a2b2c547039e1502225c03d089618aa299c96b031e2702294c341067a21a2290c59119c112e618c8970896716442ab82510b0d12be12986868953084c17a41ab8bb2348469e84ec80870ab40d58042894b01fc64c432f83a60cbc08540cd819a2e9a251c3ff0ae5128662d8db10de1127617e877a8097018c0258e2a830306042908782890f0cf4422447d8c22162222fc479097d11764868913194a243a22bc55507f21632221c3f7085d10fe2ec857d09e510ee1a38cc088730d1c46f4435886a133426c8998886b261c269899084cf099c001443391ba0c4c467442f89ee145c278429587260a52158c2b11a1e2032206c38f081a1e82211c423161e1072215c0f91945102612885571b790e1623b8384840b155c10244038bc6373a1f2c4590b710f8e1bb810e87c312c40198557164904f628e813c879301ec14043b9817212c41dc43bd841e085401943b98bfe321c59a43b788e21eba1dace37022e04544aa43ad982e2ebc2948c14875713644e743a99446135c50343a7943a3504510432782d60c9a1c2c09702550df611981ff05010dee3ce8be486af012411f432b87920edc5ff4325819e1e0a191c31912c50c7e2eb85d10bba398a183cce3067a0d144414305868a0d0449542cd90f60b3442f430397be13ca166c87b068224b20e2c5f703890b2e2fc8d5a85870fb472342b989ee351200dc02d00350ac62198bf2843f187c10f42ad885a0222153c4f71c7d0a9601a87068547127440842a189f2191204ec1a301390a7e2388e22853731b463442998bc218a200dc01b1a950a5627d8d56851717ac6b4428789f636b213fc12b025e015433042478baa3142118c38f09aa389a10ec4530b7107de3188104828f08744b3814712ba0a2c4bd897d043a259c0a3895d0a1a091a0f9caaf06d9051e0a3821d12ce136c4be414792fa051c43281f703e610220fbc97d12f625d45e2872d0dda24cc0fb8231124108d61628af084630d3468f41f792ea25f40a3886503ee14244bd87b10f6608d4304860703e6347c1a48ceb08f22f3427783ed14a209fc118836c84ff07dc5e6814710ca142410e89670f62))))) (q (q (q (ReplayFast.packedGroup 6 0xa1e14385228cbf134c26c89e88cb3136426989ea82370d1408d827a8ca30e5415d461389ee184a326cda70611112640484490c71190e21083088c83079c27e817916f9070623c81c08c7f124c095463988e613e418180ff09e518de0588dd68c6b17a423985de8c1f04a43074633811e0322249ce21092518b626c84d3129118ae1ef82a0849311cc12441f582d207d4064429d8a0e177414e839d0cf1189628a8d548c1f048401945cf88de088a2dfc2c506d916ee27b85470a8614640b4458186322562124c5e91aba09222bec11f001d15ce10386448ae309ac51f4567871a128210ec7410e56142c318821d190507be0f78c7085a30b44177821718aa28e429ec0ff025914ee1c681111c3514de72785b28993166c082410f8a12043a258c1cd18f607c20c9c47109fe064a1dbc4dd076d064e5d284dd0325117e28a845e894b0f7c051449f87f2161224ec2430289097e2cd80be843f07b45d0825f043d10ae2158dba891f080412e4481871a1a02234c209031d116e16282bf019110ee0c6828088631bcc37f8dde885b387413f41d783ae1312007c00f0b01104e00784a48323003c0c84411801e15ca202c00f0ae1100e007857c87c3003c1f043bd801e0ef21dcc00f0771070e00781c284bf003c12f40ed801e03b2086c00f0219052e007814a8743003c6534397801e2e52006c00f00190e460078b3486f7003c307424f801e093a1bbc00f1c890dae0078dec8697003c70a42bd801e0af219dc00f1b2d0cde0078af48623003c6dc42c7801e0c4215dc00f19b90a960078ce8853b003c2584277801e3412135c00f04ed092e0078336848f003c5d441a5801e2c5a0cac00f15d50636007824a830f003c15d40c9801e03220b4c00f08d100ce007803282ab003c612413784120742098c8170209043e0078099153a2fd40558aa9036103661c782310b7e170437d855c81a72c145d540c198c6063a05fc631177616d205ec6ed192102be1298d5f0079026e03483311bf902162288d2e80d3163c1f886a30b1100463788c9f0bb213ec1f8803b002213c2033c00f0ae2339c0194065801e0d2a031c00f0ce5010e007821104ee15542b9403f8e3a0412012c4fb07e2163c37884f10b9e12040c34023872e0652010c00f0246344200bc0fd0281003e0c68239007e008c00b8085004a0e842848021001e04c4600818d00ca018c17785dd079e02940ce86af082613ca007cb4d031a2e4401f81ed00460f3c007402380460634033806500c6010c11c8a8702a22d42021c04300460634034823900ce0194031809b14c20d940b08b4280d302bc09b80850faa1f0426c8023031a0b043ea87cd0ef201a43de833f1b7d01a60c680af047219aa021c023015e0bf40aa8151031a01a40318239147e2a2c3e787d50f9a1f4c2a58bc50ace18aa011c0af0bd6021401f818d058202fc05e8023040e0bbc17a866b147e17742eb825901a603641ea8247093e139424d86590a1603040ee836506760674021810f05fa1f5433b8a42821f01a40328169034a043c5b98b670ca22cf20d2c06516ee2a7c3288b4082d301945b88b650ca22cea087c42d00ca018c02383770112043c3618a6519120382021c06900ce01940b4815116ba2d6456c8b5500862d5a0b4c06900ce018c54c8a4b15262a54547804384d6010a060c0af040e021406c824709ca126c1ea8023017e0634160866b04b2101431680c100d201940d2873502d2058431c41a580ce01940d2816102a22d12060c06700c6030402382a506ee0a740878a9a854b01a4032806317060544555429d808e0ddc2168089021e1b0c644829c8183063406084c2853b0634060806500c60a742618a72853b0bf40a6889514f5091e10380af031a19ac51f803f017a2a5c20541a580ce01940318a63029a29e20b4c06900ca018c53f8a6881b302bc10382ef0bba018c01f82f50bd602140c6806900ca0f74052836506d607b40d2819d155a303420884f281a7021401f806900ca018c26384c1014a07b426440af831a08e400b8085004204c4160806700ca2d341b28309015e2fc418b878b0f9a08243bc40af80ca019c0c68017010a00840988b4d06ca0c2404d87d506321e2a04dc49d1c062d4a042c03f010a18f43208660810b00fc28380850c820f2c1bd861f18cd02160c6803f024e2e4201fc18d0472021401f8021002e0bd4177812d0bae37c2042c017004204ac1c88017004204ac18c818d00ce019418b8b4d08061e2a01fc18d05820214247809b007e0c643b9409b891e0194033818d002e0084042812b169a0d94184864c807f005c01080850256019403180130c82123c0328067031a005c010808502562d341b2830900c6004c12380d903ba0b1c2638525015e0b0404d82b50ebe000c0698537054a0f3c21d803f0e561cb431886330b6a10c422d87210dae29540b48a5319920a745b54537810e197a296c319028d123e00b8021010a04ac1c8c7b7031a019c0328b4d06ca0c243e442a5831a0b0400b8023043102160c68b91010a04de0c68239147d033614e80cc810b02142dd818d05820c5c3ab87790f8a0d1c2698b4a810b063416087870eda204c3ea81370042005c0968483015e0634160809b00ca018c296816102ce14dc29e80a515ae123c04382a50a7618dc35c8085072114f60c680bd015e) (q (ReplayFast.packedGroup 6 0x1f2c052412986fe0fb409441358452096415a85db0b0e163c09483370b1a165c26187b705fa04d44c289ad13221e844d441358d5617c439587190b7904a62ed85dd07ba0e2c09a83a0819b28fc15f82f505de001400486b502460b142ed85dd076214741e7838b07e6070406440a9922628c44e689b10802281a004c66b05de0afc51f80050bba0bd40048c4b0d5a022c0d2801f0152380427a40a985de002433582f5011628fc00282bf1896069426182d30d5a007c094822906ca02a440480dc81530b0417a8d6f019a02a2094c80909c9007e2eb85dd1019002616082f51ade0afc51f8005003e050c004812909ca029202ac7b309dd00261778a3f000a0bd40b686bf054a0afc1608d6f003e050c33582d304b2176c2ee800906e20cbc3d98808801308cc16082bf056a182430583670b0e002424884c707aa0f0c213838b07be01540a481c7077e1efc5068a2b14321fbc2868670877f284c68489ae80ab0b042f086ab0faa1c9439587cf0891007e33582ef05a6096416a85db0bae177417a8a3f1016007c02a83bf0d720dc434487e503b6203672084be8d7318243058587084e20321dfc5d707aa0efc35c480d86060fec69e8dbb1a45202e17782f5147e147426f816c835b007c2ed85d70bba11ec26284eb09fa0fb40d648039006242a3fac99b1376285c3fa89029007269c4fd8a270802271218fc591063d1f3e31887ce8b632cfc51241498b62052444247fb8bde1f8e3f18b4a8beb17d45d647c5883a107c30485930b1e1f1466a47f98f1a0c2a21cc5e108721aaa3fbcc4b0f6e0db23f9c17302ce08a23f7c7350532276a3f6c6ad1baa04fa3f2ca3f0cd60d8a3f1c4491bce1cd23edcd4706b219323d8c3f3019119c622c87b0863f03ac1ba809d063e0a020b3c7d306d90336338816702a22e045c580cd15c519c60b3815116bd161e004858685570aac12c45898b0e162404080648a7f14fc33847d985de0b4c0ba42fd8fb20bf417c8b788fb3295c5eb47d58d3e2d2a29eca13140a29ac51040fb8d3203ec29e8d4688731c9436d8727091610e431747d38166030c0f847cf856a0b0437786c70c8216642da47cd95fe2e8a01bc6f50db62e8c24487f8806b00dc01a800282eb05d41b740578bd604b416a810318c2177a02ac05500ae0bd23e4c37509620dba3e2c5951ada107a0f7c61f03dd06d62cd81b48f8314e436846dd8dba36023deca0b03c2227a3dbc0c719891ece0ed8be900b51ec66e985b88f5b0bbc178805318751e9665289fe822f045c3d0c54b0819028e27080a28f03199405146bb8dea1c245dc8dcd0e5d10de239878106fe13ca180c3011bbe0de421b86ba8f3b0fb43c5c17d00651e1e3228ae117ea00e40fc835b072d17ce2f984cf169517c62f88b4a8f0b0fcc6ed478188e63534404477f87da13ca3becbf5066e00e23bdc11f07791a462cd857519f22fec68b85b28a3b175c35c83b10549146627b851881b3135406c415d8686057209ec13d0a3916ae19f8690887f184421f42c389f60b0a00dc02f00350cb62f085aa863f0cb418f47798bce38e20dfc4fb037d0b3e1678b468ee717646c241c388f2070a0a7c4fb029d0dde6cc837681cb1644072476d89f6308a32cc659197919ce33984d5099e223221cc76d068210e23b6c879067e21220a1cdfb1baa050a224c449068e0cfc440444991ce0d0442742f38a9a11bc61882f28123164c0488d00818b18e41fd80c5026611223b5c75719551ca6394898e80eb241450f89a100ea26fa307ccf9100615d2135c60f04d60bd23b2c59b11491d8e2a485db1bc6157a31ec77d0c791d7e0f08de480c7177423b847500c51d5e1ce83950c1e05547024755867e0d0c49a474791160d1c476473f912e0d1c47c47358e6a21f41a388e28e6b0cfc1a0884a8e6324d419f88cc8c831904441833f10a119061a0834711d107f626d81fc816302c43204729940623e403a89b48e43138c330866508e60ae431f839507f51c7626984d913d91ac63588841067e215a127c4fb0b26109c20e809701220fa4163824e8d97136c36546d78e3a1b5c4c4471d89aa133c4c3471b934213544c747119236135448c470d90c60d1c46446af8d5e22ea265c4cb12ad1c1e1a288728dfb25a426a89528df70e7402984988dd704ac0198395001d1b8e4b184d512991b5e26589928dab060c36a84f10bba2bba36ac18309e51b3600e820f1a4d17c62e085f50be236bc4c18b5b13491a7e2f8869e8d9713644c446c78d8e21341a088e48d8f0d1c19f887e8d8b35644a746c3933a13544c546c1865e074c09982f08c7b049c31e82f10d7f0e741ca82a48d73177416a87368d6b0bbc17a812305491a2e345892f067e231a28cc1e90a311ace26989b88d630d1c1a088bc8d5f0d0c1a388548d3f17cc2fa8996832714540c9466f8cde0a0a34dc0e3050918ae285862a8c7f18e420b442b885618fc20b4697862e0c64491451d8a3a064a073c0e7009d10ae0c284ff08e620242798517085516f646d833f13010b862de82e1068e219a349c4f706051a461a3834310ad1a2e19e834311c51a06580812c8183030431742e185c20d0c2de467989c6087a312c2c10cb5028e0518d3d0c4919de26c84db13e911ae05980c708d5146628c8544827b11c426e813c8ceb13e46c646739a76223a337c04f0509) (ReplayFast.packedGroup 6 0xc3a017c02100120844017804306c207c405680408087002417685ff008608441868d31039605b405681f0808708ac721402f8426085c09084710bfe0bb410887f906be1b9411c83750c12182c145816d005602ec2d685890ab1008600482131c9a0bb410b8211005e010c010840500bd0086021800904263934108802f004204d417682170bd613f4091840500f2022c1b687b30c020e1c50440438012084c7268211005e008410b810d008605dc1fc88f48087002410b82131c9a0844086802f00420ec4093811d026a044410381c109fa04fc03a80430ee61cdc25e85ed0a16147c11e80a90b4a071c06682290c2e1d1437a8a4d02e7286426b89fc819b0ec424d8c190c2e1d143a587090dda033423d8c1f07260ac464880a4819b0f7c1f680a5019a324439789da808713f40e0821704263934108810d024e047401082ed0222081c2f584c700860cb405481c702e634ac50481a1011612ac1b6837507020d24304845d084a0334094c26d025105ce0e385a501520cb4263811117a20fb41bf84ab014a1e0c045836d06920d8c22e846b075a03340948269185504a60c085b0819b04a44f14075805e04740e0813f09fa002410b82131c9a084401083b1024e04d410385eb00ea1dcc25e850b0a3e08f412e817309fa147c11e850b03820334695808b0461033628584fd07be0fb42758595019a0d8c02e80b3193903362d2836d03ba033211ec3f9036e34ac304808b06e901d627e821704263934108810d024e047401082ed040e17ac263804300ea34ac504808b0a1608c6550836c80eb131c35587250d4e17bc5e883ed09561e0c045836d069201d41188c790b360a644e1833f121108c637a8de718662c143d2407580ea1ca440182311bce2782021c217042217ac02184ab00cd060619f89c6814b27dc4eb8a190f42287203ccd8309dd00be09a800500120bb410882170bd600bc03c812d020603fc3008411014a318419c858309e613d430580d706e902963fb87c90c16387406b805b06d901e600280090422048413583950cc204840028009042209ac031802f026a0bb41098217098e123430080790c6a0e2431c84ed00aa142c1a4829b0e8a1d2c37a86ed0ec6286463788ae80f300bc300848d098e04840028009042209ac031813505da084c10b8635071218e427680550a162a8202ac36d0882035c3e9806704b500be09a800500120bb41088213042e04340178055025a0b4407f8339189a09041a4832d01fe0444103818108ba01e41d480a50453280426b8a1c80f308a46fe832d00f108a66fe81bc83030cb41038181037f19dc4f88ca501dd060607f8dfd030103561fb80d480f301e4052ccef194a02920dec9e5145628bc3d08a06830317bc35587250e5a1bd437681810222081c3a08b4b1a3e142c70e860b06ea07740de86630b8a157c4ec8e53142906f6449834711ed06065a5873f0e8e034c48587e1115901e64ef80791165029658a88ae813f0e3c5034055801200141088041824209ac1ca8674805f002410b8211000a04d43e4860b02da04b410982ed0f5a015470e850b030200bc3048111040e17ac11d809f037e156458084b500820e341ee853f014906a670c80ee80830cb40208173029202a43998c45184e34344fc41738cee03bc0b98df30de5027e004823b042e084400281350f92182c0b6812d04260bb43d680551c3a03fc08684f3005e182456e8dbb013e2ffc1ee846b1616161a04fc0090426084400281350f92182c0b68217025a0bb43d680551c3a142c3f9832d0bd60e8c25a86810a9206a41b4809f037a0524399862f0db21bdc3b189f9180e28aa0dec67713e206f4077409f865a084c04f82fd0e6a0a644d441a9801205e611d80a482e727c452680ee80ab04d43e4800904220014305816d042e04b42f58e1d0a1612ac34084c700120cb410983cf07aa318462d809f00aa1cd43f782990f8628620b6c12104d60e546c6413584720022091c47f09fa05e43bf80b0813f084c3b186f900950156109864100aa0a64515405598861d8a025c72b0e3e1aac0a44041887205240208c4513f90026025812305ea0bbc51f8005001201b42ee866b07b60f4c28e809f0c8a04d467081a90346068402a836c826b182418f409f8f9205b43058490809704d431e82ef0bae05cc06e84e5147e001419681230bd60bd42ed82d30012012c036806f0bba19ac1ec83d3078e0e2c1fc83ed091e169404f82710452071c0798c2084531a7c3558c65062e1c9439188d911ae0bcc46941a5981609945fc417385de28fc002800900da0f6c28e413585de048c17a8a3f000a002403685dd0cd61f240b6860b0d7e0f6c2484129940a28b43d08a28824708f4004c2ef147e001416985dd05ea19ac004823f02e619743f9822906da03ac69882830c7a1ad409180c3018e0abc0ee87ed033a04a429184ee82530b542c4832d0bae17741d8851d098a131c2858d2f07be03340948bb5143a2724487833f0ec104a64d789cb0c9e2882066c5ef0d56290c3918c270e4a1c2435380750fea033450d872e819b267c4de834d0535002651f8005057e0b14004863d0d6a03340a184e502520ebc06481e7014904a6004863d05de033451f814305ea001416a866b05a61ad409185eb01ba139415f82c1058a176c2ee8111026a04a41c583930b2a))) (q (ReplayFast.packedGroup 6 0x189c63a83c081eb152c2b640cd88a206da063c5b308a61aea061c50b054102ee6a085a31bde1d1205ccbcd07e206da05bce4f0b6902d628585970c3102ce28287428087155c02140ad938e090c486404380ca010c03f8588815303d406440a58a9615ac41a855e81030be451e40318aaa00c40b64063816602d42d640438b4a01942bf857b0172010a02ec3f90715016e2c786850556161202ac54b004100de50e850d142100862f18d2c802728842868a12801302741b64005801217ac01084a90d320bd41788a39000a085c1528013006e0b0c30f85950c2500de010800905ea085c2f5869914720bc40098005054a0b542ee8036809716745c9403787f21a4a015c36f06e20afc0f480c880430024010805b00aa00ac1678027001207bc30f802105da1eb402e835f06c2032408182a700aa00ac16780270012187c01082ed0f5a01741af836102d207bc0648349065a084405480630426085c10385eb15ba00dc09083b318c21a042f6804b0292071c5c9404b8096029201bc0090042084402a80a900c6084c2ca861f006e1f041ba402b8012008410880550152018c10b821309fe00ac04086d10b2a0e6423287c48153066401580fa80c7002433e805500420bb4109821103de187c0548063059e1eb40138add00ba0d841af86e5019205a4090844d089e111c23e854080c7002401082130c3e0844103802b04720dbc1a48b8f0bb232ac031883f105a329441b4063840e018c28583cb0c51018e6368cbf00c61d12054c0210012015417681ef0c3e138c16787ad004e03fc02e836106be110c06440a58bde048a031c6f5019901761b7822b06110156010800900aa016e11c865a80af1bbc3b240558042085c0048211000a00ac096810301fe0bb42f58bc709ee18043688057087e177a025c6590e3a226c32f403784720082015c4ff0eae018c22a40218012187c2f582ef147e19ac2ee85d70bb60b4c724876b00261a040368021147e1f62010c2ef001217743358a3f1c92187c15f802100560d942dd402b857e39240f7861f06e207a415c80c8804328fc004866b0c3e008454b83d50a310086004866b05de177430f8371011614d429c84ee802707bc32d82c10c3e102c32d81ed0a06247454b81d303b606bc5c384190a89002601080090d3200ac0a1801300420bc401b832f14721a6401587b30bba04d43e4860b09dd00de01086990056050c0048037002718f4272823b002500de010802b05e20b5400485dd147208e41b68d3114e2035c277402b80420bc416a800904261a647268217054a28e4108851d076200ac01b804b027e0f3c0d6404b8bae17740ed81d6806f00241088213042e008434c82f11472393415282d50a3a00ac1d885db006e09742d2804b057e08bc159404b84720ec41b683cf03ce07ac3d8847a806f176c01b80c3018e0afc09f80eb035a0cdc0db403784b2161c07582c5038500ae2eb84df065a131c2ed85dd040e00ac1a484b10dca1edc197868d08ae1fec0a480a9038e012c3998631184e16d415a83750c1613bc017c50b0c3900ae26f832d098e081c01587fb029202a40e3804b0e6618c461385b5056a0db469881dd14e213bc2858761074d00ae01783b1005500be15f8166805709642c3860901d60dc41628c4b1a6a19542624021804200bc12a8021005e00ac004805f006e02ec02d8bb0806f0024010802f023a00ac02f80370012084c0178021024e13941b0835f023a15c402a8595028217ac27e805d02f101561c98277024238041d78633083d00de10982110dca0d7c10b803700ca010c03e843e806f084c10886e506be085c2c38b8f0c2215c422b86a300cd00ae05680090422085c010802f00aa0d7c10986e506c20d242ff812705da04442f580b7006e17642ac802b07620e040a5850b0242114c13b8187014a06041d48229038e385a0c0c1a90ced02962d28213065a081c3a0845d014a071c0d28156824308ec1ee4037816e002402a8211042e00840178349024e0bb410385eb080600dc0df83a9045220ec41685f71c5900de10882170426049c1768111040e00da05bc00900aa084410b8021005e04741af82130dca0bb42f581210086184405b41298bee0a3a090cb8f080502b60048211042e0084017811d0bfe0bb40568040816f2e1403240378bd60a2c201846d171e00dc40387890fbe0cfc13d40378d561c9436d803709121ffa056c5eb095a129c0568d3f19d502b658e806480ab00842ff800905da08bc18540438aaa162462385ac805f008400482ed0222084c1088207008603ec3d6802f01ba01541a4835f0dca02b4308860b045e0c3c2e985ed0b0e13ec19687e3037a071c22e81290a7902b60048021008603ec17687ad059e03fc081802f00aa01d61b0807880ab01d400440438042002410b82110242010c0cc8d4706b215c4031839500aa02b424884e70295015601083590332048400482170426084426f848d0fb608ac02a40ad8242002417680ad0ae20e54248860b1a620dc41158642815b02b405b81f10f1a1cf2021c021005e048400480430baa017c1b086c109f201e20b6c3ef0d09010e02180088247180c39286f51696033639a8a4d0d8d017e02f8075845e0c2202fc42104720db2021c2ed00860d840a0804080871fe4210830c805f008400482ed0bfe00bc3d68041845e) (q (ReplayFast.packedGroup 6 0x199c49e821b118a021c0b2815f0335027614c81a9021a1aac39587230c62309c09f833d068a0d0c10d81f5013a222c3ae875b10ee1a440288888813b0d141a181f505820cf43558723184e1c9437a85ef0bc206e409188b5018615346d48ba304820e3417182810506172c304861108da363424b889d013a333c66d41238d561cb43768723184e1cac31887250d9e17bc26483d70b3e394c1f281050ed2048a061c6ab0e4a1c242f788b50a9a36a42bc83df07fe030c62b41b985821aac39686ed0e46309c39586310e4a1b3c2f7821718220f5c2cf8e5307ca04143ac81238372048a0fac6ab0e5a1bb43918c270e5618c42f7800505c21d443a988470b3e394c1f2810503c606e46bc413f8d561c8c613872b0c621c9414c81a9000a17840fa81070f1e1e444a2813f04c21a44028814683eb1aac39686ed0e46309c39586310e4a1b3c2f782990352001408685e103ea0984160832f0ade085c6088521059a07dc0418e5307ca11642cf85a10706103c06d82b706f20f9c364868e83eb001417081db08b236cc3864007858208fc6708281000e03ac1988d4683530c64002810d03ea258c3718971127e21840f081a90d5507d6002810d0422036419282ed02eb00140fa82c10bde1aac0ba872b06b238ec1354325800a043414c82ed8bde0eac26d832484d703ac12f8146842f00141d3421186320014086821107260b0410b8697059217bc0ba8c11062e09aa108c10d042e0a620bac5e10c061c941328b05027d04360ba8a3f0c3e043416083a503de0dd41a4835906be0d841d18463042209d618c827512da25644b884d31a3d09d62f7861f0bc204f417e8629028e142c2a68cbf04d2134c6ee8da90e4a1cac318832c827b178409e862d04d21aac39286db04ca01ac09f421188c6187c1d282c109c2146c1d98541097a18445ea835719c1043618c8211021a05d451f861f04ea0aac0f782d706b20b0c6a38d7d0666095c176819084eb05d451f810d0bc21ce414c866709a605940af893b10ba1c3c4614211821a05d451f83190c5a0dfc09e41f58672084209ec62d053104360ba8a3f01fa04342e18319129a136414c410d82ea28fc07e813d0422084c13a810c827b05d451f80fd0632178414c87390cce13640b2815f118224e4387885a821b0c6408340fd89c613fc30f85ff076e04f414f8669072a04ac016802701fa04341dc851b03e90e9e1708cf7060d0e8e123843a870f0cd466143818f6e091a1bfc2110b860ce613a810682eb187c002837f0702131c0f7817506720e1a0bac2c10b221484366804902e90e8626c8cd886730ce4390438186fe001430f83a50d2e0e0417e8319069233e40a3438187020b22196c32d027d0dfe1bf83a1000a0b2426383a30c020e4c2f0862f0dee09e62f484170cc209fc1c6827916010e8e30f81928743001414c8393862e0c64357437f800a0e1c1bf43898c5a0c5421a4387862e0c6426c891886ff00141bf4381862e0c6442a8917123e045c48c437f8bde0b2414c8211062e0c64069891680c32384030437d89ba1e021b4c4f9086d02ce2f480b2804711d4011409b899a173a033c7f100cd004604d801086cf08bc1be434d89f210b420b41db83b6086a1a3c1c910110ce623984f9085507de392872b03ee04fa06cc0d9128904fe42c8dcf124d0146028813f0c910cde0718246866b0d1419e887c85fb17a417e4325864a252a197c6f5028e2ee41c6854d0e120cbc4b4886709f236340df895e81b325a406c8952865b1c24196832f8b36128a196c3070ddd0c9626c80d2863f0f7c1c1430f914222b426488aa85fb16443f342f5982224ba179c941071e253a178c887037e274a177cd9105050bb628b83f705410b562398649011601e2169c2ab0531031631f84170cc20dfc06241e983d23472168c4ff1a8e11cc62084931a510b3e16b83591a9e0b0c2e98b2485870b5c1ac8aa30d6e049a159c52307f60a82157c2590c910aae35885ab068a121a152c3591b210a6e0ec8808851f254c4a48dc312950a2e0f38d1c84d7051c48b826b123509c60e0808d09fa03540e182bd049a0a0a136c8bf067e249a11dc7310475018603088c484d717bc3018afd099109a6182885c84cb216c6e7892884bb0d1419e886a84b70d141a1884283770a4c06d81bb18fd096607c80c4847b33e468f88b08477254c4b485f5124508de10884d50463076c42f4217862e1b2a109c4d9042308441a2834310910846460834710b5041e083885883b70d1c0ed41f185c20a620ebc723184e1cac3188347068a1dd43b881d683b70d1446241d78d22051a083c347068a22fa072c2011c0e36dc1b6405181ca0144083406387e204240db8063088a108a0e9c3251019072e30f8612837f13446c04187830e2f0a0dec431174506b620f83e9019106a639686ed1ca5069626d86b2833317845cc418789b6134c47e403f807e394a0c0c9f7071e275a0bcc509080a0fb411b8a09179e06840f28bb282db28344fe8a451431027e04f89e4815b02b4514416789a231ba0a4c5d51c09050e32483cf082d05061ce8648821b00cc08680fd097d04fe072804d020d04d62a4867a825b180c39286db0dea379c5268a0f13ba2fac4ff41278c9a0cd202ec40500b9048e1498c8c8243162403f8065093e00ca08ec5d50f8d040e2a4805a81f7) (ReplayFast.packedGroup 6 0x2cc1a484c70d2e33e4296405b80b607d4012405b8d2e0094008850902ee14b42a680b5098e04e403b81a5030e36740888136804b0044012821f098e196c15a840b06921a5c10e86aa804b0044284808f03d6079c063802500b600720b1c6ab0e5618c438287250dea17bc2a58a4d17fa35c468f859d0ada15ac0708cad0559031e0088697028a142429680b58d56183c2cd87250e56182431880c6811f023c0b1838d0d2e051435587250dea15742a486ab0e5618c405a81090692165c0f94163811e17bc0a286030e5618c434b816306da0ad42dc845318b5058e0478349028a02d2047c0110a121a5c0a285ef0d561c8c613852d0ece166c1a4808e8173163c05c408580de02120a9c509083635aa01cc1eb03ce0b04570824d01920fac2308038828b1b2c18a806a81b70f3c1ea8bf4814309f4570408f8e4a1bd45dc838d0e5618c4384872f0b6616d41ef8453056a10743048372810b023c162846680d7136426d894a80b714241f88109193e05fc36a8084804b17642c783f10de237f40cf8d9f16f61b8419581e4803b163c1f881090076016c209834b003a06dc01284f117a62cc2031c6cf160a32441eb83e5020a394c3c9843d0375002e19e86ee8003324472983e507ae1324082851101b60a4c15b8c7f0d1e000400586c901a20f9c1c1404f8e5a1bb439586310e4a1b3c3aa8c9107ca142c139831f054100f64ab894b00d624f2006c61f0a0239242c782c1052e0e940f783750b9a1edc006824715cd0046027801105c60044002804f007a07d40508315028e0c7403186968143013c00881f505c60282015c61f03de0a9c163802a80c71aac39586310e4a1c242f78de70b3615d429b8144802300440318317000a028438d871102a608441a2856910dd054e2f7825b04d623445d688d4814300142f7804f0bc61aac0a98b4b0e56164c0d4825f028e0d1443840638022013c01e80050bde187c0508063062a051c0b186970eca166c384872f094a0e220b1c60f03e1018e027803d0142004400284fb00c6131c0fb838880c7001414c8063035102860f7861f09f6164c1608297185a0e9430682a7058d018e355825b03ae2152008c04f007a001427d85e30b1e0fc4057801102c60c5405086fd046e1bbc3a281990a1613b42ec80628333343436240a1802213ec2c785ef0d562d2c39681db0dda02840314163809e00f400880050bc6054c36b871b0e2211e412d86f10dde142c3a28d0d0d85054e00285ef0d562d2c392825b10aa1f8445d40af89f6163c0e581030b9a018a01ec317007a00140278153015e06640b18211809e164c2f785e305321c7c38d825f04b9066602780af034e00140a9821a815f00140a98210807b001402782ab042e0a1c057803d02c70b8c14c403d862a051c2f1823b007a166c3858e2f117902be02783f1015e013c1f88315055613ec2f182990c0a1bbc35486fd0332058c3624199833224b41938d2a850f0014027828705a60b8e2638664850f0014155821a84d717bc385825d933e2eb44c6421b8d960a6210bc0050556013c108c299098e08443328388842313ec0fbc5150e7502d663c80b50e8102be31f80af098e350a0fac66509c6069a0a7c4650a020e6431484e3195616a42a384e919a6107a081c5930a021f4414b85d10b9a07d2057c50508e60fc40a78303071a00b4081855c807b0aac42a885b0bea217a008c3f1007a02bc2ec801083eb094c311844b079a0b1a0a9c25d02a506a63838922834f0fc42c7847302720e641508dfd03aa0a1a050c5d90aaa155c250801107360dda040c50d1921013e0028319009d014e0508ba2809f013c48b8051040e250452686f3184e014c4a2404f834e0144103804f01020d1418a8dd90042152c4d5408180a2013c0a381f50102081c5d186f50e2a1bcc61386ff035225942648976810317bc02882071bce020436241f580a2081c5d186f50bde187c3b28696835335243158da4809f069c02882070bc2013c1a283151b7e3114010862f098e0e341c785c70a96318c17581110352262c24a899d0be6265a0d4c5a71315013e02781a903730c5c48f41a980a2081c52686f90e561aac3798c2709b6246c02989688103293437986f9184e1cac355871101b2014e0408cee809f014c0d480510e1a164430f81ef05820e9402783750cde12bc1c041a98c3e0144103889b0d2d014e02882071b7e311401084c7071a0e3c2a5894f09fe12643d7805308ee04aa0d3c319062e21520ccc4cb129504d62388b25026a12420b1c7450e2a058c6b841658a16362a0a9c91506822152086c4db0599030e18c8da2810f136c4b14051810e0014061810d00a224fc1a28886821b0434002808709b604fe450834512c5014604380050186170c160826103520434355872b0e4618c461380510f4e25c443087a30d220d0417a814680a30cd41a28051061d048e2f784db1695030e2f7810d010e00145a584db0645027618c88c6810f0c6404e81a9010e136c06141078a160d32061c005021a0b044b480c3059a014400284c70bd23674238831712362a8c6b183590bfe08042ac81531a620e5424c40c3800a1e7c3cd82610bc21ccc3778c270e2a25942ce8d7119de343468b8198810f0c64086809d098e06a4002808703b60b8408384590e1a191c0d3408789b6001408685e10e72)))) (q (q (ReplayFast.packedGroup 6 0x18600b804b005a001c18c829905c20aac0ba80af0585012e00b803d8c3e196c2058235057e0d84064851702d2320a016c017000e012c263821f0c3e053c01e84c709fe014437d8219005a031c0958148809f087c27f8473082e124c036404b802e001c33c803d05a613fc2f4861f05ae0a5c1ac82cf024e03ac3a1822b00a1005e002804b000e005c03588f30686082402d877901dd005e003804f0632024c35582990e46309c17080170e19013e18c800704aa0a6403086ab0e46309c0038073009d024e1188298809f233400b88c8809711cc27c804b098e124c20b8007009e01b613f802d04321994028404f8096001c171804f0632136c462404f84aa012c26384170cc20e3400380b112223674047814717721bcc37f84db125a12744b4404b800e013c02582d303ea0b3a025c04f0272013c00386ab0e46309c0258319118623144668dc31191012e35587250e1217bc12a83fd08e613e4241806d034e012c0a38de7016a082c49a82430601013e003804f00a2081c1248d5d0bda0864016812b09021922027c4f9000e095435587250dea0a64030804f18ba137c1ca829d0269013e355872d0dda013c18c88c3117e143464888cc809f0d0c027826c811f047c09285ff04aa11cc27c85e901aa0f84032845b07f234ac2c5819d0d05017629183af00b902366ae80c280b7178c02d4073853201843558723184e1c943aa8c6b1bea005c498403d853e2e94095802d043200f2036c6f502ba14ec5f740638b1e0fc462d8461036e17646fe86f103aa0792025c6030e4a1bd46d48bef028d00f609c8050802b016404b400f81920af44514007800a001c007803d093617fc160865b009614243228ae10ac2083c10a822f004a31f46c88afb002a1df41de83cb07da3742025c00500961aac392831901b202342bb816305e5012e002806c807b003c003800504c20b0432d85ef01ba00f428486450ac2081c0128de70a5900f600280dd0d561cb43768723184e1cac31887250db60c6406c803d00c6005c4a0400f800e003c025807709360c6403940778582164c0f7861f09c201da039c00500d61aac14c87250e461c246138073060e25dc16b8e3b1562051a039c6ab0e46309c395863102c6001413080730f56218c3488092811b254c0b1894e80ef140423283a506ea15042b2835f0a3601da025c007001e023430f83a506b20d841af834905820dd4232850103de17bc00285e30096180c39286db011e0a64050826504d20c1c10385770bfa0e8c1c6823d07d634da047c5e3000a001c007808d0c3e0e941a48359009617bc047404b8bde1c7432c862d0742012a046c2c10b2600142f780dd0c061cb43768723184e1c9438486db0532023405080a9040e0a0c120828f01be03dc5cf895e81bf36840a38e3b002e0b32046c2e5011902a64b2895b129e218c28681711489028630187250dea29346f48de710c6024e1a081471c7624c2047c6030e4a02341728b4a811b1b6c37a8a4d0abe37a42e2834505ce1224449407781da063461f40179b86058a007c00700a2083c10a822f001e17fc63e801703de187c1d2835f06c201d403e8bc680eb1384064837b0a360ecc0a58d210bba100a00bc075000a043400b830680eb014410380051b7e01b618c806a801f0014007861f074a0d6418c813c801f17bc028820701ba04b46df8e3b000a0c1c007801782ea336417380a0801f0b3433984cf0609001e03a805900ee0b0400383c3079e0f6c1ea84df002e08fc06982250582141c0aa800f023e00cc036808d06ea0db4304835905dd02360d1819d1a8e0d9a036c2c10b220194290808d05060e2c0d183f51a3a06541b640178a0e2244117820f0582141c0478155001e017c1af836106b2005c40a838b00f20fcc16a81a10151001e03b807505820164283806d0bfe3174238835d07a60eec1ca811f097613040ec8093000e08fc0d182448127083c1de8397188e01f4697406d80ea0b0402c850700da024c04b80d380fe0f22049c225018e047411f406d80ee01d402c8507041e224404b405981260854036839d024a0162063c02d05b2089464240978ca20daa03ac077000a0b0406385050b2604e41cc8dcb0cca11cc0fa814307b60f5407c8427049e025c6928075050607fc11f40c780ee0014028820f042a08bc5ce84f90dd60b6c03a85ff1b9101d627c84730286017c07f807480ef001427180c7043e0b0430f807705a203f41b7834904e903362a681d080ef138c002839918e601dc1c280de818f138c1e58465195617542ec85dd000a087c17e805101ce0b441b38e28818707e410c40b3819a1612047c20f042a15f41de4011800a0042033c4fd06b6019a012c0990b1e0b046708ae1049a008c1cc80ab021e0fbc3bd40238132163c6708509007206ca008c011004a189406180b3004a0b04008809915c2191403f81f9040e085404780c7098e008c15d40c78bde180c6f387250a5a1bd42b1838d16f5023e00880250bde0b04322820715c201fc0a2808f1bce00e429640a18bde1aac5a586630e4a0b942e28830811f142404c81af0582028410640258022031c10f84e3004a031c18c808f0022087c26385ef01a60c5c48c40c7804a030c059c4db0d2e030c18c808f08b236cc0dc408f862e245a02dc62f1aee0082012c011004a016c30f840b043e) (q (ReplayFast.packedGroup 6 0xed40e3862f0dde012c37b87450066024c59c83c307b6027c0238b9b09ca2ccc52e849b07c50076009801b000e00742f186ef0e8a1c7c2c98005076a04bc2d281c7005e2ce41d482291a1a2e6c05f8527144100be00283b50b260b042638093071a012c10383db07aa0a0c0358295049e07fa00ec01b0026001400383b5025e178c2d281c70c5e1bbc37b87030e8a007459c83a9045223cc5268cef0a9617dc2b682090cad007600381c7000a0ed42f184c709ca17fc6a980c304f611e427d85c102ca074a00dc01b0bfe004c00280070bc6007423c84fd0382035422d81090c12181c08780310c5e1bbc37b87450066024c6158af9149a081c1748271005d00c612a8005004637f401880950f1500e65e58af88067178c1d4822917fa34340c08527015d00be2f1862f0dee012c407841517fa00bc0c0401f85d2195a00ec01b0026001c019801d006e0b042c88005076a04bc02582070a420a0c024801f047e0914131403786c20d7c71d84790bfe2f346fe80c9019e042c0208090803b00cc160836d18961f4c00283b5003900ce00284790bfe00cc16b83591546351c12b830d0306019c06a80c908b616fc07480f106de181c5de858309da12b425b802d07b900ce00283b508f217fc01984fb07e21bc401583031c1601a2019c0050bc618bc631806d0096203c20a802f815202ba015cdfd0de2033c0ea810b0619007e3e98c4b066e00761d286070b22001402582070a42038c61b8655003e1d3200dc013003600742f180070dde1d1431786f701ba0014049809f18562be452682e9041237041b6802b0582240200ec013000e03740028063071a024a00dc0130036001c06e80050bc6077400e87390c5e1b7c37b808d012600dc04f818115f229346f282e913a22e7c4ea401d83d6079c12a84fd0072007404a85d90075006e003801309ca00141da812f01ba006c58c802f05fe1ef2017c9f703c22262015c0dd000a0db416082ff0169006e62587d3002603742728005025e001c1da80d7166e006c04985ad006e088404f401b8b5a1862009c0070bc600ac009835915460b3c12081c7058234c43778b890e8a288451682cb0b922db450940138056006c0178013027200ba009c0070bc6071c39c86ed08e60f143b683df0f7e2884509801302ce22da017c005055e0da40678259018a137c1ca83d100de0acc62582628037141c00d8139078a03e4021401b8056001c05881c70bc61bbc3a285070bd2006c08680330bfe137c62e8097072a0b641128311061606ac1a4802e806704340194073850a0a240fc82a4806703e403981c70bc600cc1a48839172500ce23983091b8a08940198143072a022c1b6878508b500ae0fa802a811b1bbc3b087451446343450e406d92d6241c104853280cf182c0338d30805700ac036836109f203b4037c36101f20c2403782331a3901be06b834680db00ac036835900de17fc2f1862f0dee001426f827880db00ac27c800701da00142f1806f05ae351c311818502d6369c036814304fe371408884c70e72199c04683f708b60db40ee804b032e105405088a6811b02cc150406f80e604cc0a1406d8c1203ac033c3711896116a02ec4df00ba025a032c2d900d90176092839d1c3500ae02e836106be11cc2f485070bc61bbc3a2802b0bfe03540e1810f0d1a08d4304806504e218546ae817d02410196283808f06b900ae1b0835f04aa141c015810d02fa019405c806f0b22161c12880670d460482037c10d0a0e0d84015817d00ca0d7c04683f707f20324019822500dd0236283836100560a84059860906ea06740a1406f800a08d40378609011902e61b0834908e617a4160836508b60fdc150850b0d46163407285ed0c350176239805d073e00ea02ec05d01630a2c16080b080bb141c076850701f200ac1848dc5021a05f402e406189c20182042c00501f901e633c861f06fa1c841ac83a50585010e1cc813908e6095407b822506120d7c1b0827700f20b540d08085035900ee2c780b9008600ea04ac39b012a2dea087c2d9044a07ec100820480bb08940198067072a0172046c587011a08fa086c1250281042611a836f06be070a07ec4dd043e03f205cc58f0172010e6fe817d008503e66d3829b00e503de324847309f20e7c08f803307da05e415084f31902054c0f2841e81e7063c1a78351041230a2077c5e3150103b626f84711b1a124c1ca839102760f82029c20900a5039e1728345037a22da06fc25510d103662948937068a2212063c0c7119e0cfc49b40c786860cf447540c39402255447d80558412015205aca01140e27bc4aa89f711f6152c6e182091972157a057c59d173502a607984590ff9024e2f1871f0c5e1be43298bfd012502862f18aed1bca1ff40794093940212144bc407389f200aa035c00500d608fa036c20f081101ae103804a80771bc4084803b1bfa18dc0ea84128097178c38f86f9149a016c4bc402d871a005e2f18017172e243a015c47300f1005e2f18911172e25e2003c02b000e005c002807d1a8e1ddc14c831909b21e5a015cb9d002f0014016802b002e131c030862d000e087c109804a80c313dc10f861f0bfe14545e3847908be150c70882b9019e19541138c7c8097178c38f86f911e2082452686588057012c0168017000e018423c831905320b84155802b02e9) (ReplayFast.packedGroup 6 0x1d7a00dc003003228ac50c89db08b2004c4b98ca90016006c0148a290b3609544e3833d173500a60018a191456008671d89c7067a00ba00dcca912e622bc1a287390dda0784298852f098e041a00cc0030026002c6548a1912e604e44fe82c100321914103815b067a09544e340198006286409c817313fa28ac2c982c1115e0d1400c8a290236056c2cd85c5040e37ac33640198bfe38ec01b84790055002e00580130006187c16083a50cb60d641c380190f2a0084506802d12e5006630f82fd0e41002e005801300060b0400d801d003207f42688a0c8033000c00c402588b2005a00cc029003207741b68349004a1f742c040259a72276c5068a2508b214346c4401d92c60c6450c4019805200942c086ab003a143439680bd003100964ed8a250b3a00fa00dc2c10b26026428480250c8a01cc00d4029897228aa00dc22f00be0c246d381b08017006c0018ca90052286450688af12e61434268800a8053000c25c81fd0b021aac39686ed053204fc04082f08037000c00d80dd0f2a008450c8a0d115e1b740b640218006160452080308037004c2c980030a0a0e6469c801b097207f42c086ab0e461cb461386ed034e008450a8d81115100866e18029142d006e50c8a0d115e28ac51281bf1036370a009c01b007a006c03080030b86004c2c080330062197c2378223004100ce009801b09c6013a018c3191299004e00d8061000628ac0018a0d12e632a400d801318ee1ccc4fe8c2709c619e451281071a1900a6301872b0c6203ea00dc01b000602742f785e1063225c4043896d0c06347c39283490fc22d2c4308bdd0d1500764b88959199625b200dc0031432006c0018972803700a40018a2b0006289448683430bce00bc00d801c805f000c512859d1a72362c5c986ef0a160d2438a84790de2276c22c85b7056a0db469881dd01da05cc5764029800632a44b98a2b000624341a18028805b31dc4fe4029800628345408a24804f006449f40218632218200ec0ad1452154c2d1866c80330c644ed40178a1a14ac40d8d0c80170d146bd4007800e29dc0a88b42800f05340b08a608007001c002800300fa006401387bb1a8e1f7c0058ba10ede04ac08a80170582034c5c68207019a20ea00bc07b003201fc014807d1c1a1e2410c818b16362c44133832106ca2c7a005c005000e000c3dd807d1a8e1f7c19e8823001620ec2a680170582034c1038020802f15343dd8e0d0f120744029811102321dbc6c988068017002c1608b8c801700143dd8e0d0f1220fc19e874f00e2178c0ad89110016016c01080450dd2057c08981590a9e15447298620801f16640de4003801e001400380030c3e004c16083a50cb60d6406c40139892031c1ac840b1ae621a2001c005000e004c1608017000625ac0a3802f069225fc00e802d0b2611644a3402f800a001c16080eb003b25fc2cd89791bde00743808745038a195c6774003801e004c00b800705ca0cf4001834906b200c2001c34505ce0cf417282c104c2001c1b6802f05ae2a8c6a382410392071c2d280e702f606740cf873d16562cbc5918003052208b4068803514b900be16080eb138227344e589c9003b166c2fb80bb05be1f34052850d08b20ac200bc013001e00140038e3b01b2005c4b5897f003a0d24012894708b200b64bf812912f1007600382f7002e0c6c35086bd000a003c4bf896b00260b0471d80d906da07740128979128e152c2fb859d08b200fc08280a718b20a8c3cc4017800e004c71d800f067a27344e082e5000a036401289c9136629342ce81308027003c00280071892031c06f800706860954429400f802600f40098005000e005c00783b505fa01e2007c0070026005c30f82c103d207bc0078429074a0d645b481dd0692149400285e305ee007439c862f0dde1ccc3338c630e8a1a94017802d028e25fc18d88690ece166c350819702de17e4289861c805f27344e588850b5e065c1ef816b085d00b6160818f151a081c12082810106066c45c8cef1165007600282fd005a255400e84f701a900b60168207005e00c64e68ca5139100be2f180c0805b164416085e30a420a0c0418241005a19fc442402d8bc628ca00fc591003e063c10382890506020c120819b0c762a3200fc6950d3a1a943338a8d0336090404186868037354c2ff82c2802f001c0098017000a0ed4088802d0b51005e009861f002e0d641b7806105ae08cc0934017800e001400980170bc618bc631802f00c20074025820900350076434809b12c1006e47f801a802f004c002800709c6191c00b401b85fe2402009c01b000e00742f186ef0e8a18bc37b801f0582004c00281c70066024c01c8255006100e61c68005022200ec718803909fa2b8404c8645015607e40d882150f3900ee4aa8bcb140100ce11480330ae62932018c5e30c5e318c37787150e8a00ec0028093071e012c1038645013e30ac57c87eb0fd200c44d9403b800a178c4aa8801100a281c4db8a01006302bc68685b501e62c9a00fc01d0036004c002800702ee178c37787450c5e1c0c37b81c7018600c471885f7164e293400f80f48063030c2f1862f18c61ce436f806d148a178c37787450c5e1c0c0258017101e10542ad85f70ad62c9c2cf80f5011232b4070402f92aa26dc23488fa803b001c009801b003a001409785e30b4a))) (q (ReplayFast.packedGroup 5 0xc425e40338686015200cc02d003100c60e78e24805f2e4c3778ada804311c402e40038006002a00dc1190819006600084328027237400989a8801b17947078adb1725002e0028973000a25fc000800b0866178c492801f0b3a37dc00c87130b6a09bc00d400b8002001449285fb12e632a4017861f0c4a2da41d2803112fe008406c800b00ae051a005c61f074a2da43128001001a1644005402186920c7401081470b22040c00540218b360082018c61f074a0d245b481cd000a25cc000824105520d8c1298033028d00be0028973058209843da87b9000224944b580310052078401b836d1a6225fc3e98c4b0072090401a8253028e33f42a680330b3600bc20382fb06a6258428783550a161e0c6cf819116de032c63f4039800a25cc01b897f05820e940008925007237fa01bc031069200140148ca912e6000449285fb12fe00dc0a3859b1c5e008201bc00512e600c401b82c1000224945e08039840e37dc00f4037869200144b98001124a0904019814704a600d649b80d91c3e1a9462940338002001449285fb1aa233d2018c00512d625cc1608001124a25fc00f80190b3a37dc3898207020a1914015402f89a21434373402d80020044164402b800235844a3402980520c4c18b800510d100a600088750632001442a401d803a26a41898972804f013407f81a1025500863b387490c6233d471680b70369007e002897900020c4c4d6401d80020b2200cc59d0bf6309c36c801919dd006e2fd862f17261c0c00cc2f901e90056365899109ae268a009c209000a2492001cd8f0003001400180010f520c644164001800a0002005c3650d3619ba000c0130002189400580010026187c16081e903de0dbc1af801500320144107821500e900660098077001500560058001002602141da82c10c3e0dbc1ac80d906ea07741a4800312e622bc4e3801f00ee028a000c019000612e400e85ef0036009c000852d09921c5c39384db0c050006001801d0036009c009826100ca38ec091838703120004263801513e1000622c85ef0c06315c392872b0e5a143c36786310dda000200dc003002617bc160801d0016006c296859b027200c44f88bad0c0633ec392872b0a161c24318802119ca1e1a010c00313e200c43ca8663070e17146da8aa28037004c005801b0272008a00dc0030bde007409c80310f2a27c433186ab08da1c9439686db0dda159c24540198016004c0018019195225cc00d80031456276c01488af13fa286422c882902e604640108a290b3609544e3833d191e056c6f2815704f618c40ef81e30a1e17142db828d0cd900860018021143100a650c834502e6) (q (ReplayFast.packedGroup 4 0x26a40048029022a0d1402d8013003a0c6400089a9000e000c0048029022a0d1402d820703c20b040068011025e264400a8117130a192c32e823f07b60f1c0188b18801b007418c8007000600240148345000226c44d480ef13310026000801d063226c4003800313521f5c019801905820034007800900b2266404b84d1041e1914012802a801f0b044d4854b0fae264400a8119081a2614322802315c2081c4d78241001d003600e8319000600044d8854b098e036c0158459001a137c00d8990801b131c00089b10006005c4cc4007803a0c64000800d0052087c0f6840b0cb618941ed84e11bf208e40098006801b000400e8319136200344c8802105ba0d1430f8001135226c42f3802700260bf44d78599005d009e1a285e70da5008630f80010325003600e83450c3e17dc2ce800c803b00b40054011800a19d41ce838d00020074008801f001213e41ae812b020203fc01383290041009e27c835d000a19d41ce8009025603fc000801d0022007c2fb8395071a009c12581c706922074008801f0de62ff2013c01f00432ff406c8ca91885002623884df0406141c09c8b9d004200241608026801307042c880d509660af434680090069007600280010039009e0028675073a0e5409c83690676009c0ce8683006b33c41444031987a) (ReplayFast.packedGroup 0 0x500020c4c18b800a8003000400e8319003d000600e83190002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23348 : (runProg 6 (evenMask 217) (s23348,get4 s23348 0) p23348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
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
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h63 h64 h84 h94 h96 h100 h109 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4581 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z5781 u115 115) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z7712,Z1928,Z1928⟩,(R (R (R Z3069 u115 115) u124 124) u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4975,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z6787,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 (R u109 Z2128 109) 121),Z3519⟩,⟨⟨(R u65 Z421 65),(R Z5283 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z7016,Z1379,Z1379⟩,(R u126 Z2388 126),Z3786⟩,⟨⟨(R u109 Z638 109),(R Z5428 u120 120),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1694 65),Z7274,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2761,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4666 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),(R Z5848 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1973,Z7845,Z1973,Z1973⟩,Z3317⟩,⟨⟨(R u7 Z304 7),(R Z5036 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z6833,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2198,Z3581⟩,⟨⟨Z476,Z5323,Z476,Z476⟩,⟨Z1461,Z7089,Z1461,Z1461⟩,(R u109 Z2440 109),Z3854⟩,⟨⟨Z683,(R Z5491 u120 120),Z683,Z683⟩,⟨(R Z1763 u114 114),Z7385,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u63 Z2834 63),Z4288⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4921,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z6426,Z1023,Z1023⟩,(R u71 Z2010 71),Z3378⟩,⟨⟨(R u71 Z329 71),Z5198,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6888,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2239,Z3645⟩,⟨⟨(R Z541 u76 76),(R Z5368 u115 115),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1510 62),Z7183,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2501,Z3880⟩,⟨⟨(R u7 Z720 7),(R Z5570 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1851 100),Z7506,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2940 57),Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4946 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z6750,Z1076,Z1076⟩,(R u100 Z2057 100),Z3451⟩,⟨⟨(R u71 Z361 71),Z5228,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z6912,Z1288,Z1288⟩,(R u100 Z2273 100),Z3750⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5388 u124 124),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u96 Z1585 96),Z7224,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R Z2585 u54 54),Z4096⟩,⟨⟨(R u12 Z771 12),(R Z5747 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1893 u45 45),Z7619,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 (R u57 Z2966 57) 62),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4594,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5796 u114 114),Z882,Z882⟩,⟨(R Z1946 u46 46),Z7722,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u126 Z3201 126)⟩,⟨⟨Z268,Z5008,Z268,Z268⟩,⟨(R Z1128 u94 94),Z6798,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2159 u46 46),Z3531⟩,⟨⟨(R u65 Z428 65),(R Z5299 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1388 u92 92),Z7038,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2394 126),Z3803⟩,⟨⟨Z652,Z5466,Z652,Z652⟩,⟨(R u65 Z1704 65),Z7287,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2769 u125 125),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4685 u114 114) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u115 115),(R (R Z5858 u114 114) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,Z1977,Z3322⟩,⟨⟨(R u7 Z316 7),(R (R Z5042 u114 114) u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z6866,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2220,Z3596⟩,⟨⟨Z486,Z5330,Z486,Z486⟩,⟨(R Z1471 u61 61),Z7122,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2463,Z3861⟩,⟨⟨Z696,(R (R Z5497 u114 114) u124 124),Z696,Z696⟩,⟨(R Z1788 u36 36),Z7438,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2874 u115 115) u120 120),(R Z4292 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1047,Z6713,Z1047,Z1047⟩,(R u71 Z2018 71),Z3386⟩,⟨⟨(R u71 Z333 71),(R Z5203 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1239 57),Z6893,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2243,Z3663⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z5373,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1553,Z7195,Z1553,Z1553⟩,Z2507,Z3884⟩,⟨⟨(R u71 Z733 71),(R (R Z5579 u115 115) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1855 100),Z7533,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u57 Z2947 57),Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4950 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1081,Z6757,Z1081,Z1081⟩,(R u100 Z2074 100),Z3458⟩,⟨⟨(R u71 Z365 71),(R Z5232 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1302 28),Z6932,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u109 Z2332 109),Z3759⟩,⟨⟨(R u12 Z568 12),(R Z5400 u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u96 Z1642 96),Z7232,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2633,Z4105⟩,⟨⟨(R u96 Z794 96),(R Z5755 u114 114),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u109 Z1899 109),Z7654,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4545 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4610 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R (R Z5809 u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1953,Z7783,Z1953,Z1953⟩,(R u126 Z3207 126)⟩,⟨⟨Z289,(R Z5015 u114 114),Z289,Z289⟩,⟨(R u7 Z1137 7),Z6809,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2183,Z3547⟩,⟨⟨Z440,(R Z5308 u124 124),Z440,Z440⟩,⟨(R Z1392 u92 92),Z7054,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u63 Z2411 63),Z3823⟩,⟨⟨Z663,(R Z5471 u124 124),Z663,Z663⟩,⟨(R Z1734 u36 36),Z7314,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u126 Z2807 126),Z4271⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4699 u115 115) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R (R Z5869 u120 120) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1987 7),Z3335⟩,⟨⟨(R u71 Z320 71),(R Z5047 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z6871,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2225,Z3611⟩,⟨⟨(R Z490 u76 76),(R Z5335 u115 115),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1487,Z7146,Z1487,Z1487⟩,(R (R Z2480 u46 46) u64 64),Z3868⟩,⟨⟨(R Z703 u94 94),(R (R Z5506 u120 120) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1793 100),Z7468,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2888,Z4298⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4934 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,Z6733,Z1056,Z1056⟩,(R u71 Z2023 71),Z3428⟩,⟨⟨(R u7 Z337 7),Z5212,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z6897,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u12 Z2249 12),Z3675⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5378,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u63 Z1569 63),Z7202,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u57 Z2516 57),Z4053⟩,⟨⟨(R u71 Z742 71),(R Z5715 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1859 100),Z7572,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2953 121),(R Z4352 u115 115)⟩⟩,⟨⟨⟨Z194,Z4962,Z194,Z194⟩,⟨Z1088,Z6761,Z1088,Z1088⟩,(R u121 Z2112 121),Z3491⟩,⟨⟨(R u71 Z369 71),Z5268,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6965,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R u109 Z2345 109) u125 125),Z3764⟩,⟨⟨Z620,(R (R Z5405 u114 114) u120 120),Z620,Z620⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z7257,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2735,Z4189⟩,⟨⟨(R Z806 u76 76),(R Z5768 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u109 Z1905 109),Z7667,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u57 Z3020 57),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4654 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R (R Z5841 u114 114) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1966,Z7829,Z1966,Z1966⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z293,(R Z5019 u124 124),Z293,Z293⟩,⟨(R u7 Z1145 7),Z6813,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2188,Z3566⟩,⟨⟨(R u12 Z456 12),Z5317,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z7078,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,(R u109 Z2431 109),Z3829⟩,⟨⟨(R Z677 u46 46),(R Z5479 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u100 Z1749 100),Z7364,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2826,Z4278⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4714 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6038,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u7 Z1995 7),Z3353⟩,⟨⟨(R u71 Z325 71),(R (R Z5054 u120 120) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),Z6884,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2234,Z3633⟩,⟨⟨Z519,Z5363,Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),Z7169,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2493,Z3876⟩,⟨⟨(R u7 Z713 7),Z5552,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1846 100),Z7478,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4307 u124 124)⟩⟩,⟨⟨⟨Z87,Z4941,Z87,Z87⟩,⟨Z1070,Z6743,Z1070,Z1070⟩,Z2044,Z3445⟩,⟨⟨(R u7 Z341 7),Z5218,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),Z6904,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u12 Z2258 12),Z3696⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R Z5384 u114 114),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u96 Z1580 96),Z7220,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R Z2556 u114 114) u115 115),Z4065⟩,⟨⟨(R u71 Z749 71),(R (R Z5738 u114 114) u115 115),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z7606,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2961 121),(R Z4402 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4969,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z6780,Z1103,Z1103⟩,(R u121 (R u109 Z2121 109) 121),Z3503⟩,⟨⟨(R u1 Z392 1),(R Z5274 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1346 28),Z6988,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 (R u109 Z2380 109) 126),Z3780⟩,⟨⟨(R u109 Z629 109),(R (R Z5410 u115 115) u124 124),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1666 1),Z7261,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2744 u54 54) u61 61),Z4194⟩,⟨⟨(R u65 Z843 65),(R (R Z5774 u114 114) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u109 Z1914 109),Z7684,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4568 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4582 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5783 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z7718,Z1931,Z1931⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z247,(R Z4976 u120 120),Z247,Z247⟩,⟨(R Z1124 u94 94),Z6788,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2136,Z3521⟩,⟨⟨(R u65 Z422 65),(R Z5292 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z7022,Z1384,Z1384⟩,(R u126 Z2390 126),Z3787⟩,⟨⟨(R u109 Z641 109),(R Z5459 u115 115),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1695 65),Z7277,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2764,(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4668 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5850 u120 120) u124 124),Z943,Z943⟩,Z1974,Z3318⟩,⟨⟨(R u7 Z306 7),(R Z5037 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z6850,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2200,Z3585⟩,⟨⟨Z483,(R Z5324 u120 120),Z483,Z483⟩,⟨Z1464,Z7094,Z1464,Z1464⟩,(R Z2452 u127 127),Z3858⟩,⟨⟨Z689,(R Z5492 u124 124),Z689,Z689⟩,⟨Z1765,Z7405,Z1765,Z1765⟩,(R u63 Z2836 63),(R Z4289 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4922,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,Z6470,Z1032,Z1032⟩,(R u71 Z2012 71),Z3382⟩,⟨⟨(R u71 Z330 71),Z5199,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1222 96),Z6889,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2240,Z3649⟩,⟨⟨(R Z543 u76 76),Z5369,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1518 62),Z7188,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2503,Z3881⟩,⟨⟨(R u7 Z722 7),(R Z5573 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z7508,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u57 Z2941 57),Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4947 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z6751,Z1077,Z1077⟩,(R u100 Z2061 100),Z3452⟩,⟨⟨(R u71 Z362 71),(R Z5229 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1293,Z6913,Z1293,Z1293⟩,(R u100 Z2279 100),Z3754⟩,⟨⟨(R u12 Z564 12),(R Z5397 u114 114),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1605 u127 127),Z7226,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2586 u52 52) u54 54),(R Z4098 u114 114)⟩,⟨⟨(R u12 Z776 12),(R Z5748 u124 124),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1894,Z7620,Z1894,Z1894⟩,(R u62 (R u57 Z2970 57) 62),(R Z4530 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4598 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z883,(R Z5800 u124 124),Z883,Z883⟩,⟨(R (R Z1948 u46 46) u54 54),Z7729,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3202 126)⟩,⟨⟨Z270,(R Z5009 u120 120),Z270,Z270⟩,⟨Z1129,Z6799,Z1129,Z1129⟩,(R Z2162 u46 46),Z3534⟩,⟨⟨(R u65 Z430 65),(R (R Z5300 u114 114) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1389 u92 92),Z7047,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2401,Z3805⟩,⟨⟨Z653,(R Z5468 u115 115),Z653,Z653⟩,⟨Z1706,Z7289,Z1706,Z1706⟩,(R Z2770 u125 125),Z4254⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4686 u114 114) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1981 7),Z3325⟩,⟨⟨(R u7 Z317 7),(R Z5043 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z6868,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2221,Z3608⟩,⟨⟨(R Z487 u76 76),Z5331,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1472 u61 61),Z7127,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R Z2475 u46 46) u64 64),Z3862⟩,⟨⟨(R Z699 u94 94),(R Z5499 u115 115),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1790 u36 36),Z7455,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2875 u120 120) u127 127),(R Z4293 u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4931 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,Z6718,Z1049,Z1049⟩,(R u71 Z2019 71),Z3388⟩,⟨⟨Z334,Z5204,Z334,Z334⟩,⟨(R u57 Z1242 57),Z6894,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2245,Z3665⟩,⟨⟨(R u12 Z551 12),Z5375,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1565,Z7196,Z1565,Z1565⟩,(R u57 Z2509 57),Z3885⟩,⟨⟨(R u71 Z736 71),(R Z5582 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7541,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R u57 Z2948 57) u61 61),Z4344⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4952,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1082,Z6758,Z1082,Z1082⟩,(R Z2080 u120 120),Z3470⟩,⟨⟨(R u71 Z366 71),(R Z5233 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1313,Z6940,Z1313,Z1313⟩,(R u109 Z2336 109),Z3760⟩,⟨⟨Z599,(R Z5401 u124 124),Z599,Z599⟩,⟨(R u96 Z1652 96),Z7233,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2634 u52 52),(R Z4110 u120 120)⟩,⟨⟨(R u96 Z798 96),(R Z5756 u115 115),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1900,Z7659,Z1900,Z1900⟩,(R u126 (R u121 Z2998 121) 126),(R Z4547 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4614 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z901 84),(R Z5812 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1956,Z7784,Z1956,Z1956⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z290,(R Z5016 u115 115),Z290,Z290⟩,⟨(R u7 Z1139 7),Z6810,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2185,Z3550⟩,⟨⟨(R u12 Z443 12),(R (R Z5310 u120 120) u124 124),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z7062,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,(R Z2423 u45 45),Z3826⟩,⟨⟨Z664,Z5474,Z664,Z664⟩,⟨(R u100 Z1739 100),Z7326,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u126 Z2818 126),Z4273⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4702 u115 115) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6006,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u7 Z1990 7),Z3337⟩,⟨⟨(R u71 Z321 71),(R (R Z5049 u115 115) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1177,Z6873,Z1177,Z1177⟩,Z2226,Z3613⟩,⟨⟨(R Z492 u76 76),Z5336,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7157,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2484,Z3873⟩,⟨⟨(R Z704 u94 94),(R Z5540 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1796 100),Z7474,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4300⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4935 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,Z6734,Z1058,Z1058⟩,Z2030,Z3437⟩,⟨⟨(R u7 Z338 7),Z5213,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),Z6898,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u12 Z2252 12),Z3677⟩,⟨⟨(R u12 Z555 12),(R Z5379 u120 120),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u63 Z1571 63),Z7206,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u57 Z2518 57),Z4055⟩,⟨⟨(R u71 Z745 71),(R Z5719 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7582,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u121 Z2955 121),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4963 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1090,Z6763,Z1090,Z1090⟩,(R u121 (R u109 Z2115 109) 121),Z3498⟩,⟨⟨(R u71 Z370 71),Z5270,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1339 u94 94),Z6976,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R u109 Z2346 109) u125 125),Z3775⟩,⟨⟨(R Z621 u45 45),(R (R Z5406 u114 114) u124 124),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z7258,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R (R Z2740 u54 54) u61 61),Z4190⟩,⟨⟨(R u1 Z814 1),(R Z5769 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u109 Z1908 109),Z7673,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u57 Z3021 57),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4655 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5844 u115 115) u120 120),Z917,Z917⟩,⟨Z1969,Z7831,Z1969,Z1969⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z294,Z5022,Z294,Z294⟩,⟨(R u7 Z1146 7),Z6817,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2189,Z3568⟩,⟨⟨Z459,Z5320,Z459,Z459⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z7083,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,Z2432,Z3830⟩,⟨⟨(R Z678 u46 46),(R Z5488 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u100 Z1751 100),Z7377,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u63 Z2827 63),Z4285⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4716 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6146,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u7 Z1996 7),Z3357⟩,⟨⟨(R u71 Z326 71),Z5193,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6885,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2236,Z3635⟩,⟨⟨Z535,Z5364,Z535,Z535⟩,⟨(R Z1499 u125 125),Z7180,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2495,Z3877⟩,⟨⟨(R u7 Z714 7),(R Z5566 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7483,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u57 Z2933 57),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z6744,Z1072,Z1072⟩,(R Z2052 u36 36),Z3446⟩,⟨⟨(R u7 Z342 7),(R Z5219 u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z6905,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u12 Z2261 12),Z3708⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R Z5385 u115 115),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u96 Z1581 96),Z7221,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2570,Z4077⟩,⟨⟨(R u71 Z751 71),(R (R Z5741 u114 114) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7607,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2962 121),(R Z4403 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4972,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z6781,Z1114,Z1114⟩,(R u121 Z2123 121),Z3505⟩,⟨⟨(R u1 Z398 1),(R Z5275 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),Z7001,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 (R u109 Z2382 109) 126),Z3782⟩,⟨⟨Z631,(R Z5412 u120 120),Z631,Z631⟩,⟨(R u1 Z1672 1),Z7264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2746,Z4196⟩,⟨⟨(R u65 Z845 65),(R (R Z5776 u114 114) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,Z7699,Z1920,Z1920⟩,(R u63 (R u57 Z3031 57) 63),(R Z4570 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4583 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z5784 u124 124),Z859,Z859⟩,⟨Z1937,Z7719,Z1937,Z1937⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z264,(R Z4977 u124 124),Z264,Z264⟩,⟨(R Z1126 u94 94),Z6789,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2145,Z3522⟩,⟨⟨(R u65 Z424 65),(R Z5295 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z7023,Z1386,Z1386⟩,(R u126 Z2391 126),Z3789⟩,⟨⟨(R u109 Z644 109),(R Z5462 u124 124),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),Z7278,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2766 u125 125),(R Z4242 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4675 u114 114) u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1975,Z3319⟩,⟨⟨(R u7 Z309 7),(R Z5039 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z6852,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2207,Z3589⟩,⟨⟨Z484,(R Z5325 u124 124),Z484,Z484⟩,⟨(R Z1469 u61 61),Z7101,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2454,Z3859⟩,⟨⟨Z691,(R (R Z5494 u114 114) u115 115),Z691,Z691⟩,⟨Z1776,Z7417,Z1776,Z1776⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4923,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z6510,Z1044,Z1044⟩,(R u71 Z2013 71),Z3384⟩,⟨⟨(R u71 Z331 71),Z5201,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6890,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,Z2241,Z3651⟩,⟨⟨(R Z544 u76 76),(R Z5370 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1519 62),Z7189,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2504,Z3882⟩,⟨⟨(R u7 Z723 7),(R (R Z5574 u114 114) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1853 100),Z7516,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2945 57),Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1078,Z6755,Z1078,Z1078⟩,(R u100 Z2067 100),Z3455⟩,⟨⟨(R u71 Z363 71),(R Z5230 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1299 28),Z6918,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R Z2291 u76 76) u124 124),Z3756⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z5398 u115 115),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u96 Z1640 96),Z7230,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2629,(R Z4102 u115 115)⟩,⟨⟨(R Z782 u32 32),(R (R Z5750 u120 120) u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1895 u45 45),Z7637,(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4534 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4602 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R Z5805 u114 114) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7776,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z3204 126)⟩,⟨⟨Z287,Z5012,Z287,Z287⟩,⟨(R u7 Z1132 7),Z6800,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2175,Z3545⟩,⟨⟨(R u65 Z431 65),(R (R Z5301 u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1390 u92 92),Z7048,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u63 Z2407 63),Z3806⟩,⟨⟨Z654,Z5469,Z654,Z654⟩,⟨Z1712,Z7293,Z1712,Z1712⟩,(R Z2771 u125 125),Z4260⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4688 u114 114) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R (R Z5864 u115 115) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1984 7),Z3326⟩,⟨⟨(R u71 Z318 71),(R (R Z5044 u114 114) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z6869,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2222,Z3609⟩,⟨⟨(R Z488 u76 76),Z5333,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1484,Z7139,Z1484,Z1484⟩,(R (R Z2477 u46 46) u64 64),Z3863⟩,⟨⟨(R Z701 u94 94),(R (R Z5501 u115 115) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1791,Z7462,Z1791,Z1791⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4932 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,Z6725,Z1053,Z1053⟩,(R u71 Z2021 71),Z3390⟩,⟨⟨(R u7 Z335 7),(R Z5205 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z6895,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u12 Z2246 12),Z3670⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z5376 u114 114),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u63 Z1566 63),Z7197,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u57 Z2512 57),(R Z3955 u115 115)⟩,⟨⟨(R u71 Z739 71),(R (R Z5584 u120 120) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1857 100),Z7552,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2951 121),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4956,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1084,Z6759,Z1084,Z1084⟩,Z2083,Z3472⟩,⟨⟨(R u71 Z367 71),(R Z5265 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,Z6953,Z1322,Z1322⟩,(R (R u109 Z2342 109) u125 125),Z3762⟩,⟨⟨Z600,(R (R Z5403 u114 114) u115 115),Z600,Z600⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7242,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,(R Z2635 u52 52),(R Z4114 u124 124)⟩,⟨⟨(R u96 Z800 96),(R Z5758 u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u109 Z1902 109),Z7661,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3018,(R Z4548 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4650 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z902 84),(R (R Z5838 u114 114) u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1957,Z7811,Z1957,Z1957⟩,(R u63 Z3231 63)⟩,⟨⟨Z291,Z5017,Z291,Z291⟩,⟨(R u7 Z1141 7),Z6811,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2186,Z3563⟩,⟨⟨(R u12 Z452 12),Z5313,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u28 Z1398 28),Z7068,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u109 Z2428 109),Z3827⟩,⟨⟨(R Z674 u46 46),(R Z5475 u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u100 Z1740 100),Z7337,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2821 u114 114) u120 120),Z4274⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4703 u115 115) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6029,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u7 Z1992 7),Z3351⟩,⟨⟨(R u71 Z322 71),(R Z5051 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z6878,Z1182,Z1182⟩,Z2232,Z3620⟩,⟨⟨(R u12 Z499 12),(R Z5337 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7158,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2487,Z3874⟩,⟨⟨Z705,(R Z5548 u120 120),Z705,Z705⟩,⟨(R Z1817 u115 115),Z7475,(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4937,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,Z6735,Z1060,Z1060⟩,Z2033,Z3441⟩,⟨⟨(R u7 Z339 7),Z5215,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z6900,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2254,Z3689⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z5380 u124 124),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u63 Z1572 63),Z7215,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u121 Z2550 121),Z4058⟩,⟨⟨(R u71 Z746 71),(R Z5723 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z7599,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2956 121),(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4964 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1093,Z6773,Z1093,Z1093⟩,(R u121 Z2117 121),Z3500⟩,⟨⟨Z386,(R Z5271 u114 114),Z386,Z386⟩,⟨(R (R Z1340 u92 92) u94 94),Z6978,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R u109 Z2347 109) u125 125),Z3776⟩,⟨⟨(R Z625 u45 45),(R Z5408 u115 115),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z7259,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,(R (R Z2741 u54 54) u61 61),Z4191⟩,⟨⟨(R u1 Z817 1),(R Z5771 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1909,Z7674,Z1909,Z1909⟩,(R u57 Z3022 57),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5845 u115 115) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1971,Z7837,Z1971,Z1971⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z295,(R Z5026 u120 120),Z295,Z295⟩,⟨(R u7 Z1148 7),Z6823,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2194,Z3569⟩,⟨⟨Z472,(R Z5321 u114 114),Z472,Z472⟩,⟨Z1447,Z7084,Z1447,Z1447⟩,Z2434,Z3831⟩,⟨⟨Z679,(R Z5489 u115 115),Z679,Z679⟩,⟨(R u100 Z1753 100),Z7383,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u63 Z2830 63),Z4286⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4722 u120 120) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6258,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u7 Z1997 7),Z3359⟩,⟨⟨(R u71 Z327 71),Z5194,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1210 96),Z6886,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2237,Z3642⟩,⟨⟨Z538,Z5366,Z538,Z538⟩,⟨(R u62 Z1507 62),Z7181,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2498,Z3878⟩,⟨⟨(R u7 Z716 7),Z5568,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1849 100),Z7492,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2935 57),Z4314⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1074,Z6747,Z1074,Z1074⟩,(R Z2053 u36 36),Z3447⟩,⟨⟨(R u7 Z343 7),(R Z5220 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),Z6909,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2269,Z3710⟩,⟨⟨(R u12 Z561 12),Z5386,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u96 Z1582 96),Z7222,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R (R Z2581 u52 52) u54 54),Z4079⟩,⟨⟨Z758,(R Z5743 u115 115),Z758,Z758⟩,⟨(R u100 Z1866 100),Z7612,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2963 121),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4973 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z6785,Z1118,Z1118⟩,(R u121 Z2125 121),Z3506⟩,⟨⟨(R u65 Z415 65),Z5278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1349 28),Z7003,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 (R u109 Z2384 109) 126),Z3783⟩,⟨⟨(R u109 Z632 109),(R Z5413 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1689 65),Z7267,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2751,Z4200⟩,⟨⟨(R u65 Z847 65),(R (R Z5777 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z7706,Z1924,Z1924⟩,(R u57 Z3033 57),(R Z4571 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4584 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5786 u120 120) u124 124),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),Z7720,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3200 126)⟩,⟨⟨Z267,(R Z5006 u114 114),Z267,Z267⟩,⟨(R Z1127 u94 94),Z6793,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2157 u46 46),Z3524⟩,⟨⟨(R u65 Z427 65),(R Z5296 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,Z7024,Z1387,Z1387⟩,(R u126 Z2393 126),Z3801⟩,⟨⟨Z646,Z5464,Z646,Z646⟩,⟨(R u65 Z1703 65),Z7279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2767 u125 125),(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4682 u114 114) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R (R Z5857 u114 114) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1976,Z3321⟩,⟨⟨(R u7 Z312 7),(R Z5040 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1167 71),Z6863,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2219,Z3591⟩,⟨⟨Z485,Z5329,Z485,Z485⟩,⟨(R Z1470 u61 61),Z7112,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2459,Z3860⟩,⟨⟨Z693,(R (R Z5496 u114 114) u120 120),Z693,Z693⟩,⟨(R Z1787 u36 36),Z7428,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4926,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,Z6578,Z1046,Z1046⟩,(R u71 Z2016 71),Z3385⟩,⟨⟨(R u71 Z332 71),(R Z5202 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z6892,Z1235,Z1235⟩,Z2242,Z3661⟩,⟨⟨Z545,(R Z5371 u124 124),Z545,Z545⟩,⟨(R u62 Z1520 62),Z7194,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2506,Z3883⟩,⟨⟨(R u7 Z725 7),(R (R Z5575 u114 114) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7518,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R u57 Z2946 57),Z4336⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4949 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z6756,Z1079,Z1079⟩,(R u100 Z2069 100),Z3456⟩,⟨⟨(R u71 Z364 71),Z5231,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1300 28),Z6926,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u109 Z2325 109),Z3758⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5399,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u96 Z1641 96),Z7231,(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2632,(R Z4103 u115 115)⟩,⟨⟨(R u96 Z787 96),Z5754,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1897 u45 45),Z7639,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4535 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4603 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R Z5807 u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7782,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 Z3205 126)⟩,⟨⟨Z288,Z5014,Z288,Z288⟩,⟨(R u7 Z1135 7),Z6806,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2177,Z3546⟩,⟨⟨Z436,(R (R Z5305 u115 115) u124 124),Z436,Z436⟩,⟨(R Z1391 u92 92),Z7049,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u63 Z2409 63),Z3808⟩,⟨⟨Z657,(R Z5470 u120 120),Z657,Z657⟩,⟨Z1729,Z7301,Z1729,Z1729⟩,(R u126 Z2806 126),Z4269⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4695 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u7 Z1986 7),Z3327⟩,⟨⟨(R u71 Z319 71),(R (R Z5045 u114 114) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z6870,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2224,Z3610⟩,⟨⟨(R Z489 u76 76),(R Z5334 u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1485,Z7144,Z1485,Z1485⟩,(R (R Z2478 u46 46) u64 64),Z3866⟩,⟨⟨(R Z702 u94 94),(R Z5504 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1792 100),Z7467,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R Z2877 u115 115) u127 127),(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4933,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,Z6731,Z1054,Z1054⟩,(R u71 Z2022 71),Z3425⟩,⟨⟨(R u7 Z336 7),(R Z5206 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),Z6896,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2248,Z3672⟩,⟨⟨(R u12 Z553 12),(R Z5377 u115 115),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u63 Z1568 63),Z7198,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u57 Z2515 57),(R Z3966 u124 124)⟩,⟨⟨(R u71 Z740 71),Z5710,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7553,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u121 Z2952 121),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4959,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1087,Z6760,Z1087,Z1087⟩,(R u57 Z2086 57),Z3489⟩,⟨⟨(R u71 Z368 71),(R Z5266 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6955,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R u109 Z2344 109) u125 125),Z3763⟩,⟨⟨Z602,(R Z5404 u114 114),Z602,Z602⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z7247,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2719,(R Z4116 u124 124)⟩,⟨⟨(R u96 Z804 96),(R Z5759 u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1903,Z7662,Z1903,Z1903⟩,(R u63 (R u57 Z3019 57) 63),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4652 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R Z5839 u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1965,Z7816,Z1965,Z1965⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z292,(R Z5018 u120 120),Z292,Z292⟩,⟨(R u7 Z1143 7),Z6812,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2187,Z3564⟩,⟨⟨(R u12 Z453 12),Z5316,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z7076,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,(R u109 Z2429 109),Z3828⟩,⟨⟨(R Z675 u46 46),(R Z5476 u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1743,Z7347,Z1743,Z1743⟩,Z2825,Z4276⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4704 u115 115) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z6030,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1993 7),Z3352⟩,⟨⟨(R u71 Z324 71),(R Z5052 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6880,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2233,Z3632⟩,⟨⟨(R u12 Z503 12),(R Z5338 u124 124),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7167,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2489,Z3875⟩,⟨⟨(R u7 Z707 7),(R Z5549 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1845 100),Z7476,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2902 u54 54) u64 64),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4938,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,Z6742,Z1064,Z1064⟩,Z2038,Z3443⟩,⟨⟨(R u7 Z340 7),(R Z5216 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),Z6902,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u12 Z2255 12),Z3691⟩,⟨⟨(R u12 Z557 12),Z5383,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1574 u32 32),Z7219,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2551 121),Z4062⟩,⟨⟨(R u71 Z748 71),(R Z5736 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1862 100),Z7601,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2957 121),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4968,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1101 u54 54),Z6779,(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u121 Z2119 121),Z3501⟩,⟨⟨Z387,(R Z5272 u115 115),Z387,Z387⟩,⟨Z1341,Z6986,Z1341,Z1341⟩,(R u126 (R u109 Z2377 109) 126),Z3778⟩,⟨⟨Z628,(R (R Z5409 u115 115) u120 120),Z628,Z628⟩,⟨(R u1 Z1663 1),Z7260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2743 u54 54) u61 61),Z4192⟩,⟨⟨(R u1 Z823 1),(R Z5772 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u109 Z1911 109),Z7675,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4662 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5847 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1972,Z7839,Z1972,Z1972⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z296,(R Z5027 u124 124),Z296,Z296⟩,⟨(R u71 Z1158 71),Z6824,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2196,Z3570⟩,⟨⟨Z473,(R Z5322 u115 115),Z473,Z473⟩,⟨Z1455,Z7086,Z1455,Z1455⟩,(R u109 Z2438 109),Z3833⟩,⟨⟨Z680,Z5490,Z680,Z680⟩,⟨Z1756,Z7384,Z1756,Z1756⟩,(R u63 Z2833 63),Z4287⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4724 u120 120) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z6270,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u71 Z2007 71),Z3373⟩,⟨⟨(R u71 Z328 71),Z5197,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6887,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,Z2238,Z3644⟩,⟨⟨(R Z540 u76 76),(R Z5367 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1509 62),Z7182,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2500,Z3879⟩,⟨⟨(R u7 Z719 7),(R Z5569 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7495,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u57 Z2939 57),Z4316⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4945,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1075,Z6749,Z1075,Z1075⟩,(R Z2055 u36 36),Z3449⟩,⟨⟨(R u7 Z344 7),Z5225,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),Z6911,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u100 Z2270 100),Z3713⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R Z5387 u120 120),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u96 Z1584 96),Z7223,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2582 u52 52) u54 54),Z4082⟩,⟨⟨(R u12 Z765 12),(R (R Z5745 u115 115) u124 124),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1871,Z7618,Z1871,Z1871⟩,(R (R u121 Z2964 121) u125 125),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4974 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,Z6786,Z1121,Z1121⟩,(R u121 (R u109 Z2126 109) 121),Z3517⟩,⟨⟨(R u65 Z418 65),(R Z5279 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z7011,Z1358,Z1358⟩,(R u126 Z2386 126),Z3784⟩,⟨⟨(R u109 Z635 109),(R (R Z5415 u120 120) u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1692 65),Z7268,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2758,(R Z4230 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5779 u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1925,Z7707,Z1925,Z1925⟩,(R u121 Z3060 121),Z4576⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23348 ok23348)
