import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s40940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 7453250302382673575962) (lf 57349)) (node (lf 3422871587) (lf 1035951066443415563) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 1008900880974135340) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1026932871938080844) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017453136196747268) (lf 3539285) (lf 7453367404769078444074) (lf 81000834017453136196747268)) (node (lf 8633913991695816810634) (lf 900825483422728216) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 119311039013061) (lf 119852807913524) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805726941383) (lf 9150621008329054142554) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403111059) (lf 9328558104) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 918820090991247388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027448519) (lf 1053942375477067830) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 828750301761896460) (lf 974947) (lf 974947))) (node (node (lf 2214830101) (lf 100061329932299) (lf 2214830101) (lf 2214830101)) (node (lf 105015911276715) (lf 8412724189696705167388) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348761) (lf 918839882737614912) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753998954686) (lf 828753600833699860) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 1597573) (lf 3473717) (lf 1044943975939096608) (lf 1597573)) (node (lf 55528894275619) (lf 85767678558232) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 9150620983040286703660) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013431976446263456) (lf 8486511192379956658252) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 253969) (lf 3514795) (lf 1044943977012838448) (lf 253969)) (node (lf 130304007577771) (lf 1053952271081603096) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813212455107) (lf 1026943867054456884) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093896) (lf 134705744871444) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10470203538) (lf 819740903416971292) (lf 10470203538) (lf 10470203538)) (node (lf 1387137825643986964) (lf 8412535038512355262492) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5436416017) (lf 9150639002936354357302) (lf 5436416017) (lf 5436416017)) (node (lf 1108019663920054450) (lf 7969786150348663422988) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214846491) (lf 105558753935371) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 1026915279751774252) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 1116998268757917760) (lf 136904298930377) (lf 136904298930377)) (node (lf 3449251) (lf 7453367392674450538516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1351813) (lf 3375425) (lf 127555698196516) (lf 1351813)) (node (lf 125355869642884) (lf 1026915279751708696) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878649892996) (lf 981886979388424244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15772442819) (lf 1026943867054456916) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433739) (lf 3285391) (lf 972888582535184458) (lf 1433739)) (node (lf 8707709976289488437388) (lf 123151745466392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448843) (lf 8633913996089433210934) (lf 5436448843) (lf 5436448843)) (node (lf 1071986469458690218) (lf 5682263784414951669772) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 100066162565266) (lf 900814492802809900) (lf 100066162565266) (lf 100066162565266)) (node (lf 101717107859607) (lf 8412580074508629049372) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 918836584202731578) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 1044949472155140108) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 1117002668079775816) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 8264979109117012951084) (lf 12953575599) (lf 12953575599)) (node (lf 122060489244874) (lf 8412634141893413404744) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326223) (lf 828753600967917590) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13422952580) (lf 3342663) (lf 1071957877524906022) (lf 13422952580)) (node (lf 1400875) (lf 136347495333912) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 109956800512052) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 1035951066443415638) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14026940557) (lf 3424633) (lf 1044957172494745668) (lf 14026940557)) (node (lf 11745452199) (lf 774704901304713244) (lf 11745452199) (lf 11745452199)) (node (lf 936861435992506508) (lf 918834385313693750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927727) (lf 6051207673089068548108) (lf 7449927727) (lf 7449927727))) (node (node (lf 120407060603027) (lf 112159514787892) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886417590) (lf 85767679016988) (lf 12886417590) (lf 12886417590)) (node (lf 12544182333624451366932) (lf 9150566947541339553850) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007277) (lf 6493974571253223391252) (lf 2007277) (lf 2007277))) (node (node (lf 123705863954589) (lf 119856096297046) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691421881) (lf 8633977040986658373676) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913153249393756520526) (lf 1117002666804428872) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244315) (lf 127555698081814) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 1044953871141240858) (lf 155655)) (node (lf 11476967587) (lf 1053967664244621323) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 981896874993303628) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112710479126669) (lf 3178841) (lf 1044953872214982698) (lf 112710479126669)) (node (lf 26941055131685) (lf 1008911876090232856) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 128649974677556) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 9150612004428334268512) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161240211) (lf 105557411430411) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 1008892084880834588) (lf 105564995944592) (lf 105564995944592)) (node (lf 14966972619) (lf 8486484158687564480566) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 828752500785184780) (lf 679987) (lf 679987))) (node (node (lf 88521223397517) (lf 900822189384204346) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844221098) (lf 9150611967044938924060) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332287332425) (lf 8633995066380284166208) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105569) (lf 7969741118750436147220) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335443) (lf 3408183) (lf 6494019616045590200356) (lf 1335443)) (node (lf 6778429477) (lf 1035913683047514136) (lf 6778429477) (lf 6778429477)) (node (lf 97926681115943860034904068) (lf 918834384642424884) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 9150639015030982262860) (lf 1859683) (lf 1859683))) (node (node (lf 385035) (lf 3457381) (lf 891817192172601406) (lf 385035)) (node (lf 130303739125901) (lf 1026932871938015256) (lf 130303739125901) (lf 130303739125901)) (node (lf 129206375243971) (lf 1035953265466703924) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098570) (lf 1103489671851704356) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 47832447000599) (lf 918820090991050763) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347742228) (lf 7379535384781250838556) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573321) (lf 8043645209526441345082) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495))) (node (node (lf 2080595991) (lf 1026926274868150283) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 7379517379178834346028) (lf 35738356211759) (lf 35738356211759)) (node (lf 16644776136) (lf 8634058116775067467840) (lf 16644776136) (lf 16644776136)) (node (lf 3383707) (lf 7969885233938512265236) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 1044949473765752868) (lf 13221601413)) (node (lf 100617059360931) (lf 100059182432280) (lf 100617059360931) (lf 100617059360931)) (node (lf 98530627489893313900199942) (lf 1116994970222805044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195719848542276) (lf 1035953265466703956) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1695919) (lf 3441009) (lf 127557308973136) (lf 1695919)) (node (lf 4228259887) (lf 136347495612440) (lf 4228259887) (lf 4228259887)) (node (lf 5167996941) (lf 8265006136212335362102) (lf 5167996941) (lf 5167996941)) (node (lf 15906726117) (lf 6272559594774731063308) (lf 15906726117) (lf 15906726117))) (node (node (lf 48930482233365) (lf 94563771711499) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 900805693153017884) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586579) (lf 9150503897146556252218) (lf 6107586579) (lf 6107586579)) (node (lf 25233924184) (lf 6051207677487115059220) (lf 25233924184) (lf 25233924184))) (node (node (lf 1318945) (lf 1026932871938015243) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 864785692092792876) (lf 12819325111) (lf 12819325111)) (node (lf 794715) (lf 109956934828104) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 1044928582104989718) (lf 3277077) (lf 3277077)))) (node (node (node (lf 352267) (lf 3195211) (lf 7969885243834116915238) (lf 352267)) (node (lf 90068884478223274941366282) (lf 100061329932312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1477229061658452038) (lf 1026930672914726964) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 13208400242012121219110) (lf 1053967664244621398) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 11879587985) (lf 3539321) (lf 1044953874094030918) (lf 11879587985)) (node (lf 16040452263) (lf 7379472334386467536924) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 9150503894947532996662) (lf 1695823) (lf 1695823)) (node (lf 131407411994831) (lf 7453160222693544607756) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 120409073868947) (lf 5771788299) (lf 120409073868947) (lf 120409073868947)) (node (lf 136352328261814) (lf 1035913683047972892) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232641372183) (lf 9150593969139103825978) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001711) (lf 7674566191972782178324) (lf 17249001711) (lf 17249001711))) (node (node (lf 123708011454621) (lf 128649974693899) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 8265060173910305767468) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913148743045081579550) (lf 8634058121173113978952) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 7969885235038023893014) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3375405) (lf 7231916398394055458848) (lf 548875)) (node (lf 12013854883) (lf 774704900767711256) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 9150566939844758159404) (lf 14161600707) (lf 14161600707)) (node (lf 141302345490641) (lf 1053954470104973388) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552835717) (lf 3391835) (lf 936849889374634032) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 1116998268757737496) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15638077641) (lf 125351037157428) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 9150621013826612281444) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 29139004497941) (lf 119856096296984) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 1116978477548339228) (lf 3557187603) (lf 3557187603)) (node (lf 16040845519) (lf 8486511180285328752694) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 828753600296828940) (lf 2007251) (lf 2007251))) (node (node (lf 88521223348365) (lf 102260353220619) (lf 88521223348365) (lf 88521223348365)) (node (lf 855786745484361882) (lf 837764092583641132) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48933972287513) (lf 1008911876090396736) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 828759098391920660) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 828759099465662500) (lf 1409392645)) (node (lf 55528894275589) (lf 819749693805658136) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713432342661) (lf 1008906378532012084) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181459523) (lf 126450683002964) (lf 7181459523) (lf 7181459523))) (node (node (lf 647199) (lf 3424615) (lf 909834889216999492) (lf 647199)) (node (lf 130304007577741) (lf 5772050456) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 1117019159478976564) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245323) (lf 134702523793446) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 84023517546404981246148614) (lf 981870486713761803) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 8264979100320919928860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085524113) (lf 900822185693216826) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798647) (lf 1044939576550342668) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596055) (lf 109956800512011) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893667069982) (lf 8264961094718503436332) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6107586635) (lf 8634085138372831739968) (lf 6107586635) (lf 6107586635)) (node (lf 3260685) (lf 1044953870738587668) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3227973) (lf 855785095410728998) (lf 188423)) (node (lf 126455515504802) (lf 112155286732824) (lf 126455515504802) (lf 126455515504802)) (node (lf 127007083520195) (lf 105558888153140) (lf 127007083520195) (lf 127007083520195)) (node (lf 195719848296484) (lf 1117019159478976596) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 3288473613) (lf 3359091) (lf 127558248497246) (lf 3288473613)) (node (lf 7449468971) (lf 1053962166686400536) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 900819986669961270) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269787) (lf 1035922479140667403) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8486403079600620503068) (lf 135802505322647) (lf 135802505322647)) (node (lf 119860928987282) (lf 1026922976333430842) (lf 119860928987282) (lf 119860928987282)) (node (lf 136904835801273) (lf 7969669061156398088212) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 53330676293661) (lf 9328836692) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292319) (lf 9150449846254446313516) (lf 12819292319) (lf 12819292319)) (node (lf 794709) (lf 1035937872303784008) (lf 794709) (lf 794709)) (node (lf 3227927) (lf 7969786155846221561878) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1400971) (lf 3178833) (lf 828759099868315690) (lf 1400971)) (node (lf 102815948431523) (lf 1035927976698888216) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147973) (lf 112155958018100) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805726957799) (lf 8412724223781565628506) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1543675923) (lf 3383707) (lf 1044957172897398858) (lf 1543675923)) (node (lf 4362477615) (lf 8264916049926136627228) (lf 4362477615) (lf 4362477615)) (node (lf 7449747535) (lf 1026920777310175286) (lf 7449747535) (lf 7449747535)) (node (lf 16040911023) (lf 6493947545257412608012) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618172539877081226) (lf 123151745187847) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 1008892084881113116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103367511405016791359471638) (lf 900825484228100160) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248936127) (lf 6493992585651732906004) (lf 17248936127) (lf 17248936127))) (node (node (lf 1008911880453079196) (lf 1035947767908483083) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 94563772039212) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101321423) (lf 9150593976835685220424) (lf 15101321423) (lf 15101321423)) (node (lf 3326241) (lf 1044957169407737878) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 1044931881311010848) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 864776894657298456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 9150593961442522431532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 8486484170782192386124) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7527046280383705464964) (lf 3244383) (lf 7969876242132420296752) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 981894675969933336) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979623499) (lf 1026940568519524404) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899593) (lf 134702523580428) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83417800140907063963435012) (lf 128649974185995) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 819740899725983772) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 8634103147273783115830) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 7969759128750899150860) (lf 2023603) (lf 2023603))) (node (node (lf 846764701413228684) (lf 1035930175722176523) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559213) (lf 94563637559340) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769369) (lf 1116998268757901376) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260675) (lf 891813891221798932) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 7969786163542802956324) (lf 4630683653)) (node (lf 125355869642914) (lf 94563637493784) (lf 125355869642914) (lf 125355869642914)) (node (lf 918844288368394372) (lf 1116992771199516724) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369789603) (lf 1026940568519524436) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 3441003) (lf 972886383511928902) (lf 1302673)) (node (lf 8707709976289488486564) (lf 126450682986520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058123378647646346) (lf 837769592020877366) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 134704671424600) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 100066162565266) (lf 94561490010123) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015777091763) (lf 864776895999770652) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322158224) (lf 8412616119798322495546) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 1044943974596919308) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819112095) (lf 109960491614280) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 7379535393577343860780) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066955) (lf 918844280784126024) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 1044923084546768918) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13422952580) (lf 3211591) (lf 936849888703545382) (lf 13422952580)) (node (lf 3288653861) (lf 123151745187864) (lf 3288653861) (lf 3288653861)) (node (lf 126457260597442) (lf 1035933474257109044) (lf 126457260597442) (lf 126457260597442)) (node (lf 9003074085041039229124) (lf 1035947767908483158) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5436219409) (lf 3539315) (lf 1044943978355015748) (lf 5436219409)) (node (lf 11879702699) (lf 1053965465221333016) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 8412616117599299239990) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960551) (lf 7969660049559096819724) (lf 7449960551) (lf 7449960551))) (node (node (lf 85232590957989897410068490) (lf 102258474123275) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076626847213796245654) (lf 8043699236229295472668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385285) (lf 981886979388653626) (lf 5973385285) (lf 5973385285)) (node (lf 9187586568371679461560) (lf 7305604288900155785236) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 87046200935750735069642768) (lf 126450682986507) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926223028272) (lf 8043681230626878980140) (lf 175926223028272) (lf 175926223028272)) (node (lf 696349) (lf 1008916274136924232) (lf 696349) (lf 696349)) (node (lf 3408153) (lf 909828289865531414) (lf 3408153) (lf 3408153)))) (node (node (node (lf 80999653353768227677749252) (lf 3342673) (lf 8191147095726255112234) (lf 80999653353768227677749252)) (node (lf 129205167055019) (lf 102260353220632) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399367) (lf 1035940071326974004) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 8486529214475047567450) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10134659219) (lf 85771235328024) (lf 1044957173836922968) (lf 10134659219)) (node (lf 532529) (lf 819740897712701468) (lf 532529) (lf 532529)) (node (lf 6375989319) (lf 981884780365398070) (lf 6375989319) (lf 6375989319)) (node (lf 24696963120) (lf 7453178237092054122508) (lf 24696963120) (lf 24696963120))) (node (node (lf 2214830107) (lf 128652189450292) (lf 2214830107) (lf 2214830107)) (node (lf 11584834533905444192282) (lf 8412697168098940895260) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 66526426882133) (lf 8412616123096857378880) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577716415) (lf 7305649324896429572116) (lf 16577716415) (lf 16577716415))) (node (node (lf 1335331) (lf 1117012563684425818) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 1035922479140995116) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1008928926708908190) (lf 9150639012831959007304) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 7674566195271317061658) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3522857) (lf 1044928582373425178) (lf 155653)) (node (lf 6644097059) (lf 1053965465221333003) (lf 6644097059) (lf 6644097059)) (node (lf 5570601027) (lf 1026915279752052780) (lf 5570601027) (lf 5570601027)) (node (lf 6510288977) (lf 1035940071327039564) (lf 6510288977) (lf 6510288977))) (node (node (lf 86321394720901) (lf 3359063) (lf 1044943976610185258) (lf 86321394720901)) (node (lf 8633913990596238000266) (lf 105558753935384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107132035269) (lf 123151745450036) (lf 128107132035269) (lf 128107132035269)) (node (lf 135805726941351) (lf 9150639022727563657306) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013723795) (lf 100059182202887) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 85767544537116) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966989007) (lf 1116992771199778870) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 7231844329804901122060) (lf 974899) (lf 974899))) (node (node (lf 2214830093) (lf 1035927976698888203) (lf 2214830093) (lf 2214830093)) (node (lf 105015911276699) (lf 8486511165991677591580) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882121) (lf 8043699256020504772672) (lf 66526426882121) (lf 66526426882121)) (node (lf 140753462083774) (lf 7231871355800711905300) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 1204363) (lf 3506485) (lf 1044949473497317408) (lf 1204363)) (node (lf 3557138469) (lf 981870486713761816) (lf 3557138469) (lf 3557138469)) (node (lf 55531042086981) (lf 9150638997438796218412) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909216) (lf 8634085144969901506636) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 385041) (lf 3375461) (lf 1044946176036126768) (lf 385041)) (node (lf 95119232770189) (lf 1117002666804314136) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416455883) (lf 1035951066443415604) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080077512) (lf 1103472078725873686) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10000416900) (lf 837755296490422283) (lf 10000416900) (lf 10000416900)) (node (lf 169328347856932) (lf 8486322014807327686684) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553310987325458780586000) (lf 7379562422871689527354) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 1044931879968833548) (lf 2040053) (lf 2040053))) (node (node (lf 2214846487) (lf 105562445086784) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 1035922479140732972) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354476007624) (lf 8265123235300205346880) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 3408193) (lf 1044942876695887908) (lf 1613957)) (node (lf 1368103) (lf 1035922479140667416) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1008908577555300404) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 1035951066443415636) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695883) (lf 3309935) (lf 127556906319946) (lf 1695883)) (node (lf 1433647) (lf 125351037157400) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 7379562420672666271798) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986469458493610) (lf 5903624713299868942348) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 18143619768341) (lf 918828887084204043) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669479) (lf 9150449837458353291292) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704933395) (lf 8043699252721969889338) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161176) (lf 1044953870201716748) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12819095703) (lf 112155823800331) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 8412553061706957799468) (lf 12953575583) (lf 12953575583)) (node (lf 122060489244826) (lf 8486421118188385828936) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178773) (lf 7305658333195195957270) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3408201) (lf 7969876236634862157862) (lf 1138699)) (node (lf 58826892337187) (lf 864791188308672536) (lf 58826892337187) (lf 58826892337187)) (node (lf 48933166964805) (lf 109956934729780) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 1053965465221333078) (lf 1892455) (lf 1892455))) (node (node (lf 1319057) (lf 3449251) (lf 1044946177512521798) (lf 1319057)) (node (lf 12819226795) (lf 6715389547731715719196) (lf 12819226795) (lf 12819226795)) (node (lf 1062963875027697804) (lf 8043699250522946633782) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 61030076833839) (lf 6272568601973985820684) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120409073885339) (lf 5637570567) (lf 120409073885339) (lf 120409073885339)) (node (lf 136352328261814) (lf 981870486714220572) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232775721031) (lf 8412724206189379584058) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 828750302298767380) (lf 2007229) (lf 2007229))) (node (node (lf 123708011454623) (lf 123151745466379) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 9150485875051465343020) (lf 106115691421857) (lf 106115691421857)) (node (lf 105784551419033653416149022) (lf 8265123239698251857992) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 1071957876451164182) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3260715) (lf 1044925284241145888) (lf 548871)) (node (lf 12013838499) (lf 1053968763756265483) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179345) (lf 1008918473160179788) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 3211609) (lf 1071984266072408106) (lf 112711552868493)) (node (lf 26941055131661) (lf 1026926274868150296) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 136347495596084) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 8634112177562782056544) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7748434236364146507923) (lf 112155286503435) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1026906483658752028) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 8634058111277509328950) (lf 16040714443) (lf 16040714443)) (node (lf 1666396739890462770) (lf 7453223273088327909388) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 103914654638235) (lf 918836583665713163) (lf 103914654638235) (lf 103914654638235)) (node (lf 855787295844221082) (lf 9150620974244193681436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769429) (lf 9150503900445091135552) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105537) (lf 1044926382947483668) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597587) (lf 3424567) (lf 828755800930730020) (lf 1597587)) (node (lf 29140078338053) (lf 1053928081825431576) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571876035) (lf 100061195714612) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 119852807929940) (lf 6913040483) (lf 6913040483))) (node (node (lf 647179) (lf 3539301) (lf 972881985465417790) (lf 647179)) (node (lf 103915728511141) (lf 1035940071326973976) (lf 103915728511141) (lf 103915728511141)) (node (lf 129207314784459) (lf 1053967664244621364) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098538) (lf 1103490771363348516) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 47832446984211) (lf 85767544340491) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 7527109337371195686940) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 8265006138411358617658) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 936849886958714892) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228112411) (lf 1035933474257109003) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 819749695819005996) (lf 35738356211743) (lf 35738356211743)) (node (lf 136354476007624) (lf 9150566950839874437184) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 1044943975133790228) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 1044953871812329508) (lf 11074183301)) (node (lf 127005875298467) (lf 102258474123288) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 900825483422728244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848542244) (lf 1053967664244621396) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 927837191354318986) (lf 3457393) (lf 999917876880851032) (lf 927837191354318986)) (node (lf 7449485359) (lf 1008926169741606936) (lf 7449485359) (lf 7449485359)) (node (lf 5436448837) (lf 8412580088802280210486) (lf 5436448837) (lf 5436448837)) (node (lf 15906726093) (lf 6493920523659648335884) (lf 15906726093) (lf 15906726093))) (node (node (lf 10330573015638421454868) (lf 981879282806915083) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 100617327796375) (lf 8043681221830785957916) (lf 100617327796375) (lf 100617327796375)) (node (lf 102157552558725185994768402) (lf 102260353433658) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956300009) (lf 6124994653782087483412) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 35736342732825) (lf 1035940071326973963) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 8043645201829859950636) (lf 12819325103) (lf 12819325103)) (node (lf 745557) (lf 981894675970031688) (lf 745557) (lf 745557)) (node (lf 3326229) (lf 7231916392896497319958) (lf 3326229) (lf 3326229)))) (node (node (node (lf 614411) (lf 3244363) (lf 1044943976341749798) (lf 614411)) (node (lf 90068884532267569981440010) (lf 981884780365135896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1477229061658452036) (lf 1035937872303685684) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 131407277777123) (lf 1117018059967332438) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14027071633) (lf 3187075) (lf 1071984267951456326) (lf 14027071633)) (node (lf 16040583343) (lf 7527046286976412385308) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 100061330178102) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 1044917586317459468) (lf 16040943823) (lf 16040943823))) (node (node (lf 6862900449933387776138) (lf 9328836660) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16644571321) (lf 1053928081825890332) (lf 16644571321) (lf 16644571321)) (node (lf 65426780905495) (lf 9150620990736868098106) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001695) (lf 1044923084412551188) (lf 17249001695) (lf 17249001695))) (node (node (lf 123708011454609) (lf 136347495612427) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744801) (lf 8412634126500250615852) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195727) (lf 9150566955237920948296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 1044943975268007958) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3391789) (lf 7305703374689027883040) (lf 286739)) (node (lf 15235080355) (lf 85765396856856) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 8412724198492798189612) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 1117004865827684428) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552966797) (lf 3178845) (lf 972878686393663536) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 918844280247222296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15638143177) (lf 126450683002932) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 9150639028225121796196) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46731190542357) (lf 123154631229464) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 7084369465202851627036) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 8634085132875273601078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 7453232280287582666764) (lf 2007219) (lf 2007219))) (node (node (lf 103914654638221) (lf 981886979388424203) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559227) (lf 864785690750517292) (lf 12953559227) (lf 12953559227)) (node (lf 66526426865689) (lf 1026926274868314176) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 7674638249566820237332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 7231916400593078714404) (lf 2483134469)) (node (lf 125905692565667) (lf 864785690750451736) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907571875973) (lf 1026920777309929524) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 128649974693972) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 3457383) (lf 936856486981271620) (lf 647215)) (node (lf 103915460010125) (lf 119852807913496) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 1117021358502264884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407546245291) (lf 134703329247300) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 84023517546408279848181766) (lf 981870490002604060) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 9150422815860589019164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008921229322191048) (lf 900822185827434554) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986667575) (lf 1044942875085275148) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858207) (lf 109960491597896) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 8412535047308448284716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6107521051) (lf 9150593972437638709312) (lf 6107521051) (lf 6107521051)) (node (lf 3293453) (lf 1044957169273520148) (lf 3293453) (lf 3293453)))) (node (node (node (lf 319495) (lf 3260741) (lf 882806693175001126) (lf 319495)) (node (lf 126456052375714) (lf 5637570584) (lf 126456052375714) (lf 126456052375714)) (node (lf 127007486189767) (lf 981890277923356724) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307766132901) (lf 1117021358502264916) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957261) (lf 3391859) (lf 130857454469230) (lf 5435957261)) (node (lf 4228243495) (lf 1117012562409111576) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 900819986804178998) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 7305577262904345001996) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738724379) (lf 1053936877918584843) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 8633977032190565351452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972369429) (lf 1035930175722389562) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812360920) (lf 1044917586854330388) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 35736342700049) (lf 119852807913483) (lf 35736342700049) (lf 35736342700049)) (node (lf 7084410014100092207262) (lf 7527172396562072010796) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 794701) (lf 1053952271081701448) (lf 794701) (lf 794701)) (node (lf 3277079) (lf 1044931880639922198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1663115) (lf 3211601) (lf 7305703380186586021930) (lf 1663115)) (node (lf 129204227498147) (lf 1053942375476805656) (lf 129204227498147) (lf 129204227498147)) (node (lf 13490512069) (lf 981896874993221684) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777095) (lf 8486511200076538052698) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 85771235328007) (lf 1044953874765119568) (lf 1812111379)) (node (lf 4362477613) (lf 8412490002516081475612) (lf 4362477613) (lf 4362477613)) (node (lf 5302214727) (lf 1035927976699134006) (lf 5302214727) (lf 5302214727)) (node (lf 1076488969238724782) (lf 828747003226963980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1286173) (lf 125351036878859) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 1026906483659030556) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1777753) (lf 900825484362317888) (lf 1777753) (lf 1777753)) (node (lf 17248805055) (lf 828752501322055700) (lf 17248805055) (lf 17248805055))) (node (node (lf 8265006124671624773776) (lf 1035947770391609434) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595545776) (lf 981879282807242796) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321375) (lf 9150611991234194735176) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 828750302701420570) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 972878685319921696) (lf 1138821)) (node (lf 1351717) (lf 900805692213133336) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8486529189186280128556) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 8634058123372137234508) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7527046286980976582794) (lf 3277151) (lf 1044942877501194288) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 1008916274136809496) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 1035947767908483124) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 1103472078591655956) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 83418980732527781374738436) (lf 774704900767711243) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 819740899860201500) (lf 12550824099) (lf 12550824099)) (node (lf 5436448841) (lf 9150611981338590085174) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 1044928581433901068) (lf 1859795) (lf 1859795))) (node (node (lf 846763051944411276) (lf 1053944574500093963) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 94563771777068) (lf 12953559197) (lf 12953559197)) (node (lf 66526426767385) (lf 981890277923536960) (lf 66526426767385) (lf 66526426767385)) (node (lf 3318163) (lf 936849887495585812) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3244351) (lf 1044931881579446308) (lf 4630814725)) (node (lf 1026915284114751620) (lf 94563771711512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 900822184887795764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 1035947767908483156) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 3457387) (lf 999907981276201030) (lf 1433745)) (node (lf 8707655931444491223180) (lf 128649974677528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634058124478159274122) (lf 8043618185729653817398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 16443572408) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10604437650) (lf 819749693805658123) (lf 10604437650) (lf 10604437650)) (node (lf 101717107957927) (lf 864776896133988380) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 8486403096093294919738) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 7674755338759085572108) (lf 2023655) (lf 2023655))) (node (node (lf 14966595743) (lf 981894675969933319) (lf 14966595743) (lf 14966595743)) (node (lf 12953575611) (lf 7527109346167288709164) (lf 12953575611) (lf 12953575611)) (node (lf 122610245066907) (lf 918844280918343752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 6272631657866327261206) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13422952580) (lf 3227975) (lf 972878685722574886) (lf 13422952580)) (node (lf 162730942447652) (lf 125351036878872) (lf 162730942447652) (lf 162730942447652)) (node (lf 126457663258823) (lf 1053947873035026484) (lf 126457663258823) (lf 126457663258823)) (node (lf 9003074085041039229092) (lf 1053962166686400598) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1187981) (lf 3252619) (lf 1044946177378304068) (lf 1187981)) (node (lf 11879702695) (lf 1117015860944044056) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323533) (lf 8633977046484216512566) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960527) (lf 8191020978444014092300) (lf 7449960527) (lf 7449960527))) (node (node (lf 102815008792731) (lf 105557411659787) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651826838) (lf 8265060165114212745244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385237) (lf 8265123232001670463546) (lf 5973385237) (lf 5973385237)) (node (lf 2105589) (lf 7674539170375017906196) (lf 2105589) (lf 2105589))) (node (node (lf 87046201075363972919820304) (lf 128649974677515) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926223028256) (lf 8265042159511796252716) (lf 175926223028256) (lf 175926223028256)) (node (lf 630813) (lf 1026930672914841672) (lf 630813) (lf 630813)) (node (lf 3490073) (lf 936849887629803542) (lf 3490073) (lf 3490073)))) (node (node (node (lf 81000833945388945089052676) (lf 3277139) (lf 1044931881982099498) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 981886979388424216) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107668906183) (lf 1053954470104891444) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407143526599) (lf 8634103167064992415834) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 94560952975371) (lf 1071984269159415896) (lf 10403094675)) (node (lf 4362477585) (lf 837755296490618908) (lf 4362477585) (lf 4362477585)) (node (lf 7449731143) (lf 1008906378532274230) (lf 7449731143) (lf 7449731143)) (node (lf 202317522141232) (lf 7674539165976971395084) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 15944730714125) (lf 136347495333899) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559979) (lf 8486484144393913319452) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106603545) (lf 8486403099391829803072) (lf 48934106603545) (lf 48934106603545)) (node (lf 16040845503) (lf 7674584206371291693076) (lf 16040845503) (lf 16040845503))) (node (node (lf 2617548835) (lf 1026943867054456839) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 1053936877918912556) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843297) (lf 112155958083660) (lf 1843297) (lf 1843297)) (node (lf 3375401) (lf 828753601236353050) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 127555698114586) (lf 286725)) (node (lf 6644129827) (lf 1053965467436007520) (lf 6644129827) (lf 6644129827)) (node (lf 5033746499) (lf 1035922479141011500) (lf 5033746499) (lf 5033746499)) (node (lf 6510288929) (lf 1053954470104957004) (lf 6510288929) (lf 6510288929))) (node (node (lf 112709673787525) (lf 3408215) (lf 7969903260431649685546) (lf 112709673787525)) (node (lf 8633913991695749628042) (lf 105558888153112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399365) (lf 125351037141044) (lf 14027399365) (lf 14027399365)) (node (lf 131407143297191) (lf 8486529217773582450784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161207443) (lf 100059182202891) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 85767678754844) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040730831) (lf 8265123229802647207990) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7305631306099873546252) (lf 811091) (lf 811091))) (node (node (lf 1946329101) (lf 1053942377691824182) (lf 1946329101) (lf 1946329101)) (node (lf 105015911211163) (lf 8634085118581622439964) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106505241) (lf 8265060184905422045248) (lf 48934106505241) (lf 48934106505241)) (node (lf 135255903944894) (lf 7305658332095684329492) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 1335435) (lf 3522869) (lf 1044953871543894048) (lf 1335435)) (node (lf 3020201989) (lf 1008892084880637976) (lf 3020201989) (lf 3020201989)) (node (lf 97926090784102505085681668) (lf 864791188308672564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564843680) (lf 9150593979034708475980) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 647185) (lf 3391845) (lf 1044949474571059248) (lf 647185)) (node (lf 130303739125925) (lf 112155823800344) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206509478091) (lf 1053965465221333044) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 134705744887830) (lf 1925227) (lf 1925227))) (node (node (lf 85771907383428) (lf 837755301926486044) (lf 85771907383428) (lf 85771907383428)) (node (lf 169328347856916) (lf 8633895967397272535068) (lf 169328347856916) (lf 169328347856916)) (node (lf 114912858317001) (lf 7527136375461634375738) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007269) (lf 882806691430170636) (lf 2007269) (lf 2007269))) (node (node (lf 4228128799) (lf 105558888153099) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 1116987273641361452) (lf 35738356244527) (lf 35738356244527)) (node (lf 15034163400) (lf 8412697187890150195264) (lf 15034163400) (lf 15034163400)) (node (lf 3514795) (lf 7969876226739257507860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 1044943976207532068) (lf 10000375941)) (node (lf 6912663591) (lf 1053936877918584856) (lf 6912663591) (lf 6912663591)) (node (lf 47834058006599) (lf 1035930175722176564) (lf 47834058006599) (lf 47834058006599)) (node (lf 8634112179769926238370) (lf 1053965465221333076) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433759) (lf 3375473) (lf 972891881070067792) (lf 1433759)) (node (lf 3288719403) (lf 126450683002904) (lf 3288719403) (lf 3288719403)) (node (lf 5167996997) (lf 864791189650931766) (lf 5167996997) (lf 5167996997)) (node (lf 1062978719843958954) (lf 6051198665889813790732) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 48929945346069) (lf 94563637493771) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 7527172387765978988572) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107619411) (lf 8265060181606887161914) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 1044957168736649228) (lf 25233924214) (lf 25233924214))) (node (node (lf 14966579351) (lf 112159514853452) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 7379562415175108132908) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489179290) (lf 8633995070778330677320) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195157) (lf 1044926383081701398) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106507) (lf 3457353) (lf 1044942876830105638) (lf 106507)) (node (lf 58827831877675) (lf 900819985864507416) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 981894675969933364) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 1117015860944044118) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1450129) (lf 3473785) (lf 7969930297422576746566) (lf 1450129)) (node (lf 16040452267) (lf 6862963500321660567580) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503516619794991923246) (lf 6493929530858903093260) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 102815008776339) (lf 5637570571) (lf 102815008776339) (lf 102815008776339)) (node (lf 136352328261814) (lf 1008892084881096732) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232775720983) (lf 8486511182484352008250) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 7231844334202947633172) (lf 1941693) (lf 1941693))) (node (node (lf 106113677893777) (lf 125351037157387) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389105) (lf 918828887621337132) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 8412697192288196706376) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 1044939577221431318) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 828753601639006240) (lf 155659)) (node (lf 15235063971) (lf 1117019159478976523) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 8486484153190006341676) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490649) (lf 1026932871938097228) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049477) (lf 3227993) (lf 882806693846089776) (lf 95118293049477)) (node (lf 24741897609229) (lf 1035933474257109016) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668971721) (lf 119852807929908) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076843046387410583718) (lf 9150621011627589025888) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1220629) (lf 5637341195) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1035913683047710748) (lf 3691421747) (lf 3691421747)) (node (lf 14966972615) (lf 9150566945342316298294) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 7969732107153134878732) (lf 2023669) (lf 2023669))) (node (node (lf 86322065875085) (lf 102260219002891) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844155546) (lf 9150638988642703196188) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287332377) (lf 105558888316992) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018081) (lf 6494019607249497178132) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597603) (lf 3506487) (lf 7969759141945038684196) (lf 1597603)) (node (lf 55528894341157) (lf 1116978477548142616) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 100061329932340) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 123151745466452) (lf 7181475939) (lf 7181475939))) (node (node (lf 385031) (lf 3359079) (lf 999903583229689918) (lf 385031)) (node (lf 97318390243469) (lf 1053954470104891416) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416439491) (lf 1117018059967332404) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545428901930) (lf 1103500666968145956) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 84022336846697872777953286) (lf 85771235786780) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 837755298235498524) (lf 34638307581975) (lf 34638307581975)) (node (lf 114912724066449) (lf 9150449853951027707962) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121147447) (lf 999900281742016524) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375596059) (lf 918844280247222283) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 819749695953223724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136354476007624) (lf 8412724209487914467392) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195149) (lf 7674755343157132083220) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 828755801064947750) (lf 13221666949)) (node (lf 127005875364007) (lf 105557411659800) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 918839882200645684) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603336999258325028) (lf 1117018059967332436) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1187857) (lf 3482023) (lf 127557845844056) (lf 1187857)) (node (lf 3154468903) (lf 1026940568519524376) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 8633941017687197483062) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 828743704692031500) (lf 15906726061) (lf 15906726061))) (node (node (lf 1261056275853262868) (lf 1008900883859898412) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015642742935) (lf 8265042150715703230492) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569923) (lf 981886979388637242) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456441) (lf 6272568606372032331796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 53328528777241) (lf 1053954470104891403) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 8265006130714777223212) (lf 12819325087) (lf 12819325087)) (node (lf 745549) (lf 1008916274136907848) (lf 745549) (lf 745549)) (node (lf 3162391) (lf 7305703369191469744150) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155211) (lf 3260747) (lf 7969930279830390702118) (lf 1155211)) (node (lf 102816082665643) (lf 1008906378532012056) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614661) (lf 1053952271081603124) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643271) (lf 1053968763756265558) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14027202705) (lf 3219847) (lf 1044949476315889738) (lf 14027202705)) (node (lf 1450033) (lf 774704903452196892) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 981884780365381686) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 6051225687487578062860) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043492070650799079562) (lf 119852807651339) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1116978477548601372) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151174) (lf 9150639005135377612858) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001663) (lf 6125057704176870785044) (lf 17249001663) (lf 17249001663))) (node (node (lf 864779649745649808) (lf 1026940568519524363) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171361) (lf 8486421102795223040044) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321435) (lf 8412724213885960978504) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 1044946174291296278) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3440941) (lf 7674638256163890004000) (lf 548883)) (node (lf 12013887651) (lf 819740897712504856) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 8486511174787770613804) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490593) (lf 8265123241897275113548) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 6346382602072256233604) (lf 3162463) (lf 127555698294832) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 109956800512024) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8560262142083443769540) (lf 128649974693940) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608659657) (lf 9150639029324633423974) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801155093) (lf 125351036649483) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550856883) (lf 7379517370382741323804) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 828755799320117260) (lf 2023651) (lf 2023651))) (node (node (lf 720662262378037388) (lf 981886982677020730) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12685107373) (lf 900814488306352172) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769417) (lf 1035933474257272896) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195139) (lf 7969786154746709934100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 7453277329477995986980) (lf 4630618117)) (node (lf 125905692565637) (lf 900814488306286616) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 1035927976698888244) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 136347495612500) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 3359083) (lf 127556503666756) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 123151745450008) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 7379535399074901999670) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 130307900137643) (lf 134703463465030) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 84023517546408279781031942) (lf 1026906483658555403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 7379562406379015110684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8265082710607389065360) (lf 8043681238323460374586) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040055) (lf 7453376395475658784780) (lf 2040055) (lf 2040055))) (node (node (lf 10805829787) (lf 109956934729735) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405495) (lf 8486322023603420708908) (lf 106115691405495) (lf 106115691405495)) (node (lf 52232909840411) (lf 9150620994035402981440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 1044919786011836438) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3342661) (lf 891813892429758502) (lf 581639)) (node (lf 126456052433063) (lf 5771788312) (lf 126456052433063) (lf 126456052433063)) (node (lf 113263121064130) (lf 1008911876090232884) (lf 113263121064130) (lf 113263121064130)) (node (lf 128108474179749) (lf 1008926169741606998) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 3424627) (lf 1044943977952362558) (lf 3288604689)) (node (lf 7449468967) (lf 1026943867054456856) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 8043681236124437119030) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 7453151215494289850380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 85231410240267290920763402) (lf 1116987274916986924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 9150485866255372320796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704933445) (lf 1053944574500307002) (lf 5704933445) (lf 5704933445)) (node (lf 9445854497302812360888) (lf 828747003763834900) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53330676293657) (lf 125351037141003) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 900814489111822380) (lf 1581121) (lf 1581121)) (node (lf 794653) (lf 1117002666804412488) (lf 794653) (lf 794653)) (node (lf 3293463) (lf 855785094336987158) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1155085) (lf 3244369) (lf 7453277332776530870314) (lf 1155085)) (node (lf 129205167038635) (lf 1116992771199516696) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013063) (lf 1008918473160097844) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777063) (lf 8634085152666482901082) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5570207763) (lf 85763786211335) (lf 1044957173300052048) (lf 5570207763)) (node (lf 401453) (lf 8486276978811053899804) (lf 401453) (lf 401453)) (node (lf 6375989323) (lf 1053942375477051446) (lf 6375989323) (lf 6375989323)) (node (lf 7449747505) (lf 7231817308207136849932) (lf 7449747505) (lf 7449747505))) (node (node (lf 18143888236565) (lf 128649974415367) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 1035913683047989276) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287348821) (lf 8043681241621995257920) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577847519) (lf 7010501419716539875348) (lf 16577847519) (lf 16577847519))) (node (node (lf 1008911880453079184) (lf 1053962166686400523) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545760) (lf 1008900880974118956) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14967070927) (lf 8634112164368642523208) (lf 14967070927) (lf 14967070927)) (node (lf 3227943) (lf 7231844337501482516506) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 127555698163744) (lf 1204357)) (node (lf 29140078338083) (lf 918820090991050776) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021443) (lf 8634103141776224976940) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345375905) (lf 9150566957436944203852) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 1026930672914726936) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 1053962166686400564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 134702523645972) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 85771907383428) (lf 85765396856843) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824083) (lf 8043600157037493141532) (lf 12550824083) (lf 12550824083)) (node (lf 6510223437) (lf 8634112154473037873206) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763))) (node (node (lf 846764701413179532) (lf 918839882200645639) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12684992669) (lf 981879282806980652) (lf 12684992669) (lf 12684992669)) (node (lf 103971162662587912732344344) (lf 1008911876090413120) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326211) (lf 972878684514615316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3309887) (lf 882806693040783396) (lf 1155205)) (node (lf 125355399856260) (lf 981879282806915096) (lf 125355399856260) (lf 125355399856260)) (node (lf 1026930679425286276) (lf 102260219002932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007363) (lf 1053962166686400596) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3539307) (lf 127556637884486) (lf 1695889)) (node (lf 8707709976289488486540) (lf 136347495596056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 8264979114614571089974) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 134705745428568) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12215050386) (lf 837764092583575563) (lf 12215050386) (lf 12215050386)) (node (lf 105015777091751) (lf 8043645193033766928412) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 8633977048683239768122) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 7969903243938975268876) (lf 2023607) (lf 2023607))) (node (node (lf 10671579287) (lf 981894679258415176) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 837764094328520748) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245001371) (lf 8043699260418551283784) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 6493992586751244533782) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1638532) (lf 3260743) (lf 999900283486847014) (lf 1638532)) (node (lf 19864535076) (lf 126450682724376) (lf 19864535076) (lf 19864535076)) (node (lf 126457663250626) (lf 1116998268757737524) (lf 126457663250626) (lf 126457663250626)) (node (lf 9003056068993060733092) (lf 1117012562409111638) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805715085) (lf 3375481) (lf 1044949475913236548) (lf 10805715085)) (node (lf 12819243183) (lf 1035953265466703896) (lf 12819243183) (lf 12819243183)) (node (lf 130305886822541) (lf 9150485880549023481910) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 1044916486805815308) (lf 7449960495) (lf 7449960495))) (node (node (lf 120407194837147) (lf 109960491499572) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 8412634117704157593628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 8412697184591615311930) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 6051252713483388846100) (lf 2105581) (lf 2105581))) (node (node (lf 87046201075363972919787536) (lf 136347495596043) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1441187619047604256) (lf 8412616112101741101100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12839366270349736509468) (lf 1035937872303800392) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3162395) (lf 972878684648833046) (lf 3162395) (lf 3162395)))) (node (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 855785095679164458) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 1008908577555300376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 1117004865827602484) (lf 14564270279) (lf 14564270279)) (node (lf 131407143526567) (lf 9150612001129799385178) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 12013707411) (lf 3489857543) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 864776894657495068) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 1026920777310191670) (lf 7449862223) (lf 7449862223)) (node (lf 202317522141232) (lf 1044919785340747788) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1946378261) (lf 864791188308672523) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559963) (lf 8634058096983858167836) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348809) (lf 8633977051981774651456) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753999085790) (lf 7969732111551181389844) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 2885984291) (lf 1026943867054456843) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1116987273641623596) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 981896874993287244) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408169) (lf 7305658335394219212826) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 7969885237237047148570) (lf 548869)) (node (lf 11208532131) (lf 1035953265466703883) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1116987273641639980) (lf 13356277955) (lf 13356277955)) (node (lf 6510223393) (lf 1117004865827668044) (lf 6510223393) (lf 6510223393))) (node (node (lf 95118293082253) (lf 3490135) (lf 1044949474168406058) (lf 95118293082253)) (node (lf 1417261) (lf 981890277923356696) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 126450682986548) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266394310) (lf 8634103170363527299168) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013756563) (lf 102258473893899) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 981870486713958428) (lf 105564995960976) (lf 105564995960976)) (node (lf 13893198023) (lf 8412697182392592056374) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7674566187574735667212) (lf 811059) (lf 811059))) (node (node (lf 88521223397525) (lf 864793387331960843) (lf 88521223397525) (lf 88521223397525)) (node (lf 102816351084699) (lf 9150593952646429409308) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882073) (lf 8486421113790339317824) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105593) (lf 7674593213570546450452) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1597579) (lf 3359031) (lf 828753601907441700) (lf 1597579)) (node (lf 6778363941) (lf 1026906483658555416) (lf 6778363941) (lf 6778363941)) (node (lf 97926681079912863791333380) (lf 900819985864507444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214162190496) (lf 9150621000632472748108) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 253963) (lf 3424613) (lf 1044953872617635888) (lf 253963)) (node (lf 103915460059277) (lf 1008918473160097816) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410282221763) (lf 1117015860944044084) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 134705744969760) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10470203524) (lf 864776894657298443) (lf 10470203524) (lf 10470203524)) (node (lf 1387137825643986964) (lf 9150404801462079504412) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085573325) (lf 864793388674187322) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 891813890684928012) (lf 2023543) (lf 2023543))) (node (node (lf 6375612447) (lf 981890277923356683) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244511) (lf 7084369473998944649260) (lf 35738356244511) (lf 35738356244511)) (node (lf 16644833497) (lf 8486484164185122619456) (lf 16644833497) (lf 16644833497)) (node (lf 3547567) (lf 1044942875622146068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 1044946175230820388) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 1116987273641295896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 1053944574500094004) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 1117015860944044116) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 3408241) (lf 999913478834339920) (lf 1695903)) (node (lf 3288719399) (lf 128649974693912) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 8043645207327418089526) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 6124985642184786214924) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 48930482233367) (lf 94567328809004) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 900805693018800156) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107586627) (lf 8412634134196832010298) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 5682272796012252938260) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14966841503) (lf 981896874993221643) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 7527136367765052981292) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410617757850) (lf 9150503904843137646664) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227925) (lf 6494019608349008805910) (lf 3227925) (lf 3227925)))) (node (node (node (lf 221195) (lf 3162443) (lf 7674737338654227218470) (lf 221195)) (node (lf 90067113590792198824411146) (lf 100061195714584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1008916274136809524) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012121219142) (lf 1035953265466703958) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1712273) (lf 3506553) (lf 1044949476047454278) (lf 1712273)) (node (lf 12819226791) (lf 7084324429206577840156) (lf 12819226791) (lf 12819226791)) (node (lf 1062963875027648652) (lf 8633995060882726027318) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040943847) (lf 828744804203675660) (lf 16040943847) (lf 16040943847))) (node (node (lf 120409073901723) (lf 9328820276) (lf 120409073901723) (lf 120409073901723)) (node (lf 16644513974) (lf 1026906483659014172) (lf 16644513974) (lf 16644513974)) (node (lf 48934106488855) (lf 8634085135074296856634) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753864851644) (lf 7305631310497920057364) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 123705863938193) (lf 126450683002891) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389089) (lf 8043699245025388494892) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 8486484168583169130568) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326235) (lf 1044942875756363798) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3326251) (lf 7453250305681208459296) (lf 286731)) (node (lf 11476983971) (lf 1117019160754192486) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 8634058105779951190060) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 1035940071327055948) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 112710479093893) (lf 3342681) (lf 891813893100847152) (lf 112710479093893)) (node (lf 26941055082509) (lf 1053947873035026456) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 123151745466420) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266164902) (lf 9150639026026098540640) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465171) (lf 9328820248) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959857203) (lf 1053928081825628188) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 8412724203990356328502) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 1044925282898968588) (lf 2007267) (lf 2007267))) (node (node (lf 103914386186381) (lf 102263910203450) (lf 103914386186381) (lf 103914386186381)) (node (lf 846779546229620890) (lf 819749693805723692) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426865737) (lf 981890277923520576) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 7453250299084138692628) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 873787397950750852) (lf 3522871) (lf 1044928583044513828) (lf 873787397950750852)) (node (lf 55528357404677) (lf 94561490010136) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840344261) (lf 981884780365135924) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 125351037157460) (lf 7181492323) (lf 7181492323))) (node (node (lf 385055) (lf 3408231) (lf 127556101013566) (lf 385055)) (node (lf 130304007577765) (lf 1117004865827602456) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314800843) (lf 1053968763756265524) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630361895557480490) (lf 134705745002532) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 84023517438318590189256710) (lf 85771235803164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579116744491030) (lf 8043618171436002656284) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085556881) (lf 7527172404258653405242) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 127555697999884) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112407) (lf 109956800512007) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893935505438) (lf 8043600165833586163756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1794139) (lf 8486511185782886891584) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1044949472692011028) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 828759099599880230) (lf 13221798021)) (node (lf 100067236438178) (lf 109955995041816) (lf 100067236438178) (lf 100067236438178)) (node (lf 98531217821735768159698950) (lf 105558753935412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 1053968763756265556) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3539313) (lf 1071975470918910040) (lf 2214731789)) (node (lf 4228243499) (lf 1035947767908483096) (lf 4228243499) (lf 4228243499)) (node (lf 5436448781) (lf 7527172402059630149686) (lf 5436448781) (lf 5436448781)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941))) (node (node (lf 1261056276323049492) (lf 1026915279751708683) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 135802505322663) (lf 8412616103305648078876) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698569875) (lf 1008908577555513402) (lf 14698569875) (lf 14698569875)) (node (lf 141303956185273) (lf 6493929535256949604372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53328528777233) (lf 1117004867103031372) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819292335) (lf 8412580083304722071596) (lf 12819292335) (lf 12819292335)) (node (lf 745501) (lf 1026930672914825288) (lf 745501) (lf 745501)) (node (lf 3211543) (lf 7674638250666331865110) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1269899) (lf 3342667) (lf 1044949473899970598) (lf 1269899)) (node (lf 129204361732267) (lf 1026920777309929496) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502125765) (lf 112155823800372) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608643239) (lf 1117019159478976598) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1204243) (lf 3416479) (lf 1044953874362466378) (lf 1204243)) (node (lf 35737416622125) (lf 8043555121041219354652) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 1008906378532257846) (lf 6376005711) (lf 6376005711)) (node (lf 16040911055) (lf 6125012663782550487052) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618172539944263818) (lf 119856096297012) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 981870486714236956) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 7527172407557188288576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248936159) (lf 6272631656766815633428) (lf 17248936159) (lf 17248936159))) (node (node (lf 1008894837821505680) (lf 1026940571136852058) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115288670369) (lf 9150503889449974857772) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195679) (lf 8634085142770878251080) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 1044949472826228758) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 7969786161343779700768) (lf 548899)) (node (lf 15235113123) (lf 837755296490422296) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 8634085127377715462188) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441489) (lf 8412697194487219961932) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7526974222789667537028) (lf 3211615) (lf 1044939578966261808) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 109956934729752) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 1008926169741606964) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1103463281961631756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46732801187861) (lf 125353654517784) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 7527091322972686172188) (lf 12282388643) (lf 12282388643)) (node (lf 5436465225) (lf 8486529194683838267446) (lf 5436465225) (lf 5436465225)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 846764701413228692) (lf 1026922976333217803) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685107357) (lf 918828887084269612) (lf 12685107357) (lf 12685107357)) (node (lf 53332287234073) (lf 1053947873035190336) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 882806691967041556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 7674638258362913259556) (lf 2483200005)) (node (lf 94569074278532) (lf 918828887084204056) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026932878649893058) (lf 1053942375476805684) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369789635) (lf 1008926169741606996) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 3391851) (lf 936857586492899398) (lf 1187979)) (node (lf 6936768500368374268044) (lf 125351037141016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478226456714) (lf 837769591886659638) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 134704134553680) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 100615985488019) (lf 1053928081825431563) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503480342) (lf 7527136358968959959068) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 941365585509941392) (lf 8265042167208377647162) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130791) (lf 7674737324360576057356) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829783) (lf 109956934729739) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 8633895976193365557292) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765570287405265141786) (lf 9150639008433912496192) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 6125039690877872898070) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1179780) (lf 3162439) (lf 909828290939273254) (lf 1179780)) (node (lf 1035927981531652258) (lf 119852807651352) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035941177416278210) (lf 1026926274868150324) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 130307497435301) (lf 1026940568519524438) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088337) (lf 3473779) (lf 1044953873557159998) (lf 5436088337)) (node (lf 7449600047) (lf 1035951066443415576) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 8265042165009354391606) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 100059182432267) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 918820091528314908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704933397) (lf 1116994970223018042) (lf 5704933397) (lf 5704933397)) (node (lf 9445854497302812229816) (lf 7231817312605183361044) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87045020344130017658339344) (lf 125353654517844) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738356162593) (lf 900814489246040108) (lf 35738356162593) (lf 35738356162593)) (node (lf 696397) (lf 981894675970048072) (lf 696397) (lf 696397)) (node (lf 3326231) (lf 882806692101259286) (lf 3326231) (lf 3326231)))) (node (node (node (lf 42334217805837) (lf 3260753) (lf 7969786166841337839658) (lf 42334217805837)) (node (lf 102816082649251) (lf 102260219002904) (lf 102816082649251) (lf 102816082649251)) (node (lf 128107132035271) (lf 1026932871938015284) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805324288199) (lf 9150593986731289870426) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812127763) (lf 85763786211339) (lf 1071984268622544976) (lf 1812127763)) (node (lf 4362477613) (lf 9150359765465805717532) (lf 4362477613) (lf 4362477613)) (node (lf 7449731147) (lf 1116992771199762486) (lf 7449731147) (lf 7449731147)) (node (lf 24696963152) (lf 7305604284502109274124) (lf 24696963152) (lf 24696963152))) (node (node (lf 18143888236557) (lf 128649974415371) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 8265123215508996046876) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106603593) (lf 8265042170506912530496) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577847487) (lf 7231862348601457147924) (lf 16577847487) (lf 16577847487))) (node (node (lf 1008911880453062800) (lf 1117012562409111563) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933595480224) (lf 1026915279752036396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14967070879) (lf 9150620998433449492552) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 7305631313796454940698) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7969885240535582031904) (lf 1335429)) (node (lf 55528357404707) (lf 85767544340504) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505183301) (lf 9150611975841031946284) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564909264) (lf 8412724216084984234060) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 139275) (lf 3342687) (lf 7969885249331675054128) (lf 139275)) (node (lf 97318390292621) (lf 1035937872303685656) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 1117012562409111604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542600) (lf 1103500665894404116) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 85771907383428) (lf 85771235524636) (lf 85771907383428) (lf 85771907383428)) (node (lf 837769598262853778) (lf 8264961085922410414108) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 9150620988537844842550) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 918839882200645643) (lf 1302559) (lf 1302559)) (node (lf 864795044787617948) (lf 1008900880973856812) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 103972048137830297449857048) (lf 1026926274868330560) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3350935) (lf 127555698065428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3350935) (lf 891813892295540772) (lf 1220741)) (node (lf 1026915284114751620) (lf 1008900880973791256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 102260353220660) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504007331) (lf 1117012562409111636) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302667) (lf 3260783) (lf 936859785516154954) (lf 1302667)) (node (lf 8707709974640019669132) (lf 119852807929880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 8412553067204515938358) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458690250) (lf 5534689831825006821388) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 12215107735) (lf 864785695783780396) (lf 12215107735) (lf 12215107735)) (node (lf 105015777091735) (lf 8265006121918684200988) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 9150485882748046737466) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 1044946173620207628) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095707) (lf 1008916277022687304) (lf 12819095707) (lf 12819095707)) (node (lf 12953575607) (lf 8043618180232095678508) (lf 12953575607) (lf 12953575607)) (node (lf 120410684874907) (lf 8265060189303468556360) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 1044925283570057238) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1638544) (lf 3293511) (lf 127555698212902) (lf 1638544)) (node (lf 19864616996) (lf 128649974415384) (lf 19864616996) (lf 19864616996)) (node (lf 1646665) (lf 918844280247222324) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 1026943867054456918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879456909) (lf 3408249) (lf 1044953873959813188) (lf 11879456909)) (node (lf 16040468655) (lf 1117019159478976536) (lf 16040468655) (lf 16040468655)) (node (lf 1062963875027697860) (lf 918834385179476022) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927759) (lf 8781316788803793485836) (lf 7449927759) (lf 7449927759))) (node (node (lf 102814874558611) (lf 112155286732811) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184567) (lf 9150503880653881835548) (lf 136902151184567) (lf 136902151184567)) (node (lf 5704818709) (lf 8486484160886587736122) (lf 5704818709) (lf 5704818709)) (node (lf 2105533) (lf 6125039689778361270292) (lf 2105533) (lf 2105533))) (node (node (lf 106113677910173) (lf 136348770959444) (lf 106113677910173) (lf 106113677910173)) (node (lf 175926222913568) (lf 8486403088396713525292) (lf 175926222913568) (lf 175926222913568)) (node (lf 1826911) (lf 1053952271081717832) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 999900282413105174) (lf 3195163) (lf 3195163)))) (node (node (node (lf 81000834017453136398098442) (lf 3490133) (lf 127555698245674) (lf 81000834017453136398098442)) (node (lf 8633859947400709554314) (lf 1026922976333217816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 5772050484) (lf 15638012103) (lf 15638012103)) (node (lf 127008828350631) (lf 8634112174264247173210) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161191059) (lf 3489857547) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 900805692213329948) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 1035927976699150390) (lf 14027448523) (lf 14027448523)) (node (lf 24696717360) (lf 6493974566855176880140) (lf 24696717360) (lf 24696717360))) (node (node (lf 18143888187405) (lf 100064886947894) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648939) (lf 9150566931048665137180) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 9150485886046581620800) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753999085758) (lf 1044925283435839508) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 2886000675) (lf 1026943869671735392) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 981879282807259180) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1008918473160163404) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424553) (lf 6494019610548032061466) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p40940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f72945c0f1028604b2944c2bf01be0c1a943c06f038249c2942c22922254a0e0db80caa503081c11e527f840e08ea403c80704d549f6020916aa22f01c488b527b8082016a903c50d0d2102d62f280b5240e226a3dec7bd016949e601e913a8fef00f43fb5277808244ea93ac47f00b549ce0768501019549c6076926f8a06032a936c01f00ad477e8ef807ca4d704e400e913a80c3010c030526985be0c1a3e4c8c10f91499e1eb81d6a4cb03840ce526380d247ba930c8cf109621241ef525f8fbe216292ec4bd0a6d496e91081dca4b31014921525781da4952434c8ed10d1495603882d9019512de03984b6a4a703a40f751d1816a4744097525181be493a25dc0730975493e16d80caa49706ac033924aa49b02f40648304a49703dc19691eea49302f41835247a3be01e23e0c7c10169491605c80c50609490e353849e8f6f1edc05a48d391de234c3855241880e10e291fc0c5060d203644e880ca47b071409d523b87ce0daa91cc113022230f2428c8db10a148de10482bca46b06dc09d4861907e2182919c3e5060d48c68d491faa3bf477c05a522f808e0a8c916c209046d1ee63dc80b4a45748441ef426786de099a90ec0c5243948a60348266903b23bc40e522781f60672912c2f307bd488e4248749109623a2419c8ef106548863e887eca43f2304405521d81720c1a90dc03f2275486618791aaa42f00fc8b5521581d20c1a3dac879107e1ed2909c04b02451ece406889d0f6548464708844a41f483c52f8c8902262c3a907d20f022204545b5520f9576045c515520d85b6093a905c821100323344005209822e33d2903c8c10f7921fe07c813c8f4b1e9443f520585b646da448c8ef1121480e36b8688906320c4478884124030be41ec48e191c623823dfc7bf016947fe1878324a33f0f648cf8830a3fb07a41fb51fb861e0c8a3d4c30f0f5147e628280caa3bb036c8ee51f7840e08da8dfc1c3237d47b618791eca39309a4403c0b52392201a402c8eb100945a60209168a3eb07fc3328246a3e7236c3fa51f183860cfc09f51ef80a202d48e88134a3db0c8c1098372a3d723c441851e981d618640fa51e7864646a43a2481d903a0c8a3d6c8ed0f59470e38591c3114547964768806a3c707a41fd51e1834205dc05a807b23bf1edc47587aaa3bb01b401e80948f3f218405a879f0f811eee3dd80b490b7236c42d47f98ff2227442f51db880a15a42275137808244da8ecc03f00ad475e03991d589fe032a8e9d1d10169473e8e780b48fa3236c3e851d18fa2236c3dd51cf8f7a455409647cd91d61f328e6c2e7067a093a8e5c8c10fc51f7e47687de90af23ac42b51c991da1ee28e3c7e903b146ee05a91bb0fd105be037816e8fef036c02b47d38fa623043fb51c58fd61f1647687c4a38723c4468424180e209028a7c073229d1e6e3cd87f8a38300f402b48b791de22da8dfc33f027109061718280847308e400f8240a37b122402e417180de04040b851bb91d61eda8dcc2e7236f081c12751b585ce232e10382508f471e8c46551b3880e11628d8c021005a08da892c043224946be0728304a32b145426f482f80de05c23d3c7a7105d1ea61b988310f5223743a24213a32a20c2108c21104261c828bdc39b22f50c86086821b06411e963d288e6a35b02242735189a31220c28d5c3252353237c8d3c8ef10391e8647087a1108a0f628d2c2ed07b115b639784470ad9468e39c87230f1e0d7c3ab51a1841a00ba8cfc7a9108146760ea83daa3370f6c8ccc333232f2104413c8f1104d207e40f83db0f4221128cac8f11035464e60985d117ed46460948332a31f0c34122833091ab2354385518d8e6a1dfa8c5c12902951f6e3d287daa31323c446e518783d2189a441c8f1110546161c5838d063609fa8c1c8e3103d4606014802b0c8945fe04481e7033145f610b82e504fd45ee0f28089033145e6387911885f70b8c13e41d385f6074c1ef517785c209fa8bac5410a921e4e2128019109a23ac3c9453b8d9612ac26f45338a6602f429d51738f0e1d528b8c01d005610e28b7c38b071e01c410482e304fd45b61dd838aa2d7039402b516989260172894c40f2251459e0398507081e12ea8b2c11d005208f28b1c395071d458605c80bd0bf1457e3c5915d87321d9a8adc0bd018e07ba02cc0e300b145660038003000213b42328567089204bc8abc85d22ab23043e9466d88ae19b433b8720a2a7030c017420d8416083439051518a0e11528a7c509097545363a9873708b9452e3a885aca29303ac2478058a28f038c0db81eca28b1444065514381fe15428a0c1bb0bf11d6639b8758a27f00ac092513d81c606dc0f7513b81c6015a89cc0e30912016244ac8eb112907de07c811e83e307dc05c81f0a26f124402d51358e461cd43ab51338a0614e2898c0e500b544be245805aa25b03a41f78306a2571cd439d869aa25301cc28384b28c3b18743b346118c221d9a893c7910ecd44862809120a24b039c2428058a247140423c8454a24311e429c511f8da61c4488ec39d0ecd446e388911987361d9a88bc2e505014456107827ca2271d14325911191be229647788a4a21f1c44886c6d30ecd442e07f8109032d442629485310195441e39585870e8d4416084816ca2071cb43a3510185ee1bfa87fc31307460dc287ec2f70525) (q (ReplayFast.packedGroup 6 0x2804033806b00d21e043be83a10dae0bac35686f3117222f428288e1109220e4312861f26ce0dd40e48573135626641ee83c905ee260c4a891030da60e549528a0c93cf282c4f387810efa142c17586f293cf4d644e587170e1a1c9c39a89e7141a27642e5857913e21d1c2e188df106622dc50353598bae27621bec7170f0206fc3be82eb0e221b2c375876701960df4297931503ce1892503c06b00d21ab4357935f0dae1c1c50387830d9e1d9c9ac837d13314db61d083daa6d709d436053698ba227629b3c06700d20e841ba83bb13314d9613a8388a6c70c3c1bb5361841209fa9afc06b00d24d5a9aec8e111714d6e3bc838aa6b3019c0348376a6af18b435753558a161bca9a9c06b09ee1eda9a8c06d01ba032a9a7c01d046d4d368bd839b01964d2e0368198a693101c237845490f719a4456887aa68f012404b5345896e12ec20484e6a687012c11e52db81d64b6a9a0c7ad10b14cfe0dd80eb24dd4cf602885691186455c09a533b806201440679337116a4ce63e687aaa66f05fc03c533585920f5c1d653338e4a08f2998c63b0d7d4cbe16483d70f7e1fd41d6532d807a025a995c2df26531414379532780de4c962f880caa64706f4080816aa6431b4c272531f8b76441298ec2dd06094b1e03c92c703b14c6e072912f808644ba98cc0fb036a061c0b5531781a600d4266807ca5831b24960531582d605bc08485c0a6270c140648536a6230114091530f891e017a986c1c302754c2e0768304a52f190c94b46818b5e17e233dc67b0d021c82984c7f703294c1e39e877ca47f48fc0f6441388261044390480780d20b3c1b78806a60b0b741f292fca607103421c53018a02115a97fd13b036e007409d52fd81da0c1a97dc4ef0f6d4be60e180caa5ef184c0fa52f5865604fa979c1c502814bc636586c4a32f465c1ec52ef8dd61df28dfd1bf25db007402b52eb8c6a1962974c1c305ba0f9419f83d2a5cf0b7c18052e585be0c12971c0c503d94b860768536a5bf0fa496ec2dd24294b6e30981f2a5b31e2c3bf52d786de0b3c3ee880525aa004c13552d586de06ac0aa52d38772032a968c2dd038e49c2967c1c722894b363048522a5970ffc224529d83864a72964c1d900f64b1e3d687ea86a30d441a48720a58b143422e514585d64512961c50d08b54b0631a86c4a57f1f1c3d752bd880e143422a52bb8052048a95cc30f06e14ade8fd821306e14ad6266807aa56710f436784e2a56314fc8ed52af8a021152956c3232557469c42183d8a55318240ec52a7825e45543cc42b5856a0acc3b352a58e461d9a951c84f097a109a910c5ff0aca0764910812ea51715a409a51c78f6e471a92cc8390e15492e2ae811aa487071c2fc51c1a3820f4a8fac11b23c31f243cc51df86da0f4a8edc79d10354706175877c85770ffc22542b785761d9415b5175808e03741598193012945963658766a29b070c09f513f81c2136404c51358d9a0af2206c40d08161c82478c1ad0f6d23be3c3913491db209c40d40f981f204ea1adc7510d410d4e1a9871906b51fe63fc844a91d7008489f48e380ca477a3d4c72d0f51236e06791e091b3151c8ba426780d2099a46bc06b24852356035925891a30b4c92548cd80aa47d2461c4f523b52306391914c9177012c8b248b583464a2a458c0e523810556033815480fb019403e408180ca0202134c06904d1055e033815682b3019c0ac444b80aa112a03cc06500f11276035849c88930154224444f80aa113a226c0550899091e0298246826b014409a412f80a204ba098c051026104ce0288132825b0144096449b80d6126a03dc06500f501fe032807e84d701a4135449f80d6127a453c8e311a9228647188b09057238c41547ff91c61ffa446c8e3114d204e47788128f2f236c3cb486791b622323e3c8db0f8d1ede47587b6909723ac43348499096212241cc84b1071209642588249033212c40c48039096200a443c8a1110d22ce46688ba915b23344594865919a2192454c8cd11511e76478879c913f23c445a489d91e222b241fc83f113d223e41f888e90f320fc43c4855907e215244dc89d1185152e460854a9127230444d47ef91821fba3cac8ed0f29213e476884e8e172364385487b91ae1c2a3cec8d10e15177644985dc8a9721ec2a540198f3a00623ccc79900311e5e3cb80188f2b1e5400c52a186de06ac16783aca533068494c517d80e245f28bbc07122ed0bee03882faa2e71c8c8b947598e461d62890c0e7224112ce03984b2813b01b404e409980da026232dc7250cb512d603984b4897301cc25c428580e20a1213ec07104f909fe038827e850301c4140511580e24452141c07105051d4e3918752812f01b404b409580da025204dc06d0135196639286588cc31c94330465d8e4a197232fc7250cbd1d5639187548eaf1c8c3ab510580de44120b6c06f02d905ae037816aa2a3103c8a85131808244c289bc0e7226d44e60219138a53f1e243b3529d85d647e294dc6cf0ecd4a6603380f302ea055294bc641005d4a564108817919a205a09cc1b702714a4e36982b8a4d706dc935510d8f220e6488652918da6137a947c61903e14a360dd860f03dd487e30781f090771f4441d47e3a43e1f8a41ec0eb0a6d1fd644e883c87f31fd446d883a87e30fe43af83f090df20fc43747dd91d6) (ReplayFast.packedGroup 6 0x52b22b6c53f0ad952fe368915ea8731ce41af9438a97b0d8447752ad861a4ab2a5dc2f907bd52e68ed8322a96f08a4a5ad38f2967502c19154b18e6a1d4aa57c2470fa604d29c9c39d272552b60b18196a957469c19254a98776529e1c983f6a94b18cc34654a3a31a1cd41f29172a8031d8ca0054a18926017aa4fc6bb0d7a1a1a99ac1a52669466e0d481ab2335527638d871f0431526e142827f29330c54a4bc395071552560de813aa9270ffc2318448a92300f4a3a51bd808646f2a47c50f08ad5236374863b0d0d522e26a9489881212caa43c73d0efd52162dd882e8f670844127400386de0a2ca4281550006004c3d954858fca472c40687b104ce001403c5483872e1d9aa40c5b502b11ece16287b2a8ff06a407b8134a8fb105c390547b816e1024026802ea8f30b341235477809a10fa093c18d024d51d606d805aa8e7012c32f547183aa51be4d58748a8db07ac2978624a8d7032c4cc80e128d30e74a33c199033a03ec41754659332189429780caa8c726643125461913e206aa2fc13b06b94e561c99394a8bb5174a2f8a27022a2d9aa2fc111022e2adaa2eca5b1616044c6424f799ef23df42b38f48a8b7237c4528648a8b30e4c3b353818e761df28aec7290e8522063c8915c90fb00fc02e464f884221f42b087050e12193ca05832490fb21f444088a9104a4e02a2bc42128ab18b432454058e7a0efca025453a8a622a432587010e0e1d148d48326a8a72084472832728a31c0c3a251fd8eca1d748fe544f83724ee2a26c4ab09c950ce3199432a89718d413786c0a8931d7425284e2a70b18b49c286a8a88f1b6431786a8a88b0e7436980930579510e297808922fe1d942715441885610cc017543f844e0bcc14d543da09a415c3539060a877223446454398f1e1d52a1bd183064550d683f8f2f05164252959c07300da009c00d92b309c150ce34a8658a8630e843bf542f851e3c52a16c2270ca150ae039806f0b8950a618f8720a84f14ac313541f80e601c4960806d004e006c365941ea84b1b5c3c154238bf21e0a7aacf631eaa05dc7665421a34e47faa0fc4e509c614ac21e541d864a506e41288e90e8d5066036801b00e2009411e82bea82f0e64a0ac72528271b443b3541180da01c415e82b70da24ff2a07c72d22255036325940b91522082a03c30d02220c928f3c30d06493d36036806f033524961cd806d00de24927a3c22313a30c348f3497fa34e47ea4b3c8e10e8924be316864a925b01cc03785ed0b8924960f4819891f323e41cd891e92431264354491f80da008c00d806f121f048c0cd48f991f2249449085d912fd23e647c891f1202045c487491f822604444b348f991f2247c08a892c924b01cc03789d10bb2172c49288f9123e24cc18983250b8e171440d853d125e177c4418733025215ec2b749d18046006c08e940700e201bc487898f12ce0c4c192881b104e2744399812906663d341b78f46a3231ccc8c8540980da008c00d806f02460652a03c0bf00460502a02c78b0f0119ae3358720a8070e64036801b00e200948af9401a6660afa9ffc26506ee1aac4598836a7fb006c012823c8f4f0ccc3d387448df71e8c37d53f98e5a4fe29fdc83310514fe619987470f4f1e9c47453f78a72138a092c0230036049277dc17f02ea3bea9fac0c1016e0c129f9c2e1041e09429f8c0490131085610a82170e414fbe3af875b06361c8410b838ea7db01a416287bea7d717f42f353e981be0a7c04c53e781d24f960dc80caa7c703a49f0c1bb01954f7e287845aa7bb0b6418253db8a0214da9ecc2d9053a4f5e104827ca7ab06e416e83e907a54f4e32893d1a2221d129e7c62d0c9d4f369dc80cb00de0e3a9e5c4c3097e3b429e4d35d0d554f1e37c93c58f4623929e1c62b0c5e34623abc6c70d9612ca19bc3610ead0cbe1978703066d4f06261807aa77f16d424d47b3851601e43d99228a77b1a9c24e53bba3961ec403d524b8072492a9dcc07105c6032a9dbd16722524ed636586c0a7670b9c12753b181e203dc76053af89b64dfa9d6c107105d4eae42183daa3a301448e853a98f121df29d3c63d274b1cfc39053a385fe0e64369808b05794e8616281fd051209a29cfc0c9017a094400f805aa73b06f40808140a70f141c9c351d38346474c099539b837e0e1417183d2a7330e1417d43098562037c04c4303861202ec1815397a30621129cac3b5062a0e229c9c09303394e461fd92d10c4d4e3e315864aa71b2274451538b8c561e729c4c78f0ecd049e07d816a8243049c00e8120a70f103c22b53858c924e0e44688b8a7030c9c220c7070c9d10de21b802108814dfe0708098a6fb012426a937b881210e29bcc09302c6066a9bbc7910c3d4dd638d865b0cb2013c2058438a6e7227c4085371906a460c8ff536f84ea458a9b4c08b09c54d9e31a86bea6b307a41fa52a589561702506c1630b85282e31c802e940310bc27349f1909e21ca41cc72525350df631c8637005d0dd61ba878926d228021bad369140220e44f885ed06ea4da4500883913e217b4031837c940f1c5c2e049e785ea0a5a4ecc06b00d21ab24e5c3950ecd26ae90883da9333079c0f080ca86fb0df49ac89ca93070bdc14b437d895617141be85c092a315142db4375a6b2272c4f383750e2e17044f888398b9627621baca0b26d2))) (q (ReplayFast.packedGroup 6 0x56962c485751bbd568e29695a18862139aacfc8250649535ea6b9102ab3b26ac881559b886a08d432f5599836a032aacbc43509cd474e02891d2ab2b045408b8a24ab270b641835591839a2a2aac7c57d1c6556360ea8a12ab17083c1708284ab131e0c3c0873b2a89561e05d80b9050a00a40b555858e6a1e02ac1c5890b1615d46f0487b8a7e21eaac0c57f156155fe1b18eb880070b2400154718b3251c2963c0cf258d48860d39220900f06ac403479f89f21e7a964c0cf259150063b09400aafb038c02f53eb89de4faa99ec1b126794c9e0e09326aaa71c74aa9514580da4512a8fc6cd2a3d53c601994f0a90306b4a4052b581a64ad29f3c2dd27cd4cde0189336a6f30e5c9bc4267859e099a46bc4f711ad235627988d4919b0b4446648c380aa230aa94c4eb2a5155ee0e09508909f037c42754f7806253daabcc2df2259512e366944aaaef0404a4a52db83764b6a8dfc0e5237d22d602888b4a4eb039493a516d872645b283ac78b20e94d9e3649366aa630704a9854b18f0e52c298fc1c1263d45f635c917ca31b1e1c8c6511585c24452ab0d5612ae60262abac4b7096a00b420a8a0d050555ce00f80212ae309fcab7c0c9096955b63ae877d0f061c5c1c285c2aad7058c2e255698eca559e0b195658b861c7c1c7556380ce01a49b15561817602f413f802d0969557e28882e5019552161d091fca0531c641c44fff845a0a624bdc97b129e1b244a9497b8da21b34504497783d218924acc6930eaa1d4c344868705ce0cf42869349236e19724abc31506a91ab6114864a852b255c356829492af257c2eb89648d5b1b4c17a8938852b0a544bb86cd0d921b2caaf893912e6559c4af429592ae22f440c86ad052a0dd2356c957116e231c36c86f8852b255c45c888d052a24e436886d312e6257c31695650c910a56356897b00ca01a47ff829522e6089c349897292af1ab44bd806b288e4d7c1ba89730d261b448b98fff12711ab63ae806700d601a481494850d5a1b5cab489570e5a1d1446f88131066557c4bb86d90d5e0dd4383873b0efe0e841dd837912b1557e03280692ac51ab6035806500d2557c37c86ad1272231c4bb88130d925582ab4c75d20e9559e40a888d285a55962118964aac71b3436489392ac325cc1138294a90b22e447094850e8a1cb44ab5029a05225dcab088b911c21d143958968aac301ac032806926be1abc4b987010da21d14ab089389fff01ac03280691ffe25ec14b88151022238444f87450e021abaab0c8df10260a5aa51c3bb0efd52163ae88b7118e1be436b9075877e521a7ffc28700ca01a483a835f1ffe22f440c82969fff1a943b0875d00ce01ac03486ad288e4d7c35786d706ea25cc31486930e6e4e04a51877f0d12071c1dd83c122ee093c1088fff0052521283ac75d00ca01a44ad8361052e41d440b884707b240d61d09486a05301ac03486cd0d920c0c49c89730472089c81486b5206941d6035806500d21b5caaf8939052e204444f86ad12ee1acc358830320e9557e36886cd12e625dc9af88b72abb231c37c555b844e4e3aaacc2db04a9555e113825d84ba4e3c45287fcaaab00a400e823caaa70e2c1c8839522f955461038252aa9f12cc960535da6ba1d1aaa6c6350d92196a3abc7570d81552e37f93c50e91552638f8358a3ef01048fb554781c2026aaa2c50b05ca1aec379547983fe51e2aa1c7890f0154fe2e5953eaa83430c86986a720fd54fe2ec953d8bae2d62a9dca1f1436163c51655399566173c50f55378e7e18cc343553581ca0c1aa99d43b0df154c60849484a28b036c8a25475807a1244a3a552f891e5242996c0db265907de01f81f6aa5b1c84206952b8c7e00baa94c401097e126aa47c673291d45de1079176aa4f038ca505307a60e0f4aa92c6cb0c8212a435f5523aa462b841148af2aa47088c1138b0aaa4354846c885791b6554862ba857f1b31547e13a82b893e30b6c128484f853e012404a458188ce133401a80d309da0ffc2c0949310b2216c4278875084a1634291458188ce133401a80d30af6160421289f10a4554762bd85810b0e391a3cfc06700aa158c0d6879f2925546e07294a0aa33017c02e80bd2a2f008422a545b8e5218aca2d8744aa2b534c3a255138312025aa88c7410b514b2601892c8aa1f06040ec550d8f421d22a85c60b0d0154262de816caa0f08dc32f55058c2e1d9aa81d229101a4fb2a80c5510e4153fe38b871f06b953f60d894fb8ad204baa7cc4d10871064e0c9876680f31eb403c54f782fe033c03d54f58f8e1f82964c17f25913c1601880cf1e0953ce9e286f6a9e30a3c03e54ef8c661962a76c8e50e9153ae2f194e9907e1f5aa73c26521fd1e963d28748a9cb0e5c0b654e38e561d1a8d5d1ab0e895386a058650a9bf051c0d181dca9bb1b9c3bf54db82c60c541c554d9a83647faa6bc8df234e479a101c20304021e72a6ac74329a71e7446e54d190ba216c8aa87bb001a04baa67c82110020972a66c6330cb54afe35186a10c66197a46dc06711b53fde31586488d1f469c194468b8d1e1c543454f0582fe4afa77bcef71fee05ec7824ef782fe05d477b54cb89561afaa64c6d30126139aa63c4050935531640e88dea98708a48fd5219a4321d22a60c22d0ca14afe03d92bf0235207e40f91fea2e71cd48b954ad872e) (q (ReplayFast.packedGroup 6 0x57c8b75507805a008431b9506ae571cd41dd96e5231a14442fc80bf2de15ca625b97278a12142cb2557258c5e1b6435557238e5a1cac6165721818a0f348c2571fae3e29642c38c8eae3f16642bf8a54ae3b0e5cb5581970336007c0f28098ae370e5cb7e838b2e3306e40cb571787160e340389704ae2b01bc038838cae2714448a057118b3215fc2ca8a96ae1f0e84196838922ee416ab86c0b7017e07d4a04570b872e5c14017970982be5aaab74c3972d96057cb745707ae0e161c2cd8dd8ae0f2a6c2c18ac0add30e5cb6596e902b604eab82c31b063a00bab81c63904315bbe1c6838b00e21c64b775625ac4a5b92b80c3bb07e95bfe28f9100adfb065c0cd80dd03e95bee17b8c22adf3174c2e48ce2ac23584427256f789ca038429c56f585ee0f62b79c2d904fd5bc60e096d4addf1e2c1dd9185071a5bb6172877eadd71cac3968cfaa7df058cb6984a70ed64fbc01756e9862a0f2439e96ad06b945f61c4917d0e415b9e08d91c503b15b963c583bb0f015b8e38f871707920d5ab70c40909695b7e392831b0c721c82b6ec1e507ed517e1da831528bd5b6e1118322adb31a3434496d78a1e1152b6ac0c5038e4612ae8c6cf2ba15b4e39286cf29055b4671b85cd1bfd5b3e68285cd19c95b0e39c8315072e5b0aae1d5c31029243e48780caad9b43f440b884707b15b2e18a83c907155b261309453862a0f241c453d3845a4f4c2af9452ad8f088cab94b858bae388a5b5cb6b17095b1636b86f896d717442ea8b6a970b39142ec8b84aac3559cab086cf2c515b0e1c5838902b6057c8bb945ead835af4b5fc5d10b9238f2b5ece751c8954b639d952caca34e541da9650ace7469c442564b8f0e592aac4c3932b121e2cb3956bb85ee08b495654c1a226237c383881ca7a708b49e994c12d731c0ca5955bfab7e1d22b5bd40b271d5ad660896471a195ace3178e90ad635ac42e685c91c495ac673b85d31c395abe2ea8b7ead5b45dc1c456ab871e0e2c171827ead535aa46c285cd1b455aa62e485d31b055a9e1d0838cad4b1c741c456a3a2221d0ab50d65f279d5a7ea068328ad3b0c541e28388ad3738ec2e68e02ad331c8c18a87390e4156bead7827ead2f33b42e48ceead2b2fcc2e48bf4ad27088c14956918a8a2fc2b47d68f0b92173c5b2568f9c6e17545b147a18f421d12b46c31507214f469e89454ad170bb4b2756898a8a38d2b43c5cb1bd55a1629f8e5cacff1764b3f56838b96175c70b56818b96175c6395613822a584aad7c6392b5d39d62e585d11ce959fe2e585d116ed59f6027843cacf70c34a6a5679844e444ab3bc5cb0ba2325ab3ac5cb0bae174470a55758042015aab6c02904fd55a6ab495750a1655b2b39c3bb205159c612c8ec6acdf14fc3ce566d862a4e541da873906be45dc1aa566b82ce0f342e187170f014ac618692b0acd3174458f5667913a23729b6c1c926d9599631587292225598e18687310f39282e330865b086a282a8d2c3a123495986ab98cf4acbf502c1945629872e58a425181632ace170c38d871f22de0e2c32f84d5086a0664487944eacbb16943a9565b8af2163c6ec56598b7e1c82b2bc22d298b531488156558e8e237c45291a7279e157c1945645872e058cb22490f8112243ab29d397065159468bb8956ac9f07241ef564d83a2072c52c564b8e6a1df2b24c7290e89591e1169573861a0c8aab3c3972acd51f620a947caae315e42c58e5eaac355c4ab99561072e058c48756458b86590e3888766ac83142c065563f87260c541da838aac7b1c5c2e15571805200acab8563bac7658f45ab85d316c958f62ea85db1bfd58ee2eb85d10bb22d6ab1cc047012d58de6c085db167158d6a058326ac670bb415c563189fe187ab17d4610d5d58b61d083d8ac57086c19156298a9e05a42e1562784524e3ab12c71922d9588e27f84b4ac430f2439e8780ac3f0c549d3561d881e141c25a449580861252814d0290f01586eaaa82b8a98b0c34a625619817a12eab0bd1ff064a0c3465f561583a2072c56a5613ab7e1d1ab08c4bb09fe139aac8d5911681583e1cc9388ac1b22e44469454ac1714e4a6456098f0e5612b03d2bf0cc1581616c8284ac0700a40158285019212eaaeac0c5018e5752b00c8332bff05449b155fd805657ee0108122abf300a441755f78b923642afac19b021a0c92af9c42f299157c629680caabdf045419255eda9920bb428a954aabd71c8c3c68766abd30bb41ef522ba4561d1aaf3c89f1189579620b84baabbb0f24aee55e38f124e02af0c5150ded577e3c5877caa2b18bc3949514abbb1cf43c255db8e7618cc34855d98a160b94aea55d78e761a4210bc2170412196a81ac6d720695756142802d09754d76394935d288d574e2bc858f1bbd57462179432ab9f06f4080816cab9b53143a4558987765622ae5c8df0e89571634986332b8953be34994eeab9322dc46386f6ab8f18b435655c58e6e1a1aae1d1830651570640d8322a447488c1ef55bf8d1e237a9c1c62d2706515aadec117022a2862addd39707bd48469088744ab73008411e55b78e1a1d9aadac1b507ed56ce17f82c0ab131e2cac453898e464e22109d363042647ea9c1d3830d5d56c62238666ab5f082432f55ad8d221a2434b8454ab5714ac2d0861ea7171cbc9c555a9885e197aad3c04f09cd) (ReplayFast.packedGroup 6 0x6e48c255c38c5a1aaa14cc22d2b860a62bc8c22928155e3e497881911555b0e2e88c84a33b0e5cb61919caf1b17442e48dcaaf1717442e48e38a81755cca05892eaf130c34bc3c22d2f0b52cc4975261a4c21bfabc1c2f722025e06bb483d8aeff50ec37f577dad8a4632aabc2452aad5d76071819cae830c6c1c09740a3d30b948c6519da33a1e1c7ce87350b4a0cda8ced1e9170a1e1c39194831f3a52f42b98217231617448ce85c92d2e5a545598e392eba075411683df272e55ca8cec5c91b1d462e1cb970d042e058c43d8da30b8e2834185831d09ae17dc988819b039207d408680bb230a0e842e8918b233a28e453396bb156d46768ce93970649462e6c98bc91b1a08b48c58329234e1f62bbdc5d119115de631787310db25dde1228668a3d347a40b18c96aeeb1e1c8c685112b09243eb9083972e6a5aac1c7838b003e00a417183cd121d5c862fa84a30b8947a65c28f9d072e5c34a5e8da3063a4664b9093112dfa07d48f48123032202f40108431097613828ccc3971b460c7498881c906161c7cb868a0d0bee07d405d9185074217445298c7f189e30ac09483db0e6646626d1c3971b465aaa8c5ccc523162a0abb9c5090bf157c6285947d0975149629295f0970b0e5cb618b852b2d5036a068322acc308b4b305771ac8e2f92afdc229061a52d25c2c39702c621ec5c28a0d0b8e5aac2fa85f7063a12d4afd96fcaedf5aac1c78029005a154410a5741a31a0b9413f4b85803e00a45c25311832e4c440cc451385d21eca10bc5132e82320c28982170f0e5b4cba557418ba2085c28987872da65d02bb6c69929615dae2ef856eaed31e8c4234561821a1582bb3c44721d125663198958aecb03241729422aec70be4aa557618a2217e2a11c78b28455d7e39d877eae9b1b5c1d0918cae930be45e25195892e4652b96c509096d5c7617a86f8aac313fc25b52bb85ea552a81bc7c510b1194e3298c978ba2172464046539906172c64b4513872e5cb4289878f2da6194c0b19561206e5aacb8e801f257540de0b183970e3e0c742e38509096a00845c2c1232c51194eb96974d0a27085c39a97490ca652c42d2851310f7058c1cb8b848ca721ec10b87872da61a6439283970ece194c29983030ba61744a968d8117ca147c11182f3206d5d2610b87872e915d7617b8bf2aeb758a4bacc04903355d5ea208658aeab45dcba9c33d07115d4617c86f8ae570bdc37c4da3803e00a46d156df805200b42a8487b842e0e5c43d96c3adde058cb9550b98866197243dc21710f645cc7ce8360970b1c7c2a796ab003e368a289c3972e1a058c85c87250e425b7c506831d0a265104b7e92130cb921ee3c396d30d321a4c43d8b849f3b0f24b61487bada614cc18183970e4a565c3b381630ca65b2c43d85d717ea36447ce8dcd05ee146c81b487b9bfe33947108e0b061a0914398862f0db221eaba7c89d11895cee016973a970b2e14722574d8f1e5d26b6995968ac3106c2b04217ae92085cb96974b8ba2174c6375749842e5cb4ba2cc832e83175c63a5737ae8a5d02b96d72d2e6e5d1e1cb974382c65bbe1dd96eeae6f5cdcba182172e8b17442e98e06ae875cdc10b97419c8e175c712573f8a1212d2b9bd72d02c6085c1cb96cb2e6e1744b9ed73d0afe174c6fd573d82c60e5c2e98be51b02337c17b830d0e5a593ab9bc217072e5cb40b196cb2e6e175cb758be91b0a382c67282f70af20c34b275737872e5cb40b196cb2dd62fd46c88e2d19de0bdc186964f2a3a2ad2b27c747283a23a408688492c9e065aab0c1632ac21712b96c2172b2d5c6e36b877cae1f088c87e56d585d2093ab68c1fd0f2e2024914569384125bcab3ac6330cb9517e1cb945eacb715e47055597acea565aa2fd6cb02b6057ca2f5629832e066c06e8098ac33007c0168438a8bf4e548bb873d28bd565eb6885d30b9237f29d2c7250c664e92a96cdb90ba63732a83c2f70f41534e2c5965aa7934f243a254738e5218bca69915ca7ef1cb43948cf2a7df1b3c0479596a2871b3c010808f086a5842865c2f52d251e9617a82928ac31e942b050c1861a1cb419850b98e3a18e4b5550ab8ba25cf27cec22317e9368e091971a84ef17442e58da2842f5b4c3678397042e058c13b877307160e3438f871d063a01c42e393ef011e10d4a39819a8a2702fcb6a42778d9e58a4ab54217ada61b3c3929507085a10bc21a827722861da4b82970b0a2600a410b952d0d411da60368073016e030c9fb427784ee0e5c7a696d30f16541c21a842d2e165cec39e83628a270e5cb82970b07121db4b9d4277aa0e0e5c21684351e9a5cfcb69878b085e560c2d197052e1600a4b9d873b0ed61db43b484592e6e5c5c1c4972d02b609dc289819d03ea58647ce8fdd218242ac86590b9219e416c078970f0cca4cf2289c08926fa136428980caae7f0f2439e973712ad5cf62e58e76ae7700a42a896deae6f45dcb99d7050711560eb9995832e222af4a8e8e34ae675cdcb2d9732ae73172471f57379c5a391c2c18dccae6b01bc01296aaab5f03ac8d655078d9e541cad757339be215dc732572da73a05040629184ab5f5b4c36783972c225cb4036808f0e321db4ad78388ae5b1b3cb08972d00da023cb6f970aae632b4c2e58abcae5f04ec1a955afab5e09dcb85572d872e1c6c38f85510cbe)))) (q (q (ReplayFast.packedGroup 6 0x30ac17b85450e661e7442088c52f455d1e31697a11901476e2a291daae8704ac3c683972bd60c5438c871f02c628342e384d70332183c19b57418b962f2ab9ec2272a6552ce6088c9f1a1a37ac116830d084252cab86ce532e17172c74157098a5616a2b75c7372dd55bee1e283c722fd5bc609581e9072e4c42b76c62d045a0c34bce56eb8f1a1684b5cc6970ea55ab63c685a1284d45fe1cb97350256058c8bf80cb094617acab55679aad259e4b5e96a1ad42172c2e68e06ad4338fc2eb8e1cacf31914b5085cb2d1259e464556a1aad238fc72e853f1d0618b4b748f9d193d1916ab4812b2e120e5cb9a87230e6a5dbcb50839702561e2439187352d5a0f2c1dd86450e41476e31691daad6b470c9c756a7872e0f340ad838a9faf3f5c3a88fe6acf338d45fe8e532dd218b48ed8cf69f3b3434b8696b48c8b056c3918f9d2ad20e5cb9a812b2d7259e4b5f8645003e10f4b5356bf8b4252f2b5ec39702561b54af556918a825a42b3cc12b02b659dc1cb863f2e16023cb5e85f1133257940ce804d2cf15af63c4877d0c4a1bbc4cc56898a825a22b5cc40d082e59e2b56d17d0efd5a9eb3c972709755a860ad8789072e1c5c2a8840d082a59e4b3dc3cb2dda0e22b3cc7892cee13840c48089264a1892b3bc52f0a4e032aab4c12b0f120e5cb9a81630bda0e2cb35956b2c8a0f2cab4917f2e42032ab39c5d11c9559be6859657181d4f3e1169635279d5956b5c864aaa5718f4a95564f8c5a59e2ab8ce370c9554862bf858b17e1540e3169284a96752cc9e754ed85ee440430383dea3b708b418691daa9730f2439e96aca5631cac3968cf890f7204c421421785ea097a095c217072e21eca5c8e4102565bbc0b18630825721ec10b94b91c8218c4095887b2972085c7208ca11b5a304c1cb81632d9655c4b7592b11a1d52e610b887b072e52e4b7781632f1552e6095887b042e17441cb8d9317ee5e2c0b196cb1c5e33c4395857f190a4ac618682f72c9d04ae43d812b042e467674485d11c9946663da85229ceb5e3c87e4e37915253b264bd60d2b8531d611389ff93fe1d22487c2c52a0521ee63a839710f65bbc0b1890f192e172c72a4c9790f6517c48783972dde058c63a8c970af214fc71b8e752317172c6824e75958218b473a4e3798ea21ec1cb96ef02c6517c4878c970af25bac6528b9f044e281264bc12b215531d61cb887b2dde058c487945f025639147238bf51c5a38dc677862d2dd61514a5c8c82921f17444874ac18e5a59ea4fdc2610dae1aaa487c87b072e5bbc0b1890f192e2b044fd96be9583172471549fb8e5615fc56085c917e5243e1cb96ef0256548243dc9fb02560e5c8c5887b121e4664b658163045239d42e58c750e5639528ccd199182e398c689822d0af253128ccd6eb0c5a31d41168c01176215e429f967a98eb59542ac855b2d41243e4fd812b23160e5c48796cb02c659da487c12b13f6462c647853f10f615e43958ca50c5a2e7c618910311be175c95888d3121e31d243dc12b072e3a3c60c8e65194e08b443d8d152d96058c855518b9c8a391c5fa8c83231638b25c2cd2118465bec186822d255a4674191490f8616243a4fdc5d102562e14b3789fb0b92325cb5f96951c56462e116862d0e56444a4fdc12b170a59bc1cb81632d9659cc4fd8163121e1c7c2e38073141a17dc18e831b072e5b2cbca93112f260224075947b09ce462c8cc5673ae7a5d2a487c163121d59be1cb8bfd191608b4a9082f723e954860b19738a3eb5b2c67b92ad2ae646761d08821071a205c8c2c26105252e166cc8d8d189e2f246cb95210e562b061168a058e8627fe888892e93fb164c2bc8ac093f71664ac04885adba032a43dc30d0c5a14fc8ed412b910a467410b8e41025622148ce82170c6104ae1cb9743025518c62e58e708257467410b888502563e74687412ba33a085c4428dad18263a1c1cb82f710f639c42e58ca1061a27fc4fe89fb02e6397c2a28733140a0e841ec92ad1086210410e822b104e469c4698333064a18c4094812b23e928163c3966f2de2561243dd19d042e22147208f9d110a467410b8d0f1cbe085c650830d0a7e1ccc0b189ff10f65e4c56a8a0d021a15ec09485df064a59cc2b74885a33a2214b5e9747233a22146d88c17072e0bdc5c28ca5045a28147ce8d13061a4ab4a5a83a11d164634378918502b659ba5c2cb85233a22146d8919d110a305c1cb82f702c632941168f9d121e344cba096a725595e9e3de88930bc55ab618a96ad12ad54ce17c9533125d5e9645588a51092231cbd1c3d92e9a1be2a5cc22d061a52e2bd0c22d28195c261cb80292e11476e39991db2ae55e763ce88a3125d59be3c395852eea17e2442d19d0c5a22147ce966f2f3a5e7e2e58c08af3b467431688851f3a59bc958d6770b9608b472a8d052ae61ccc958579b8b4a52c2b37ce37190638b4677966f0a8a5c36399830d23b559be5fa964719dd22160b183972dde22126d1c36122e52216442862d1f3a46740b183971b465c34185831d2e825e4c988838d021a07241d083251036469c42183db1b2233246ce87332cdd22167ce81630c5a4674641887b191e368c6188a59141a1ccc094853f0af60c2c2ef88d3110a15baaf7c30d2bdd5e661868733114d5e5e2e485d117e55e560fa9310af270e5c0cb96fd018a) (q (ReplayFast.packedGroup 6 0xa2c8164bcd979217445e656e982c25ba2beec2d905be1b02bedd3ef24595f661328370af6318d432d97b12faf013c32c52b5806a4ad2beac1bf105d4d3e014934eafa7102401757d181e204babe7c2e305095f363538268af971054259530d86b24c341aa44198e3e1c7420c57c98dae1b02be3c2e704a15f16b7a939723f55a2625384dea2a7153c0b091532e7e171a8a9c5c10b8612d40b09152ad0b5a24b428e3eaf8705742e157c18e2e5b62bdfc73f2f5a1c82bdec89f0d555c460ea9224ae0f5c44b8357bb8446096abdcc22323f55ede1ac97b5820a1c82bd9cbdb0b162f52bd8c6350d8a48b432d57ad862e5eb289fc049227d5ebe5f18c190b122ff2bd6c319005d5eae1748250af53422486b836f20112a46a2f8a90af47024c27157a18e3e0d52bcec58f1a655e5618f840caf270134091578982ba171abbec0fd01fe1c82bb7c3610ea95d1e18c8354900f07fc4035735810e0662b85c9990196021ca3446fd87b25da437e56e98a9e170a347c68f118d5afe1d192acaba720143f454b38d9a09d4969839d296602ec0439535057955a63bb8720a96718d436682750d821b142858073073a1bb406583cd29654b4e39286cd22bd0ede1db92d2a967056c1c64a858d9a2202540d4b3150216442bb8a84a96736346b8858515052a465488d98a8bf52cc2bc94b30b262a126d0cda10af2164c55f4a81950215ec6b952e5941a55ac4b1c54d09691916322945f043e19142b9812b0f2207a4313852f072e0eec1fb92e512c54f3e16f877ea5cb4b948c64ac7a79e15e42c98ac6a96736342c38a829b432acc2c38e2a8c8b087c2b994b30c892a8eb748aa30b2215ec6f04a919b4215ec54854b3872e0c54b9a812b0f12514c1e494872d4e0b949e94b8589c64d14250914e8c8b19145c2821ea81f163c2cd8ab0970b2e148fad1f50af2164c51d51f597e2161c51c4b85a3ea2e1431693cf9c66161c55d4b85970a31fc675822d281d47d62bc8593158e2954bc48a68970b1cac2c38a53045a444a569cad30b1e15e45eb4ad397e2160c5ea4aa1aba6374c2c18e32918b35c42c18d8c908315dc2c88a548c8b087c32296bd0c8a04ac10f96bf2efa2fec5cc97911755191610f83970c8a21044628cb31b6e2e140b1970a918b04ac462852b10822b4c38f974315412b4e09588c50a562104ab48aa18b9652ca462c84102561e242b9861f0bda172c5694841872e322c6cc822d05ee47d40b188c48c8b04ac10f96bf0c8a4f3cbb78ac70aee2a82322c12b2d7e2104322871f06165d0cbc39746908318b409586450e3e0c2cba18840aefb5df451d857714695df62c8857b17ad5dbe2c8857b1bbd5ba671a8abd0b0a3752551caa30aee2b22b5ecbfd180e15ec5234ad39c7e39742bd8ad2ad2353841914495892a015ab3cc2612cf1433e0b185c6a18b424c86286f5219d59e624b86aeacdf0dac1a95657984208b465853d38f1259dc906c61f0c4e17c44cc441988325c127eec62d0d51258e09588d98f220e5c0f483bb0a410c6e17686d7278e1d2210fc12b043e1e440f4831b0e820e5c1dd945f0a430d9c1fa421f8636483418a821f0a4259bc2a485cb27a515262e58c888a8f172c2eb8ce2843f087c906831506160c6c2a388d90b96152246cd7870b9618b45d7872d158215549e845498c5a30bc396910327a2237c2aa88d28a8f4834290c71f2e8604aa117c1291fb9087e18d920d043e1c4c09583970daa4a7a10fc71f06160c5425e96790c5a04acba1821f17e62e645d596911581087eb2b97870c5a25944b18c2b05ee1cb48818a0527a2552c46f88e511d208bc10f88d30f4621242a3854911b21be41ec87950a2e148436e83ab0f71386e2e585d71c35595e640965719d959e66278bc92cae3312b37d66f19394f4e5fd965719e94836ab4831b241a59e4b5e85cb193a4f4c60756bd8c5a172cb5e8b9d0e92237c45294550aaa2b04b748baead7b18b417b96bd0b9604ac3c48c8d0e561d0c47288e90f46212437c86d70db2598464d5679acf232245fd822d2b9a1c1cab856798c5a59e45f98b992d222b04b748baaacf318b417b96792d7b08b4ab8567982561e2463f872b0e86239447487a310921be436b86d9190e598639d962d0efd483618d95692cc2172c6298da9241a2f2ab30cc4f1b2e2f24906c22d13fd476e39f8688866f150429f8d9a863759e418d83369f3b058c9884337862a1c7c0959743066e2314b858337118a18b42e58e5d0a7e3e72462ce3517fa394c67b91db1c7d0cde64f85cb19150c6eb5e88c502561e341cb8315063a0c6c38e87190e3e5d0c19b81e90776483219bc337279e59842e58da9181e37a411682f708425bc6bd28650acc3172c64e53cf9b2e2fec6448cf505ee08b4b3092ad10420e843d1977c918b04ac3c68397062a0c7418d871d0e3223140f496f1070648361fa83f7241a4f3aba3c5cb2edd4f3eb56878d231a5dd416f86f3060a0224297819d0c4e048c3a880212db123169e788c4866f1e342d08336a79f04ac18a830b0e3e5d0cb5f85cb0c5a4f3c5ff8baf2e8e2f629e7d76f045a502c66a8a6b084204549e7576f8c5a32346178c652e8f14fc39991c328ad5d0e2f68a0c918b0c5418597430c5a23145f9969117e22e645d587330f3a228c35655b18db256c2462c62d10835d1cbd08c7f189e) (ReplayFast.packedGroup 6 0x457c54444438e4a1cec3498adb0d2a5c1c3a488e50f46219454d851b2ec61bdc54486d70f1641d43bf83c10f66576c2218468b1af2a6c36886cf147e2a9c17a851b31ae552ac00c5113001635e22f9706b1ab1b9cb25577faefe1942c69c4ab2ad56346288850926613c660e08f18b19f1cec37386888663091419858cd8e4a064c26e86d127e13fc60d481ad1fe1632e30081dab1931d940cc58c7805a009400f83972e656316b2592d123195b9e07881a32dcd5fce01e97f2b187011c9bf4b91978608a45c85659acb20e3ac5ec72d0e893fce3668275071a0e2438e81072af61b12779d8bd1fe63bcac60c6cf0cc162fe07d80ff0b852c9603882e5164962f60bf8ef2b17705fc0ba8eeeb17339bc56f857b1ca15e8638b97a0a00701a40339002a767081c1a693b2b16f159cb8058b5834a035c3e058b38de614443c058b185ca0a12c57c731048a6032c56c50108b562ae87f83a3233d3fd6820909504b2417a7b3c78b2ffe1e02781c61f01d6188a77acef502f605d47814ef59dea05fc7fa4f019e023b4a7b2d2af1eb3008402d4f579eae05dc7b24f019ece05dc7ac4ef39e0205d47794ff382f63fca656c223044e32b2c54d3c50dfd2ecec548c3304462ecac54c229044e2e3a1a1c25504a20d0c10858a781ee04bac52c39b0331628e10a827cb14306fc1c29314a353160c395874323525b6ac4fc50929116276107867504a1626e7d985691f55618632a9860b1331d0435158978e5a1cac66958958172031c29b589386260dcac48d255272a0d9ac47c1c102d55e560e2813e9e6f13c427d8f36a4b700b40159794825b068c92d812cb11b050c766588ba24a189a854d055065a42a2c44c043224a016c2448626a61f039c9875887808208f411b98858da21962c41c39d0d9a57aac40c0e3036e07d2c3fc78d0c4d4aa606b92a8b0fb18cc349865ab0f7083c170824eb0f346dcc3bc04130eb02ec02b5873807e048ac38c13f027a02e4c37c01d00b561b6283840f08b961ae267829aa59b1194966586988125cfac0ec6c9303913f627e86e4b0cf01440298334b0cb12ac2e358638bda170ab2ac2e904a952ae08a94aaac6317acb1885c0a98353043809654a98353043a25861809e08fac2fd77d024561761258236b0b72fa4c2cc5d117c9615e38d85c30b8e105cb9f58558a1212cac27d84f147e162c51c585397fa3064c28c58d148d613e2cc859317e95af68fa96bcb09b178c0ab87df112d612e3659388b093146c20f86f728761922c23c4bf0ded08ae11591faab9357243545845809e3c82c21c78d0b421d4ac20d717020200bac1fc27904da04aa8eac1b500de03ac8ea583d836a05aac1dc40100761e62c1cc21104a560de0d885652fa160d627c9492b06713b42b39492a4df039c0e3926eb063038c313582f80e20b84065582d89e61014224582b88da4af2c14c0f30342055ac13c1012af560961f583e30ecd4a2e0d8928ab0470ffc23198218aba109299cd4f7267222d2c0fc0e109fe134c04b80210965607631a86c0b037605c42158118c764daa9adc1513021283638c871702c628341cb935ab0331aec25a581790666042c0ac11723cd604e38b95890b816046187837286630c4c19853c5a78a1d12c07c30f0f39603618983a306614d961ca9364b0174dac13a96a4a6d71b349b557018286602ab47c78b2e014c86049932092ef1e444bb567facfe5a3aacdc6d32b35576635d95d8a28b071c8a2551f872a547aa78c0d129e15136365944ca66f033c99b52098f0e4822bf6c6d12fd9473e02891cea33706848cd532f834a4cbaa68c05129a1256639b8958b017068cbe851a180824682addd5bb23fd602617f82fd01955ff63c497fc99cf0eec1fb82ff2ddd26166738984ab0b0e8490052098e6a1df4175958499cf4824673852b0a5e017ac03c03f00b54cae37b93c5220d48262eb8cf49a3b1cec378877e9a171e243114ccda6561e0a4c2ccf5130a1e2431285ed1a152ede2f98624964b03ac8fc49858f12333467a8bb70efa550c17589851a3a26642ec8b249a3b1e246668cf5300e2edcaa181b90efa0bac1e980bd0a1607b4ab58d0b8b96342a68cc77f05ca59ec1c6810702d933362f68d0b0b9633d2660c1eb2ffd2ede39a8d21300e333439d8d1d0e4e1c340e487890e8a237c47491a7109248945db8d190ece0e744e58b25198230dc90491fe9a331b443698d1919ce6024a2d49ab93561d12c04c42319e90f7617b83dcb00f07a459285d919e9601625185c0b0070fccc00c2df27c55ffe1e183c1019547f63c483c10efe0b7c8fe57fd8bda1892b80c3932e0156ce04395b2aff7010c02e57f98d82445434857f780da01cc27257f580de01cc2e357f381b60262be9d7d31b06175c6c7400381a2000abf8c6830e4154b61cd81e9033936fea9685d10bae36fabf7c73f0d195fb631c82330cb55fae0da882eafd306740cc80fb24255f9e18c882eafcb06e40ca57e3805e057cb8b4dff8b3237fabf0c2650525231646285790b1e35cabefd0411e5e0a3483f5681ad0232042e68c6eafa7172c2e68d80a8c3518435557c584465f12be4c28907b157e613097c8a85f01bc038838ea0e31d7c0ce502ba0e250bc815502dabf209f2790c0732fa53c660e3838a9e1b3c3483b8f21051a40e2786cf0d05120a3c78c4f0d9e1a))) (q (ReplayFast.packedGroup 6 0x3b0c76691bf1d9e017c22f8491089664dc76b596d86f60e7417d466b8ce219aacafc471291d614e1ce808703394e5eb7a93972db5289650f8a250b1628b27aac5930b323902779cef31ea93ef61ca995e9dc33b8414682891dc93b86770828b1f793eb6c279852942328447d68aed022a2b827d6c11102262e62508ca391422045c5174fa3a7963e8a755ceab1f5a131c76b4eab899a12fc76a4ea39d5a3a8c755996d1d3565be39292808267068c2b38132b2db159cc7f5969809e10fac7ac72331e96426391836b1d3163d61b58eb2aaff1c8cabf4e89b1fe1c8c74498f50aea15fc64558f59d121c8ccb498f49d131c94391990931ea15e41148e88b2131c9439185750afe6422cb5c50f08b965a62bc8ca6b2cf1c8ccb2c3631d75658e8e894d132c30054224595fa2c606fc1c4595d94522da408a8b0cb2b730c45d8822d1a1d6566083816ab2af0c3ca55595597aa1764574595381ca017a4e2c5d30ba227128c4d103231243faca8c36b06ad653e03680712269653601380230aa1652e146828b1ee165261c9942ea23b1b4c88e57bd8e321c743434811afc20994bde8810b28f0994c554f61839604447b05945839604447ae59438e4a3c0636888808ed31b3c3b4842f2fed3bde77b8f00b283030405f88f907a564fe05b801b00ad64f6038806f07925a32c9dc17703b164e642d844ab26f2184c5a593580e201bc92f593380e201bc1ca838ca4bf0e4c1c648c39186497ca40579b8e7618ecbcd5931860e0ada505c6cf141564bea678326a70f4e1c98084e2863f00b4015831eb25b1b3c32c58e58c666392acfd45527a222ac381959eb2570afc92a82c0966364ac59885d1165964ae2ea85d91a9d623e015854d0b8e623c2e059298d5a2bf2c93cd910baa2ce2b51d6a328a92e1e5b685d1170d64962ea85d116cd22161ce8884b24764842e785cb1659648659785d91a99647e25185eb0b81647636982fd301259dc25184e2b2370c7490959198c6a00ac13a831d26d64b048b1850b02d212cac8bc07100e64b02c8ac275072a547c192c2bf01be025a188c3870e41043e188810f0649644e14f91dcb223292453381171429643e28f8c62903b1c4c3b1942f11f11106220881cb21b16f48a0590b81e204c2100c1fb04020c8ac84c2291c99274639689d0b20f32841138b9eb20b08a41118c12b1ff156cc7f59038e0e0c8ac7fd8ff18fe1c947178723298238d2c80c7250e461a8ac7fc7251c5e08a463f58fd8e4a010411e820904721d8c3b0949122620af2c7dc857111163e61138b98b1ef3adc2c08eb4b1eb1c947208229190563ce0b1963e910b602444258f183d2188a8e1d1c30c9163be3d694f6b1db215c42658eb89b24d1ac74c1af2fa126ae39689aab1cf2db408a8b1095bf164c5614ab195be04546584a2194aa288408b8ab0b04700e4c1158df8e7e0d72c23c30f04ca0ddac01c6cd0c761b0211dc27504f608eabbbd405300241d2b83c7312eed58ce82f8fe1065a42ba9e4c62f0db24f22b12d20b2f7556b60dd81b52c49480e1dd97752c1246341c9878b24054ade1c3931f22f94aae1868731048a5b6c334889d913a206a901d8032d1d2b6636c9847288d2a6e37386c0947f0e8c87f83d904c258ca221ca3f0dce2b6454d8a6d08862b54bc88a58947f480c3c38a9b08862b5495b97070e761dfc3be92ab147e0bd4ad683bb06c156b651f822714fa56b456c978faf1e5f82ad6c63b26626344bfc86c1081e61ecad652ab95364adc1b092030e465c1c8af520395360d9c95b4a9b88862b549018a59256e637c56c86e720ea2a241b582f9231a0e849558a9ab1bf110c56a92b70c5a24bc45188ab113e20948fd8a7d0792637ca2982610d561b5c8c6907506d5637e95b8395072628fc544836b2cdb0bdcbd252b7ae0e110c56a98df15b61c8c3c38a5904521d9c95b8ad9125e22ac412979114da2b5452c822923f629f41ca966d147e08e41818a8905ee40c254dc3c915354adec6f8adb0f0e1c8cb83876708862b5452c82290c761b9c360918d04c20e841bd8a7d061e4ada73ac2651ce96396c3d8690b1c7089c49758e1882a16e425d58df94b2110c4328ad4b1bb0d541ac81c32f6e04eab83c44315aa5c1c3698a3f0d962b6452c97872e0e1b4c36587650ec21d7439d830b061e0c3453e8a6d02565884b6594532cf64c7c10a827eb1b70f64a18c6d72861636611694c0b1af09c48b1579b8dce1a1aa69c6d720e9480e1148a5890cb08a4a604443ae0e110cae888652f362b6a432d7072ba2110c31986cf156a533410d873b29a61d2447288010f46219412d86f90486480ac20c6e720e95c1e55385d715692a6e8fd8a7c92b31b4432d491381c607ba234c787231a2564b2544438e4a1a543498adb31ae11a43498adb0d2a5c1c3a488e50f462a6c2218aa70a361bfa221c4430d262b6c34a98d712261e2c88d8a252dc7176455a49139512110c3498adb122618cc34a98d72e0e1d24474884911be469c39d8a5906d60f641d08ab50b5a636c849830f061a0c0c53e8a6d2b36255c1ca94532dc6092c14e9841085a4afa221c69315b618cc34a98d72e0e1d24474884911be469c392873b0e420c2c2218aa710ca63645448a59156a636eb6d83df147e0c940e4810d27265652c6cd15f147e5b6c52c48658e4a11a617a82f9147e) (q (ReplayFast.packedGroup 6 0x3b1c1638ecb331e3b1c16a8edf0a163b542888edb24ae3b5c1668ec905a63b3c05980af058603bc01486eb050a0db41c28ec10b6a52043f3883f0bca1804cd6525785aa3b7c096850524ad11de23b92aea8ff0b542b4866528fd64e616f80cb060e1444a0257cd825a04ea2f3c601034e3b4c2768edd0926179c76c54fb9da23b4c1ff84ed00aa01cc22f99b7025a1424a7d8edf0ff23b0c072998f249e495416e8ec71d923b3c33281a5327259c2a7dc509025a0b7ccc754d18ce661b21adc6631dba124c1ad53b185d648ce0729232a4431244076805ea3f30b7c8fc51f3b2ee3b2a8e9c2d12f99473ea6884488f3f039c02f41b78f3651e2096c12d08be06dc76980c701726622096d9b11dae1e7c2758ed5036e3b4c0968ed9111f11f48a8412da3a63b1ccd88ed70f3e13bc76d81c71d9e071475f832d03763b0c0e093b1336e18240a391f302591e7ecd88ed7336e067c3fc8ec30f3e3b3c0e181bf038e3afc9d88edb0c02473ccdc8ed90aca488409787d7111e17642ce51cf836e3b4c8e98ec70172051c76c847d24f6654c76282591d951e7ecd88ed7336e53ecce087f91d8606dc76991d31d8e014c0cf80c701720b4c3de87ef239e3afc0e28edb0c0247cc0ee99a70f3d47ce05c80c507aa0f5c1838eca8f3f07143cf8edaa39f474c763805333623b5ccdb99c1033e0b4c3dd91f3036e3b4c1968247002666a48e781471db16706cd88ed7336e06dc76991d31d8e031c035806701523b54760840f037a06fc0e08ebf1d9e3b6ca57856508aa11f476c59bf90f2148acdbc0d7335953ee33181b71da6664c0db8ed3018e116a0dbc1b7336d4fae23092ca836f66c476b84ed29f63afc0de8ec100ce067c8e98ec700a606dc76180d703863b3c16987bd1126071476d99bd1db2158c9f559bd89263b72a7dd4fb1db266e605c94a11db953eecd6856733623b5c23284ed01ae18240a394fb0fae21e444785230bae1672cd8d9b91db953ee0a391d31d8e04cca7d99b0b377124406380b9018a0c1497e8539221a6252cdcc491336f02e402f59b5842a0a12cd9c63b0d761a22cd8c32d1d9d66be06a99ad8ff23b0aa7dc19f038606fc0e38ebf276253ec76d59abb2fa3b3acd4c0c70172669e23e9989aa2e016a8e9d1d31d7e02e40628057003e65fc12751d3a3a66622cd2c7d710c21132cc4c0c5049e007c936c0b900ad474e93686630ff23b0c05c8edd0cea19e476f8ed323a6051c02f84931db1474e05c912f1da20cac3fc8ec3331213ec1ff80d708c2474c2258ecf10ba06fc0e3915527624a2c76d526d8172031493682508f3f3b6405c80c50ff23b0c02b8147003e3afc766879f1d8e0d04127479f9db21fe476181471d7e06f476080b905a61e7c76e45e78ac660d42f3889310b91e7e8978ed100be11fc2488ed31dae035c3cf59a38ad211328e9c19f05ae13ec8e985691db6070476093b100ce473a8e9d4d123a601a4cd0c0111d92113c33193f2b33f0cac127599d8ad266163bd8edab2e7070c0a0528381d24a0aabcc34b0e421034082855090bf101422547f99dba65cc769885f1d8e1fe476f92772af23b12cb9c47f2af955e612c8ecd2af23b2a9f6c663330a3b5c1708ec905b63b2c1748edf00a20b0c06480bb27da59c444d885b0dca1a9c76e8ed50cf23b4c226844f08be0ffccb98536b30b0b6c76582e93309666e1b78158a95f06bc028832d001e1eec8f791f30026091a007c00d001e52bacccc2c305b60b747638ecf03fe0cb4a3fc2470fa651faccbc6751db95ed608197b4b32b3b54c368ed2b32711fc76e59918d4a0a12cc7c0e5019566360d282c90f6d59c603482cf0f75495e16382cd1d96495c7645123881e448a9e5d98701ae0154275806b27963b2cc4e96710f7606940d38ecf1db61bd43bd8edea797663476d931b27963b4407280d709d6546c02b8ed9003a4b3443a885b306648f475f598da6364f2c06b84eb0c02148c43a885b305a158ca8d8ed8ace313ac42d982d01ae0154035989d2ce23b6c0d386010ad21ef475f88932aee3b042da85e4ace359c40d181a11d7e55dc7605671b13a015403584eb01ae1ee443487b710e259c406b84eb1db24b349e5998b89165feab38c49322d23b14b388ed3331617ec8de805f1da202e405e86812a5159c696186792ce1662e2758871237a3b449e584610a45627616182c5058e0b2c7648ec7313a3b7acc3c4611da2010c22f805cb3030f94766597588aa02f402d549389f265d476d52dd84b23b1242fc7f91dbe0ba433a8251003e44ea3fcc6d70ff23afc42f998b1d95217e98d8ed109f66604a938ed92926217c3cd927d1d8a4b7416d9986a5bb3b1c16a866503f6091c766832d07de4b74767598b81c6017c24899828ff3038c3fc99899dae124402f47f99dbe038c0db99851d9644ec00d87f90192661e90a83ef1d991fe692792551d8e1fe476459858dea3b7acc1c6f51dad6606cc092ff1d7d66062b385691db23b6c249860f0b4965fe1a08eccb1c31424c70597d867a3b32cbdc40508023b4c768997988e60182cbbc2591dba3b1437a91371dad65d627984ed1daa3b5c039926eb2e7134476859718b7a459a8dfc39703393cde0cf813e8ff33b74ca9845f26363b4423f84911da63cdc33283ff0ff24c6c76880e500d20b540298665119a13ec1ff832b24d6) (ReplayFast.packedGroup 6 0x1fcccdb87df1dae542c0ac420391263b4c1808ec70cca073c75f80ef004604b4101856b019a66dccd783ad01963b5c765832d0a0613fc7678ecd1db63b541f291df118515ae1808ec723e6073c75f83011d8e07ec766832d24663b3a0fdc8931da613ec0e78ebf035202bc03380510f8221843df879b06023b1c332824732ee005c0fd8ecb08963b1422f91308407224c76984fb06023b1c33281cf02a23afc0d4806700a202bc077832b0632042c29e83ad0f7e47bc3cd856b32ee091c0fd82030ff6097a1d6c8931da6073c75f80ef004604b406699b701963b5c28184ff1db64cf476a430180520eb418099af13e23b2a180c3ad113600a48ad82e105ce0b6c7648ecf1d960c0479b515b875a665a46bc5030c1617e244dc8931da6008c09684e909f613b476f8ed705d21b9607380ca875b00a41d682e732fa093a1d6cedd075a66dccd78ed724423b2a1d6c6631d9e3b74337867511ae224c7698edf09f6073c75f81a900ce02bc07791ef0ace3b641d6951b1d950eb60e78ebf0cc63b3c76e86751dbe19bc46b805111263b4c27d81a9015e019c3df889b1e6e3b240aa836d2b161a94372415591263b4c0e78ebf00ce06a407780af23de159c76c85691db601443df87f50f721f7c99783ad02aa3b0c1ea8173243d3cde4498ed3039e3afc03381a901de02bc8f785671db215a476d80510f7e1fd43dc87df25aa0dbc9508173265e0f5490f8ec291af224c7698edf09f6073c75f81a900ce014405780ef005600a4195866d1d9666bc127987b0f721efc0648ec90fbe226c1b781590b5e1d5c25d8ed50d4e1b92449d99300560074cba480d817a1152403c1cf1d7e008c09692d101da3b3c927832d1d8d1f4e3e994788cdb0b6c014999e867f47bc180c32b04a5099e3f287f5101a07fc196826705e64a820e7c1cf003a61d20e7c301020a040c0158e971dba073c769847f0cd9073e011812d06025fc476381cf1dbe65dccc78eca839f00ac0808103020a0c04011812d01963a5cbf88ec71dba19ac44980cd039e3b3c0298ec100ce02bc07787770e421dec76d81ad0f7a1f048e5886f067e3b5435cc6b733290cfe0d684050b6a201a180c1cf1d9e5fc4763805302023b040338103015e03bc05e84e90d720cfc46b8ed31e6e65dc7658ecd25d20f948b1830091af5fc476386b9067e3b2427480bd00a604047608067015e1434283850f1db63b5476f81ad0b6a1f04437997b11ad3cde76f85110a163b6c76a81ad0b6a10143de87c1239621bc403c1570bb6126a35cc1cf1d9e5fc476399b704763b5c76f99771d964c14766433f839e3b3c35c8ecd067e3cda35cc4e9017a073c76797f11d8e014c0808ec100ce02bc3de87c1239621bc1a28edf32ee3b2ccc08306868b13a407780290a1e14442858ed31db63b542da9481080a66420e7d7f11d8e014c0808ec100ce040c05780ef00520e840d581cf0476456c8e586b909d2143c288850b0f823b4c76d8ed510de16d4a40840506de0d1424f46b9839e04140818e970d7219ac76e46b9a2b6472c0e7823b02023b040d583a12fe23b1c082810301de00ac014889325ea1ae476a93d932fe453c76485af33351ae601581cf25ea08ec0808ec103565fc47638103020a224c8ad91cb074203bc01486b932fe3b241b785b302b11ae60298e970d4a1dd439086b9100d4bd60e7823b02023b0403380af03565fc476380530056040c08288930f8221bc8ad91cb074203bc0148edb334e3b542da948106de3b24cbf86a5093e101497a59a79d824f64ccac5c309754f6602986a50d76201e4038ec89127224c76d84f925eb65ac76948939d2e65ac769889309e63b528adc1cf0476040476081ab2fe23b1c0298067020a040c0578e970f7a456c27684eb1da63b5433d986ca2b7073c0808ec10356019c05797f11d8e014c11d87bd004604b427488bf8196039c76b48938de621b635b84fd8eea1c8211dc023025a0334cdb80cb0a0a3b5a0e7c1011d8206ac1d097f11d8e040c05780ef004600a40968edf04760334cdb80cb1dae140428184ff1da63b6c76a86650b6a073c45f886d09fa23541a2c6a532fe3b220e7d9b71dae140c76d84ff1daa16d405291cb1126055c2f281730bf6073c8ad8ec284773b7ccd381011d82019c05781ab2fe23b1c02999950f8221bc3df889b0f3600ac11d8edb068a19947698edd30da116423b8ed508e23b5c2da95291da10d161d097f11d8e040c08080af005204b427e86a532fe3b2497a94788477665401592c51da63b34bca97f11d8e199402981011d82019c05781ab0f7e1e6c1d08105020600740148e9706560d14a3c82470e423b240fd997729363b14765863504764f62ccac4fb09ee6652cd3c12d334e1cfc09f59a79dbe040476081ab07425fc4763805300ce041408180af01de00ac0148e970e4218eccbf8ec903fe0dbccd3826b0d4e3b54cd487bd239605642d7914f0f0966a60158023025a13a427884fb096a3b5c7698525255d669e03380af01de202c8f291cb0f72056427d84f70b5e3b4c8b38ed4b2ff0a14a4b827eafe365fcbf85991893e0db4cc8599780520942bf8c029049d02be05782c30052093c05797f11dbe0b5ccd55989826a455cc16434d863204041a687e6afe302bc1618029332e094292bc67d2fe11f9ea4b9177072102be1618023025a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0c0578ebf03f63b5ccdb82571d9662740e78ed9092613b40d1833f0602658a19fc2571d9662740578ebf03f63b5c27687f91d86068ccdb81cf1db2124c00891cf06031184bfd8ed0839f13b40d1814708ca159c0e7801132c50aee12b8ecb03f6660a0e7c14708ca073a133c47f0cf24e7c22d4257b2a64c6c76881fb1dae1fe4761847f1da6179c9e58edb29f63b520fdc4910f3d073e0d18567239d06de276846105750566276805f237a017405d8ed1003e11841ff82510cc6112a0aac6350cbd04d6203995e815f003cbe640a181da47e2007ce970056224c76981551d82041c084800f09d213ec27c84f31dbe3b6c76a85bd10da12ea007d9ad014204d476f8159001e3b6c0fd8267039e3afc05780ef003a068c1804135803a04d48b58eca826b095ccbb8ec68143099c12b8ec711263b4c0e78ebf015e028419f8edf0cca52bc76782dd23e50286064826704ae3b1c0078edb11263b4c0e78ebf01de0284cdb99af1dae3b2c40382df05b204d476f8ec90faa19940db433f84ce095c76381cf1d7e02bc07782eb05ca3b3c76481af065a498a133c8931da6073c75f85671db200741334257801e3b6c4498ed3039e3afc02880af025a095c06482e105ce0b6c1748ec91d9e3b2c76f8069035e66bc3e0886f069e0d14761833f0ace17e43078ed8867f0cfc0e78ebf04ae0b6c76599af05ce3b3c0d793ec868b095c19f800f1db60b8476482e91dbe01a405782db1d9666bc0e78ebf00a20b9c76781af0f8221bc1a787b70fd21efc3fa80c9025a0f5c1d693ec867f003c76d825705c23b241748edf00d202bc16d8ecb335e073c75f805105ce3b3c0d787c110de0d3c3db87e90f7e1fd406480ef005204b41a28ec307ae0cfc1d6c1af0bf217ec0ee812907610d3e0aa8ec111263b4c2d785bd11aa3b521a2c25705c23b2403480af05b63b2ccd781cf1d7e01441738ecf035e1f0443782e91dbe03240078edb02aa3b044498ed3068a159c76c860f0476450476a85af11a90d1612b82db1d9666bc0e78ebf05ce3b3c0d782e11d9201a405780ef00520cfa12bc1551d820424015801d004600a474b824f04a25efc3378edc84771424c8641fb804604b406699b70196140c76b400f8052003c76381fb05ce667c0078ec703f60b9c0e78ebf0362224c769856902aa3b040848107015e03bc0148e9725161f5c430823b23de01a403580111d923b5422783850cc6562c12b86bd069e1c8211dc029068907ee0078ec700523b3c0fd823b335e3b2c16d8345875a198c128423b9d9e08ec4498ed301de073c75f81fb25161f5c43087d1001e3b1c0d8856902aa3b040838051015e00a48f7967100223b2422782e10cc6095c39e83568477224c76980ef039e3afc0fd928b0fae21843e8800f1d8e06c42b48051015e08ec8f79671334108ee0aa8ec102123a5ccd78ecb05b60d0c33183ac83f7003c763866d1d9666bc19581cf1d7e06c44498ed30ad200a412993ed049d003e0e78ebf001e0cb41f08ece801f07ec76588931da608ec76f8665068a073c75f81b10ad202bc07783ad001e47ba1f0c1fb1d9608ec2ef832b1d9a0f94b258368868b224c76981cf1d7e03bc16c82dd1d923b3c19687d3251508ee0fd8ecb039e3afc0d888931da615a40aa8ec1015e03bc09682df047605648f7834506560cb47618ecf07d203a41e9815f03d905660aa8ec1005600a4034806b1d92056476a434583f63b2c16f823b039e3afc0d888931da615a405780ef23a247bcc46832d27623b3a0fdc1cf1d7e06c44498ed30ad202bc077801d335e1fe476199771dbe07ec180d1d1028e3b64133d9bd00b907ee014806900d63b2476a81fb04071aecc5841fb82aa3b044498ed3039e3afc077836d070a3b3c196928b10764cd20acc50b0d760a140b484ba82ab05540fd8edf004604b416f823b331e07ec76f81cf1d7e06a403388931da6014405784e90a16144428287c11daa3b6c76b886102b105560fd8edf039e3afc0d4806711263b4c02880af1d9666bc10187c110c2055428585110a0a3b5476d8ed702b310142b499870891055676599af039e3afc0d480af00ce014410187c1107e1ee48f283011d8e0554766832d1d9e0cac0ac81fb1dbe1dec76d82671d920c0476381ff11263b4c0e78ebf0ad207ec76f81a9015e00ac0968e970ee217a42d785b51daa12ec35286b104d60db41e983e10ecd099e4498ed3039e3afc0fd8edf1d9605541808ec7065a3b3c3bd8edb0ad266bc0d480af00ce014410187c1107e00ac2f485af0b6a3b5435d84ba8407073c75f83011d8e05541968ecf03f63b7c4498ed309f266120aacecb02b2224c76981551d9e524c76581551d9e66bc0fd8edf039e3afc0d4806711263b4c05780ef333a47ba0aac159335e07ec76f83011d8e073c75f81a900ce224c7698051015e00a409682030f721efc4688f3702aa1f7c43487f50ad2159c764836d1db63b641a282850d4a1aec76a8405093e16bc2fc860f07620f5c761420391263b4c011812d09d213b445f4159b35e07ec76f83011d8e073c75f81a911263b4c077802b01920bac1728ecf1d920cb41b782671e6e056427985af1daa1bb425d41fb86023b1c8f982030192224c76983011d8e19940e78ebf035203bc09682d905ba3b2476781ff33320dbc196947f0ace23340fd8edb1db2) (q (ReplayFast.packedGroup 6 0xcbe64a83a10e5a0cac3a08129229a0cbc8c88709062615c4623866507760d947f1458992f23c0c311861f0a2a162462d940503c6297c61b8c95025254741d083c1077654848848c472c9631b41898cb30b364fe2a8ed6090f0632cc36b932a8b13187c28a85890c3e188c78189792a425474b258cb2aa3b25e478186230c3e54843be872724225472a90c5050bcd54769b68622845f161c1174589ac121e043c18cb30e4e1b5c2c4550b879e521a333c62b0ccd53ee0458b84a9cb17b4b2554cb8d2650e2a57cf030a6e187aa49c22d2969520636784a7085a1392a3fc5050a7151e6255875d0d8a1b0c38d876f0b8151ae2fb85c50b8206fc38b8784a81f4fb406585f71ecd4fb62fa86eb2bbd4f9637393310d8e1b3488a51c9a392160ca0751c9a392161c2c98dc8a3932a542bc8a969f7701a48e44ee3809a10f2770cfbb1dc23b8a0fac0e903e94f861dd93dd8dce46329ecc30f064d4f2eb2f938ea78b08a4b4f53bfa09a0dbc82853bd85f24252971d2e30f014da63d196c48afb17442be458d8d96520a2bed3690b1a15f45ea86990d2e2fdc5fc862b277a180c37f53bd918e22943568b98a77717545765369aa424da29d8c3bb25c65b929b4d85117f9055636481548b1b15f49b4858d0b1661425c3c3a1170d4e7e18988d28b1b16349cf48a191922284b83539f8ae628d434c86971482290c17c8a33234628c4afd8a2ea6d315f42b98bd505f22f249b486990d2e468c5fb8bf9175618ac398824514722e6411486ad061a228c4558827104a0cd40a28326a6d354845fe4589a78a1bda2bec5890afa2fc299cc22d208f22948d3900bb206192a7dfc7d30e366192787cf7f20163c3c7df90472092130c99c53598b7a138a99ec1a303b14cd60a492a8a65f052492553058222045459c470b8c561cbc38552fb861e5a423dfc6350fa61b3c0aa944d0412011c15187bea5eb19d4b2a52eb8e7617c4377877ca5d310bcc6052e38f160fd41f998010efd0eb627b83ac9f7701d47708fbb051e3f1a96ec075051640aa950c41308a9498e05d92e2a49f00a40169619141610f2919d95d2466044c08b8a5ca4672ae40888c86a443037404d40b18f225162052c59d1112219c42b87ed089202c405281d8a43f13e42ff8563089263ec2ce51f98e761e028e0d1c10f0147ce27a85ff0bc547160a492a9238a492a8f7c4f5277d477e0cc8045032d45ae02580470335458e1329724a2b71b34b07513381f605b2886c41308b142e606482df05b21d5a855d90f191d41ee36282bf0a16522a817c5ef2f853cde36594ca9e471c348864f1b805a09f414182e52a493b7e01a80cf02ee4eec0ab4edd870a54c276dc04100b93b663668275072a0afa76bc51d0ded3b5664c8b9d2ab6326a769c3bb2ee93b461d181cb13553b3e3198695217139560e581112b752e1e130837093c31cac72a8373970e1cac39687030e4e1e243be877f19f227842f885f307420f3c1e483bf1ab2366c7678e5705f20f64421883306e20dcc130981d1cb609945ff970b16de05e40be95bb19193b3e3958865191938261ce8196970f1cac5c38ec11c123952766d7810df13b2e36982b705820e54aec84e29d87139c27184090975382636b86f10dde38246d0874911ca1e8cba84e098f121cac3968cf913c2396c6cd94050be6032c0f58ecb1b421cac6ac89e10e5a33e4a0285f301960efc3938749191a237c8d38ec32f723822765c3bf072658fc9ca831507ee6024abb8ec9a2ee637a763d4e507110f7617b83dd1d8b5da437c4e09aa8617cc4f08bff2cee51ac70485db16dd3b0e39587010e92237c47288b70f461aa435586f7092e09942608bff1c121b4c9b44ec18e561ca472c4ebf839251ba74bc5d916952e1e39587290dce39624fec9fd16c6044464049fd822604545834599aa3a27f42c985991c592b6e03982e92c812b2627f84d3096d2abe039850927c1127e24f8f231e1e0a2478d49fdaa3a27f47324aa78a56139a4fed51d0b1a38d2466c8cd15b62af42ba8ac893e30704bb948d5838220ba468c3152fcd233646689fd156923362c5958091872a94553858b155d22fe3c8839b26b1226e39c8893aaee0d5a436c6d30a6d20ee368865e90231b5cc0e48078d9209eca2092ea8ff733942eb8cee8ff30c34a5588df220d1fce36682750d891f4e25592f08f7f025405d80e10a7609fa3cdcb870bb2175472346bdab5e03acc2284e28d631b2c369812a8cf342acb9c8e468cdf038404a466d8da65e8a2f4c6d90c5e20422f3c2eb27c9095e06a82568ad70e6c1fb449f893e41ec146903a893f0a3c145902e889706fcbf243e181ae4bea1d6c40127790d6e06f829f27b908ee307823a869f15fc2c58d8c868b117c8a8433f8c1644ca180c537221a14e2108c21104a10aee0218056801f003c76e425785961eea007c2bb1dbe003c769815988fe04b6a4780af80420172007c2bb1dbe095c765989d03f63b5ccdb87f91d8602bc75f81a300a213b40e78ed90926003cc4697fb22d23b44762812d0f76216c1ad81b6825b01a476482591d8e19d49f9400f83f63b5c3fc8ec327963b540578ebf001e04b418085691db605640338ec12af616f48df882e82b31fe476180af1d7e07ec76b99b704ae3b2cc4e81cf1db2124c27681a300a21eec42d815922d24b7476343018ff2) (ReplayFast.packedGroup 6 0x5efa099d8cf091211cc892845f008265bc0d19087039e0cac34393f30cc618f433e8133116a1f5c3e888610fda4354874933502e605fc79c82a323b94356331807109da420ca63844d08121aec2b397bf31c243e2099cfb11f5613b4099856733491a1e93e91f7224a11cc2449087039e61dc465873f0656633c02092810cae1a1c02b508389da43ba343c28701b60af43af83990ea60dac797933b1f3d18f639f8473008254dcc66868724fe1b4c31e843e839f081cc3d9205049e46e416182e931be073c37a90fa839f035c0d180510c12073c84190d521d601a41eb84f12376537a843c1a3319e12242399125040e3ebc87990e7028603c42b3949f30f648141279087214a0b0c174806901aa474427d90f6a93f449422f847321ce12248798567319e3ebcc5b87d710c260b48768041065649f402b87f701763d04465933b0e7e0a1cc0d949f22ed633ec3c98cf01fe0c64103804100ae02ecc7388cab19f0104c678056a1df113442f856721dd637ec6f90a0b19f010410380b7319d639e9d2823cb1bf42940e790a6b19f510411e58cdb19a4a060209280b19b54dc2399432b15f0d04c3c58a78c4e06ec30f54eb8f12550c31194eb0c3d27ee3b2875d0792514c4fd877e898b229445b9455098a511a9e4c729279162763f9850b26d5624e023823c83ff07fc16682688c871b3432182730d81623e1ca827522693b1e7638390b03300bc128824f0a9e4e929a0c50b2f5652242a79256869b1a54a9b41698a166062085c07330f64fcc39f97ad293e562c25c834d02d2153c0855317a5d64d0498b555f80e2557a478c06711e162360df838332b1614625f86a8a46348c43a1583787760e4c1c45835a47a0d72c14c58f0b162f6a7e2c05100a63f1253ac5db0bae2d1a533ca67305229d42bc8a68b05315ec2c98d0294cf299c675858719ed6096ca5800eb037421c7a0828b21495fc62f585c4afcf1dfcc008780afcb1e2c1dd856aa417482c12f57e384ea6072be6c0930da65842b5bc22929875adca6157c18b962dfabdbc5152ff94eaea5593aaaf4708a497d577b8e7a17b4aa15775879e3472bb9d2a10d2159c60a89670aecb553421786a0a32f0e8c8cb98ae9d871d947615757838205bab9cc597029d5bbebee92fcadbb1cb48d556c58a3a1bfab4fc6e726615a4634a94cc970f1d7c3739487170e600ab38d81b07b559ae2178154acbf06e48e05641874626aaa10c06d056d48e612893f305b60ada55ed4211085000e0bd800293fb27f4559811714ad285e91c8a17149528b651698e7022604446454a2d957a28b408b8a60ab670e8cc4955ab8ba22c22ad1c30f2b3b08a4bc24b3fb24e17642e88b3eab031c7418c97569bff164c6ff5549a61e139aa90c7650cbe0554c2b4a17aa422cb408a8a16aa43045c0888a76aa3b197c238865aaa270b4c167904ca9e71c64389871f3369040e081997298db068463653e58c764f92a75c0eb2a4120b62c6882ca98f13e4cd141cf81ae073a099c147026551fe253988e9fe70e547f9546d87365b7297bc1bb25ed339e0148ce6a7d70e6cad94cb38e3632ca9e3c6cf140119163238644843f191c10f4caf818a32ba001c1ab00054e4627994c694bf1c3c52f538d81da51fa995c79131e14bae27693ea86e717ec1b952e781da4b9a928c06d24a14b8e31d98cea3230514c1b51538ac660d2886c1753051441e3c695aaa2071e249754171837a05c27f1c0e131d534661e58d189f770e5cbf14f9386325eda781c1bb0275339e00e915299671534be04caf87825d92551d1c9154532ae1c996ee994b17dcb354c9d8f2251b2042c0852b453256a7597d0991303749a34c7b81ba544a4f8c5bd13e131b6067993a98b706a4c534c478c4e1d7426f4c378b7a453a2f2c5e5112a1fa2587c7172a91297e38a871d221925e6367852b085e137a173c2e704a925d617886e10df1239e17685150dfd221e2e3818f09c50cbe1d1832e905b04ac415c6d32905199e17682048c931e2c1c98ce68b3707941fd45898f164b8a2b8c2093161152639b95c5294a533417491b6888b205c14d414b82965dec652421984960862197c3132321052e197814a86671e441cd9391117d0cbe2f68549193908169e3874482971e240a541d38da6272a0a5c5890ae625d44bc814b19661684b04920918da297c64483a1192a14fc19785d718f659dc0cf83d107860f3461b8c5b188e1ccc0948313066620a4416882b1066234c443884521fe08142b881d307b20b1422282f71f750cbe2c4814b19663254b2586d71912168463696090c4a166c19785d718f5166e312859b029632cc6448a5f241258244bc8cc127ce518c62d8b0f0242044c17c8f928b3716240a58cb319123254b2586d72c121684636920912f2145428d862518f60cbca318fe2865f1c8c05e92eb2e4e32bc3978447065e32ac31584210cce4e34324432f83721b3cc1284df09c663340f6414b992a166c28a86250b1215cc52f91070296237436b882711061df43c193810e7a32bc1978c36829716246448573220e239447387a30fb61be478181c9280a07a461b8b0f0252044c0a54fe38bb22c3a2cdc59b186e1cf43be86d7192a4cac52f459b8b12166c36b857329e6440a781c2f918b51c261d1989302ea56722cdc5890ae61e0c9c08caf22ba2374413888314be))) (q (ReplayFast.packedGroup 6 0x34c46e78d7118c20c3c2e78b47223a2f5411691fb104208b4a5a8dd12f0a374c36586e7320926f685198af31ce5a1c2e58de51aea31945ec830f045a0bdc4de96bf19a926f62e88de3045a2a6408a9787279637a46f386cb220626f2c86c6cb2d3d5a1e3918787223a3a5e2e58e96a147641cc869686914f0c4c1b888352146229ac86d8eb0b9621946325907b206373ac82c817115243f432582610c521b02c81cdd531f7219463058f18da6024c15f49bd8dce5a7c31d873d137a17442ec8de316961e24af1948722a217cc1e7970b2ff163ae2e58de48b3716241e1868d3012166abe5c73b0f12578c88195430dae0bacaf09462af375e6c971912927c94bbe38b97cb0b724bbac73c5cb1a69637e375964a8d8f18ec37386c6b19b29d4c66538b8a7e4e2ac67c0e10a6d62bec5798cd9b7a172c6dc58af8b9a175c6e558a18bae2d12874c39521d15a9613a96a50fe5621ec43838530c9621e36584ab0ef61b0ac3cd2a531a61c6cc28437f8d92520cc8b863522ca0dfc3df5877918e5caac3ad18d0d660e32c28c4ab0fa662842e25645839252b21bfc7d3086a09ec1bf834aaacf17b438d87150b821adc9d446b5aad6591435a9566b0372bfc1168b4e823b0c7408e58198bda24b4a7593a8b02715340b493a8af93318c2bc8c60af7b1b9cc0853a98bda4ea2bdac4231ae15e06b9582f72f015da61e586ed0efd5d7ebb4972a902309844085759b0265b92ba7c6e727015cd625586cb254a171488d854f02d5484690892249a1717b468556dd8d9a1d9ab14d7c3238156c61cb839d1771566639d91f90efa0e8436b83710e0e1aaaac9d7eb033955e62f68d76aadf0e140b754df8e7e1172a6dc569262d53660749592a3b7092c8ed54d5af6a04ea8aec62f2b611556315915d11be22949cf85551fed478e3c8839b23c5533608a94d8a98f1474aa5549f8d9a1b029e0c1112355419e2239066a7671b64b9553b1872e536a9a0c4ed08914cee1d197c921fd4cd63a0836aa5031ca436c8204a4ff0c34b6e51f7873a024c36982c0a39f0e7436895eaa3771e24baf51b9845218acbd2864a8adf15142b750fb8a7e535287cc6d90ded43de31d90f38dce575a877cf370e364a92876c1e52e6943ae0269758a1d31b3413a936f071a1c4c38e87670ee24daa872c721070e628a86ac39307765c549d850a38e663782346d7ff0b11144e38e87190e3e1a3428997bca12f0b8ca795087a7e6255a841d74d07b140e681887512071408e1218334a0431b9c2345019885e64b27f8c1092c513f96bbc974f0df13f4ec2886f691db23b419a42078c72081c32d4fc98b162e627dcc19d0eca139a7b4d905320d3c1e783817b02ee3da2783c00f02ea3c1a7dad29123b93cc603795989e13408c7a0933b1f5d3bf677e8f2b01b23c7277ec0d101a6424277cc2891e113b1e21e84390d9e53326e3d5df07a5203620384731019289686f90e908c243ca466c5d71b8d22d62eb8dba80f301e476d4427899a00d423083ff036e63b421340118ace658c00891ce8f6b03ec2de87b490bf01940358ef88b7316e428497ca8f6b2344763882e8d0f0e541c4467d8cfa4392341c569331101f627584c30a461ed403e467f80d201940358f168b331664466467d8dea427a31ec55d243d11362a28d8e826304c42fc434d8f1234721a5c7210547153c2a6802e80f3010402b80bb119601e410382a30cea19f4c4342a38696099c151434bb0f2010402b80bb1196081c1a6823c8547010402b80bb119601e4103867f310d073e3698aa680f3122c03c41338b322892098c7890efd042ea9f8b5680f3449408580791fde4494c5790c880f30104103823d02660ba48db82072f5619f4331868324fa113422f8473319e042c09884ed008265bc2158657085e01e403895813032073cabc8f531fda3f4c7da885f01b221643d6834b1dd60a8cbf9434b806205ec9e040798856081c09997ab0cc649f4226845f08e6633c085813109da18f4037806d06963d4c7f68fd31f923ed4775885f01b200c4145817b00f221621a5c04100460ba48db82072f56198ccb7913b276662bc1a592570aa216bc83f88b52032428c84b80d7059e1a1a45ac0d9058a430c343c06d00c601bc276805510be216442d88690f764e442618f3103563bf231ec42b02660ba48db82072f5619f493e844d08e6042c098804132de510431e81052f7d18f6bd5867d0cc613b402a845f1fda3f4c7e481cf00d6217c06c82c51f6a216c3dd8ff103561dec7f241338082081c343863d02651a1e93e844d08be11cc08581310d0e425437a90d28d0f55443318207049e0b0c8dc84ed00aa49dcc578fb91fda3f94035993710bd11361038041089a22d4c3d824f019208f42048686916b102410380410c7a4fcc12880c9047a1a1e217981d096911362048041040e3c84039996f05d246dcbd69341085e4a02098cfeb315e42f2085d879319e1224239912508be0104cb78207065604c47d790f321ce05142b3990b047a1f5c2158657085e2184c1690ed00e63c84ac0810b268254dcc0e956f04a104c61038041026204cec3a8250826304cc244845f0cc6093434384ed02621f5c4309083298e11342b3902521f2038c5574131865604ccc67848924ee3dac81280f1028a159c0984687826611cc93b9020839f10ac03794410212) (q (ReplayFast.packedGroup 6 0x17b450681632e8655acc0995649367172c2eb8dbc92c7258c2ec8b4e92c71e2418083970bae37042e58de50bda329450681632e86634cab2877d0e3e447c172917e903f17b4c3189630b891ea68a886908aab175c6b743dd8bb26282198ca0727510c061ee89bd060215541988dcf0f52286c6e688872c1e2f54b438dd304ca3184187822d286e20543d247a98662373c2aa830107ba26f43d48dcd103e221e2ea8b46903f35c43c38723223a2f5417b881f1ba63184116978e903f44745ea84ab0d964594b4f8dc91ba23184315830f045a28d4325853d114a221c463851522011ea61988d7106020f744de87350bda550c1d08a950f522d1c63081cb0222207a3d4c3010e6a26f42f695430aaa539436b9209066235c46e7878713661c8c88e8bd50f525cf46e947a98bda437c37583d128c90cc64de83010aaa0cc450d87a9168926fe36584ab2dee14ea3d4c55506020cc4b43839b137a286cb07873507ba17446f689bf17b637bc3d485890c5a09941d083bf19ae0c4c6ec83710a7e1ccc92c47a986be1ea250dc92d2f190cc61988a1b168b17642e88b4c94370cc450d85d11aed28d6315872f2d69286e19883010aaa1e1c391911d19b217445ed82f714360e848c686d72e56319c99c88c694370f64421933918cd131625585c486630c044de83dd098a0cc24e0c5d916910cc639a85ed2a860e84a7286d70662229e2ec8b3486630cc42ec8a1a866317641988afe898b26f41ee83010aaa13144534989b1363d4a262c7350bda550c1d094e50dae24b43c38723223a2624bc084c5146926265e28c4b061e08b499c94b5118e5f2c6bd44c5af022e54198c30f066252ac0e488c70989229e39a85ed2a860e843c387231af22a742ec8b4f223a2f7417b83d91086655c63447a9b20a335a385d3150b891bee4bb80a123c5155637d830107ba26f46df85ed0aaa36e453a8c61061e1c2cc4198d517aa524c6e8470bab3a374a2aac5ed125a17642eb8b451b762a4c62f853f061e0454a5591ff118e2094be5870b1b850cc618793aa86030f744de87a9066215546ea88a7060217b44c443019baa0c044c448cd8da6457a180d40519ba0c4c3c589c1193a598c69c8df7119a18ac29397ff1ece0c043c1871717c61b5cc3192a502a24ffc6fc48a79baa229c4c4c5d11be1229e6ea88a70bb22d52453cdd5131235fc66e83a31d7e2f8c86f8df9114e14fc6f050df8bda12acab392a50b8a1f4c38b939b2a85229e3168265114d3afe3c485ed223a447c38696289be70f64667c26105da5112550c62d273d15563d4855531f617444328c66918b17446ec45558f5226f419885ed0f1224b42aa8c9d119a149c4628f672ffe231c46487170e4e1e0c45b88e1254a170436b8743092e3f7455048cd8bda1e242d4861e918b32743c485150a4e1bdc2eed7ff284915563c489bd0bda0cc41ee85551ae223142ee85733032188c39e81c92c823342462c72b1b91177649685ed0bf612f42d7874311be23a441988490bba334439e93a92a860e8417583d12cee3afcbfe45dd862656cc1d193f923360f6c07b817902ae1f742ee4555937a0f743c485ed0aaa15cc2bc98190c461cf40e488c52c82334a2aac9bd06621e242f685a93032187c31187172256618c2e0931909a23ec42af90de898b5edc37b43319b7e15546ea8db9136613143c583dd137a17b46f994050ae63344396874311ca23743d1882714ea0e6c0f489772f9614546e886ff05da0fdc1d083308aab36fc4de84c50f1637cc2b985ed280a24b43d483dd119a17642eb8ccf168a1cb42aa87431b8623943d197ca9be717b49ad44c58f5226f46f98dbf0bda1e24262857326b76064a5787172c6113166dc8dd514ea17b44d98c6131b21d245ea88df11ca0e7445287a32f9637442628ff71ba6132c36686f7253e1b5c38693a89be736fc4de892d0bda1ea41ee88cd0bb2175c5a28d6f18be37cc66798d90e7a2f4cc0c9543073a15cc1d08749243251bc46f810d039220cc9ad81969be71e2439683a30e8a26ac47281c90f46188cbe585730aaa370a3d4c9bd1b9e1ea466c8dcf0bda17645a785a9265534e639d91031ecd1ea66e787a919b317446f647a987ba31a44de8dcf0bb22d3c3d489898e7a16a4c0c47a99be635e466c83a30e5a0c3c8d587a90f4226ac086815105ee07247048bdc8df7373c2eb8dc087bb34e46988989137a0f742eb8d2f0df65e3639a85ed2412582464e83c31ece59dcb9397f112ee4c521eecd391a6226f4bc683dd0df7174469b43dd9a461c8c3c38735131217b4a7292092c121b5c1d085d9165244745dc82f70df60f44b3b97fd03920f7237dcd231312470406383d928c6211c28a86faaf1b34c42eb8d2eacc71c3438894858bda647c64e97ff2a8534fe64e8977117e149cbff4d399a72521469f55c1845218ac18696632b8152164328c3aa1470a14c5882e30efd37a631d97f8937b62bc85189bd1bd234c46e78c611b96583c5ea94852f1a3732a42d4850b9e2d1aa42c22d061e0e6caf596871ba60994a1b8815106a5f8495c82ed29095a1e1cd984a9bd35a1cc5798e731d6172c6328bd915320c3c08a822d064e20844548817271e379cae386ad0f4a37a4314826115371b2c54d590598ce5e446f75687937a428cc57960f8da6583a4ded0a30f0e1c8cc5789bd1b96) (ReplayFast.packedGroup 6 0x7044df4f178932099403b8f1699c7176c2e78ce2b2af358c2e98d46b2a31c94367929eb29748340ae85ed238164ee67685cd19bd59a62ec9668a31309948c4541d8e5a0c3408a8593283964de2e58d06b24f453c3be590faaee23441ae590d8bae5e7e2e68bf2af2f0e74a0a5695af2e5e7cb4a5907b2d64b143be5905885a64b2c81d81d25821bac25942dba7e60b6a159c6d10e4a10bc94f82b3039d63ee39e9835280963c6c0481eb07320fdac75c04700960672a52c633294a101cb6c58e791960d72ad5d5ab1606175464158d58e7a4fe43bf82e906b938863c891189c07380c71085d71c8503fe07f979285b7094416d82b8b15f0b6c98545ef8bde1892b2dc58b2cb53676239807929490d3e1a78d9d0af23642c50d86d09c1626e76d97fb0cc1624e39e945322ee526ac3ace2f0b96395ab8cc73d07a217cc3c04adfae322b7c717584bb09638c42c38ab8b097164c2bc8ac4b03717242e88e3a9c0717442e98e02a6db4db49d8581395aa162c55b580b8bb63802bfcc01d01315fc62eb8e40af6f077c1cd815d2f1b477c04c98a4af030e6c0ce4ec9862a0ed476457738e8216aa764d63f272a573c7645761879e032a1e2c3c5078e032a97cc35506b20f1497c4893862a255c44987e6aeb30ae4c4982bc9ab7172c2e88d5aae7b17345b15727ae4e294c2c38c7eae4f15e42c98a54aaa755dcaa955ab8bb256aa5a9d10916a6032a9b6d36d29595c86a02851120e9526e3c48315079258841ae85f32aee04ec1c8802929355c662c38579156d5c4e2ec85cb16f14f763c493dcadef4cc4b73c5cb1ab912b62f585c1323e25dc25684af2c455ad6abb835cad170f249d8566384965fbab29c5111109590637886ef019558c62e985d11c0158a604297acac1764942ec8b80abcf0e54c054c678baa319aad7cc610b963192ac9c0df23c529d60c1829a87bb0f7453a8db8aacb37bc2e98dc4aa5709648604ae995d2173c5ec54eb82865b9aa72c827218153361ce94af81260662998c593299934de69b85d31a5d05e60bc89aa9d2f1e440f4856a866707a4492833326552d1e74b9331168d52362e68db8a66317642e78dca8dd31ba4a46850726611ea63d49330a8cb08541415437862a07140e087e706b94ade1dd83930e7a501483a92b7272950be2d9935698d30eecc9a8dc30be61cd43c583930776346406581eb18d261faa12c265029531a63c5839307ee03b4938925518d234629fcd8b30efd227e451889f2b854f8639d90d4a7bb53ac3be53ab8e7654ac390539f85f2395258acb150baa335a9adcb150b9e3352983c78303724c1a98ac75f0efd42f685e8f2f21a243247f094db2169450605e80c703d942fe0ad9808a16707940ef91412abe058c92f49fb8e7a27ea858c3bb05620aa4bf2818924bd3cae3c583e92fcd3ca631593c49e4b3cac79484c3097e3c92794d0b1099a3ca2795cf2b217e131c8595289877e6504bff526585be0fda92cc5f30de61e0a906d7d5105e17ccaa15203ab26066a8cdc7812e261dfa8bfc82f314945f62f885f321bf0f04b854f4d86ce478a75fcf4d019626649328b4e91cf239ca644df9aae6479c10d8df1821a35fa6f6c31507925b2cabb99509bcb08b497d4dcf84ca1b64b9295e72e5537361e7834c9b871cd4a75964a9b8312acc864d7fa7265a2c8fb4d7985da47da6bbd11704821e1266ed4c119a327fc0a54b55873a63c2225d0712382112c3c04b45a5120ae24dec31f2541231638d871f2ee51a0e0d880f10d051926a31899924ca032a2aac1bf2e310c06462855506020eecc9a920306be19246e78c6119a208a418694b52f2237449f08dd28c9319245aa8b448c930c042aa83bb118a58248c68ed30e6a1c8cc9a83930f16221c2f989bd1a32032c0f583f7301226fc324987527112316462990699b30eec3c596e52ec21dfa634c719306d2d4e0f58626937f4c7c0b6831d22f9229e9958b4f0be649c2443c5ed2eb11ace45b88ae8aab15543598dcd110e0c04c83872316a51ace2aa8dcf1ae20c043599903152a1c8c5a38789039631840888a751b72074c5ea822d2ca64892359c5551ae2229c18083972bd6373c63089bf31061acc5ea8cd1045a0bdc18692ad296a0e849ee8dd0937f1e243918b4d1b7217344df8dca914f641c2aacc691af2231418088a70f0e1c8c5a6855498d32d546348b4483a307449124c6996aa23143c3872306020f740e985d91d2e655457f85ed30360bdcb04962107424ab458a4be385f22e560e583de96ab23144de872306022d4e3c3882d1b7d26f646283010e461e1c4de8b4d16a626cc35ac5ed0d691ace1e494530d6646325a9c7230f0e2d344df89b29383108c54949bf8bda55acb9392e4937b0c043c387230b96175c6f28dc10bda5d0cc698ca503a6482438f917e92c74a5c9b548c592c62d144b188c512c636fc66c958306021ac41cb85cb0ba2378c6f881630e565c844de86451bde024cb518199083656bcb0549bd937e6194875854d0879258e1808963137a2e544e08c6917c61e2429f85d91d2e2d545a985ed0af218b4b108b1515822bfa634c3950bb265545aa98d915fd2f8e36587890ece1c4474b8bdd8bda4a925cac3dd137b258c3c48301072e26f45a687130e1a50bcb53967b2cee16a45a7c78924192d360e9858d0c8926f618083971366)))) (q (q (ReplayFast.packedGroup 6 0x7c4396874311be469c452812115162c24a1b945d1ec52c263a088651612407480d84930d452a2e09081f1168236b431699292b8e073462781131ec529fe6a0851d1a9d1fe63fc8a7f1515390602f949110fa5d72545c72d0e8623a442488df116e3904b278865151628ba720cad52ec6181ca5d4a8b90ca281452c85d314a129fe3fc8a8b14fe21949844a8b8e5a1d0c474884905f20f7c0ea8a8b33063902545c74311be22dc4328a052e891fe6396874311be22943fc8a8b2b8e29328c4d1891b251fe6396874311be22943fc95c7261136b66d695c718a956f63a085a92c2a2c12982d5bd260a2a0a609d95321252f0e38b954294ff1cb43a188e91092237c419812b14fe304c5e197111ac56686a648f210cd9667e52998818bae2942984c72d0e86237c43f87410b4e08bc61fca590ba2294a43fcc3f18fd08be3a08369045e4e7443f98812611667657e99998bb2313acc6d98d179e5b1c62b598d925e367e11482271725313662685d7189d1fe63fc8d9e91cf239c8fb4e059c0a174c7225977948a57bc5fd59738a3e2fa2c82cbc91b2a458c693583b8a3e43e2b8cc5d118aa57bc54454718ba236128c4c72d0e86237c8d38a8b2bde315a609d189074651c460956a58baa2a2253fca4129ce29fa260d447098243e25a0cc57280e2d02b51ce050b9a38f2b26d8d91755498e9319350940b281431696a30436106caf64c3f916e20cc502862d2d46175c10d841b18e257b410f8c3ea9d7035ca755615b0e208ba3fccd930ff2315a584d64d161130a6af68c28999f4f2466792809487297452194d72b2306049124b59b2e62d62ac6d58d16253b4662c8a5d161a1e2476889cb188950deccc96152b2236b20b2c92d32ed008e0118164878f0f1ca1b528987764a2250dc887143543b61cc90eca49f009492744178e36105a966c0d7259958c606b983a9417217c505556f8e3258c28c3c791230d476e31f91daa5ef06fcab75097872a5a92075c0eb25ed339e0158ce6a0f71e24b8c485f8c6e64121c0c06710bd0d261c0909682070d2408146c1a0f61b0244dc35f11351af604486bcb22b1e34bb74d19818a3462c26c1ad309915263498548900f01c440352dd85da4b72927c01f249d47ce0d391f28d730354cc643e1834e0f8220bc4170d71632e3669914b173612cc5c52cd89da4b32c1dc1a731955ece035983aaf631b24bd857afaf665ebab99d7152e654576397915c991f31c42e98c8eacf30e848dd55ed96aa59e49904961abda30a22b7d72312c231c497297cb025231cc2ef856eabdb57b48fb599b82423e7c2af8b03030206140be901d1e5e40149319141036a4d42ccccb41144e07545c0558d963e075450a4b09ab1a2c22ccbcae10e76636e3c48ad0b053052ca6b8984af675eccc14859517e96236367865a94f362342bc859314f1623653b85871a955dae38b88c4ac631c7cc4698628d1762c43455477881a51da552c421083e2a92346c6ef0d1950be5b085cf1c5548462e485d516f1396e72d85d90b962c7272dcced0b9e2c62719cad10e892c8659085cf1a0d2b46474884911ca1e8c17b98db2e552a8667885d11a1d28e62b986270b31265639d965f0f121cb4908874311be239446e87a3104e220c51c85cb132a2b445508bcb17fe0cbc51e4ad19cb62b441978da8932b356453d89950a7e5daa550c83329ce0cdc5508da494731cb43a188dd1106209c47287a311be22dc4198a39332e58c4a178d9715760cbc719542f8626539c1328377285e363accbcd4b1a9a29dc4c785452ed704a4bb597caa4231cb43a08573152247d431381c9242128e65e48bbd17e20cbc51c56979a9a17246a7518bad2e17448c55995af163902cc9c5a721994f361e683cb279966465d585d915c511362268d8cacbf1e242f697fd2cbe550acc4c3bb27f1661e0f4952d01f662927f8c7212efa3fc2cc2c163295a4c4401480fd2d55660e2e88ca1283a2b52972c78922061cec2f692e5103e05748e05981956e1764513597f8e760d2abdbc0b92f6d596e2eb965ab2fb328c2e88c86aa7f1ceca9f597b98f2175c64359778bda440c3c495e30de2518a885c34d22165ff42a85975a63e1c82a9fc6f10d1133be39d981897071e2c1dd91f88aff33bc2c5857f19d5042ea9f810b0bb6173c6fe4b6996d217442ec8b8296d3390c2ea8b68b2e717245ad573dae7a2c0c2eb8b00ae7b17642ed8c6e821754fcb9e810a999b33341fb434d8a5214c4bff8d390be60d3488459378a0614146e358138e561cb467e57178e5a1ca468b4cbfa3f655cc65f416782ce5c5c2e2871f1e315c5e0b385c682cb0e54015801d2e665c5c13681650195144e3898512987f052c6288c3f1736539c616580b8c5e4ffab41d6831c0338042e68e38afe364dc6784d479aa2175c6a3574b9b5a17446c94b5d96ba5d2ab18ccf11c962fdca738d9299df29b42c98cee9c3f58c4bf88e1eae97602c5b34f559eaa604ab1bd74b2e891feeb1b87fa9a27344c2e88cf4ac6f174c2e88cdea40b48143454b37ac6e17642eb8b36b2df2c4c2ec8cc4acd359a4cb5ccef0baa2c625aec5d90bae2d72cb1c1e30bdd6496c928cdf0bb62c62c92c5d90bae2c5ab05d9252c163902cafcbd30b9a2f62c46c5ed311922fe1b388beb11b6234aa1595d87261e4439d83bb1956221cb72877f137f) (q (ReplayFast.packedGroup 6 0x1d2446f88e9102621241178a3105e648941d48a1503060a6c1118a488753087c0ea8a630e9223a4424822f14625bd491281a511ca1e8c482890302e65d8cb9580d70c0e21fa117c21f03aa298c3a488e910921d041b482f92ec614541178a150baa0f7c2e78a6d03925ff4535422f8e9223943d182f90df21b5c9408a712ec60e741178a6f0e4a1b4494f846f14da147c532422f845e29220eac21f07520754221874911d2212428e82f3244a2e542b7958c8a3b2f8c571444383aa0ea410f8b13174e309408882232b7d07561d4821f088614743a488e9109223943d18b8f244a5bd4b9593b303aa0e8436b8c35237630c228ec74911d2212447287a311be469c28e8a1905f24a0437c83d911ea2ed250cc74912c3239440089608a3b04ac28e92252f72075465e451d8a3a2ec24b0c2f30446097a221cc25174e088cadf811519890ea6221874911d221241d4821f2cd22f8c2b7c74911d2212447287a305f24a0437c83d911ea2c8a221c3a9043e65ba1d4c4430da21c941d4839d043e1d041b4929f0da21d2447488490ade1c944b097632976333c28a81c903aa34449f793930c661cecc2f4a058a2a5d8a4b0c51d19c915be3a488e50f46174c17c976325021be428d8d110dae11bc66b44438752087c2b7844318661d2447287a3045e33f417c872b25021be43d08d1711eb1b5cb3c456f8e92237c452856f186230cc316957128aa174c10d841b12c115be3a488e9109208bc687851d83aa52ea221c74911be22dc452862d045e55c4a2a8c2b0436106c2eb8c288753087c1d48ccb0da21c941ce929f043e0eae66485d119890ea6612822f8c5a08a4ab8421f845e110c10f851d0e5a1d0c474884911ba209c47287a3115a237c8d383a90baa0eac17c97790df2290c36b8a7e8a3b1cb43a188e50f4622b450c8a332ef20bd4b528a8d0df2173c39d86d727522a1a10fc443045e087c28e86d10e4a1cb43a188e91092237441388e50f4622b446f91a7075217541d582f92ef21be41ec83df0dae0e840c091e723763b421d5ca5923ce0604a5d43a9942623dc47a94bb140a0be4bb1860701ae0eac1d4856f0df1147650c85d91505110e117821f0e5a1d0c474884911ca1e8c45688df234e1d041b484430a3a0c0c51f82f92ef24ef45ca86f921261b5c56a8a8b332d28fe181874105f24ef48498ad50d2a16b228ec443045e087c368851d0e5a1d0c474884911ba209c47287a3115a237c8d3874106d20be4bbc8b950df21b5c51f846f2b7a59e4502446f8d2a50ccb4890cd277a11bc9024a3f961a48cc8f3451d8e820da4396874311ca22b43a082f92ef22da428e85ad1825110e117872d0e86237c8d38443280e6662221cb392bde2bf2117c21f0e5a1d0c474884911ba209c47287a311be469c3a08369045e28fc221830305f25d8c9de86f921261b5c53e84930d4229feb3c96f5140a28ba53ec72d0e8623a4424812b07b20f7c1d1860714f9110e392872d0e8623a442488e5115a237c8d3874106d20e7436897792ec64a7c22185152be629fc28ec6953325110e54484430a3a147c5278df915252a2656b851f153d29fe56b851d155528fe117872d0e86237c8d38a3f14665b1c5264a3f843e1c941ce86d1253e08bc54485d11505281639695732a561e82117c21f0e5a1d0c47287a3115a237c41991a70e820da41178a3f140a0c0c17c9779277a1be484986d7151629fa56ac4930d4129fe3a08a7f1746539c3c48c452da665ea545c72d2bde5b1c3d0967917f128fe10f872d0e862394456874106d228141818a3f2ef21d045c98c5905ea424c84a8a7f8d2a16a251fc72d0e86237c8d3830d2db657bc5e44a05845e087c3928995873a1b4494f422f932a281410f872d0e86239445697792ec61d042d3822f191e324cae890aa940b26543a085a7045e31424cac21f0e5a1d0c474884911be20cc8d389952bde2814b6394bb03aa2fd2502d1e7021a55cc10d839d0da237e451f95972ec652ecb228a7e932b1cb43a188df234e2654b8c96c717912656396874311be469caf791e72ae636442e9810d043636049c987f9a3ee53645aa421f843e1fe4cc0872d0e8623a442488df234e4624a2e82f923ce2e5458549179426176452947f9843e1fe448b872d0e86237c452892f0452515447287a30e820da417c86f90dae1e24396874311d221243a0999b2cc21a7248bc72d0e86237c452892f043e08a4cce421f8ff21cb43a188e50f4622b410f8995122e2adcbbc8add15aa172c5664995843e2a2c3fc872d0e8623a442488e50f4622b446f91a705f25de437c86d7132a281465487892cc12816af796c71bf22fda4cac21f15161cb43a188e9109226541ec83a31a8d2656545872d0e86087c4748849072e0f7cb4181c919ce3e7243fc6dd0adf1b6c8e3421f8e5a1d0c46f88a5125e2a2c3fc88e50f4622b445b886505f25d8cbbc86f90dae087c502856f333d087ebb1851510ca089c10f8995174515be396874311be2294a2a88dd110623943d1874106d221fc0948b090bae15ba584cc8718de4b94af19103097e12dcbca8fd88adf15bc63c4a8b9516462256ac5ed2f952a2e396874311be2294a2a841b125e086c31688b7234e6634af682291899289e15f960505811fe63fc8a8b144e219450985d514b1289e51385d515a92a2e3a083690ff2) (ReplayFast.packedGroup 6 0x1cbc68f520f8e621ccc7374c13ad7a62e453c8c13158d345e90d8d1700ad4816350954ca3c30bd41025195878605aa8c4c78b018a031c1e19258932b48444ca4fdd8f121b9cc01974f237609bc7ee50f996d21b645b550ddacee138a296c52d1dc5435ea3e84e4a1573c6c32f508b803e02527ebc1291fad422690486f2a0d302dc02d50638eca548432f806f06f9406e285877ca0131b1435f86ed27ad3f7e39e8357247a1e027abd90308124b0277acef51eae003a7eec5f307a53f6688b82410efd3efe0dc8780891b1d7c246862485f709f417d80c501921bb40988784891b12343114fa38042007c37686eb04fa12cc3624fa1af2a1e027cec16f037e07043c04f6f8bee5f0a7a1d8251edd3c6e2069500986b30d41c54ed78e561ca47334ed1ad36172c2eb8e189d5743e48ca935c9ce7106c28a853a9cc764146cb4ae595ca17645de4e239c4617642e78bf29c8b5dec83d85ed153e0f3c9aa870a9b0b56cc6c290fe9c8751c46c047e3834203dc0ab87e303fd388e57685cb15dd386e2f6956717ba61445e14e158ba2358a705cd2b0ba2349a702c5d71a9d37be365929e9b5b606c73985cb1c85361613081511f7d352e2e58be6809b106c7fb4045809a0114667468bab161a2a6a3d02f01952a761c481bf071d270654a89c11539345e29886269a1f629c0f686269a0b3c842714cf58b9617645b74ce5a406026405c882e99c7058c2a684b10b8d2c5e7298b171aad1f663208f1b195105363ec814c944b289467190dd08ca4362671c46708c6439a192c32505712c265848b6d9c7e173c5b6444d889a2a4a5d8c6cb25e22ec435f4cd7ad7a0bdc5484ccf8a561b2c2734ccd8baa3852665d5390bb2172c5114cc99fba5acc3544ca989524bc2647c4530c761d5a643c2b705821b34cda4c799fce11847f54c678d4630a262cc41f08422f92614c5ad18510b3616a82cd21153146313862301da140c29b4003a14e402484490d71f62000c7a14c4d9d563e8c7d04c45805610f261ed7ff199930d6abb83529853560c8664c25b0f64bd4c0e4c1384ca4f22603c1551e424b025f1d06920c611848364bb5a2a219cc9b34bb185ca09f25d3d0271e220a348264b9fa15a3f7c196905c8cef19dc95041ef817603140f7429d853a5a4a5c7c0c902612e065238585180d2dde281862296b703b49894b41a5864f7cb254b1fa29a5e54aa14b1784ca2ff2584c5d92f812b8e16f86f28aeb2b8c6ef8dd30aea37ba571cae32b4a15dc7314ae3ab1e39121acd7c706b122864508ed6916b15e42c788b495bb1cf4c0c4ad7acce1d1256ac5d30b9a176c5bb4abbb07645747054ab995da176c5f24a37947a173451b4aaba0f61cf455585ed27521c2c28584b5103e00ac0b54ab5977e172c5de4aad955a2c1c2e58b02955b17642e78c8095570f24bbd4a9f8e7a4ea2549cb390b9e363a547d7131c72173c5b34a75a44a0bcc1118a74951b173c2e68b5a95170c54a3f97ac951347dc5aa82d933692a0e8fb9445299219b41048071009e1024c228fbb2dd2580a53fcce3162e173458e4a7db1b22b8a2a3c547327529ce5d585d1176129c658f85cf1a0929be0d291c694db47ec65d4a67b37e62d2532d6f92d9d298e70d96a2948b38142eb85d11c45290e038806d057d28fe01084ba889b17642264a33a9ca2372518c41f2f6928ae5158d810ba63642515c5d10bae3612514c7893295287e319997e8c636654bc5863094334d7c7ee935705a25b4250ac3a32401265673885cf1701160ebe4858f0b0631fa482cd310b06352a481cad1173123d63a086a090ff17442eb8be88f332e642e88b9e8b27174c6a0456fad8632822a9cc3d0ba2310a2a5c3a32b6605d44d5451d98ce2bfa226c5cb16790cde19b844c88df17b4af141d58d9e4afcc60401980322b1c0ea401983aa1d0453381d500321d04b5e972708871cb47a3433591be469cb63422fb21a2f92087c5d52dc5006611781d5066a5c9c396874511ca22b446f91a70e820c344e891e704360064a2e86d1021e605455196912ef22ae2087c7412a76287cb4885532a2a28a200cc72d0e8a237c8d391e713a200dc46e8827061a619c45b862d26be4f44110846f0bb2234c08785db0b9e100c3cc80190a9621542c18424866b08bc0ea85870b261cb463f8b61061a4f02117c1d52e4e075411783350e5a1d1446f91a723ce05cc186957311ba209cc33846f0a3a1c944ca84428a3b156c55b446f806e1d1446f88b70c5a4d7c9e8822111a603d420191e12495110e2218a530b162962221c72d0e8a23a442488df234e1d048f38df91186156c2e98ab4866b075411797270e5a1d14474884911ba209c46f91a7061a55cc8f3814502920cd412c83de845f517c0eac1d5045e29cc0a58cf5022a60a4689422f83aa1cb43a188df234e08bc2378443148911be0ea822f151e11bc515872d0e86237c8d38abb302a052a237c14b15761cb43a188e91092237c8d38df90bae2ab2117c72d0e86237c8d381d5045e052c90791e6845f08bc396874311be469c0ea814b2d8e65da117c1d502960e74117872d0e8623a442488df234e07546fc95ef08de1c94368929f1c0911be396874311be469caf781d5043e392a221d6c702950ea6367842d2d1108be0ea872d0e86237c8d3814b2bde365a10fc2292ae5075610f81d514c6))) (q (q (ReplayFast.packedGroup 6 0x1ca426093b3172e2eec5f29331146d339607f82890f125e5c3928b5b05c241ec5a9874911be22dcbbd8ce507420724a378e630bae36246928bc722c6361a7abc7890efa4ca43124ce5953e5decbfe83cf26512d1618a96b507150b6e5a282da95570dac18190c480fb034c03e44338b522aaa170c28901fe2d6c3a0954d0d421cf431a8155322e55343928487090610ac219836b15ba2d3cbd698dd05c23d5a5bbcb770c4d2d4e39e83150792521cc6a955329a92aae350836b2199253639e83950792421ca2948f5955658ea144d63b16b60a2455543bd8d7e16e43c24289ac760554aa68b5b2b1e121c39e9819021503fe5ad8b53077a504c1cd82890c66591434a8ecf0e7e256447a812b01fe090410c891f08561c94bd68ff1288103fe215873f0c660e6c392891f2f7e5eb407f8ff12eb63394a20958d04960d7247ad64508563b3c319839b0e4a07a4492910b2f7d0a265ad83bf05122d4c5ad894d05fa1e2c47a494d85121b44a09839b0e4a0b043c5819307ed0a265ad83bf16a62d6c4a6941307362d4c5ad87411d2e1e2ca02972107ee06ec2cc85f919ce1d2491e88df11ca63548d388b70f460c2cb1b8a451c065b6c191924305110f463c594052e420f442fc5413ac762d4c5ad8aab9556042a1dec74115461c94a5f83bca5cb5c8439e963f02b6624486a43bd96b60ef4902d07505be46ba8bfc39b312604aa879d7d5214f5fe47d14abb8b52189a4e2c1e907365e324a6c78b077e1cf483a82df316523d639e93f8877b2d4c5ad8725077a18cc47a839b129a1b4415c82c110760234205c73f2c3210e420584072c3e562cc588690929b0ef447a8b5b0e821e2c1df9075280a5c8470e8e970ad651b42d681df2abe4d440658f0d138a253247ad63b077a1d043c897fb2cea23d42d481fb0c4d086618b8218918b1cfc8bb8281222e519406488c494bf5fec32f4661948a36fc70184c115750ef61de87410b5a14cc35097fb2b7e297c5128dbe86a75d1c91e8352877b2d6c3a08661124a3a5c1de85a9265649bc8c34fa383d2661c8bf46618e822d6cbfd866102423e8c368879116a61c9435095bf0e361c54a3285a91f6248847868a109f471d943c883b507ee23d60f5805e8cc35fec47a866096a72d4c1cd86c90e4a1e2c3b34b5396a658ea603c791077e41d4b90907b31e24c4a5a9c6c90e4a22043c88155322e55345ad8fa307260efc83a972120f65dec60386ed090e2d4a7d1c6c90e4a449a780c3bf0e7a16225adcb5b0ff62d6c2a38f01240a00643c8839b0e8250541a646738c6a19cc8794289a5024f2426082889e8f0984c0e4c258906121c30f4b5b96b6309439286d122be00626a5c6d10e4a457a612c7412a9a3094ade90a696b72d6cacb8b5b1e02481400c94130e5a3d1c3968d4b0ae6461c28a87453152237c46e82ed234e209c74b83a121820964ab94d4b9a965e7c7d14d4bb21a352a5add4130e5a3d1c5ad887f90fe4b925adc7411e02481400c834d87362d6c2f6834cac0b352c5f24c1797f6174460b54139e02481400c94132c6e1b443928e20a82758dc90280191e020e6ca09834d0bda5a02a09cf010e825a045adc1e92ffa2d6c7a6520582aa56f4bfd4fa3ac0a2f92780d9251f465cf4396830d0e8a237c8d3963b0f223c0490285db2db6505c5f252059e023e8cb1d87910e5a1d1446f91a70e4a48141cc94129e0358ec396874511be469cb9e830d1f46605439285d72db63c0457552f5a2061b9c39d969f2752522255ccab90bb24bd2b22c6952ce95856396874511ca1e8cb624445888a2082b02c72d28365b1a144c28917d1429e85386a08d830e5413a86c089fb12ac79b87d304e600bc15185c7254a041c27e55f38be6032aaf7d8cb00923b62ac7c8f52a993e8e00c8fa32a9a3094853520596062bb4b638b189f470064aa6815509161d049028018980f1b240aa86352c3245c4ac786ed1f4609f46034b45a7e609245a246738ce644a49b355eda7e65d4aadfc6a10cb956f6aa6848b02a932560d88c94ab4b176c596558fb03a4d9c13e80c929115636a6a9577247a031c25a85c4aae34bf42df866caacf3b443159682aa93149427355478fee07ec270552ba37a54aa17dc0b701820c1cca7428385f60a0a6bbc07100da02dc0609930971f445c14082411aee03145c74d179a2e21f21e8c73d018a0f449fc553b8dce6072a9cd917262554ae3b287f72a9154863059677079e550aa72c48b09cd51c63fb927d0579488691095470c4d517e021913b311550de28285030f0542f6a1a90bc8f5318ec3d452f595da175c5754bd185f22f42853c6350d921cec37392f50f5124be2d186a1214d227e44f892ea7cb09e406553c1885a07529aad17b01954c4e37686eb01954b965fa85d317c9490e2e99858869b24940f4878b12ee0d342988529187a4a2474b87830dda0c12229c73b0dce5d3c3bf845324851d5e2f887150ef23a5c1ad830900421d5a10ac215214538763c583c11a391e9e39683130f4d126624c92e497a30bd45e84b5f9c3a2dfc2e68b5e9c3b176c2e78e1ca6132ff42ec8af6a5eb60749b3869530f666ca229c6e70c76114a5dac6951769114e229850927ca575a647c451191d4b96a2386b32ef14966c5e96672ef1484625598650b8a1c6c3b78f36a41f5d940aa4c2986d230a2397d20f1a06) (ReplayFast.packedGroup 6 0x144485948d99da631a22cdc3990b351a3639d868c916302dcc78437f8e4a0dfa453c48b1b3920761df98fa8f6b4adcb1f4757924a229a37dc9251a7d10e6c43987887f707043da43e582e6285a1a6c17313f90c9618b9580863f068476f431b98b2516a0a0c141064a03fc5a9834d063e0bfc83a82df0e824b941cd940507ca0fec2cc831a87f75c84492907b2e150f962fb891f32710c7e83a86e705be50143a083050daa49148bf80df07ca41d4373878b077e5dec88c831f0b4e166433a8ebc869b050483a832505be5c845a9839b15c60d3436683fb2eee077c9a88071057d0fee83a82df0f160efcb909405281222140e088b1242e06521f2cfa322c10d360a09205064b03fc5a98141077e1e2ca36940520ea15ac0ef955f2e4264fc98980cb05d20c943fb82b6864b0efc74b86d52b2e0c7e1df878b19ce446438998fa828303fc5a9831f064a0eec1a693d50e8205041fd83e50ef60f0c47c86fb2b2d0fee1f282ff0ef61ddc1e1839b02e60f542d7942b11b2028434684e90d3a434480e90c9034e18042f29630869b0c940a08777063e2d4c1cd878b0e82504421c86ef06ce166a16ac39b0f160fea0a0cb53063e0c941dd8141069a4f5440e82d50eae23661e1839b2ffe01bc03698c93255207607f8b53063e0c941dd8141069a0f941e187410d3a3aecacb8fa3056238823abd1032b2d0d363a08b5302823d34acb42d5873607949f580873192067407d97d482830c941dd83c107860c7c07f8b5307361e2c3a0834d19ce05043ab82ff27aa0b549c085f52ffe01bc9a542d5a7aa0f9414381730d3a0b9c47c8fc5203a3aec820905f21a63f84c04911905aa068c27482a1056241fc79780690066033c923475796a60c941dd83c1063e0e6c3c5941108721cec9c085f52ffe4fac87680870ec254c46434439864a0b9c3a080ff0d3a0d9c7fa43fb86ce0fea1a6c6cd27d6457ca01870d281d0c963a08b53063e1e2c26582fd064a0d3421c88bf2b2d10e61cd878b087247e437785f7123e221221cc6f33166142c2888a06869b1d043c58b5309960c7c17e8439069a565a21cc78b0efe1c5c3c185f70bea5fd4442434d924a10e2192c31f0e822d4c3c584cb05fe0e6c5ae832511f24c4c0ef8520864b1b343c5877f0e1a446218fcb53063e0d34192881d07860eec3bd95971f461d5c4bb481d87361e2c3a084cb27ea4934571873b11b10d3618f80ff16a61e2c3a097b7064a1b5488c881d17421dec1a6840a97431e2c36a9119103a1c341cd874111b30d9c2c4432581fe2d4c18f87410dce1bb4192836711b10d361b386fa864b1d04376839b0f16132c18281e50a410c7e19295970e8203fc5a98325069a1b5418f845387361e2c265877f248a4934386929f28450d3619280ff16a61e2c3a0834d07820eec18f836717425e6c22986a2974303fc3a088d985ce1a748d78ff4863f0eecca083c31f461d5c4bb85f106ce564c18f475781c24dfc4e2801d2fa90d361cd878b09961dfc3c19245249a1c342fc88d91f461d5c94f432581fe2d4c3c583250daa446438693a908150c9607f8b530e820d3466b8325077665041e083a10f160e6c3a08ba130261d1446f91a72c2e04341b38c330ef2503c0f2978101be0fea619cc7702a230ca66bc74101fe2d4c3c584cb0efe1e0c39d869d2ab20d9cbca90412c662eca63bd63d2bbd30ce3a288df302e655a609d8f1019510e61cc878b0f0617c42f9980908712fa613a8ff320512d4e5a9973c97432e8463b8ca118660bd4b0a4be58af243ea5ddc6e723752d76366951f1db24fac036808d16560edcc4e871d252e057c9b74b5b924a12b46a34b5381fe21945ae4b2b84ea425c92f95e70a1642fa4a6c6a31d75241638188c7234e5b6a47ac2f505351a46432973c8cc33da411382291f91132e1cd843986ce0fca205ce1f064b2194b1b431f938a0edc87942b985d60fda144c31f28f903fe144863306aa20ec07f86d12d222d6c39284cb064a0ae41ce88f4864b1b44b488633107658648b8969f00863c8215cd6190e7e289c024840b08720c9415c8407010e0c1c934824d0d2118e648285792f3916b66a085d91655132e144863306aa20ec368969122e22d6c39f8725062a4c0c0248ed909960c5439f86330e4a42aa265d68b11e90d5614484cb23921d0407f836b051216b45ad873f0c665fec32f875d0eca52e42d4835511ea373483d910310fa3afa2d6c6c902aa4bd437385ad0a66560c55544cb8d2a591407f874106060dac84a8cd70e820dac34a8489219913062e68dfa86ab1d2446f91a706061d042d1963706aa0be456897632132490c2658be886ab2f34bdc8e0a85c36434b0242db872e514a144c2890e820b842cc4289851213041ce86d101fe2d6c3a0894d0e7a19840aa883b05b61c7431c836b17760d52330c74101fe0b84330848b16a52eee1e797cf057e0ae40438306929b130407f8b5b0e820dac4a64b5386d6664a260c0ff05c22d4c2608bbb309d13063a488df11ca22dc3d18a451c06130472193b330b52eee5228e0305ea4a025a9d5bd0cc3563c17087412b061d2446f88e5116e22b43d1866094c74584aaf4a378e5248c2170c28905c21e24bcb8b5b20f61c943a08a3716a6304a51bc2890f125e5c1708b5b20f603fc392874911be239445b87a316a63394be98a631da2)) (q (ReplayFast.packedGroup 6 0x664137827325fa03ec18384e328f6139a240c48109064332330c275311e281c9f397328b4f1a8c61441ff8cc20b5400c86cb0b4e12acb4f82d50e821d2446f88330c8e08e41b1801901661a748208f690ba220240ff89ff1731289eafb8d8e93ff23a442488e50f46313ca768c8290131b2c1cb88092c861d5a0ffd8d905aa2f3400c86a5016605cc32389ff0ba2656c0ff8bc093ff0b5400c8bbd1b0a5932404c1632421169eb4a98d90ca512b638b84ac8a9717d4c0243b7955e406a16ac0b30a960e6c3a08647076e1e2c16a86d3119a500cadb87130d1a169c4ff86918da6500c1cd878b2b6e2334389868d22f2447c0499393314a03ec3488a2707ed1a46bea8f370ef64a92346c78b07360eecb53967b2dca594c3bf45a787361e2c36995b72806074479585a683a351140e891f68b4f0e6c36980932726629407d880885ab02cc16a86470a960edc348874106ce319c1cd891f03ca077c2d390cd0d3a1cec70e868d1e56149486245218a1a143c3c142d5816614843a082d495c317d437793808cc3191c2bf971f0cc22742560c19d153b03ecbc945218a42039498e4a7db1b2089c668452181660e6c3a0878b0a41289eadb87810efe070416f927126b220ba50cc69d1d7527fe1cd891f03be0d9c63389c505fa602429284a50cd927163698093288a47dc139826f047a10c4aa448c39656623a405d44523ee08249a14809afd2048c00f8a268a5b12ac36580892f02513429684e28eaf12ac86746918e823eb4c6c971e88a712ac0ae85c4876f02cc2a581e908a6024c3698f230a8262943ab860b03821a445c283b71f45114e059874108a619143c985ed0be217cc7d18089251222fa229c9250f220e6c365916522361c345ee87570be217cc22980890a5e46b4a9699872f25114e944931308a51e4e49281e90f220e6c4bb8c9d1a72149c61e4757924a25dc64e85271ecd1a460f48093314a07043698925323a16f4a228e9705c643722a5c1410436152c34894c12e3d1a463a488df234e050410d8691114a402a348d6370a9702cc323817902821d042a545418a820bf43ab45dd805a56e22a5c1e907360d9cbf482ad23c5150e3a08dff118515060f4892526563a5c68597e522f9107698995e681eb03d47dd4419856a5fa2201c419071d08c64e290a7105d074610490a282f308e40a040b38d2202cc00c823102f207442a0872d0e8a63644e8821b083a34fc47287a311be22943658e1b0956100cb4f841b1fee175460a45418e5a1d14c6c89d111be239410d88a50f46107469f86cb0956100cb4f841b1fee2bd20e8c1d102f208c439680b300321a443a2927f11be20cc2a185410a96648a2a1c72d0e8a237c419927f022e386c59f854b0baa353a0e8c2310166006434881d12cfe05e405998d900321a94118869103a215042fd992303ff1cb43a288dd104e237c419927f0746603487f87a713561e840ff814301aa202c3f7933c8a8302cc22641d18e5a1d1446f88331c362cfc6c28b3082f308c439680b30e8a1a4400c817903a22ab447287a311be22943658e1b09565a7c201841b1fee1754651440389561b2c29d944d2fee145407086f70dae43bca3586c30bea4f920e8c17904621cb4059874511d2212447287a30d22006457e8aad0d96386c25584392d3e2b840e891011ce6516a0bcc0b30462006434884030e5a1d1446f88330a82173c6208c53074605e4ad945418e5a1d1446f88331c3617546218d8518a91076365839504ea3b64048808b140e01b4b829733153a4f3498984a50d8508c672d80b30d22006470d96688443605459e40f584f65cca059cd4701ea1e4c2ee89ff016618b4cb5872d250902ce143836d0c5a1a4425e96690e5a0c343a2911327a2237c46e82310442107445b88d3104e4d7c2a0854330ce1e5c50c880910d6126c05984f724521aaa2eec7931a8e17744ffd5ab0f2703d41c986910f220eec443971513fe03d44438bb70f2527fe79196e51a3217cc2f88c128f2703d44438aac81eb351c3c9979101ea59a23c9d5ab01eb219407a83990d221e448878f230da6500ca428aac8807351c3168afa81eb351c07a84030bbb1774c6c85d50bb22fd22eeca7d061a5e1c57885d115d9100ead580f591f2351c3168691097a191c2ee98d917421d244ff8e2311be239446e8231044217b457288a5106622b44138c9d1a726644a6b8ac1061e558ca2a872d0806155c07a8bf130ce1e4c8ae8bf88bbb1e4434888f91a8e18b4352864717421d2455688df0bda22dc64e8d3923121c2c24b84a30bba1aa257dd72315f62be45818b0506262f926a3c8651a8d0ede369941f11021c4c38783b69a8f052cad58d470d21213e3c8839322ca1c3438986cb077645b4c1b967b2dca1dfc0e093270d7659dc0f590dd09be213c1fb4d479c362ab258ed1a7043d10e625587f3212e1c6c21c43b784ea4d94c4e93a3076d29c653885d50b922c7269fcbb715593396015816c99af086ca604ca995a2302a586c315161931a63c48ba3a0f61cf4989877d290e17c4bb04b0da6ca4694a8f41d1961a2e8c0e88ca298b35ef47ee4aa595a22e724e0caa5138130ce0738536976f63647114ba1a3ea2b7cc6c972696bb1e245db4b5995aa2d6210cc63f04312a6e31d8a9a951b17245464a178f22658a20bc50b082d281e3208ca893fb) (ReplayFast.packedGroup 6 0x17545a495832b9a174c10d8b551b750f7e631830f060211a46f086330e76575c3448f0722a2115420392bf043647ecae68821234e15cc3d188430dfe0f7c6e495830a2a072462388b4a36b318c39d83010c660f542348de1003216ec69986d10e4a0984ac595d70d1245448da92a108aa5dac1a494f3080e1e1406292bf0262086c2e38151042546d618086330e760f542348de1003216ecac595d70da20324853850d22060a149c08dd904121d7c2ea82c101fe024c5a445bb86021c941ca83152bba5b2c39085bb235f375c2e58dc8a34b0c0431987250e76377c631828722fe34cc18a95dd223e1c848bb91819e0e5daa8bfc22322fb5f8494a97b8a23f514c1e49314a23311a41804bcf85f20bd45e7510ba20641ec6e680caa0d3006c8345105846a08cc0174c3198621744615434385d20d0c92b86750676144a87dc05500d613cc3dd4d9fa1f6067262bcd9f18ae088c5e750fb833203ecc3950f38f1e15aa453c8a7286543be3498958a1db2fdc1118c84a19f0b5400c507980da01cc2714e439d020914686404b808e012c00e98eb22d6480cc1f91d491870e543c583bb11862fa23abc2652fc24dccae146b5901212ac9908e4289031e2435a4167872e1b2c255875731a6059c388871b0c22120268acd150ba233da7dec6cf2b51281e1ca8725087218d4bf182752b36281cb99970526de3ef48829568a0e70e6c80ac79110712bee37b8afb0d5126f64de84549f8f41e47e3856920e5404e2299734913b5de444e91e6a0230e0c9d64fcf8f9a215c2b484f932c253f27e6d6df041904f609e813f003a49b27e5c1b90376582277fc2f517913b9677f8fcd1f9e3b942c08fca9dff051c77f44138826641a77fd0151dfe40442c09012a18b136c31350bf8c1e60f42e150b385e65b32855c6e70f511b1e363915121ed429e0649248a13351f4b11508980be07ec071987ea10f61ecaac82b6988b0074622507fa8fa12ca80dc2dd0d0d402e02f8ff981ce60c27fac2dd23193f7e07593dc9fbb0b9cb2a918c9f93141477b445988b6116405e8f589f374b0c9ef877c9f2f146ccb94f5b8e7a0efc1a994049e0f14449034efba0aa13e482e47559f363e5c2308f9886671a4c3aa42a78ae60ccc2cc4249862e08cc04582a701960924b814ef7a112592a030c06114493bd677a8ef708c23c1c7fc8f071df63d6a7d6d7c72f5646327c6d3f32f8e0e22668ccd107e93d36a4884e09e5f175c7284f218e4a18d4acd84fc9da31c8c7684edf8cc25322768c78722393afe25597b09a931cf46a44eaba58661b422c84110b81137ec3698ad2366137a6a4d81912ae5ff25f7cc7d1a92389c5f78e29061e602a739c5d91c99398e3648e209c871b3c31a815509564022701c74311ca1e8c7554dff84960a8a6fdc39b1e0136ce36b8d9d8c6a3cda6c4c7a32e39094613b82f72d29084612896df0421361e21684352f5924beac1892e9a9f0e54b654d478836513269fce530ba23a3a671cbfd022e2bda668d25307e5333620c8c86994f1b9c6f44c67845263e2621c5152efd31061cc8f0095e336542e88dae951b2a345fa85d915e130a611382290f31304e114822717392f9698691b511960d5c062813a97bb003cc12828f1f192ede1138229145d2e8601483171fbd2d66c3292a526460704cac8356967b53548c0813a91370c541da889b2c7d12e6a3e84b896575c842fc9404960717dca024afd8b963a022f5c5eb09461c2a57dc515092e4a4257ac0bb0d96386c04484ab21b912a6254932095cb329c2e88c8a95ab36642e88db2954f0c5454e83952cf60f249fc45a78e7a169a54ec31507924d92513cad5144d19be2e88a588a7712ac29d944d1762007c3374a8d8ba24eea513cb59151a3332449c73d0792224a13bc277144d27fe6cb85d11b610abe36982af16a5271607384e692af41ec39e952090171c4c88e4431812210c40e7443d8842107c6c040278036009c21e97f68c3b5fd4c8f80ca8b4f0f244ab44a5876a255a17dc071284107d6021843c811f0b5400c86cb01661d0432381f50b4e0e7404982fb0906023c29586a332ce18749c9819931d603ec94b96ef1015023e241839d05f61b2ca64866d011e12942549555252e024c1ce86cb2cfa5fa40f089992fba2712047c08f2b4d169e2d3864717411986049839d27262a740cc461b811e56822d3c1f505aa006436580b30e82191c2d3839d01260bec241861b2afe44741b48ae50a562a9c33694490862555425597e92426198230dc0b305aa00642d38483073a0bec04981f50c8e27fc30d86190c1e447caaa85dd299219b490992a52cfa10c425286618cc2480a4ffc093073a5fa22d3c5a713fd2b963a086470d4643324ffc74105aa0da40fa80190d96191c86686a30a561fdca7245a783ea0b5400c874113fe169c2d4861b06d2124c75d952b22c927fe3a0970903e9169e3a085a92a56191c11c845f0e820b541b4830303ea006436584bd092617ec84a8ebb203a432482080d50ece183486884ef0a4621cc3d694f10fee3cba2bfc27316a9120636584e30d7e4bc4044955e83ff338c3ec41f585aa006405987410c8e07fc241821b0b4e07d4b8f89d10afd07d6049836503ea12aca2684810cd907d6241955501260e74bf492130336480c0ad81f5311d120e049839d0d961fe45aa91f72726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386c71348359d1a17545c598f3094b17247404445a72a0ed49f984a486e332c43c8839b0e4a459474a96d31ad60c3c0b3883523065b6a0b3c30f04ca611c1b8815107421112022c1e90d22059c02281230fee661a0b3c39b0f2220e4748965702ce1f6472891651bee3b8c21082391d51059e728816715f92ac66588e9705da07a43c8839b033a4e4c03a8c21107239447489657053620548c18ab10651386eb6986451d210ac674b82b11961111674b82b183d20e6c0cb810d0332037c03a91df05da1e441588c21013220e4748822d088a0ca2158ce9703d20e6c0cc8791055a0ac4bcb8e910d3a08a47578e209bf704543274df9a8ba023c5164de18f1a187a6efcdcb18ca045c5a54ddd8b42370a30ece1b0bda1b4c3c487110ec61c342e193a90f0206fc175861d2cee022cac397fd01d20af26edc5bd30a931e663c8fee9bb30cac094845f08b261c47f587511fd12f765ee8f429b9330d40954dbf8b6a61326ddc79107c618926b9c0a10a221892252ca33094934ce11c8c1f1d5d30d61c9939504f60c54c208f8d076a30d439e8a32995b63ac11b4c35876a0e4c18a8c3486b70d6c07684e2983f307c65682291749334e92295b4983f32b460f4c638e824f0407f4bd787362d26392878b25352a5e395818094eb10d40aa914286671cdc19946c18da218d4a59827502aa1b043e995ee91db0c3412288ed2d8d26e631986930e6e5b648db80c905d21154ae249b786be37ea1efd38f04b21be20c0cc63030235cc4db8cd3077e1cf41ef89b91a6628cc86a49b987be37740c08d73136e334c4dc835f1bc22a5c39493311b9126e60c08d73136e334c83a86d7137231045eb88b5916a5ee2519c3931b1126de51989b717ad28ce0c08d730f1628cca0b8dda94cf086c0a049b787be37744dac2f5048a5894b63497f84ca51848ff44cf85e645fa0c0c97f099e377c1ef8ddd03022f5c17b92811bc21e1c39a86d90c5e4aac37c8cd3118e233c18a83c9102621249fc8a751b7659ea4bfc18117ae133c6ec46e180325b249e441819466376c36884cf1bbe0f7c6ee86d90e4a0be494086f91bc2231c467878712fe469c4248b49297606044e591ff1a65133e5198ddb07be377426786e11bc21ca43a288df11ca469c3d1972b17ae1a84aa6821b13a247ec6698a9d1a651b8617c86e104c2133c4da8bd704465cac46388cf1026469c42496c723f629d46698d3305b62d224dac78712fe2d244da8d331caa2a5a4daca331bb61b24418c72513951b8626782f91d8a1b845eb897f05f220c24bfca331bb63b448e78dbe90632d245ca8a968dc3133c11190fd1032233cb9544cf9466376c364872507be37744db89b50dae607413086e10dbe20c45eb82f7099e37843c3918d07420f64421876710660dec95c8d32899f0bdc39487450f4262a446f88e511d2204c3d18849052e53b491280cf099e299a418ca331bb65f8c6998a331bb6607413083df1bba20c41d0918d1bc21a84b24954d11be086c4bf483190624ae26ddc3971691362618a95ed168928ce323830087bf0f7c18048b59b122082289d33930ed0f7e1ef86d70a26318c51986931bc224145eb8dbb118e232445b88e10e8a1c043738ddf0d56098445a8d33072a514a45aca330d2637846dd88c911c21d241ef86d70e4a318c4828bd70da222d48ff855b1b9136ee1ef86d70df20f7c36b8c6314661a4c6f0890517ae0be46a58d72916b20843d186f905f222d2482d1e1120a5c72519cdbb146537666ef8d331baf0bd48bf4dbb8a261cfc31987251372217cc9684352db25efc6e4824b054636ea3d4c73f0c66217cc9684352db2617476345138f522f5c6ec8dd71bc237e46b98c630446334cb638821102e1e9413087370f1e1d4c17a863307be1bbc3738ddf22fe34ccc1b85132dae4d248d8865c9bf32f5c17a873719a60f7c1ea8c63322a088cb6396bf1042469c699881710861b9c0958a751691375e3d48bd707be1b5c6eb4dd98f522f5c1ef86d70d2637846ebd89723c11ea666987a90d263784c5e88df234e375c10d957318c5375e66987a90d263784c5e88e91092237c8d386d10e4a03fc6318dc9302a2d246fc88b5a2be35ca3d4c6d119a618cc1ef89590cb25fb410d8c6313a2378439b96d529490f7e88c8de118c622d45eb83df31b2376a1efcc63116a2f5c1ef86c9303a09846eb873f0f52090c11182f50f4a5eec3ff88149baf318c45a8bd719a60cd488c8de1317a334a45ac3df1bae1cec45a4dd787be1b3418098111a66318c39f87a90486375c10d91fb10422004c20825b05f235ca6ebd1191bc20f7c31d80ff1e6e46ba6ddc5cb1bad311e11487a5102a460c44696db0e0e1ab2519cdbb0bae372245ac6cd300661ec3d445bbb11a03fa1efc3df1ae641d41ef8d730b760c0439d878b2bb61c94aef877f0a1a0eec4de45bb99a60f7c6b98c6304860c0439d878b08d21dfc6f083a1146662f21efc2f907aa26e4180873b0c6611a46f08019234a2f5c2dd83df116a638462385f1275241ec6e68dd72e16173c5a44c479bc237642ea8b492b065d8c2e985150cda36ea45ac30108d2378439d95e30f0a37641d0950d0c0a180c93043df8e760c042348de107be578c3c283a12b0654321efc30107aa11a46f08019274a46d4631873b0c6616ec699830f0da20f7c1a391bb1bb2) (q (ReplayFast.packedGroup 6 0x1b5c8c087848e9707c4ad5873d2c761da436787250f36043cb3f87bf0cbe2dac3a58a8d120a375c36b8b31062a5b2ccba95dc8e971c94119959b1516287a397c79b2c7659fc5b486a1250210bc3df8b6a840f2cfc0f8879b2cfe58ec1d8960b0e4a1b3c3b4873d05f2186c32d992d086a361c217834b0466081ca528303125d186e31a863316d64a045b443b183e21e6c43295aa83e3043cb1d87230762582c0f89439167e0be43c387670da630a41aec239060640ea0f8c3b12c161c8c087963b03e21d3c1af91652b562cfc5b595c705f25e920f8c35d0762582c30d889b03e256aa30dca8d05ea0ec4b05822709530c0c11c903086bb1c8c087963b0da60d721d8c723021e58ec367835d8f0e1d9a115c6cf0e721c8ca7795d10c6610d46c387210696081c659410fab56043c17c822a849309242e885d916e109265b085d51c59043e1d88a8d0456186c10d82292c161cbc42483d9074259fc3af873d0f0217dc2fa94870dae58ec1ca947f021e2da43b486f91e42231c5b593f915c622dca2382e505d20adc24b809104925eb401784a902020d72397c61b0452582c087963b2cfe233c37c86d71b3a43e230dc3b1151a0e54598822b0ebe47ec41091a70f46210c39e86c28763043c5b483b1045514ee11182f30c350ec611182f30a76582c1d8861b91921ffc12f453b85e6556c43297a50f350ec6b1d967f27665cac6d98b6a84572cfc1c98b3107322a3430d810f16d208ac1af879b0b32088c51b422b967e41d436b83bf0e7a0e4c5988399151a186c0878b690ebe58ec25e967f0b5e08ac5b584ab16b21c6cbd087d3041e2ec2115c73d061e0cac35282650c5e3f6483e897f0d564ffc0be80f3117222f40d58157230620643f291cb04561fd43d883b101460b2403d8296821f043c59f83990726186c5468b313082375c5b541f196620c3c546963b2cfe08b48fd8821115250b43259787083618a429d8b6a821f1d94b3f963b021e07c45b5410f8e5e1d7c3b2967f021e2a34ad5839516620c3cb1d947f0e7e1d8cace960b2ba218cc199987d0d26566cb6c833b04661da41a5472f8ebe56ac39f963b0f362194b0595d12b061d2447288e90f46212417c86c3a40250c437c41f189565a7a087c28703e208e408785d12b56088c179828707aa0484aca83031ee1043ead581f12c16043c5b293391086231ca7641f18ebe1b0a087d5ab04460a1c1ea8239024207c4ca2810e8d870a1c39f963b2ba21ea434995830f362b443a4461b873656aa2bfcc4f0ba231522b6c36719a114fe2bc858f030114962bb856c8953171ca4e82a2888b1b642404131a772557c098437d8e4a44742229393073a52bc07d837d24262d521bec525088a4e4c1ce94af01f612a403780930e4a0df4882842d29024c84a3e83872baa4eb21bec44527260e74a5780fb095201bc20e91f70afe450c1be883b085a00bc138853e8aff47dc16c839d088a52bc9c980fb0a4a12a420e872502c655c4cda4525888a4e4c1ce94af01f601bc39287170e321c54acd8525141620ec3a5842f0afd166e33692870b8114fe90e882e8a4b14fc2229393073a52bc07d84a900de024c882842d29024c8429295d5105d14962229393073a52bc07d806f220a217c3a582330a7e1c54acd87190e2e1c94136815b0a4a15fe9d586a08a7f1c54acd8719088a4e4c1ce94af01f601bc20e809316aa51141199105243a6684a4092fd203620ba222d277088912a625486352b36645c882857f005d12a621684a8890300646db8d21074635b2222c7f9083b1c944664371906a01166fb841d1d5e1e240228d6b1c3612041b8441d808a35ac1cb8f2f1c4e1e248878e512e862bf2022c0451b6a32c420e84451a3e0e8c29f88348aab086c4248df0888b20d422283a1083a32c40228db50a7f3abc252c4a5021a47fc40d91a723d6210c6f992b8894b024c1ce939303360724b38441d996201146da8c21083a3a44b2b91fb234e210c17b96bf07b2347c1d0844487f71cf4a4387850eba1d7c83886c307f6066220eceaf008a36d461082f7083a0e841d18d1f088b39442e885cb1d1a5dec740441d996201146da83d9108620cc95c826104ca3a5472886350fa62bf2022c04510690ac684b8ff32b1101162528045083a0bf474b8e8d056235ac1368399088a0e32292c6d30a4a186ccd0441d894a0ac46b58045083a031c0ad949724be1c6413a86f325b1107625282b11ad60114507878b110a02f420e93f90e1a28344158e810b9a389a252c2b1077635aa222c16309490ac6728804505621b443928399224e3aa2158c2b106e3111474042b19ca2011429f86cd07320ac450783710f1656dc9f683670b3514fe74882b11d2a3944658853f0e5e18b4c0788a32b8d14fe29f8e6e8a8b1514bcc43718bb22e2a0b3d6c70446208440b88f4808b20d46588df70f220e6c6108a0f1d5e0dc47488ec51042206c40b91eb02ce0114365952d22f201d40448fff156209842aa93132769059e6fb879118423a5470d81671ad53b161b88e910562591c68f4eaf9ca2175c7134e638e4a398a6fbcdf71d193aa62e88e8c888b172c72842b1906a11141df97210e7a37dc746977b20f63a5c1588fa324a2643a6fbc5d11ca111162228835971617647284445986a0ed49ca84450e1a20d43c898f31c423a5c74082a10b9a) (ReplayFast.packedGroup 6 0x129c31841d183a2181420581d5021e63cc2a588cd20ea169438883b101261b4c1cd82ff05fa0fbca5797e902ba166c251992a8a97043c0ea840b0d2218120e8c40b0c0a043c0ea854b03a21a463698691119a500c0f281df0e1e4c4c79b454b83aa102c302841d03e219e416a863083a3102c30286d303aa043c466878b28061c44389870d0a963dbc346980903a11ab6557933f0cd9186e70a8d508c0b043c20581f10c3607543cc886517ae464a2d2c39b123e3c020f8c5a5081607543c78723021e0e6c94d9193105a07c4b438c170f320c3c61497848b4b043c768840b83aa21fc2d287fb021e0e6c205878f282a387c8ad872f14891696087839b08161e3ca0a8e1f22b6291444d85932b4658da205d7370a86237c8d3840b0b2658dc53391fa8817565c08798f305aa1fec70f80ff06b7086c4e8963683ab043c1ad959703aa5a2c1ad85930b4a0d6c2a1840b11bd150eb9b87450e921cac2a1965b0ba638b22b8c19b04c257fa205d1a72e6e58dc8fd821b01fe102a0eac35b2b2e16bc51585a52e6e0754087817300321fec352872d0e8a237c46e8833104e14f42c983a30f4e43fcad9980d0fc626aa29ec16321d10d6e2d281d5021e0e74302835b0ba215c433c8ad50d8633dc57286ad1aae20240b193790a7a394a361c5a50ae20d6c2e881d515aa181457287ff040e0c3c56a86790c0a043c11482f92f0a1d2c729457186b616940ea8605021e024c2b886c304365304b8f87492222233a361c6050ba21b0c4328c4e8d87043c8fb82ed0c0515c608782770ca61586a6085710c050d6e2d281d50c0a0d6c047810f15aa34543618d1515aa19e4302810f073a20240b1937915ca3a3c29ed4af021a502c0e491e70436469c8fb88432bd10d6e2d281d50c0a0d6c29e8e8f0cf2043cb4582072b462b9229ece470cf21814087809310125134103841b0a7a228c6e08ae51cca0dc4187938a8a7b19e47fb8dc106e10d6e2d281d50a7a0d6c69582771b221814087809318aa15846d887f90abe156490c47f9ab3e51542ad8e368ac351346e0841b28b636ba29ec605021e5a2c253c8650ca50d6e2d281d50c0a0d6c432855286b716940ea8605021e024c1ce835b0ca6530410d888486b716940ea873d021e181429e856106b6086cb328ca31b825c7c66e435b8a963dbc369839d16aa47dc13082d924aa120c3fc92fd06b646b4544814b295e129c20d875b192e30dcb8d45618aaa530410d8b5523ee20d416c8e89090666d229ec5a503aa1814432853d021e024cb8f8c830e92237c47288e9114a1e8c42488cf0436239c2b08d7e919f19446a38cdc8c0b043c1be974b233a1814467892f1ac623d4650492f821e0df4b45863091eb043c1be8f550aab0c3c3a492192b9a155447448cf8c0a043c1be919d2e9618c400c8aa11012358c3568ca08c0b043c1be919d2e9618c42e8860500322a844048d510d5a3212302c5d1021e0df48ce974b0c6218148fb82ed119e1d24a8688e9074221249d88d7f1aa2043490c8c84919f3d548ce4605821e0df42e888cf1909180e30286070c06488a302d54b0c0a4982467c21b021e0df48ce86312d1635441878f552b9922165aa883504c204346bf819b2c02210a41ad1ff103647ac187839d16aa47dc13082ed06ee56ec0a881c9295d1ffeb9b8679021e0e740b19379276252bc08683a103920f6c42191a704520ca2361c20715ca1ab61d184a4840f355c2e88d6883ab21fc2d28bcd0d5a464c367861b0f32043cb4a874f03e207542179433040e1ca43a288df234e47ec10d86c283ab1694b4a887f021e1d3c30d8bcd0d5a464c3cc81f1061e5ebcae6821b03aa1b0e103861b10fe483c17c9281182d0756392873b1b8218cc00c876903aa231421a8d8704320d2a356c61b10ca1e6230dcbfd0ba230622d2c6ad021e186c43f874f03e22f3417c85a514e60e8c8cb9201040e210c8d38799043e55cc8c9821b0d9e61f22d2c6ad06062f3430d879905f21b0c10d8c29232621fc367987d040e169434c8eab106a17442be8bf117aa111c3ff483597ea2f6c6008eab088e15dc3ffd08f0fcb1d4484f45a5a9624ba42d246c38e720be4087887f0e9e07c48fd8821234e1e8c42187870d851e6e0b0854f30c91d3e404812a8d5b043c76886ac8e97024c24184ab289a086c336841b18851ab6087839d0e461e1cb6e9415148a387c3168a2b05f25e9435696368e5f5e44b1b45938b2638146a245938ba2164a30dc10f2b2e3b44b4a4571843635e21d8d1f70ae251121bfcd5b2d2d081e60a85d117f107c65de85d11781043ead5810f2cd258ecb3f830d03e2582ca5b979116d237045b541f1821e59a4b3f963b0e4a1b3c103876703e22cfc1cc8393151a2cc44da8dd716d22dac3738d9c83e31c94b3f963b0d9e043cb3482070ece0c3417c81f10f361cd41bf8b31072a2a340b389b5272e01d45b483a1290261f43498d1d0c6657448db96d886ff58ec367810f2cd25afc8cb821b30fa2da2124c7bf06fe10b4790839e83e30be41ea81f0840f043cb34963b2cfe1e2c3c38b3f0f360be40f8c72d003236cc102410f83e21e6c087963b040e56ac4328b492c15081e59f82f9040e2cfc0f8879b2cfe58ec1d8960b0e4a1da430d873d0e5e57443a5842d086a19546c3834b2f7e086410782492b061caca8682050742))) (q (ReplayFast.packedGroup 6 0x1184bfd9052840f10240b484b50876413435286552742409a0f8d4f122d2409a0eac12d20bd07460b981771ff603eca8441cf8ef6414207cc0f91f8105867fd810faaee3f0207acea10ecd012e0f480930cc2073a022c10f03a20a1c025812b01ea154c0e88045061a5b6c02281d102c2043c143804b025603d470582f7065600641038821234e1e8c42183d90742463436b972a81eb012c0f880f503a201141d197c481eb0d6c022804b03a20bdca1298aa809701140ea81d1050e043c025874f044a03d417e855281eb07440ea804b01ea367411286d706ed08960ea804b03a2370402283fb136a0d6a07ac1d500963704022816103a203d418982fd07f65d2ca49835a81eb07540258dc103a20a1c087874f008a0cac1a7861b011e081c1c78552809701140b081d104ee012c1bf83a30449012e0b080450656075408783ab0cf2023c31880f50096607207ac16103a20a1c087804503aa0eac33c82510e5a1b5c102404b84f65b4c31a99170e4a0e5c36595250d7e012cb8280f5005e5a9c9cd876d2efa5bf2025ca7500964fba1d5c7230f0e20b217ec2f70746467c6c24045808a30c4022810f03aa0744143918b0e9e0bf418783ab099e088cb6d8d13104212ac40b8dc10f4a102c130949325822a821d5c04502c20eaa205c04519e6174468843fb82c22bc21d4d1b1269e15421bbc2f30a761be2112d7c50ca507c60f886b106b507c60b089fe808b07540e88287021e08940f88725008a2b943c3882d0ca60d6c2a9876905ee08accbe8dcf029618d435a8d9d0f361f4c6c386d7222a5d7cb1682978e7a60d4b04404583e21c940ea816103a2043c0228787105a0a5c705837f0a761da4115971d069e1b5c36c8d9d08150a5e14b81d503a25ee441087a306ee07946ce437782c2074413b97c52e9a5c7214bc16103a20a5c13b84cf2d810a5e0e8828703aa058418187690d9e08ac11197b91042200440b87a30d62166c17a971d0dfe5eec14d85150cca01d41d493c7270e15d4850867d2296423a115c693045501160ea816103a2043c56a86790d860a5c0228dc1099e34fa14bc1d1044619e4361816115aa074408791fb1042469c40b88b30f46210c17b90fd22c65cac91283d9053609841fd8d3e83e3074414b837703e219e48ce86c3045a530a0f8c723021e07543c3882d071e186c0f881d102c25d2c17b810f23f617a441091a70b4a205c3d1884321fa0a6cb95922507b209841fdc0750dae07241d083fa871f1c8c08781d50f0e20b40b081d1045a4e3c455882523f659b4705437795ca0a5c2b7835b03a207c4b36938e852f0a5ccbe8ae50ade07540e88287021e1c8c3c38b4d0ca60d6c61485531b8239d40a54297894e0a5a1a7c10f03aa07441438dad0e9e152a14bc1d502c20744143810f2e9618c4296874f1b82186c26785a4844b1d0439e81d5097a0744143810f02e60d3c329874f0aa60d6c179837711be239447488130f4621241ec9225074e0e3c1d2821b044a07c42a1814b04ca0a5c03280cf00f61eacb9594ed0db625c43db45439b82483a1c7c8df10260d6c08781d503a20a1c329874f0aa60a4cbf08261029651e45684377ae3e1d221adc1610afd0d3e0ea816103a20a1c087822306b609dc3a78e0b23f62094474834f0e910d6e11182f312c21d1438181ffa4165b6a0eac1d106b65cdcb1b822303fe07543fd435b83a20d6c111963686b758dc0e881611456565c08781ff0ff60d6c2c997c523f60e84410918d0f4607921adc397062a058c9d8838f0742098485941ff83a2058451582f32b2e043cb6396bf255a20842c983a1102e0e5c0b19185071907560b08a2b2b2e0744143810f0e8263642a18e1f11be23a41aa91a71092086c19491fb021a4db42c9416182c207540e8828703fe0b543fd8e1f06b60d520ffc16103a207543a08287021e37242a1859311be469cbdc963683e307441438c291ed2174487641e58dae5c720b0c605021e07c40e882870e9e07545eb878b03fe3874570816111f20b5430d8aa10b4a1cb418982652b961e2c5708e1d106622dcacc83770bee05449aa41618f160e6c58183bf20ea501448f80cb03ca45ec044946d02c216f4bc080a12f261382296ce850ba239220ffc78b17ae07fc36584ab0a5a404c8bc911b0d7e1b14bc4955e8c0b181408781f103a20a1c3a781d503a21c3c3978aa1317a237c8d386910add1cbe83a86d71dae4782387c1d110ca089cb32997c8d23074443297b90c3518165eb810e83ab181457286052c6e043c1cd93890d9e5a1c348860503a2052c38785d103aa3282387c1d519091a4630281f1021e074414396370e9e154a302c1f1021e0e6c0e882870c0a1c9434886c30f1e4e2494d86c90256164a361c1d1050e043cb9b874f040d1a460f8860503a21a44b9b86b11a7e367436b88b48d63375c0e84691821e1c941cd81d10f1e4e2494d86c91bae2912302c4a7233a043c70f96870b4a07c40e882870e9e375c30d45a5ace63a1a296c1e50a59166e74585d11c9d152e6a985d11ac9129e0e8822d26721ff410b441d85ea482a205c10f03a20a1c0958d550ba2359a17eccb70ba232f20f8c1f1021e0e6c17e93890cf10bf6acb810f094e2f5c31841f1ab2e074408786cb0d9e1ac4b60863106fe075617a82272f1d07460f881d10cf207542058605083a) (q (ReplayFast.packedGroup 6 0xd4892905324961f0c3e698b722464152103c0d524cd080e8a990372495043e2b4810e805b0e1414098b10ee20e7400f802d282a10fa0e8c1d1080e03dc8d9910308a907460e881f7800211f402f41dba9223c420e8d05320b2416c23380051f02157401a83131529068e30682b482ef0004cbc40df897a135406f852282d3068c99e8567002a1fa20acc473257904d68929052825f449482c412d8586032a00ac8570f9a112400a812e823f3ed42704035806a416408ec0db000d040e82c80fda922036e248905e806b1fdc01a407f890e417a01ac03520a6000415d40359e22417c000805f092611fc82d858120a900ce00092ed237a414c7fd8f8102ea48f482e800708be123c23e90591df6035c30080f900171fdc78840078002017a002d1d900030dfc002905d01c6403407390590c0213bc09680cd00ca002c291887310e221dc3d687ef000e58c403d800100660f84813927d209e0bbc03f4007806a3e04071900d000e02e40b9817703ed002e0739059099a002c829403581ce4164002905d01c6403430084ef025a0334018817f01f2414c005919900f5002e00380e720b202f425e84c32912415a003c005000e1c7c2d785c306fe001c0058173020e02e40b580e3201a05fc7c0803f0239002e17e80db1e22039c82c800520ba13bc003812d019a18040d3803520a2040c7e080f920a603f42f18899107e1f443f8970103b23e040a3800b20b503f6002905d017a15a42b2835b20a903e62669199256900d6002905d01ce416401a963107ae0e3a01ac00520ba069c07390590c0213bc2f24005806a038c806800701b63c44002817702fe3fec7c08107023d0016073905901ca413c37a90610ef6039c82c80db1e22001482992b50f621fbc072904f006a001c071900d02d21c7438c80cd01723ac482883f107ae2cec0eb94d506a63f040948b12806b0014829800701c640340b4812d01ce4164066817301f23fec07280db209e3c44c648035099a4ad48d687b10fde1bd4830877b20a20fc41eb82c9133a076c6b788db0c1213b482d847d20a903e60b9800520a6001c071900d02d21c7438c80e720b2033405c8eb101ca036c8278f11006a133495a80f90f621fbc37a90610ef641441eb82c903b61464a6a827b11c5002e244887c800b00148de905a800b036c78880e5209e001c071900d02d204b40739059019a02e430480fd02e605dc0058ffb20ae03e4cac84eb00fa0db41c38001000a243c82640fd82b2036c788800701c640340b480e720b24aa43f88879026a03f4203840920aa415c26192cc826b039c82c815901c64034003816925521fac3d6860901b63c44072904f019a4b1c03d81350986102482b4169834a068c82881031f8103f606d8f11000e1c6438f80b71d6200cc01890271f0203f48d0415981c64034003871d0e3202e4758814729aa3f02005c17f001504d600380bb016e0a1c147828b204e4134105804f2e0a09f207cc0070e3a1c6438f80bb1d620a1c14590e5209903de238905e81bf13ac82b400b83a23e02003c0e720b2001c82a80e5209e1bd4830815920bd001e06d8f1100ca038c80680e5209e037c82d800b01ce4164066816920a6001c25e84c320ae1024c4f8ddb0b5e3fec0bb81a101f2055c07780f7247a3f0207cc4ed00aa18248e587dd0f7a1fa417881da800f039c82c84ed01c6403406d8f1101be416c005812d01724b3443a887310b621a43d694f71f0204d400384490ace03e209ac0db1e22038c80694f71f02033405c807b026a05cc0bb85af03ef44cc7fd416981c6403406d8f1101ce416406684cd006a4b3443a887310b621443d69833304601ec7e08f8102e607da06fc00b01be415406d8f11237a05a482941f18926417a0b4c0e720b20394827837700aa039c82c84ed099a073c071900d01ca413c03286b90f5607c482f411f807e047a09ac0cd017253dc03d93910449037e00580bd1d62417c23d86772585002e005905d01ce416430082fc80174174005905501b63c4417e827700ca0154073905909de04b406680bd034e037c1f087b910e2479429184bd09861334072905720a6413c021905f0916081a06fc27701ce4164277812d01ca413c16482c520a2413406f887510e6216c43487ad026a415c20284c3305a47bc24d85691ff616bc7e0838502e104d60739059019a02ec35d816929e2409c104936104060a1c1c2813500fd05a625e84cd02d2102482940df825a039c82c80cd1d62148c25e84c320be037c82b43778dea418206fc1692a8a19c4a3e400ba0ba002c06f905706ee0e3a09ac1771ff5037e073905909de037c43988690f5a04d41c7c0e5209d04d6073905905920b14828904d01b63c4409a880d20a504d6a9492b50b5e16d40b992f71ff5037e09680e720b2033429184c3097e3c4482980df209e0b2c09a400b80160dfe06d8f1086ef039c82c86f520c2534482f435ba692416a005c00b05fb038c8064135a0c204d482f400b80ca039c82c905d09de04b405d82fd10960f84000800b01ca413c1a79057098601f424e8287051e0a2c352902726c241321a7d151062711fc82f42fd825a039c82c80cd10e2148c26684c320a6415c239915084f701447e042259f02074482b412da0be089422f812d04ef4184073905901ca094637a904e844b117c073905920aa) (ReplayFast.packedGroup 6 0x5d443a8ffb10b6043c97541078202134c82c801720a61184276800b201a035c25e80051f0200d428484a320ba02940d3860103b2148c0b9817510e23fec7e795cf1f810406080800b000e0014758932d2fe60e74083860d1c125b742de972c820f5fcc9968101001600144f88e088203002c806810120b2035c0028f81006a41740d386012a1e029600380a50fd2041c01a801720a61fb442d905d00164034003800525d6043c7e7803380663f02083c01720a6117c230915120a9040613b8006812316bc25d400b8016001c0028f8101223fec0bd8099a61e0582048c065000e00147c0803501223f04078823b20ba06c404c91d505860bc482a8efb0ad24744068904f01ab546c82f4099800e02447e0823b20ba00147c080f1002e414c01a9059013202964479054813311842768043a9fa15a43eb88612595005e00380051f02005c788804302c205fc89c900c8123040491a404384fa001a00bc00700fe4df2003c0071e2200f4021801720a61354239937a802f02640b98043081e141c00b8ffb012241740d680051f0203cc0038f1120b600d492587c30fba055c2d784b309a641648e280a48133010c0038f11007a024482e80171ff6416c0028f81006a000404b84d309aa416482984670bfa157404c859d0b3e15943a081d11f8204cc89e8175201902660028f8101e600d444587c5249605d40524043800e3c4401e809120ba416c0028f81000241542b18043012e12f426984d520b2414c97598ed3045010e048905d20b641542b180051f02005c7fd80f3006a05cc10190530086416414582ee812302640038f1109aa414c2699059097a416c0028f8101224154c11885110ea4b34052d2792019024604c80071e22029404884d3081e416482f847f24ea523c1bb904e814b001c788809909aa414c000803d012a05cc06a900d09ae3ac40c98615008902660038f112fe6001c788803d0132414c2dc8509000a3e0400b8ffb01e6001c788905b006a0004758809702e6492c3e187dd01aa403405284b719ce615c2d78157035206ac7e0905106a204e206ac0051f02416c00b8ffb01e600d492587c70342471482c80d5038a082a052c6a5073a05cc7fd800500023ac470496dd155e09bc82692d70ee6414204cc017000e3c44039800500024fc4024840930d24d1c704843f155e06ec989944a802f001c78880730002029482e85090b7a0704065801702e655ec0b78029003a00ac0838097012a30dc9b284d704da0e5496782dd28965d6200bc09920b2416c0038f11014a417428485bd2916414c23380051f02157401c81c1000201cc0658035025a3f04078924b0f861f2c402885710aa60cc82a912932e212f42128017044a5d5c0c4900d0c1253aa112c6a505860db413c826b209904b6052905d038216f42848073000204040b892f3078a5cba06dc85110ea4b32052c09920b2001c788905b092e00147c080350bfa036c1348189201a069c05280d703b21fb43e8886723223f040de8101025a414c26a828b05fa01cc0008225019504b606b85fd006a069c0ec87ed10ce1f1c3f48073092e00147c0800108ce4cbc004800d05fa04b41f0426981b6001c788809920b200f482d85fd0bbe00147c0932d09aa414c2ae8b650c424ddc18f8b391f820be41ad904f20be49d482a40db800e3c4404c9059007a416c2fe84ef00e600147c08035000205cc99684bd09aa414c01c855d08ce036c291887510b61f44428886722a6464421284290b3e41547e083fd0166141c99194df2f5a4be206dc09920b2416c0b980051f0217f4277803501ae403418f8fc10aca173c64a4099800e3c44269809902e64cb204cc0db0b7e00040038f110132134c13497c3265909a600080071e22134c8eb932d01b600040038f110132417426984ff20b601cc0c496e9201a069c0528225896a1a94161803d2fe600bc143826f03f2190c82682692ba60892052c5ff000a3e0401a83fd0812103c82990550aba118c2b180a481b700040038f110132417426984ff20b600147c08035303e522c89484b30312414c82a83fd201a1574231921e8133134c03985bd0382376c564802b00421904417809926264daa06ac7ed01a9001e00380db06890d6e8c8915722a50d160028f81030a058218fd827228e4ddc89e42fd8bfa415c0028f81006a141c82a85630ab61672178c40f08ee417a16cc287204e0a3c8278075174e0b64000830482c3417c0b08001225d0bbe0c0848b20bd0a2e232834520a9058682c80051f0200c401a9053256a1ebc3e381610abe046a0b0c0051f0203c4079816084fb134413b427b800a3e04b8087cf0f5a1324a7b4257897a1344269825720a63c443d787b10f5a019406787d10fde09f47fd912304f509f60028f81006a03cc63685c9063d09ee13d81c10b7a235a13dd05500aa00147c080350002417477d81a7021e1ee4be882c31f8206f48eb427789fe0004247853684af00147c084bd09a653dc78840d58002475c27f80051f021f8494c80d5209e495416e93be81ab00147c080f303421f840ab85af0002475c1129061006a035410381d920a20b8c13b905b04ae4154207847522ce4edc31d930084af0684033805509f6095a13bc5fb09fe17fc2fc905c844b00d416f82eb209e081c82840438812010c24294f8841700147e08f8101e6)))) (q (q (ReplayFast.packedGroup 6 0x1014009905300fe416c2b1934110ba216c3f7887501be4aa2009c00720ae1014004800b20b2180406b84f5097e148c43a803310b64d02005c013091e002a011c4db10da4dfa005c035000a3e0400390570012069c8929053001617ec0118f112a5e004a011c4c72591002e0098023000e415c0028f81001213d40d3806b000214cc29c84bd0a02415402a800b0f721eb4a7b952f1e21004e82d912520a6001c82b80051f0200240518ffb015a004c02185af2b9e05c482f8397039251d40ce40ad800e415c8929053001200147c0855d080200d422f8479243e4152021d12520a6002482d80051f0215742ff8035015a2224067845f00861672067d05b015a22240028f81000e415c004912520a6028c7fd84f50aba17fc20080350002004c06791f30b3a225c231886920aa126c280925c819f06f42ef80071d62158c9ce90550a024abc22d8411274e170446840ad800e415c8929053001213d4200800110ae212c44a9153093647cc82a84bd00864f6a051c0f302ea16d499794f52219008e00480010046010c0198f6520a900ce00480050ac6043c2b4803320b5010e23c848f20aa158c82d4023800e415c8929053080200240028f81006a008c22f8479091e415431e905a8047008c7e080051f02010c07780f3292a3fea021c0231f82010c8279131204e02b4051912520a600240d3800720ae00147c080350002033c826951305a207f482890612f664a749c687ef00de01b42fd98bb03b1033e0118fc10086413c161912520a600240028f81006a01c4067906105ae41440e1927320aa036c10180d520b5036e0028f8102e605fcc898f10819f001c82b800909ea00147c080a1271a06f42fd8ffb02ea36fa021c00105920b141659051209a4184038929c8047001c82b912520a6002413d8f11292200147c080f1000e415c27a803508be11e402190548013001c82b800909e64154275905909ee418423c81d4802700147c0905b0aba001c82b80351f8203c4a48812d1e210026011905d0012004c0809058802704d400990610046416c004845f08c6075482a40098026418406d905120ba000475880fd0012033c1649513209e557c08199bb20bd040e0028f8120ba004c830800101b6414407e8009019e544caaf81c11ff605d407981c51f820694011905b006a416430491c502d2414c0ac90548013008c82d905d000e415c0028f8100a2002402a8fc120aa040c82c815920a6157425f811a8207015482a905b000a3e04c15847920a615744d740cfa0ba004c830851101b641440d2802320b6001c82b806b000a3e0401a80010f761ee43db88510f5a1fa40678f1100da00f4081817302ea025c7fd84bd0382032c16f904f07ae07742fd860900b64164890848520aa608c8294103834a001c82b806b0f721eb43db87e9019e3c4401a92a90205033e0d280051f0200d40bf8017266e081c0eb8287209e0f549734013820e3c4400b80051f02033c009905301b6414416b81a520ba001c82b806b3056415402a87b920be1eb489b82d9266d041e0099053004641740008eb1020e117c08090590a0644fc7f184d90265041e009905301b6414416b802320b641740008eb102b2415402a810720b2140c89f8fe309b21214099c39d10da184429a4107834a001c82b806b006a000406b8609316a471c43c80df82e6037c9a340138046416c0039057000a3e0401a855d0026014400480551f8241540968f11020e046c25f905908f226ba08dc00720ae10040028f81007200d4212884d10a6212c3e4849b023616bc0b981752b9e3fea096c4c71e09004e003905700d6036c82881a505ae00147c08013020e3c4406784c731de1ee2083c45f2921004e011905b01b6414400980fd81ae033c82c80fd1e21004e003905700d6069416b8401000a3e042ae8039006a1eec3dc93530f8e21448f287e9084a12f42638f11007a4cb4bf98173050e081c925904f00264fa48e9904c81b700147c0802320b6041c829855d20ba001c82b80350002036c8309145259e3c4403784c71e0a03cc7fd40db800a3e040839053007241740e3800101b6140c9dc904d0392001c82b82d1025a4b44037806d1ff606547798f1111e6131c46d412d800e415c82686a720a60004827905f092244dc81393a1101e21bc92e83ac820f449406dc0171e22008c82d905920ba001c82b80051f02041c82a813320a612fc06d812c8267417c24580a4825b12fcc114107800201b49679061038e143406582dd04a1040682d845f08ce119482992bd20a9008e0f88023014b005c0ed4023a0ba07c4000833e802f00147c0817f02c1002e06781da800f005c788800b201a00147c0817f02c2001c12b8276802f005c1a79054802f002c806810109a641640028f81006a008c7fd8067034205d40968017014a041c03980010586032c0e3905105ae544c1649061209e1aec14f908b04fd005e0028f81001640340118ffb02ea068403380a5020e04042699059002e01cc01a80012992065c1cb812d0586032c0e3905105ae544c83086bb222d04b6276805501ae181c8e34023814a040426b80071d62008c0c787670c1a27c2011c107000201cc05281c1019616f4abd9757003a02541e58022814b04042699059002e414c23084ed0016403406b84bd000a3e0401a905d014a069c30081d90a46) (q (ReplayFast.packedGroup 6 0x574452e87290d9e380c0a587bf14ae173c50941ab885e1b3cb8f81a78a561fdc27341a3839252ea0d0d1030e6a610c8b987230c6611a40d087a9034659d4a52917106763c6a0d1d34f2362154422a83432db1068623486e70c66440c6e68735308645cc3c4875320f61c8c87786d129de4d24a52833d06865824ca6937531c2068c86e41598e6a1e24b1083c9062a64f4c6a85f1290e62ccabb80bb05ca05620cfd64b1f9237820cbc5cb16f5063e00c814b090247b46b6417fafae196a0bdce23155a110c72d41778c6e197a0b8c25527e65a320b4d1b1245a553a0b0c3b9294d05661e2968c80ab2edc02a41578ece1c4c1c4413983d6078c70e9103019504d68a68fa082671b24a2c412f82260444615412d8332477c011c0e1004504766e382310e2e2d6a08dd7f31b3d0466a488d9e81a71e2c39286e71c3a5d3c39d80d2821f1d0490780fe820f59ac07f41038c6a1fcc1198235323212c401741018d9e1c941be874f1c42006418a96fb276103f69e8814a81ef14bc8d640f3922e1d8c3af8765223a520c5178a4b04ca2edc44f40ef848a000206aca530e461e1c06a86d70dce03bc0a58a4f28ae18b44529849118e2944b958a2f223a245a077d6eb187d037e61f8a533102286c06dc5cb14ad035639a8a53008a172c9d48a5681a718cc364953b1bd2634488a98a327ae5474bb540d18e562952067c0190e7a4ea4056ca57014b172c52940a3949a1d1447287a311be22dc0a5862d00321cf4517972b0dae028c357826104ca447c52540a3949a052c3a288df11ca1e8c4748849145e5cac40988ff11fa13dc35395071306489488094ed0dba034c0d28183238d004e926801281330e74049857116a902063948ad70cd101febfd8edb02a901ee36894ef30fa1524027924080df0f245a24043865e4feca73403b8db20be47f24035825223b2019c3030472010c01a82f5006500d6021803b006a08e418194c117260be4019404398ae0be402140498bf60112021c043007608a40244043807600d4181806f00860c0c1b584932129010e18186a3008501be1b58bb70b0e424a024c227173500ee1818bcf00921a74351866304720dac22f848b03f611fc01d40559482088c52d403ba0624234848908f0076109c0db83ff1e3a216495197f280932f3c181804386d6425201ec0d70f82471c43c85db0a4500de27891c6806b2f4411c8c1f060600ce1b59030806300544cc4017a3820f3c3c040158bda4ea4175954280271e2c18297ff279d002e12a873b0f6500263c594a2800f5efc3d9400580da01c49fa849f12a90006000817700020c4c0028f8120a6001c82b811d20b212fc004905b0aba119c7a68db8801307dc000c009201a4bfc82a8009201a00047e0800b0ad2159c82e905b251a05cc3fb80991e21002e00580051f023f04078800720ae415420284f300aa0024806806b002a60b400987cf10d21eb49c8849d0b5e1a9400b905d0b6a3fec019817303123c44018807b01a202043ca904f050e07e413196f3209900ce004900d036a117c0b6801d00b1005e82a800720ae3f04005801500261f3c43493910b5e1f543fa87ad0fbe60b4004900d000206ec00b955f209a00d4019877b20a200dc7fd816d2eae007401583932e6500de16783d503520dbc1d7403582e600dc01a8ffa806f05cc004900d000a3e04037818930023c44827803101a201ea01ac009201a06ec000955f209a00147c080f125aa073a00bd055000e415c20284f31f82002c00a844f00261f3c434849d27221f543fa982d08be0004830943d0dc649ec81380170b663fea019c009201a06ec000803c802f0154003905700d600147c080f1080a00dc3ca81f9001240340dd84f310d2127435293910b5e117c000801720a206bc0198035007b07cc96d860f20b2119482d4035800a3e0401b87c50f5a0024806803502e6062408c8f11043a0202019c3d5075e0db4c3797ea802f0e14be74013800e415c82a8fc100160054c16845f080a13cc0028f8101e20154004900d00d600d40008eb12fa2642ca7e8c5b31d2067c195905d1ff6414493d9027006e004c24e886b0f2e07e40fe904d1dba4e6ca2782e3070a4e641f483e307d617d43bc816f190e0aa40c94013800201bc9678009201a001c75886a5002500560028f8101e2001c82b840509e60024806803500023ac442c885d10d2455424e990b29fa316cc7486a5065641747fd905100de4b3c009d43d1dba4e6c1c283eb0ef20852005cfc1000e415c82a84bd001641640099053098e3c440028f8101e2001c82b84f30012403401a803d265a31ec8a481731ff6416c0d484630ace492c00a87c280273f04097800b897a00147c080f1000e415c82a840500aa0024806806b006a000426184bf1e22414c0248c8927e231ec0b98ffb0352002c06c904f22720a7c156905b209a409c2b3915903fa4a9a005c1a9000a3e04078905500124034003905700161f3c3e887df21f6055c16185b520ba06ec9a8851120c20b2c168904f053e4132005c1a9000a3e0482a8009201a00d4be885672272416a004c00900160292004c0090016416430080d7000e415c27a80051f02117c0099055002e414c01c8401097e148c43a847d10a2608482d4017802603dc82a401388be002c00b8f110012416430080d7034e001c82b80350002) (ReplayFast.packedGroup 6 0x1cf400a8a9f0bda1e24b108e450de6142c2e2818b00a502566e28d2f17a6375c62f40538bda2b743c496211c8a1684720402b8056016c49685ed0f12048cb0495430f061c5c36b85c130c6125c9ce81b501c64c4c56d8053012a145400c8371016a1a74b1940b5930a4f0cae44095ac120d8a029c5ed2c12016c3c487832a861c5cc3181b5125a4c4c00c85c115b64e74c3684970dae063c02983010d3602541b29632812b0dc44c28d0322ba1acc66440538f1217b43c195430e2e170428580950586016cc3181b5125a4c4c00c8adb273a125c36b96090bf616bc22f81ed02ba0d940b981631dfa014c79690c7217642b45cf84ed0902346c07c938480a700040298efd0bf606c47ed8ee71faa13bc03281b3016906c600080531dfa17ec0d890b721523c9c27780f9130a4e1468d41b1836213e42b489eb2f4d06b651680b328b9048e07181b900b624b42f681230bce0bac28583d32ad607b2091c1b90056063c02d85ed27521c5c38a85c130c64e6c09180c903da05740d6949f288a0adc2ee84b4835b17b402d964b0065048e2f693a90e2e618c02d892d0f12048c065418f80b624b40c790a727cd063e07485ed0f12550c3c1871705be170428580948057016c2f68789005617142e081b50e2e1e048e0801527524e6c0b192c122821bca015c5ed0056016c3c4878327521c5cc31939b303a06e409180e303da062c41c9575096905760c49262824703248a08163260d00ae285802b01c6025208eca2d01372f447c84095925a17b479885e71786618a015c05b0f1202ec062802b2f2e07b2015c50b0176005438b98630bda4824376871505d60314aa286d7092e1e2404a84b52dc200ac010811d0c3e048c04d90288247054402d801906e207245f781232942197208ec71730c6054402d801906e21c540e485ed0f1220f408e902917de048c248865c8247006410d818f0c5e1aa445c88bd230621240918c5d23f634b2091d2250bae2ff208ec0210056026e8d89062812b016cca8818b03d9016e49685ed0f12221ca028123013604740f481e3198204e40f5870b01965824aa18783092e1bb416f82e50e2e618c98c983d005200740158095096a016c30f85a9278e15cc11f8df917ba4c2416a8c1d26ba306a02dc09b0bda04740f4888703c61c2c3c4892d19821e0c0f580cb0dda550c38b9863307a00ac25a801d0a56016a08ec09b0bda1e2468597fd023a592c3c192890a6216a208ec11d024f039cbfe411d8bda026c9449609023a0fc4a028366823b5ff409182df2615026e09185ed280a221c3c480c9017a031c04d97fd09fe149ca1b8505023a1c2a04dc789018e02f406481230bda501444381e90bd61c2c04d84ff095e142c28383b70c3e0a0463b87830e2e42fc9ce83e707d2007402c8493091242f2091c5ed110e24b43c48399282a06dc09181c703a2170409380c709fe12bc285816b2ffa1e0c014801d18f60fa4be79555056d049e2f68789110e06dc09181c70b8224b40e88399039e5b743868781002a4ea4a078cc10d760bfcbfe80e12269048e0db85ed280a221c496897702ba06b41e081d53012478c091873506cd048e2f68123125a25dc0db815d035a0f041cc8789110e50140ea86493012478c09381e906ce1e243918ccc8247150449685ed12ee06dc0ae81ad07820e643c48887280a0754324980923c6049c88481e92dd21c4438b8a85137a10642d481231eae0adc3a8801f0d150756256993683a3221c30e88cc839f17b43c48887036e071c2e08399096a00ac0b5983d0172285c69c8c3c838f1c5c2a791950f0106de1cc85ed0f12618c2e28c770e221534887850b01b612d20d6c7891d2e50dcc0441ab845239f2082c73d072a37b2079d31312c5036e1cc96dc815b30d41b585a6814b029452d80a38146667c5eb89168147667c05680a2819f03f4bb640ad808a29340568a5d14a6033c0798a4a819f0be48cb8a49019e036a079d99f014a296c3c396d3122d02b605280ad14b5037eb4c83c9062a53fc082829681ab1e2ca5440a394c25c9c52980a314b612f40d581ad0bb2284a056ca530cde294cc4086932dd62404367885f30fa26e411580da814b01140518a610f1a1c8c52989170bae172c5288a57169a4474517873501be02942f680ad08a64702052c0450296028c5308787149a1c8c0528a5d0db203ccaf586d3145e373c5258b4d122d029652680a301aa2982051c0a50092028a052c08f333d028e52c89010146029452b907b18d22bd4ccf40a38e8206dc52e80a30f22052c480907b077e5c848858a5511621cacb278a2e838b03dc63441c39eb62e84bd540fd8b420112068d6eb0089033ebbd8a9f07421b5c76640ad92021e1c5d180bd017626640568a4d2ef65ff41d085152f05028e53080cf0dae03440a5862d01fa1d14051841b11be239445b87a315f63f4c52840cf8092033c52c41b794c206dcb2488e50f46237c45b814b0c5a1ca4889821b01fa028c94093c915b21b64176826114a203cc94941b794c2052c31690cf2c92237c47288a50f4641d436b83df010106be61a82d4835b1d041be8a2f05ea552c28a8a4f0a3e29643a488e50f465c7436b85a9230e2aaa0d5ca510d9e57442178a5d0e5206ac3a188e50f46380c0a58107035a0df4517971d25761b5c28a97db303906b6528842f0356))) (q (ReplayFast.packedGroup 6 0xa2e00a87233086441c6f785f105161c84af2820685171c8c6f7910730866384103428185be3fd213ed3cd0d0d09ee17a974884f33b9480b8fd102863e5213bc7372d7109be1ce96dc849f29dc2e5824114f5059631986931c3a532c03d865d02ca493c127426baab650ecb8e423b952a01142e5823a84d3460c4708265a8a20c8a131c07b30f907960f2918c82e31d7c39c83972c420f24bb4969901be4c7c0b842579a960c02128c63302c9090600a80448477005454c423580ba017cbfd8021017a039c821904908c211548224233914a08a4220422ba8ba117c20f842113822d5c0888c6e844b02ec1e78c6931a9087e2d0976c843b1a64b56927725d1085638a9018816b645c05a410190120402107c8a72d21082eaa89086840f662caa341cf818e073a0e3c791038d080e61a965083ff005490641fd8c7e598a0fcc73d223d07de0df901083e71d947f841f1937e5d5a0f1c717077900fe01f8d1683bb1c9450f41db8e7a526a0ebc1e913f9075644388d883a319cc97141cf819264da0e3c0b9116106e661a8ec8836f168447741b58d2606820d9d95328da017a03dc6931372217c03d91b0836355540b6418f8c5e24820c5c35f1881060e1be8a0682d71e1c39a8aa682cb1cdc34994a50cb90576989981c824f1d1446f88e51026048e3d180d3a1fa2044b9540098dce1cec00480d2823b09640404103a8fe13f207cc0f9045a0bdc14d8103030a0ca2081d1a71086060c91240f9845a205440b9183108e564419440f1aeaa2d12076d31f062102d608186c0813718d43e982091d7e6184917944c80fb429c970405ba922017cbfd89c480a7482c8fd403985ea088c0ff4031845258d4328402d84520be412f90470ff900ae20f822929c2087a00ac053006217b43c4801523f20e8467785732e9e016c496807d003235240e4946f00564c14cce402b802a016c029802d19de00acc3185a92ba200cc016805b06d602d2015c07d00b617b43c480152e9e006467785730e92237c8d388a523f20e84018892d00a635240e4946f20f6440c23786f126a2442c01c96210e16255cab7802b0e7616fc0b593232b0e4e94014801d01361b4c30e82b709ce1c84335867b0436106c314898906521934648409b847e2f7457385d9179101f602985ed01361e2400a846f0de224b48fc9863037e59dc881807c813700b400a8cef013603b42d480b58f12014c38881d30a9e005439d805b125a14ac21897fd2cbe48d405a40ed813600c4015802d002a11bc37887892206016c49680ed194a032c01c811c81db00c4016805b00a617b43c4801523f20e8423786d72e9e0e7c41c80ed145a03e407885d917f903e62ec8c8a81e303e4078822d1ce503e62ec8d5681e30c3c9ec881b23d65f642ec8e5281db2ccc5a18b11171a2e2457b82f7045a1d5a04dc02d00b60daa029c02d0bda1e2400a91f919de11bc378974f220624b440f81bf00a624b400a910308de1bc42f6878923f25d3c40f81bf00fb032c07197fc806300b400a846f0de233bc496816500621c7c8178052806300ac00a873b125a440c01894ad02ca33bc02d85ed00fa026c4ab84d30895026e03e801502ca00ac23786f10bda1e24ba791f922061cec496881f213206fc3b1864880fb005467785ed005a059423786f1125a1e248fc85c5037e014a015c121013601f401685ed0f120054ba78cef0e76059401587110e3e5c2484c409b80fa17b4c5f80150e76016c2e2812102c628a2015c01508de1bc42f687892e9e47e439d805b125a618c0df91c12cee5d0c015407d802a11bc378892d20f601f4884809a816b37fc587409b805a00542d48cee80fb00540b28120805b0054237892d22061bc401680cb01c624b400a910308de1bc40168127019500e607480ed2ff900b600a8cef0f123f2c98785ee802b00e42f680152ffa00b477b892d2412342c2d096090dca06fc262989480a744242d44039802a5ff4685848f0b5100b62f684ff0a0a0cc2015c8eb2c45005649685ed0f1200ac05a81e7030e618c2e28717002a0edc018402b8bda1e24015962120f624b439e8039006255bcbbd801526a24f9c016805300b6026c991983d005201f204dc5ed0f12588483d870b2ade5dec54f873d00b6618c20b87110a9e53541b5807d261a2f9410782b7073e1d9c72286c90d3901f61b58358807300ac0168053153e1b5c56e86190bda1e24b10873d00b6142c37591410b8a1704b7485a902a2062438f8c2509c20dac34e8be51e4a5e5c1aa8bee805b014c0158add0c322a7c2f6873d20f624b405a803103ce13a428586eb0a1e17140c58189327217b42e087110f121d9c2e281512aee5dec54f86d72c42016c01697971072090403e803906d6026a03ec0ff0cae0dac85e403980b617b45f780390bae2c5c6cc8e3505ee3f1a01cca47174a04545fe402d95ba16a422f85ed0b8a55dc19585fb0b5e00b427086d5050e03e40788fab21c6439c79c803900f903c6078800f1ea63ecca6d8fae81e300e40ae80f11fda3fbc03e8eea81e303c4091415da1e23d1403e90f4824715a494594e90bc103e686d90e11f4e3f9c34190d8805b17b42e285c10e7a5dec00a8a9f0f12588402d80f9222e0ec401640f98a9a00cc1d89969056d02d6015907b00b6038c0f6405380562a7c83d892d00a6038c98940538056) (q (ReplayFast.packedGroup 6 0x33f47068111280e003c4108077115a06cc601427d84aa57ec58d42558c5604449e2414796ea324c67f8e0f1cce0444114800f1e923dd403b832d180a082c7b640c1a34623bc0118215058a0b1c0608b751926399c088822904a9030609e80c104fa31c2060d1a311de008c3fb8215058a0b1c060828b022257ec5b940c184aa0304114820b19fa09147af8f89028e3d2a163d1f12f2a582210ad76d029d04f60a7878f027a1a6410a8752827b04f4b078238827b1fdc01188ef23460b2c1668121027a0fbc16382c91cce48ccc128c46827b008c09082cb23460b34060813d00460b24562923304a90b366168c931736555c64842cb91de053c3fb83990da60b041f796ad00890b1e60282c717350b160528a69158a57ec5614279814a08a4554412fb22204bc58c811515f109567ae8f7d028e3d220a7d1a304aa29a40a7824504f23f740c097fb10fa1e7c162427984aa008c51042558302053c01191a304f20a2c12297fb00be116409e879f0176038c12a8be3029205147db428b985a044458d4279829e468c145818132a65feca48805f10fa3b6c22c813d0f3e02ec071825504f20b14122825919f6165c7be42c59f0e3e242338f82853f008c090428b83025fec22c879f211228920d9d15b0f1e5054bbc8e68829f008c3c791a3029e33fa0b0c1cd2e71053e6498ac516ea501c41187db022206047188591029e1e7c0e481cd0c4e3982041d24502c1008e041878f004606cc13b8c928367008c04181b329621a5c76880fa8367020c3c791a303661d4c39b8cff180a0bd4b6388210f461bfc28a9187008906ce011808323461a6434b8e67018233fc602830d2d8e5e1c4108e6d11525a1c3288e0f084638c2096c30d007103ee70785d71c61008ea5880230089030611480c080470e6caf5802303d2461c3c78b77265624941cd86cf025a1a7c0e08e1d2ced008e477874d07361e3c02281e9230e2ddcaf58c51025a008c87980fb077607fa041c7230cc60a2c04194b10d3e1b44710804481070a2c3c780830e2e1d4c844808307361e3c14586630e2e1d4c34f88390302468c14f82c50a660b2c5d68c011f2e09142cb81b28597088c1658245299e5b1a165cce10ba633ea041c28b234623bc14f82c505960b340418115136a33aa166c1810cc61c8c5d68bf1048a164408a8fb11f121d34c1c42cb851621f2041c223083a0ca2011c39b230e57aca9685370106008a0d9d06d05ce06ca145c29f23460a2ca58869905930b1c4da8cfd188e52dc130830b061e60dc65c42c7975a57ec60142c594d226d451d42c39f0e003c7c293171f050a7ea5882070d3232448d18c2d2aae2e6c145c541008909f62eb8c7e840f0e6c72041f79eee3df42338f7a83531a3cb8e41a78bb22c8a09fc2e72ab20fca06ec229278a1c1cc9740d9a7ce5f9a066c73d2a8503061118c02810b1cf41ca96cb0792514cb1081c114c61dfa028c045002a36840428ac70b9a172c0288045019a5a0c07f80c10e4a086c3958c6f13a21d1466f88df234e22dc8fd83231a821c1c1cb89fb253d033604280450e822b7c55186cf085e069a042cac7008a02142ac85cb06e64f42042c08510ca5a02060c4c11c55021604280c10e561d1446f88a531c647d2060cc7f31b22fc2042d0cf0e7a011483d878900a215cc88e808508364f443958c7f31fe567a042c7891016024c1ce86d32f9a532499097f701ee12849ee813104fa184ca3440518482014402bccf5285d01461208587199500de2958789006e1c3439e873506ce01445ae813f00ae0b1488e82ce80af00dc39a869c80a300dc39a869d006e1cd439e870d0a56014430780c080a30d9c3c482c50df6447401940378a56117c25e8789002a17ec156828b0e261c74a6a80370f021df4883862503ee4b7c14f82eb0d3a401484a8fe12192434410880d900a213bc0008523058e23c44384037851614ac3c480370c4e030434e81b700ae02ec06e81eb06c20ce418b831927f21b2c66780851a09015e29585f1006e1e2431380c1002a1fdccc5820700ae333c51f40c18fee038c15d98a1092900de2f8852b055a0a2c389871d29aa0c2c2d0860f0d3a03341b58367053e233451980370fb2507c365962918d100de14585a10f1214ac1858713055a1c74a6a869d019a0a7c01b81a901824fe2066c0cd1f3d06a6389836b053e2334009952b07ed03367f082cf203a050c76f80a5246652dca2e40378e261e2400a85fb0176033410893f90de63f140fb834920060a7c7f08f9f21920004802901d21a606a40a18175059a00da14fc33906cd0a2e295828b0eca0b0c14f96ac858714ac3c4828b0eca1a7414b81a708360b0c7cf836b07da54ac31342c3945a48cca2d945c852f1d8c3b2839d1c4200ca145c52b055a1e24145829705864a7c6f7869d0da62cf401982c90596183c1678367077e6352167c2391fc240748208f9f02860152165c7890f021df43128c9d280a5b94ca085e6859317c4b908793058b0d9c6fc8f9e85870a2c2958789058617c434e87810c4a48ec75d42c38a561d8483c828b052e0ab416180bb0f121a7475d836b06ce0efc0f5998f07ed0b0e3c480cb0d3a3aec1b58367280a0efc83a860f24c90ab63c485f31f7e2d7214bc52b0f12189c14b8761053f1fdc07182bb09cd0a5e29587890c4e104c34e80e30929) (ReplayFast.packedGroup 6 0x558c076418991be061e409806500d2279a076c8e50f4603b483a86d72e3a352c49e40ed8e4a018c1c98315272a58fc1da8c350f1641d439e94052cf61b5cc59971d0c66254c34680ec814f22dc05340ab916e20cc4b99563132e30d450480a7a9a62762007c0ab0312237c4198187001e5a2c05389a6831300343a2872b1349061e4ad897d001a49fc4d08115121105ce006814980a21d220a2c96d0b962592073c5df12a10036120800d01ce173c2ec89d281cf24c42e5892a816b262c05a89c88157249c2ec89a0801b003402280ab002a27da055c21d001b003402240a98e723622053c5cb1341027e9b78275063a0e341e680f28023276c2e589f4801f261cab1895a801b1c8c0b9809f001a029c033806b00d217ec3c681f7073a4474af5800f05520044800818d03123e3c807829904fa4214313814903b21fb424287c7265e4202008d8830e461e3488e8010801f1c8c3c69883223a003c33f8011802a5ca2007c78d052a018c6e1806500d607841ce98832bd60a9478582a11e3e1e340078f3500d6019412c8f1304ce3cfa007c381038201940358f3d04b23c4cac5815f001e2ddc31380e7305d003e1c0809f0156029c054806b00ca061c3098f03001e3cec7748465028a00420f0c39d310657ac15282a100ce019412e8ef103323bb40f0958b04b23bba14cc78d052907860f381e10f1a09b455791d705310976c4187230f1a447412e81632e5a558414cc2950c3d0976c41801504b90a562d082cc84bb5754b01882e83ef09740fb427d8f1a0624c3f8b77319d06460c890c484f3088c81c41f784f20e5c0fb829912c907de0fb85cb002a25b20fbc27d022a172c0fb828b802a264a13ec06500d2242447d89072ac620dc40b898284f31e3439195eb052a09e414c85d704fa23ec485883922ca0a2a13ec11503ee24f44c5883904f90a660338069128a2634111821285170b0c13ec06500d2045414c81f7132d09e6af5878d0e4601940348279039209f42eb829f10722d344d4828b129d0a7e0328069133e250c145c98310f6489213ed5eb052a1e34164894484f30a5413e894504f2270c2e689d302c60b1498889d50d92339a13ec36d052a019403485d70b960a2c4a1890b04fa0454364829913910a2e41c9165169a66144f6425d808a1e4412e8723007e168414f82cb059a251449c88fb022a172c0fb893d0bae250c5a6828a859b620c39191cf223a0b344d889db13aa270c9af841f2c190b3603580690bae26b44e4938313990b2e022825d05960a7c167960f0bae0b32167c5d912350b362ec89288597011412e829f128a24ac2ed960f13850a7e0328069053e259448682cb1256044414c81f713aa26341c990150bb6270a165c29f12ca1e441cd95eb059309e44e182c78b9a00544e942c580ce0194034822d0532084c08694ad131909e6365883913b609e44ea429f8e46176414f82951c42247214fc5d90f220a7c47b839b2bd6175c48586cb10720b0e48c827912290a7e2ec828700ca01a408a8299022a172c0fb85d70516248c49a892907264052145c39b03d257ac1458997139227b43659984851707a41cd87911cc620e413ec98b330a271a13cc06500d24d7c9b98ffe84bb011400a89f7043b172c4ee41f7a6e2558a0f5c91d0bb225920eac74100650736323803283675ccc672838c828f48dc160413d805e5c14c6b412f83be15aa07dce9d0ecd00fe01f804481b711fca8c40c19ed201540e69522807f008c3c7900a806b2f7478681451dc1008e3c780230c4e07eca584023843e468c01196eb0f1e03ec09780c1007e00d405281eb03d249dc06d84950c2607dc114945d1311036e3c7945f0fee02948d1802301f65bac0d9872303f64ddc0fb822904f20154a2e80db2e7e3132097c0c12dd61e3c097403f8f1e00fa01ac78f2dd600d4060812f827a117429493768183008489d40358fee23bc01a878f0e46036c0f483ef24ee0adc89d801f0e6a0754851403583d223bc1f791a30f1e008c07d96eb0366488411c80c1028e3de4508812f24661ccc01a40c1847203040fbcf79025e48cca2e824504b903065d98129029e003c0608f4f0af60a3c5cc41b38f1e01140d9821503ee402a10ac21d0d9e016a0fbd6eb006d06ce3c7803f008905860dd8912829f2844113945c828f08a4a9185d921d903ee93580fa827b14349628697118104b609087f72436367a07dd7950c45030611c8f511efa04a45d9402381f604f4114829f01821e3c39b87530d2e060434980232346051c11c97fb0f3e07dc0a7812d1421051eb0791a3004603043c787370ea603ec09e872301b61a5c0c081470c5a5e449e2814f851629a20a3cd010056384209ec0fb01821e3c39b87530d2e0604349802323462b0c5b98cfd0222501c41187db02c2397c3c787370ea61a5c84440fb8046048407d80c10f1e1cdc3a9869703021a4c6488c7f10821084bfd8fa481f7008c58282c30149030607d91a300460854060823904360b148ad813d185a0a2c9e58cfc827b091412e8c9116e639a4088889c81f704f407d40c1804604848d188ef0046053c3fb813d042a0b1416380c107ce051c0d98c2d160a31c4122827d0587044c63f427d960a003c03b8b9b04163e2ccc5849108fe0b0a0d9d1a311de008c3fb813d042a0b1c16280c107ce051c1f6827d16e6))))) (q (q (q (ReplayFast.packedGroup 6 0x6440e240fd8f0e03f4bb68277159a2b3c17c91b8804702a401181c381fa00fa011c0a9150e0114b7585a10046087c6d38d8f1b4a045479440a983860f54054836103b102a66e585d11bc60c040da81c318ca372c54c811503de463436b85d11bc60be418081dd03ee34d4054815902e318d40b841f7861e52acaae41ef98ca0e841e49201157a34d20eec7870e6a1e045d08fad06a5070e18087871aea05946f381dd077e41d41af81c283bb35d41808cd518ca26d46a58bd883b3335418087870666379c7ee80ee83a70bd417c8bca83673b54bd28c52831b610c022418984b647ec10082d307660fe41234187872e57aa06bc00d05ee5bfc880922512ea543406b851714dd025e81592dd051a40c2005c73b0e6a0dc439e87150e1a1c6438b836301de0b9cc3d820b2aa2002cb2a82530d0e527c05d801f012e05cc857844521a505ce34e8fbd0d41055e68689b5182104fe120878b0e761cf409f83f50e6a01140f4926b02ae1a74b19817305aa5fc20b9c06906e2346c61c8255164d055e3c5804507ea07a439a883916be1e2c41c83f524ee05020a4c21b021d051672c80ef19f1040e7de80fe8203011439c98430d3203e6640802d9c7203e46a6830f04524bec8fd80452f0a20844128e3d115223a432587010e8a38fc391878d0206372c20f8dfd22ca00e40168bf30732363a07cce3901f2219471f40f99c7208a407c810119da0c340228103add652d471d40f99c7203e46768101913600b46c740f9808a372c3918e390f1a0c341149785005638f46fe86cb169a2d8ca2c81d31b1e03e45f940ed95be39aa073c3bb0f06028406a40b5a0f641d41df94052e421cf43c88393272a30d418a967b2abe071cc4940ab82de05b400e81b2814f26d41b8406b87760e6c3c588c304ea40a4af38087071a0704989406984825cc2032c14b18fa2c4464f8c491e2e2e92031c1ef267d003e3b284dd15826322006c00d001e01ac032884311be1d14394837500c60f641d0806797760112031c00f05ee003403288df0e8a1cac0318949001a019446f80a70e8a1cac035806700d22a744c889e502ae25a2031c0ab00d61b24392800d00ca237c05387450e520dd431d872700c654ecb4f8273016a1a5419295d102fe1ba40ee907e816b003403288df0e8a2a5c035800d00ca237c00787450e520dd43738843016a56148dd40b5801a019446f87490b2a1d1439589e28157003403288df016a1d12053c06511be02aa032c06500d6063454e80a7015700340c4874480cb204c007806500d202ac073894504462592073c21b001a039c07f81870291039e2eb80e6816b1cac4a440ab9306029c8d3800d04ca24e2053c83300d6018c05580ed014e270c080898d087202d40c189d4816b029c05589c301da23a44248965001a335c08140a7815603b44748849234e01ac006806500d2172c05a81730436076412089ed028a029c2ec832904ea0e540478931021a5a740499445272644b478a41d98b9620cc03589c712be558c2ec898b0a7a24a20b9c5cb106601ac006817316a6271c29e898b2ac6257a0b9c5cb048227b4081c06b001a003c0538b0d011d02d62e580ed106601ac03187250c6a02d41be959b020502d6323806b12be271cab180b48207060c08180a681db039c076821b03b2061c0b941d99026003c0328069128a0bcc14840e79026003c03280e703b250fc4a241d981ce204c0078065287e05ce4a181499272172c4a5883300d6558c2ec893d1012246a076c833001a03fc0c380ec81cf204c007806500d2260c4a740ab8bae0b1c022406b80d602ac4e685d713b502ae0ec80ab001901ae0ec800d00d602ae0a4935e80d7003400783d50032019c03581f7140600543c4817313ea237c4198891015627a4073962083ef00340ec814b31b2254c0fb85d5126d07de00681d90ac2003a0a4c8b911c205220ecc1d906ea05cc46f8833001a01a40fb93c9015507de0fb872503b20dd40b988df10260034007806500d2260c9e4895312f60e5494f8a030baa174c49b837d139907de0ec8375001a01a49e48a0883d70c54a2982db07221d7c98f91f883c318cc392873d01921bc4126953f2bae1a5495041d982e6237c0ec800d001e0f5400c83c9031907660b988df1026003c0328069130607ac0f081d912a507ae0ec814a83c320cc006800f07aa0064ab181d913b6266c2e585d9293227d40b1893683b322dc4ec80118dae46ec022400f801a00443a2800d0e520dd4008800f03121d24c20805083130034396872b1301055e11482128203558c4b240a7906605140809563014d0406419898d2ac60512053c5cb1325004646f8833001e003400882d5014e04046a5878b050e25ec1cc8a0912e6558c4cb83bb04ea055a080c8b700d601a4357972513b21c1438383750dae2244419806700d601a43c5873b27021dfc2ef83a1077616dc1bc82411325029e00682d511be20cc0c4894f1276029c07f80ed92722514ab185d90b9624f448d81011295029e46f91a7043655cc49c401191be22dc00780a726be03b40ec8c3531e600420ecc8df031b06344199563131a011441995630b960a2a0c6c9650b9609044b640ed801e029c0f58865001902ae0a595631335029e46f80ab1026019403480a701da06344f38938831b237c05392d3029503b646f80ab1066) (q (ReplayFast.packedGroup 6 0x37ea0d9d7a31a5106ae17b93390a26210c84141a58e6a50e41af9405077e41d434f867506a50646235823310c5020e8cd8082831356b406a4099824200da011c3bb0f165e5c0e140118bb22bba006c00d0022008c04c8044815b55cc536409980920dcc3c480ad01325e5c0c282b304360dcc0c4418d8e8a237c8d391fb324106263a288df234e47ec59785db1a8506163c48725020e040c07f871d0e2a18dc4bc95f1324d026669a830f0e8a46ac46f810d234e20cc191821b01fe02646ef40ad8f121b44418404b820a0062011c00d0022008c0248301008a2194025406b817602f4b85404b809601ac70b85d71c7101ae6ae8da51c72395c2ec85790aaa2de2025c9ef0f120e54b4186d3253e14ac389870d1c7259ec2ec8b791dbe19b44cc81e7076d008e02280230092095c1cc804b0d9a352c0359419180d01ae1b982d5005a5bdc566404b80d6352c1b9804b2a063572025c373061e1d1443288df234e0c8c10d814100962a3a035cd4b10ca39ea011c023077601ac05a88bf05aa2a3c1cc9015021501ae1dd993300d602b439e82d50e76352c73c8d0724b239ea0b4c719306e32bc39d83bb0f161bcc3c18f19284502b605683bb0f16466c06a41579d962d4a056c3bb326601ac3c596e50efe144436b82ed30120f1c9588204802300340568010828f06445bf40ad804637ac02296a100962c22035c3bb00d60ac2008c0231bd6003401e80ad0d9a27e400895550bba011458496a1052e10c42958093047a4a5c0a38edf21724852056cb0909065a8201ec023001a012474180111cfa00f46d582f92a665e44ae386d9115621244018825297648040d28188807b008c02481ab00231b443928b09073a4a7c1be96b0801b01240118169001a00446f58dab007a061405681b31d0630441b886d9039a09840c640ad838a1a54c0e837127e602b40ab41c58c6a4064b504185982236ac17b86d703660714c3b91a71026088cab98329053634340c282db16fd06361b88e83031a18bc0ec88b70d52125c4bc8b5f05b6055a0ecd87718210736b9288bd10325c3a0e2c0452a8a25e4b5041b7872e4a7a0d9d5d12d41063673b812b2d5d00f60118032802305a40088049001a008c0e9803d0446241413489d10dae205466a829304c207e201ec03303a600f407f91b1031a0dcc4f086032d51063607f821b0e8a081446f86d710260a4c130990303f2006201ec2232ba227447608745040a00f446f86d7198e204c0fc807584c2432a01ec9610e8900460b4804917b22f2c0088c0b03a600f4ae88c0d2c924a044728c0f1002041c10d825e807b2f9c07f85d30436278460489d10f4208143c49035175d00460b48023039900360118049001a00cc008807501fe041c0e995d1007a303c9408c0c807b088c01e818c80eb00446088d611b560bdc111917d1d0618d47de96a08023086c0088c111ac236ac8fd82f7104245f440b87a301a63a0a008c21b00ea2efc8fd882511d22f2c0e980110e8901d610d80751a520634093872b1ab1063669482f700321cf430189e1008a636c3a2407584360bd401ed1fb10421e8c40b917d053601d437f851530d600f46d48d830d92280201ed1fb234e210c41288e9244a181c0d9400d97b235d40068d348023180c4f0400d8092008c6f582f7061e26ec6e5800d1bce4e5c48283a100210036006830f0e5246ac2e887a1040a62a4998855b074e0e9436f803d245505a6024802302d237ac0c68d35036e2d2c2ec8dca836f0c3c1808bd71b7a03fc10d8323104a174c47481b393c21d120c6c3010e4a008c6f5878b07760e4c3b386cf0d9203fcc6681c3025505a60b4818c8323176471f4169832206cc0b481c503b22f5c0db41d98282086c4e88a64838b0dcc3a2817b11be2f5c8d38141043647ec4e88cba82d306440d983bb072605a4ca881410436070c4e88a7e83870e4c7318e9703d20a74c638cac82d30eec0c881b30f1606dc5eb812b09960504364863505da4914926942302d21b5c0bf890518122f9c2be94c6836f06dc11189d114e106de5d78aef24fe045c5f941b38e4a068c83a86d7032206cc4828bbe83675c8402283730e8a237c8d391fb043603fc08381032bca25e20c8c7251822064483a86d7034622d46b041a3816a37243da419198220bd40ab837100123a0c8bf8d6106ce4f820c6c18d182239f417a8c4704c24ce43fe97bb048606446868e432f223a0c3738c8f21ed06466238261272a35841878dd7296e3a0cc208370831b063460994c0831b302c111890513a21b5c83a8d068093008c0248c6481fb011462c801880935a040248c9f01fa314c4f0874511d221240d180fd008a1e2464f818d160e14aca138edf006654acca8418d98a60be42ea89e10e8a23a44248b95014903f664f9681014a01141b9874511be3234452858701fa040658385d9190103f65eb804b19323b545ce82d518ea61040a540cf81de326a011c0a90046033c0e18c52819f033c17c83d5190203f434b81b30bae31cc7688aac81fb1cd40c6402381521e1c39a802307aa064407e81011c721a64bb740fd83220be407e83d50f0e1cd439185d1019e39c4c218e570af62a3cb41911d060608e413c8c0a83230be41ea87870c8e08a401697a50ca201142eb85d92b8e589c20d96eb0b4206dc70c89f316f639fc1b08037199e) (ReplayFast.packedGroup 6 0x1434a95d1013a1cfc08d8315274a03c48d8934f0aa206ac0d9916f02c62cda0d9c7252f62201cb2c41ab813a06943198103000a1cfcae8819d023603c41cb8b3681e30c5461a83b5072603c208dc0ed11be469c10d91fb035629e408d41aba3f6349c2eb8d24823703b446f91a7043647ec191824f0e06584c10d91fb06520f940228b2d073607a408d41a58e7e1b44107419d800a0f5499a418b9db6297a066c6e70d9218cc18a83c903c64e9204ec04501da23943d18015031602748dd80cd0dae1bdc28a819d0d9e41e45c2910b01122ab20cec0152d0102761df83a10f12005407688e910920274556979724022e4a0c5d103002a1c9439f86c92a762eec0d58def2ba242ac125996d155903b60d2874903161d143958741033a2a8cae880ec833b06943a48051033a2eec88180150e8a062c395872730ea06ae373872526ce07441a3907e834b1d143a48729309506763a287490e521cac0ce8e610b1638c20cec18b0e923d543a480510e8a1c9c3a086c9041e560a0c5c6470e9201443a287290e561d044328c9303161d14395874900a21ca4649984112d61d04019971f18d241ec00a837300d6173c582418bb0825ef4019417fa3f605d61948115049d033eab980ad0b9632da03ac21b120a09a436b881500e9027639e80450f120054b93874915a2313c03cc5cb18a501961e483150fce5d548bb83410ebe0e5c0fc98d52c424c7c3428342800f05b4ab680aa800b1a54ae886330e4a1cfc0ba800703fa5fbc0bf8079019e5914b488ecf12b210ac3b29177000a5104bd697bf02125df40f9854f2d563e7c04e84b900ca5f7c67140798d2a18cc003807882ff001c34a819d2a99001e39f80070d92083a003c47d08e61a543ac8175000e5744b0e90c308f2432434284510c661c9439f9675216a12fc02089cf2f5a6372003c1750d2a5744319873f0d1254dc8ed824d000e58740c5847508da1d64b3a9885315e630c8bb94352a82308a003c4510c661a5434495d10e4a1b24c8b936702fe001c151912883171a5486486330d125744b0e84730d2a430cae88633310a196485a91770eba12fcaa083331c5105d60ba818a833b1a54319807980f25fba0c5c6950c665fbc03c810282eb1a540ba86330e4a1cfc342818b00a21b24c8b832531b9062e23e90cc82eb18cc08186950e7e01e4344414d8e7e18cc18a872531b9051633a86a3062a4e941e483152bba07ac8dd948722ee1d7c9b389f1071501d603a981c826b185ca8282b5275d03e624f800300a22e0206cc5f10261033e199875d30f902860df81c12c1100b6cda96df05090006000800d08be654a000c02d014600046d282f9001a326439a845f159a55f4a48887d00ba3d8400e8b79033a06541cb81fe80a70284c6240018146033c0da80a3019e1e1c39a800d08be2d040008053150e244455f8acf088e04d418190a701b25e5c0b58a231f3a03e40a2875102420d347d541459446407c803817502423ea207cc00d00a603e455f4135801a0be455f807f01f315dc55940538146033c006845f00a6326c6d38e5905f2161407c8303181a088c76d9039046903e664d87872f2e05ac5bd8e551abd01fe3f290a080a70034000845f1682028c06780f9191a366c17c813517fe088c0298d5900fe056209acc8d0f0e5e5c0b58b6f1caa356207cc00d01461e1c39a845f088e55f4a48879f00be21f476d97fb00ba654c10a80bb02aa007c00e80f927f204d48e681da826b1e1c39a800d214607fc15b8ef5032a2df45778dd7165d03e60068c5305f2062c84e4001801a117c5a080a3019e1cd439181dd07420f241e78211000203e40a28c8d1936111c09a4145801a117c5a0814d1c76369c0a28d5e829b117c09a84471c56366c6ac8145822a2af490041359db6654c81f8259211d03e6051800d08be2d045438abf159e0be42239953211d033e39a94bd322a0d843498fdd019e29ac0778ace819f3f740a2800d08be2d042b987870e6a04d4067814d0385033e0678c2e814700b4006845f007e15cc07c8c99014632340b28c9b088e02946178fdd1bb203ba07cc03f001a117c01680f9159a2afc0b28acf1682111c0528acf14d63f7412281b281f300b40d58e39022a00b472b803f0ae6003422f81a51a0e0c3409480f8835700fc006845f02ca2d040d580a50387117c6768d0919f2045422381c30ea221f47cc41c390fa3eaa0d9c0010ea241aa0d5c00d08be2d042b987870e6a0cac09a8fdd029a38ac0a28e59022a1d44122887d1f1505361868129029a045407c414d9c7609142238fc281f352ac0a640a586be0efc0ee402d8c8e03e4016800d084202940d582292de106ae17c802c814b00b417c80a48317146c63940a5805a003402280a52f4a515c0a598830bb22c1a052c0a507aa074c00684212f4a304c32840a5990206ac5f9402d8c8e00b405280f91826003421086511156200c412818b042e2e720c5c00d007e15cc6098dfb0bb2244451e8a232d8e26dc53540a5805a191c11c8c13001a1e1c391845f1b1e314c18181d3084240cc2268437169a06ca016c00d0c8e1cd422f802d12de02946408c530316108401f8c2f008a2c7cb078c8d086e3f5a016c647001a00b411481c3001a1084114803f0ae617641cc85d11bf65e8c3278acb1446093c08695eb216254b20e1ca870b22))) (q (ReplayFast.packedGroup 6 0x667c580811318dd00e63a0800502e500ae01580311b32019403e8d950072015c6c94039989e00c44328d98806301f46ca80d1007200ac040806500fa365439f839507924634022806f006219d4066408180ca00ac0408a9d112500e601c8044810301146938c4f1ae2019403e8d950f1a0ccc6c997a3087a016e369805a80cb01946c98bc905ea089c62793390ffa097a032c07d1b2a00ac03280051b3101965e4807d1b2a00ac17a86930c661c948109173189e365c8bf8d2700ca037a03ec02b00fa364c04086d701c236648c683c901b903860708bc90102313c36b807d1b261b646cb981d0c6a1b24015873d0e4a268c03a80ff02aa36746c38721008a11343c494832dbe0a0a070c081189e1b646cb807d1b26198c0158a9d1a4e03846cc80ed11be469c0a491fa81c3020401586d91b2e2a7403e80dd1b25033601586d10e72610cc4d4081819a366439480cd1b320204383862f1b2e00ac07688df234e313c03e8d930cc658ac08740cd80fa364c331802b019a2f240b580dd808a087c01c40cd989e00acb8e82230352231c9828813234e432cbdc826105b6349a040c081040a3bfc01580ed11be469c627825923f6349c54e83950dc2365a03ec62b189e01f46cc8729250901f6627802b00fa1b5c8c683c901e101f6015866304d6040c0b58bc88057019c6cc807d1b2600ac6ca80cd198901f60708d7101fa360428d80671b3200ac6ca8cc50e6a313c7ee8245136a03bc5e481070ea20114084807d312a03742f88c3281bb1cd43c3964b033e470406e95388213019c6cc802b1b2a03846b88d8d1682419a083d9150a6641ba07ec02b1b2a03f45e48cc5136a313a07ec37d16721b3c0338d990e4600ac6ca80e11ae233143c38735008a3f7400a929f048a363c1ca84df1b1a349c7ce844702a63ff2033ccc5189e0c34070802b1b2a1d04084402b80563664662872d01c21d1446e882711be20cc8d38019189e0c3403383a12182090c36382612572349cbde96db179100ae02280e11ae203f46c98cc5189e0c340838bc92f0e311c0158d9704c22a6c6c0410781fa364c62c8d97189e5e4466240fd808a1a4c39b991481c303f46cc80e10d32368a07ec0e10032041c10d8cc513a2313a070c0e11b32364c662872d0e8a23740228015189e0cdc18698d90f3a2f2431580fd1b29038607080d11b2903866c98cc52bf6313a06ec0e1311d033606e8c4e8073313c693830f02362a040668039179103366b88c4f1da2473c6c08d930a36033208dc01515250426a5b8d930cc63664350964911be469c191821b0b7655343148d970db204749404103989e03c6b5b8d2681bb18ac3988b1d105222bc8c7974d2e0d033651881908063005401883371b1a364c3c38723189e08a406e8d712dd6365451a830f1a4e2d3406640dd88be03743a8908881bb117c6278d9304523b6c11a40319b26313c0909305008a03c401882291db63dfa018cd93008a313c98280f11ae21cd49e2869f01ba1c1c31682430062365c21e86cb215503c6627821f2dd6364c7948d94819b0904be9409b8e6a5972017ca8f14fa388a002c02f013a0a1c00280cd01fd001639f802f013a0a1c00287250c660c5439083c903c207ac04d8c6304825cec2a8827f021203c43af96ca81e31cfc1e494dc813b015c04e80050f521cfc01780f10e820dac081409d80ae027439f802f01e203b4474884911be469c07f821b02360ca40868ab926da0b8208dcbc70bae2f22066c7250c661cfc18a8721019a0f240f0936103d5026e8d8934f01364d82081c741028a0532078c0f10405015e01786d10e4a01141ca929e805f001404e80ed11be469c3a08057005e014431c95831cc647ec10d80ff0906088c569402f813a03b446f91a7023647ec111805702060df4002804520e600bc9598a05127d00be08186cf0c66027407688df234e046c8fd821b0cbe361c02b800506fa011421a8c630f521c9439f802f176a329a017c73f0e4203b447287a3118a08641a5802f02125f2c885914f2885046e081805706fa011408d80151569046e08d82230139046e04e805702060df4076815102362ef20a8c0ed11be469c0bf411b808a25848398d26813718cc392809b2a01040e081809d01da237c8d380ff043647ec0ba8d408207027407688df234e03fc10d91fb000a18cc392873f0bae17341918d31131e3534185851b0e4215342a7910525762ef202bc09d01da237c8d3805701fe086c8fd85ad0bae569202bc09d02061b3c02b81510d9e18cc10d865f1b0e10d439280ed11d2212447287a3008a046c0be822315da220459c920105f20e8437c86d7237505f62e7873f01da237c41991a723fe05f4088936304c208641a58ab282a3086c3928223128e01144408d7680af17642e5804500ae0054499405781da237c04e85d9008a067418785cb1066015c00a910332a241ec6e6910b073e59dc0458b871d85015e36786330206086c32f8435000a318c392809d2f7e361c02280ed11be20cc0d2994302a2015a0d2c6cf0c66040c10d865f1b0e011404e830f086a0014631872501da237c41997bf3286054471191a91695054639f834b0a9e092c10c8261118a4ae49b184ab07420544c1a85c4833b172c2ec8241165d046e12099228207090404e80ed11be469c8fd9922800b06940ce86330206) (q (ReplayFast.packedGroup 6 0x1e2439e8003003202cc386826f002a1c9c22f800d0e8a237c8d385cd2d025dc42a3406f80c2011400a968280c31cf40478adf0e7a000c0478019190a33c403387270e8e5314a6b88df11d220cc42480611aa200e487640618e120e8c99d8b67094a2fda01cc7150e3200e2017c02f2d1d011e315862f1d2500e69b2877726d500be042800707760e4c3c58039280a5b9401795ad07761e2c01c8393280a001c2b64039877600e483a81d702c100e600383bb07261e2c01c81d70efe00be01784ca80730eecad683930f1615b2011c03f0e6a43543c587510135001e01f8007007e58241f3952722e5002681580971df23c72003c60f0089000e0018d4b0482000c0118bd7008e001c0bd80390b75001e120800300460024023806f0f161b3c3a0863300c20efc00393f9030a02ec15d960680c3000c120802317ae05ea003c009000d011e8d880090006008c367806f0e4a09047e68237086a011cb0840098006008c5eb82410e82002403080ed20ea237c376920f234e086c9a788cb103a0c2c1918aac80c301840118003322e2f5c42783bb00de09043c5808319b1018600180610012043a040c72d0e52069c9fb4061800618d4040402380de000c39282410f1603fc011806101561b2431a900925de0a241068283320502ae0228241004602ac05e80c70462042a055c02300c223e4001804501fe01bc3928241015633047e6810b073632b2040c06f0e4a090404040ab80060114011806101fe01bc39282410f161dfc055863301010186001804504825c841df9075000a0184055cae31d2e042a030c023048201bc001872501fe3f34141806081034d3c7e683a92851008e3c5806f000603fc011808102565da43a083bb2dca1c940d18241099645841824081800601bc3c583bb0efe5b943928393048207c40998caa804701bc3c583bb0efe5b9400187250726090401181f119561b24058406f815601bc04040ab8156000c03780ff008a1cec39282410736398c94f802331d64624a33937f061225dc3bc8e9681570114037808583d20206120810a80df000c5eb82410e7a05ea030d1b1320500be1f7813e80271e04288877e800701140098003073609043a0878b124a07a4017806100de25dc2f8980901aa437c1fb406f8e82000c009802f00c215040f4892504821e2c30580e700d601bc3c081cf1ecd01be0098003124a00bc2a0860b0e820184120878b03d2039ca34808d01260e6c3868135028101861e188be805f000c492824102f200bc03083c1077659dc7d1897701124c92030c7410006004c45f402f8f160f0c922812e8027000c1cd82410f161cf4b9083bf280a41d4022892503d23a5c05a907b016e60240bc839b248a004c9a68089244e2352001c00301c20184017804530820262017c0e1000641d4376972104822d4c51380ef0471000e00180af000600bc003c24107a1000e017800700c209043a0878b231205bc070873d2e420efca02907527f22b8c028869d01320b9405d878b16a605e4b1c88bb0732000c94680b680c70904547402f848202fc3c591f9005e17cc022402f8e761e2c3bf802f073201bc031964080df50449fe82af1485018e39d878b0efe1bbc8fc8241038e17e2017c24100a200ba014c78b07e64fd42c4400784821e2c1c983bb00c600a439d8e1d17061dfc3738cab0382001a014c06307760e4c030824100de32ac0bc8081015605b4899802904fe00dc657408180c601bc65583bb07261e2c669406f80c606bc1dd9935048205e4427899480c71e2c1dd824100c61cec06e8cd90efe02140c486d705aa604c33340638f160e4c1dd8be900a21e2c1c983bb17d20904030845f001a01bc38c87270e7a60dc16a874304c2237c45b85cb1c925c94725406184821d043c5830131320204031839900c20eec5f4806f0e3245b40608f2302d2168c06394370a4205b46228a2481830184120808100c60e643c583bb17d201bc38c916d306e2d4c14e8189036101be3c58d1933110186120806120ea037a030d57d0f1609040318399016e020403086f32e42037a030c06100c61bac0378b5301824ff4c0440c180c60e64120878b07ee02fe1df80de80df1bac03186cd00c201bc3c58399016e090483c980901960fdc9d1808b077e1ddc35d815709c259f4c7e925a80c301bc040989906021d0405c93df16ba168c030406f8f16018c1cc806f016f0b7c15c406f8a0a090403180f10089018e040806305aa5c5c3a288df234e090459080b7019a0b540379572816f2bccb638b0a815f09040684063b1321d04a0280b7017e02bc03197732b0608e481280c1209503e620690d6815f02bc180989901025c8405b874108ae5fec2d58a24817f02dc12080bf165502de3c59511201502063a0878b008a03f404080b70eca038407688e50f4603f483a86d7004a006c0368073047e2d4caf084e2816f1cec3c5824101fa03840dc8f9d30822e3ca0283bf31320c043a08103003601b405b93f507ee049494680f9004a08fa081c04501fa1d043c58081827205e40408aba81fb01148818e1d048203c606f80ef87320efc83d81c701965044157940281c3090406fc2d5151d03768818e1d07762e0cc9a81c72be501f6c0482ff00f9034616a8994819b32642e78b0a8103440c70e873b0a5e59dc03ec5f31ecd01bec0a90ec80cb) (ReplayFast.packedGroup 6 0x543a0806f01fe086c03a91fb156901bec8b8c69017614bc0448b4f278e16a2030d67728c61894285819309c5015e076800319523692023c0ed0f120054001800b008e172c027caa518a5011e0058903005500e600181d4804f5a04b419339045d004600587890022000c0138039008e20e41cf83c90efe1b5c07688e50f460054027802b00ae173cb958bf280af5cac576404f808e00443c48003004e00e441c839f2c42177c00280ed11ba220c00a85d90b9600345b7852516f5011e00a8a8f004e004407688df002a2ab499c8e22802302cc00a8a8f007200643c488390006009c1cf804f008e0042027ca9b06f62eea008c0270f120054001800b06e61d1446f91a7009e015c568801080af331c1108c52809f005401387890006012e005806715a22fca023c019021e020400c8003004e005410d85cb010a019a01cc0150215009e00a810b004e1b3401c907b002a000c3a0800b283e31a405d852f0116139c86e8409008e1c9402b8635241e0844882836b1f25011e013941f0d9a00e483d8c690176022c86e852f09ce10240018789002a03b447488490e82011c1d08bbb009614bc3c48627013216a2025c0150f1200e40018027283e31a4297808b001603b447488490d9a139c83d80bb21ba102402383a10efe1e0435d86b7177602f49f182bd02ae1d8c02794d52f5a639a023c741008e072402583db1521012ea37844c808f14bc313848903e9009e0288003002a00e43a0802700ae042c219801505660612013c0150216011c01c86d3004e012c04c4047808e00e43698027009641ec3c480030e82002c0378079017a018203cc6d30f12005437980cb29f61df2037c7410f12011c00180bb00c316a4687404780721b4c013804b008e1e2400a800b1f3a41ec3a089570a56149c297967727ba1a6c1e781312f52648a013c0270a5641e2025d1030f125dd4369907b002a442cb3b808b268a4372023c0030e82012a01cc039016600545474039802a396c001801918b2043c10d801513a22ab2005c045002a00e4b40803900c2011400580150e6a025a005c0450072018400a873d0016023c2e58c9880171c9c39a873b000601143c48061001600e400a920f008e5e5c556404780f2086c2e58127173900e60058061008a1e2400a873d0e761cd439387150e1a011c01c8def00de020c2c6809b0156086c90740ab8e86237c8d385cb0159026e2b9853f284e10bc7de9175199d020e041806f001600e4022804700c2026c29f842f23ba333a04dc73d008a00540308047000601bc041873b0e4e396c1868967283a5314a6b8747108a232410d811711ba06144139867032e388c5a380d70899020e022806f001600e4a0f804700c21e2400a873b0e4e5e5c0c1810f0436172c0c6406f8e1a011401c804700c21e2400a873d00de4474059971280df011401c8047002a1cf40479875008e1cf40228039002a023cbf8804700c215e4386873d008a002c01c87270e7600543c4808f00de538c474884911ba209c46f8833298a020c2c696e726760e8c8c78c1a81070184023804500721cf400a808f2e2501be00180150b96369201cc04700c2011400a806f0106011c00580450f121cf4393870d013600e413780b316a6086ca0d8cbe8137020c0238061008a005439e809b014f5a0c2eb85cb045a2f9a041c047008a005439e808301fe086c04dd4c50a8d020e023804500c20054037c58f0105011e39a8045002a5a84023800b008a1c54ca8806f203210bc7de8ccf22ea48bc2468775276901be023800b0e2a1b240c540478e6a011400a96a101361cd439d837100de0c04895800b00c21b2c26f85a9008d01be0308045002a01ba04dc735008a0054b42873b06e21cf468195c11cd501be22f8082808f15dcbb3400b8e7a00640058045002a1cd4b42873b00c21c9c04b8019002a011c2e58e7c808f00641b88047002a01bc18691c30842020e2e5800c80df0054041801980060062005c0450e6a1cec1b8873d00de026c00580a718722e94791803b18b9029e0228735002a5a1439d837100c21cf4041862f0e4e0c3446988af2ef1002e3c4873d0e6a261461197971e46002a04dc735008a0054b50406f808a005439a806100de025e2e58c9e80df011400a873500c21cf403780838b963432037c7350e76029a030c7350e7a1cec037806106e2322c67b89b517f901860228061002a1cf4386800300321b2404b8083036e042a041c061012e03fc10d873d00060064037804500ce0054393874511be239440991a70f46020a04bc06f00060114030873d00ce00643c480150e761c9c386874511be239440991a70f46025c2c681490107020c8fd80ce812f011403080030e6a1c9c037873d00ce00643c48015010a086c0c2874511d2212447287a31c46489488081c90a2a2aea042c74511be239440987a30106274472d408381a62e62037c04500c21e2400a873d0e761cd4bcb806f00060064033810f06c6042cca882b305561a849de406f808a1e240309797002a1cd45b64061808a005439a873d0e7601841b89685191633dcae08e4c80c3011400a80611c021cf4001872700de1d1c46f8061003201143c480150e761c34059808304de0c0404293392d01021618d8bf880df1cf40018019008a1e24386806f016609bc0418ad331b2160a041c061008a)))) (q (q (ReplayFast.packedGroup 6 0x55dc751803d008e0fbc1538eb8808f1c8c1b598f5321263dc75c403d8e4a1d8c391876100d201540a094d9057d00ee3b1803b0fee367a01dc02302421c8c01d8005145900ee3ad872301ca52840fd8a391d3d00e6002806880470014386871300720314063921d00760fbc1f4928303be0d5c011403b80721c8c03487630eb61d847538ebb00760d9c75281bd026e4c440908a2d01e900e639180e50072032c1838ebb2e420d9a01dc7630eb61d840a1921701e9008e39287630eb61c8c3b08121004500e6386875b05ba4f3a018c7250e4634ca014cc1f1d35008e0d680fa800f008c0038dd1004600ec02240078052001c0188263060100a60228023005200e46e8803b802a172c6f34039808a00c43c68333060100a6018835f008a08ec01e878d0046001c01c8d7b060200a469d939f16a25e5c5ef8dd71bea18d40c54039860200c40228693002a0682014c735079205640ee81711b11008e33180070062008c1808d4b27120e6ccaa803b136a029401c402380460904018878706025e5c5a34023805209040114029805200f612095ae80772bfc28e85cf002a0122014c029060200c43c38723000e1d9c01d803d1a4658841cb8b350baa173cabc80a8807b001c6eb97b91afa208431a88170f46432cafc971c807700c439c803b0a76088c018878706025c749d986d70efe0e84be290b31e8e34f201dc031079214ec0f2402380460032014c00700621c8c0148ba9184e330c180878704461d9c01c8397196a375cbdc8cdb1042205c0914039962a00549ad4029800e00c4391873506021e1c3b3827b005226d44a08bc50076465c5f095b107ba0924574402980621c8c00387870ece0c0439a895d189600ec8cb814b18760e5c1ee8aff0492173c00640238b962f52003c3010d9e011c01180310eca0c04367875d282a1b24003874107ba00a400a803d13665232014d5650256375c69b402386021b3c3b2875d282a2f4ccaf85d3002a2f6a003c00700461b343698dc50bae374a011c0070052008c18086c919b62f844da830d2d8e37d440d8827047600c40c0807b02521ccc81182508047001c01c814a800f001c1b686a5005200c41808d4b0d9e02540118c27008a00540b2800d093231aa011c0310602008c6eb8ba9009605945ef404b8c5e228424c8bdb002a0032011c30100621b5c36c846917be375c63540078d4a00a43b2875d00621c8c18094150d9e001c025804f1da60eec06a918d15c66574011404f996a30ec5dc8d2f165201dc0b3404b8d9e1d943ae94150d4a012c0958d3680971b3c01887350d4a1d7400a91fd02ca0034cc485cd1a5d011e62f85d718c100a601486d1060100a63b2803106be1ce41df802880731b241804031800a375402285cb002a37aa00cc01922e600c4114804705f200e2023d51b22e500e62b99169207100c62d08019002a0f5417c8aad0062319c2544031873a3902013c121207a08ac7b94019808a00540028e4d190a275c00c8bf7004e0c042d096eb007e392401889b519e22a3c83d80150f0e5a0c29d93d32e3a1b5ca85402780322fdc17a823921da00147268e2f004e0c0c1ae90390b0a2ada013c06308be081a00cc045000a393400a87870e462a3c88e968280230e5c0368087011a027c0af815b01e500160228003001600540088005073a247c013801920f600e4028804700961d84389804f00d6019c1d083cf019617c402b4067873a247c01c907b0f125e5c005877f00264fe4c6a82e515c6586c09d404b800a00443c4839d123e0064023803900a241ec01397970006002c59e804b0192004c2f883a100af3d5c0e485cb28de00aa025c00500220e7448f8015003241ec027806b0f12000c3a080cb2a160f3c174966e808f41ec3c480152eea440c027970a803300440028789003209bc0018c592f2e1d041b48a18804f005400680270022001422f87892f2e0054027804b008d013e00187410209012e1ce8c45086e5e4c0499202808f0044002839d123e005483d806b2216117c0088789000a5e5c3a0869b073a247c001800b0b523e6c9ee8a2501d6046201cca9d20f600540358c68804f0054006845f000600443c480052f2e1d0400c8c5904de1a6ccb2400580220054001800b000a009c1b9874511be469c023804b009e00e402b8c0b2ae6023c0534057800600541b987450f1263645688da4809f1e2400a804e8097000c00a8027000a0dcc3a287890095011e3c48015198e2b445d74039802a006401c800306e61d144748849066a2efc50a8bca804f009c02385cb000a000c033878900161d144748ad100f2212450a8baa808f0014395872d0b9633aa013c0050032004401c85cb000a1e24001800b00ce011c39580271c662fda013c005002a023c3a2802711bd011e5f88c7f31b238ba01cc7250d9206da002c00b000a1e241e4877f0dae03b447287a3002a000c37c803905f2020a01cc047002200141cb80ed0f120054001800b31b22b4401597d30b9620e402b4005807201d402380ed11be469c00a800300f247fc1878081010a00346078bf30b1e155ca3980051819021600180ed0072011c03a807901020c3c2e58bfb010a02745fc408581da237c45b95150b62511a041d7410055020646f91a72f7101e63c4801500162ad4568802b0b9634a203ac047007203b446f91a70022) (q (ReplayFast.packedGroup 6 0x1c403a87730ede1dacc99838d07160984136871f06161c740658077010e125cb0e98690336639441d810d00d2086c193862f2c5d000603783970002006400e80730e361054368813d220a43ac32f400180de0002040c5cd00ab172c02a407f80161dfa03ec00f001901ee2848078806f17242e6803680f316bc25b40018b8a000203bc5c7000101d62fb800080e317d4000406f82c60002036c54d000101ae30c8fde802f031400b405fb2921a3200ac395002a013e0098044802b013c2e6824100010036022801500bd0016002800c80d300141b84065800a2c5a02fc0051611017600289ce80b700144ef4057800a38d202ac0051c0d014e0028ce8809f001463e403f800a384a01dc0051b1500de0028e24806b00146454031800a33da016c00517f900a60028d56804f001432296d3001900860228005002a5c3200fc6cf085a05da00ec5c300010066b74800080271b4c023400f8fee661cc39952c801b090400085cb1c9900260088ed8800f00d42f885f30052168483480070502663a003c0290b425244018800d006a183c2f9802d000e004c00a80190ea245a406d800f00be017443e80090176007c3aa801d04fe05540a78026803b524408c8195072e40b2007c02900321d4401485a1292200c401a860f005a001c009805d10fa1d5400e800f1421006601485a1292200c400680350c1e17c401680070ae6004c00a91731db600ec01b805d10fa007401080190966065477a8a11189a2baa01dc0290b42546201bc0370076118479c9045051e01fa01dd09b1e660a3c8214037a14a41241478f40801f00640ca400d805200d4307878d001a02ecc44800f001a00a401685a1006a17c40098015006e4774273403781761b2c08f8f590975003e01485a1006a183c00787650231003e0078029005a1684a4884e6801f00a401a800d0176183c3c69888801b00a401685a1256600d430785f10be6005439a80cb006e022401f800f030e138c5c284090076065403493ad2a6218d4006403b9dc65e4c31a803a807f02242708fb901ee57f4365914e806f00a401a85f1005a168400a91bd00ba54ac08f802100ae12ea01ac02d005216843c6957d0c4900c68de8028805b4c3c014c8ef296200a401f8013002a000439a878d005a3f2c07192792afa486c89d836103f664fc0f6869904ee00dc00e8c6902b22d3c181813b171e0894185803100aa00d45c885cd17da2facb5b8b9680630054ab39683281a5a02016d4b103f661fa00cc0150e6a02840ff91bf02d9004e0098019005352c493b913730fd006600985a11db5004e00c80e500320a04009803f060d004e00c802d0e6a1e3406180c70be2004c02980290c4a36ec1ce9140805b168483482810e6a032c03e921c80534824b2587352a861e3401185a10052032c2f3886d16b900a6b2587352a861e3406392df1ae5006600a87350f1a0bec3fb82b7003200946ee95432c96482401498df0a0a00b431296e5072a0e148a09807033500a617d87f70e6a0adc00c80252c96550c6ee80150f1a01aca278b5d079a21b4aec853731121392012c0150be6036200cc78d1ff2168400380bd017202ec3fb82b7050e005439a878d10fa5fec3cf805d2a3255f4c29801f003a008409d805b096600640188025005a5a7c0aa92390d3e645463c832b1e123c3c014846104563eaa014d09b04b2419200cc0150b42017401080bd0fee016c25980072afa546443e97fb0f3e02e4c29801d02da3bd42a880bb00021cd43b286d1009e01b406a96cb06c2645401480191e4a04540324019803200aa036c5cd143901ae06593b923d101a60ca8c4511a9019e0228003802a000a031c0150001006e00d80f880c3006c0304059803606da016c01b0059015e00d8dee80a3006ca3b404f8036321a025c01b0b19012600d882a808f006c94f40418036447201ec01b032500ee00d977c8063006c4e540258036457a011c01b0ecd003600d87208007172c000c04500020014b50804500361e240118d610006447460896851cba38fc64f800d0062343401d8e7d00de009201dc4211bc900c600d878900463584001911d1822327c39980311b560e6c5eb8def1cfa5bb4741403185ee0e8cca398ab2d760f6474182611cfa211c9b4981c8047006c0018b4d2da639f2001cccb001a00145848003008a1e3422f900a8007000c018802303961132011c57302022d8c0118b792a7a0854022403180060484080803100761d4422f957d1ed500ee22f8f6322824a3c89c80592a2e1d52018c111022a2d8a014c0db331607ec3aa40259bae3a0a001c0a30006051a011c2291bf5006e39287630ec2006c020823926660824a38401b804a001400d87630ec2008c24987f7058200c2011c0290076043400280230e4628b42cc87230fee54b41b5403b800a006c39287630e461d847568c1f0fee0b02014c763025a1d8400d87630fee0b0400287250e4600a2012d57d000a006c39287630e461d8476d949102320b0451681210051008e01180251d6e1c8c75d847f0926122c75a8eb91d66001403485810fee3a62012c02309223aea011c7250e46253200dc02300361c8c55185a91d79008ec80801b8046006c038802500da50049fa40238e1a00ec0118f2b01d248fa011c03b00461d8c391876124fa4c6ca8d847f0922486c3fb819b09ce) (ReplayFast.packedGroup 4 0xda400981e7133201acb20850f00d201540c788b9111a01341cb8f25011a31ec1548402802700440228789072e247c1e683cb0c4a442408c401180221e2c0248367005d0046008801305420e5c0414013802200548fb8019072e004c136993300121a9400d801d0d5a06ec05e8680803b0074541401ba3ee0e5c04986d304e264cca6698eb070e3eec005801a803b47dc049801d02b62c940058784803b0e5c1c5991b03350066369827104da64cc1cb806f071653348b5831d0d7a1ab400c4015802209b41309933001200540008005072e00fc01b806f07161c7c1858719003a01dc3bf807100ea125c3ae80cb26ae021c45c82c10336460c190403780fe1e2401b403f802209840008005001218b400a86d70d5622e4036806f0b9a014c2a2803e80db01b40008005001218b400882610dae1aac45c9183002a0e5c1c5830b00460aa4afa406d872e1e243b7804707161c7c01b801c808f1e2401b806e80230e5c1c6806f002251140404011872e0e340378001000a002400a80110da61734bc8805280230e5c02383890e320e34037815b2a6a032416f86810f0900260108009002249f4c47401980320074036813c80e7142c03c4001872e01cc0004083808e0112039c6d1008e0df401b4001802a52cc010837d072e01bc6a794150002))) (q (q (ReplayFast.packedGroup 3 0x7a4020802b005a489442191a7002a0014000822d23f600a200ac6cf007a4f1a009c0450102018a008c77d0f021b5c1d086fc80030114000807d006500268d8801e80030e5c008800100265b2c02380228003004c00883972d9601bc39e831500be0f240008005001218b43ae89fb0efe22dc36b88c70b9a5d4401d40118022004e1cb804e8023011400880130ef20f341e583bb00020024352839700c617c403d8015123e032c043985303320e0c02880190c160da4792805480331dcc9378626802b17c403189990b9a0172009c001008a1e2402c806300220f341e583bb000a00243528397123e002c3be86d700e6) (ReplayFast.packedGroup 2 0x18428a82ac8013004c3c48041000a016c01c800b0be600242d493d3017617cc01682f70052016c3c4800b004a05740108065008641dc01882df2a1500262f985f10d9e1e2402080630a5610bc4bc91ad0012009406580910dda6072002c04b004d000601c80130ae61664551857b0f12509c00681c90a56)) (q (ReplayFast.packedGroup 1 0xd2000c0450002000c02b4001808a003400780630b96004c3c4800d00820004019878900260104016802b05ee001402d800b0d9e00243be80170022) (ReplayFast.packedGroup 0 0x1000e0112000c00100ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40940 : (runProg 6 (evenMask 217) (s40940,get4 s40940 0) p40940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,Z7337,(R u1 Z3 1)⟩,⟨(R u1 Z825 1),Z4655,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R Z5278 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z5711 u106 106),Z2463,Z2463⟩⟩,⟨⟨Z272,Z3715,Z7661,Z272⟩,⟨Z1073,(R Z4826 u76 76),Z1073,Z1073⟩,⟨Z1855,(R (R Z5374 u90 90) u106 106),Z1855,Z1855⟩,⟨Z2656,Z5830,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3988 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R Z4941 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2010 71),(R Z5477 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),(R Z6936 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4335 u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1484,Z5036,Z1484,Z1484⟩,⟨Z2249,(R Z5598 u106 106),Z2249,Z2249⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7097 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3568,(R Z7472 u52 52),(R u65 Z23 65)⟩,⟨Z873,(R (R Z4742 u76 76) u107 107),Z873,Z873⟩,⟨Z1726,Z5305,Z1726,Z1726⟩,⟨(R Z2502 u110 110),Z5733,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u7 Z304 7),Z3763,(R Z7716 u52 52),(R u7 Z304 7)⟩,⟨Z1106,(R Z4845 u76 76),Z1106,Z1106⟩,⟨Z1898,(R Z5397 u90 90),Z1898,Z1898⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6162 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4064,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1309 u28 28) u30 30),Z4960,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u56 Z2049 56),Z5504,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6988,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4431 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5202 u90 90),Z1553,Z1553⟩,⟨Z2285,(R Z5623 u107 107),Z2285,Z2285⟩,⟨Z3333,Z7146,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3614,(R (R Z7529 u28 28) u52 52),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4778 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1764 u106 106),(R Z5332 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2550 121),(R Z5768 u106 106),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3823,(R Z7755 u28 28),(R u71 Z325 71)⟩,⟨Z1128,(R (R Z4869 u76 76) u107 107),Z1128,Z1128⟩,⟨(R u46 Z1926 46),Z5427,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2767 u125 125),Z6885,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4208,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1375,Z4985,Z1375,Z1375⟩,⟨(R u57 Z2089 57),(R Z5532 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7029 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z746 71),Z4508,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1588 127),Z5228,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5657,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3390,(R Z7217 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3651,(R Z7596 u28 28),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1023,(R (R Z4797 u76 76) u90 90),Z1023,Z1023⟩,⟨Z1819,(R (R Z5353 u90 90) u106 106),Z1819,Z1819⟩,⟨Z2612,(R Z5797 u107 107),Z2612,Z2612⟩⟩,⟨⟨(R u71 Z364 71),Z3860,(R Z7815 u52 52),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z4921 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1972 u110 110),(R Z5455 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2832 56),Z6903,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z632,(R Z4272 u90 90),Z632,Z632⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5012 u106 106) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2160 u58 58),Z5564,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3204 126),Z7071,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z788,(R Z4592 u107 107),Z788,Z788⟩,⟨Z1633,Z5254,Z1633,Z1633⟩,⟨(R Z2422 u63 63),(R Z5678 u107 107),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3445,(R (R Z7255 u28 28) u52 52),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R Z7393 u52 52),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z4679,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z5717 u107 107),Z2472,Z2472⟩⟩,⟨⟨Z288,Z3725,(R Z7683 u52 52),Z288⟩,⟨Z1077,(R Z4831 u76 76),Z1077,Z1077⟩,⟨(R u68 Z1859 68),(R (R Z5378 u90 90) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z5841,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z431 65),(R Z3999 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4945 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u71 Z2018 71),Z5483,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z6949 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z680,Z4376,Z680,Z680⟩,⟨(R Z1495 u125 125),Z5045,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2253,Z5604,Z2253,Z2253⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7103,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7501,(R u65 Z31 65)⟩,⟨(R u20 Z879 20),(R Z4746 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1738,(R Z5316 u90 90),Z1738,Z1738⟩,⟨Z2507,Z5748,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z309 7),Z3780,(R Z7734 u28 28),(R u7 Z309 7)⟩,⟨Z1112,(R Z4853 u76 76),Z1112,Z1112⟩,⟨Z1903,(R Z5403 u90 90),Z1903,Z1903⟩,⟨(R (R Z2740 u54 54) u61 61),Z6370,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4967,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z5513,Z2061,Z2061⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4447,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,Z5210,Z1558,Z1558⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5628,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3341,Z7154,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R Z7559 u52 52),(R u65 Z68 65)⟩,⟨Z954,(R (R Z4784 u76 76) u90 90),Z954,Z954⟩,⟨Z1787,(R Z5338 u90 90),Z1787,Z1787⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5774 u106 106),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z3828,(R (R Z7761 u28 28) u52 52),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z4874 u76 76) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z1933 46),Z5436,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z2803 126),Z6889,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z559,(R Z4219 u107 107),Z559,Z559⟩,⟨Z1379,(R Z4993 u107 107),Z1379,Z1379⟩,⟨(R u57 Z2102 57),Z5540,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7039,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z758,Z4531,Z758,Z758⟩,⟨(R u127 Z1592 127),(R Z5237 u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5663 u106 106) u107 107),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3417,(R Z7236 u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3663,Z7614,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R (R Z4804 u76 76) u107 107),Z1046,Z1046⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5357 u90 90),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R Z2635 u52 52),(R Z5803 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3864,(R Z7828 u52 52),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z4925,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,Z5462,Z1977,Z1977⟩,⟨Z2863,Z6911,Z2863,Z2863⟩⟩,⟨⟨Z644,(R (R Z4279 u90 90) u107 107),Z644,Z644⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5016 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2207,Z5570,Z2207,Z2207⟩,⟨(R u127 Z3242 127),Z7077,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z800,(R Z4607 u107 107),Z800,Z800⟩,⟨Z1640,Z5261,Z1640,Z1640⟩,⟨(R Z2427 u63 63),Z5683,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3469,Z7274,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3527,Z7436,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z4734 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5290,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2488,(R Z5721 u107 107),Z2488,Z2488⟩⟩,⟨⟨Z292,Z3735,(R Z7692 u28 28),Z292⟩,⟨(R Z1097 u30 30),(R Z4836 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u68 Z1863 68),(R (R Z5384 u90 90) u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z5855,Z2665,Z2665⟩⟩,⟨⟨Z452,(R Z4020 u76 76),Z452,Z452⟩,⟨(R u57 Z1245 57),(R Z4950 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2023 71),Z5489,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2952 121),(R Z6961 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z689,(R Z4387 u107 107),Z689,Z689⟩,⟨(R Z1499 u125 125),(R Z5194 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2257,(R Z5610 u106 106),Z2257,Z2257⟩,⟨(R u126 Z3306 126),(R Z7118 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7512 u28 28),(R u1 Z40 1)⟩,⟨Z884,(R Z4769 u76 76),Z884,Z884⟩,⟨Z1751,(R Z5320 u90 90),Z1751,Z1751⟩,⟨(R u57 Z2524 57),(R (R Z5756 u106 106) u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z315 7),Z3787,(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨Z1118,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1118,Z1118⟩,⟨Z1914,(R Z5410 u90 90),Z1914,Z1914⟩,⟨Z2748,(R Z6410 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z517,Z4091,Z517,Z517⟩,⟨(R Z1363 u28 28),Z4972,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2074,(R Z5522 u106 106),Z2074,Z2074⟩,⟨(R u57 Z3033 57),(R Z7007 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4475 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1578 u63 63),Z5215,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u46 Z2300 46),Z5634,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3376,(R Z7168 u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R Z7588 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z4788 u76 76) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1794,(R (R Z5343 u90 90) u107 107),Z1794,Z1794⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5781 u106 106),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3833,(R (R Z7766 u28 28) u52 52),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z4879 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1951,(R Z5444 u106 106),Z1951,Z1951⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z599,Z4235,Z599,Z599⟩,⟨Z1386,Z4997,Z1386,Z1386⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5545 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3117,Z7049,Z3117,Z3117⟩⟩,⟨⟨Z774,(R (R Z4556 u106 106) u107 107),Z774,Z774⟩,⟨(R u127 Z1598 127),Z5245,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5667 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3425,Z7244,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3689,(R Z7633 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z4808 u76 76),Z1054,Z1054⟩,⟨Z1847,(R (R Z5364 u90 90) u107 107),Z1847,Z1847⟩,⟨Z2644,Z5817,Z2644,Z2644⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R Z7840 u52 52),(R u1 Z389 1)⟩,⟨(R u56 Z1191 56),Z4930,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1987 7),(R Z5467 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2869 127),Z6921,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z651,(R Z4285 u90 90),Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5022 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2213,(R Z5588 u106 106),Z2213,Z2213⟩,⟨(R u127 Z3246 127),Z7084,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z807 u76 76),Z4631,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1653,(R (R Z5268 u106 106) u107 107),Z1653,Z1653⟩,⟨(R u127 Z2435 127),Z5691,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3475,(R Z7290 u52 52),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R Z7442 u52 52),(R u1 Z18 1)⟩,⟨Z859,(R Z4738 u76 76),Z859,Z859⟩,⟨Z1706,Z5296,Z1706,Z1706⟩,⟨Z2498,Z5727,Z2498,Z2498⟩⟩,⟨⟨Z296,Z3753,Z7708,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4841 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1879,(R Z5391 u90 90),Z1879,Z1879⟩,⟨Z2706,(R Z6062 u28 28),Z2706,Z2706⟩⟩,⟨⟨Z461,(R Z4035 u76 76),Z461,Z461⟩,⟨(R u121 Z1277 121),(R Z4956 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2038 56),Z5495,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2957 121),Z6978,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z702 u110 110),Z4403,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1541 126),(R (R Z5198 u90 90) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2261,(R Z5615 u106 106),Z2261,Z2261⟩,⟨Z3323,(R Z7130 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,Z7518,(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4774 u76 76) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1760 u106 106),(R Z5325 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2542 121),(R Z5762 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3805,(R Z7750 u28 28),(R u71 Z320 71)⟩,⟨Z1124,(R (R Z4863 u76 76) u106 106),Z1124,Z1124⟩,⟨Z1922,(R Z5422 u107 107),Z1922,Z1922⟩,⟨Z2758,(R Z6554 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4191 u90 90),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1368,(R Z4981 u106 106),Z1368,Z1368⟩,⟨(R Z2081 u120 120),Z5526,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3048 121),(R Z7020 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4480 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,Z5223,Z1582,Z1582⟩,⟨Z2332,(R Z5653 u106 106),Z2332,Z2332⟩,⟨Z3384,(R Z7200 u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3644,(R Z7592 u28 28),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u20 Z971 20),(R (R Z4792 u76 76) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5347 u90 90),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2607,(R Z5791 u107 107),Z2607,Z2607⟩⟩,⟨⟨(R u7 Z344 7),Z3841,(R Z7801 u52 52),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z4885 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,Z5448,Z1963,Z1963⟩,⟨(R u56 Z2826 56),Z6897,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z625,(R Z4259 u90 90),Z625,Z625⟩,⟨Z1391,Z5004,Z1391,Z1391⟩,⟨(R u46 Z2147 46),(R Z5551 u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3121,Z7061,Z3121,Z3121⟩⟩,⟨⟨Z780,(R Z4571 u106 106),Z780,Z780⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5250,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5673 u107 107),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3433,(R Z7251 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z268,Z3696,Z7640,Z268⟩,⟨Z1064,(R (R Z4817 u76 76) u107 107),Z1064,Z1064⟩,⟨(R u68 Z1851 68),(R Z5368 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z5823,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z415 65),(R Z3976 u76 76),(R Z7849 u52 52),(R u65 Z415 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4937 u90 90),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u7 Z1995 7),(R Z5473 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6926,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4300 u90 90),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1473 u61 61),Z5030,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2245,Z5592,Z2245,Z2245⟩,⟨(R u127 Z3256 127),Z7088,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z811,Z4644,Z811,Z811⟩,⟨Z1657,(R Z5272 u106 106),Z1657,Z1657⟩,⟨(R Z2449 u107 107),Z5703,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3505,Z7302,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3515,(R Z7341 u52 52),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4659,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1668 1),(R Z5279 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u46 Z2465 46),(R Z5712 u106 106),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z284,Z3716,(R Z7671 u52 52),Z284⟩,⟨Z1074,(R (R Z4828 u76 76) u106 106),Z1074,Z1074⟩,⟨Z1856,(R (R Z5375 u90 90) u106 106),Z1856,Z1856⟩,⟨Z2657,Z5833,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z427 65),(R Z3989 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4942 u90 90) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2012 71),(R Z5479 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6938,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4351,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1485,Z5037,Z1485,Z1485⟩,⟨Z2250,Z5600,Z2250,Z2250⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7099,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,(R Z7481 u52 52),(R u65 Z28 65)⟩,⟨(R u20 Z875 20),(R Z4743 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1729,Z5308,Z1729,Z1729⟩,⟨(R Z2503 u110 110),Z5734,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 Z305 7),Z3775,(R Z7721 u52 52),(R u7 Z305 7)⟩,⟨Z1108,(R Z4847 u76 76),Z1108,Z1108⟩,⟨Z1899,(R Z5398 u90 90),Z1899,Z1899⟩,⟨(R (R Z2718 u84 84) u120 120),Z6178,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4067,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4961,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z5509,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6990 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4432 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,(R Z5203 u90 90),Z1554,Z1554⟩,⟨(R (R Z2289 u106 106) u107 107),Z5625,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3335,Z7147,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3615,(R Z7544 u52 52),(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,(R Z4779 u76 76),Z917,Z917⟩,⟨Z1765,(R Z5333 u90 90),Z1765,Z1765⟩,⟨(R u121 Z2551 121),(R Z5769 u106 106),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3824,(R (R Z7757 u28 28) u52 52),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z4870 u76 76) u107 107),Z1129,Z1129⟩,⟨Z1928,Z5431,Z1928,Z1928⟩,⟨(R Z2769 u125 125),Z6886,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z547,Z4211,Z547,Z547⟩,⟨Z1376,Z4989,Z1376,Z1376⟩,⟨(R u57 Z2093 57),Z5534,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7032 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4515 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1589 127),Z5229,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5658,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3412,Z7220,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3653,Z7608,Z194⟩,⟨Z1030,(R Z4800 u76 76),Z1030,Z1030⟩,⟨Z1820,(R (R Z5354 u90 90) u107 107),Z1820,Z1820⟩,⟨Z2613,(R Z5798 u107 107),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3861,(R Z7821 u52 52),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1169 71),Z4922,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1974 u110 110),Z5456,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2838,Z6905,Z2838,Z2838⟩⟩,⟨⟨Z635,(R (R Z4273 u90 90) u106 106),Z635,Z635⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5013 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2194,Z5566,Z2194,Z2194⟩,⟨(R u126 Z3206 126),(R Z7072 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z794,(R Z4595 u107 107),Z794,Z794⟩,⟨Z1635,Z5256,Z1635,Z1635⟩,⟨Z2423,Z5680,Z2423,Z2423⟩,⟨Z3446,(R Z7256 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,(R Z7409 u52 52),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4695,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5286,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2485,(R Z5718 u107 107),Z2485,Z2485⟩⟩,⟨⟨Z289,Z3726,(R Z7687 u52 52),Z289⟩,⟨Z1079,(R Z4832 u76 76),Z1079,Z1079⟩,⟨(R u68 Z1860 68),(R (R Z5380 u90 90) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z5843,Z2662,Z2662⟩⟩,⟨⟨Z436,(R Z4007 u76 76),Z436,Z436⟩,⟨Z1235,(R Z4946 u90 90),Z1235,Z1235⟩,⟨(R u71 Z2019 71),Z5484,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6953,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z681,Z4379,Z681,Z681⟩,⟨(R Z1496 u125 125),Z5049,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2254,Z5606,Z2254,Z2254⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7105 u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R Z7502 u28 28),(R u65 Z32 65)⟩,⟨Z881,(R Z4747 u76 76),Z881,Z881⟩,⟨Z1741,(R (R Z5317 u90 90) u106 106),Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R (R Z5753 u106 106) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3783,(R Z7737 u28 28),(R u7 Z310 7)⟩,⟨Z1113,(R Z4854 u76 76),Z1113,Z1113⟩,⟨Z1905,(R Z5404 u90 90),Z1905,Z1905⟩,⟨(R (R Z2741 u54 54) u61 61),Z6374,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z509,(R Z4083 u106 106),Z509,Z509⟩,⟨Z1341,Z4968,Z1341,Z1341⟩,⟨Z2067,Z5514,Z2067,Z2067⟩,⟨(R u57 Z3021 57),(R Z6996 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4451,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,(R Z5212 u106 106),Z1559,Z1559⟩,⟨(R (R Z2293 u76 76) u107 107),Z5630,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3372,(R Z7156 u52 52),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7562 u52 52),(R u65 Z69 65)⟩,⟨Z958,(R (R Z4785 u76 76) u90 90),Z958,Z958⟩,⟨Z1788,(R Z5340 u90 90),Z1788,Z1788⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5775 u106 106),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3829,(R Z7763 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1139 7),(R Z4876 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1935 46),Z5437,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u126 Z2806 126),Z6890,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4223,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1381,Z4994,Z1381,Z1381⟩,⟨Z2105,(R (R Z5542 u106 106) u107 107),Z2105,Z2105⟩,⟨Z3102,Z7040,Z3102,Z3102⟩⟩,⟨⟨Z770,Z4535,Z770,Z770⟩,⟨(R u127 Z1594 127),Z5239,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5664 u106 106),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3420,Z7240,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3665,(R Z7616 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z4805 u76 76),Z1049,Z1049⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5358 u90 90),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2640,(R Z5805 u107 107),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z369 71),Z3866,(R Z7832 u52 52),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z4926,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),(R (R Z5464 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2865 127),(R Z6915 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z646,(R (R Z4280 u90 90) u107 107),Z646,Z646⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5017 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2209,Z5579,Z2209,Z2209⟩,⟨(R u127 Z3243 127),(R Z7080 u52 52),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z804,(R Z4615 u107 107),Z804,Z804⟩,⟨Z1642,Z5262,Z1642,Z1642⟩,⟨Z2429,Z5685,Z2429,Z2429⟩,⟨Z3470,(R Z7276 u52 52),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3528,Z7437,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z4735 u76 76) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z5292,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R Z5723 u107 107),Z2489,Z2489⟩⟩,⟨⟨Z293,Z3742,(R Z7693 u28 28),Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4838 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u68 Z1864 68),(R (R Z5385 u90 90) u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,Z5858,Z2694,Z2694⟩⟩,⟨⟨Z453,(R Z4024 u76 76),Z453,Z453⟩,⟨(R u57 Z1248 57),Z4953,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,Z5490,Z2024,Z2024⟩,⟨(R u121 Z2953 121),Z6965,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z692,Z4391,Z692,Z692⟩,⟨(R u126 Z1530 126),(R Z5195 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2258,(R Z5611 u106 106),Z2258,Z2258⟩,⟨Z3317,Z7123,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7514,(R u1 Z41 1)⟩,⟨Z897,(R Z4771 u76 76),Z897,Z897⟩,⟨Z1754,(R Z5321 u90 90),Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R (R Z5757 u106 106) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3789,(R Z7743 u28 28),(R u7 Z316 7)⟩,⟨Z1119,(R (R Z4860 u76 76) u106 106),Z1119,Z1119⟩,⟨Z1919,(R Z5413 u90 90),Z1919,Z1919⟩,⟨Z2749,(R Z6538 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z518,Z4092,Z518,Z518⟩,⟨(R Z1364 u28 28),Z4977,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2077 u120 120),(R Z5523 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3034 57),(R Z7014 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4476 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),Z5216,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u46 Z2304 46),Z5636,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3378,(R Z7170 u52 52),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3637,(R Z7589 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z4789 u76 76) u90 90) u106 106),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1797,(R Z5344 u90 90),Z1797,Z1797⟩,⟨Z2599,(R Z5784 u106 106),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z338 7),Z3835,(R (R Z7768 u28 28) u52 52),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z4881 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,(R Z5445 u107 107),Z1954,Z1954⟩,⟨(R u126 Z2818 126),Z6894,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z609,Z4239,Z609,Z609⟩,⟨Z1388,Z4998,Z1388,Z1388⟩,⟨Z2140,(R Z5546 u106 106),Z2140,Z2140⟩,⟨Z3118,(R Z7051 u52 52),Z3118,Z3118⟩⟩,⟨⟨Z775,(R Z4559 u106 106),Z775,Z775⟩,⟨Z1600,Z5247,Z1600,Z1600⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5668 u106 106),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3427,(R Z7246 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3690,Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1056,(R Z4809 u76 76),Z1056,Z1056⟩,⟨(R u68 Z1848 68),(R Z5365 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2645,Z5818,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z392 1),Z3898,(R Z7844 u52 52),(R u1 Z392 1)⟩,⟨(R u20 Z1193 20),Z4931,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1990 7),(R Z5468 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2874 u120 120),(R Z6922 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z652,(R Z4291 u90 90),Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5023 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2242,(R Z5589 u107 107),Z2242,Z2242⟩,⟨(R u127 Z3247 127),(R Z7085 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z808,Z4632,Z808,Z808⟩,⟨Z1654,(R Z5269 u106 106),Z1654,Z1654⟩,⟨(R u127 Z2437 127),Z5696,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,(R Z7297 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7449 u28 28),(R u65 Z20 65)⟩,⟨Z864,(R Z4739 u76 76),Z864,Z864⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨Z2499,Z5728,Z2499,Z2499⟩⟩,⟨⟨Z297,Z3754,(R Z7710 u52 52),Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4842 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,(R Z5392 u90 90),Z1893,Z1893⟩,⟨(R Z2713 u120 120),Z6114,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z462,Z4055,Z462,Z462⟩,⟨(R u121 Z1279 121),(R Z4957 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2042 56),Z5497,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),(R Z6980 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z703 u110 110),Z4407,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1542 126),(R (R Z5199 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2262,(R Z5617 u107 107),Z2262,Z2262⟩,⟨Z3326,(R Z7132 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3609,(R Z7520 u52 52),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R (R Z4775 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1761,(R Z5328 u90 90),Z1761,Z1761⟩,⟨(R u121 Z2544 121),(R Z5763 u106 106),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3806,(R Z7751 u28 28),(R u71 Z321 71)⟩,⟨Z1125,(R (R Z4864 u76 76) u106 106),Z1125,Z1125⟩,⟨Z1923,Z5423,Z1923,Z1923⟩,⟨Z2761,(R (R Z6562 u28 28) u52 52),Z2761,Z2761⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4195,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1369,(R Z4982 u107 107),Z1369,Z1369⟩,⟨(R Z2082 u120 120),Z5527,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7022,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4481,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1583 127),Z5224,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2334,(R Z5654 u107 107),Z2334,Z2334⟩,⟨Z3385,Z7203,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3645,(R Z7593 u28 28),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4793 u76 76) u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5348 u90 90),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2608,(R Z5792 u107 107),Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3854,(R Z7806 u52 52),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1161 71),(R Z4887 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1966,Z5450,Z1966,Z1966⟩,⟨(R u56 Z2828 56),Z6898,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z628,(R Z4263 u90 90),Z628,Z628⟩,⟨Z1392,Z5005,Z1392,Z1392⟩,⟨(R u46 Z2149 46),Z5559,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3200 126),Z7063,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z782,(R Z4575 u106 106),Z782,Z782⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5251,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5674 u107 107),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3437,(R Z7252 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z269,Z3703,(R Z7641 u52 52),Z269⟩,⟨Z1067,(R Z4818 u76 76),Z1067,Z1067⟩,⟨Z1852,(R Z5369 u90 90),Z1852,Z1852⟩,⟨Z2651,Z5824,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z418 65),(R Z3983 u76 76),(R Z7851 u52 52),(R u65 Z418 65)⟩,⟨(R u56 Z1202 56),(R Z4938 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u7 Z1996 7),(R Z5474 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6927,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z657,(R Z4307 u90 90),Z657,Z657⟩,⟨Z1475,Z5031,Z1475,Z1475⟩,⟨Z2246,Z5593,Z2246,Z2246⟩,⟨(R u127 Z3257 127),Z7090,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z814 1),Z4649,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,(R Z5273 u106 106),Z1658,Z1658⟩,⟨Z2454,(R (R Z5708 u106 106) u107 107),Z2454,Z2454⟩,⟨Z3508,(R Z7322 u28 28),Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R (R Z7360 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),Z4660,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1672 1),(R Z5280 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u46 Z2467 46),(R Z5713 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z286,Z3718,Z7674,Z286⟩,⟨Z1075,(R (R Z4829 u76 76) u107 107),Z1075,Z1075⟩,⟨(R u68 Z1857 68),(R (R Z5376 u90 90) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2658,Z5838,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z428 65),(R Z3991 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4943 u90 90) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2013 71),Z5481,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),Z6939,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u46 Z670 46),Z4356,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1487,Z5038,Z1487,Z1487⟩,⟨Z2251,Z5601,Z2251,Z2251⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7100,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,(R Z7484 u52 52),(R u65 Z29 65)⟩,⟨(R u20 Z876 20),(R Z4744 u76 76),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1734,(R Z5314 u90 90),Z1734,Z1734⟩,⟨(R Z2504 u110 110),Z5736,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z306 7),Z3776,(R Z7725 u52 52),(R u7 Z306 7)⟩,⟨Z1109,(R (R Z4849 u76 76) u106 106),Z1109,Z1109⟩,⟨Z1900,(R Z5399 u90 90),Z1900,Z1900⟩,⟨Z2719,(R Z6226 u52 52),Z2719,Z2719⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4068,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4962,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2057,Z5510,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4435 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,(R Z5206 u90 90),Z1555,Z1555⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5626,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3337,Z7148,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R Z7550 u52 52),(R u65 Z66 65)⟩,⟨(R u20 Z926 20),(R Z4780 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1770,(R Z5335 u90 90),Z1770,Z1770⟩,⟨Z2556,(R Z5770 u106 106),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z330 71),Z3826,(R Z7759 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z4871 u76 76) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1929 46),(R Z5433 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2770 u125 125),Z6887,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z550,(R Z4215 u106 106),Z550,Z550⟩,⟨Z1377,Z4991,Z1377,Z1377⟩,⟨(R u57 Z2095 57),Z5535,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7034 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4516 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,Z5235,Z1590,Z1590⟩,⟨(R (R Z2345 u110 110) u125 125),Z5659,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3413,(R Z7225 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3656,(R Z7610 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,(R Z4801 u76 76),Z1032,Z1032⟩,⟨Z1823,(R Z5355 u90 90),Z1823,Z1823⟩,⟨Z2632,(R Z5800 u107 107),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3862,Z7823,(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1171 71),Z4923,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u110 110),Z5457,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2851 u63 63),Z6906,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z637,(R (R Z4275 u90 90) u106 106),Z637,Z637⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5014 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2196,Z5567,Z2196,Z2196⟩,⟨(R u126 Z3208 126),Z7074,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z798,(R Z4599 u107 107),Z798,Z798⟩,⟨Z1637,(R Z5258 u106 106),Z1637,Z1637⟩,⟨(R Z2425 u63 63),Z5681,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3447,(R Z7263 u52 52),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z7413 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4703,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5287,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2486,(R Z5719 u107 107),Z2486,Z2486⟩⟩,⟨⟨Z290,Z3727,(R Z7689 u28 28),Z290⟩,⟨Z1082,(R Z4833 u76 76),Z1082,Z1082⟩,⟨Z1861,(R (R Z5382 u90 90) u107 107),Z1861,Z1861⟩,⟨Z2663,Z5845,Z2663,Z2663⟩⟩,⟨⟨Z440,(R (R Z4011 u76 76) u106 106),Z440,Z440⟩,⟨(R u57 Z1239 57),(R Z4947 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2021 71),Z5486,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z6955,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z683,(R Z4383 u106 106),Z683,Z683⟩,⟨(R Z1497 u125 125),Z5052,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2255,(R (R Z5608 u106 106) u107 107),Z2255,Z2255⟩,⟨(R u126 Z3302 126),Z7107,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,Z7508,(R u65 Z33 65)⟩,⟨Z882,(R Z4749 u76 76),Z882,Z882⟩,⟨Z1744,(R (R Z5318 u90 90) u107 107),Z1744,Z1744⟩,⟨(R u57 Z2512 57),(R (R Z5754 u106 106) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3784,(R Z7738 u28 28),(R u7 Z312 7)⟩,⟨Z1114,(R Z4855 u76 76),Z1114,Z1114⟩,⟨Z1908,(R Z5406 u90 90),Z1908,Z1908⟩,⟨(R (R Z2743 u54 54) u61 61),Z6386,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z514,(R Z4084 u106 106),Z514,Z514⟩,⟨Z1358,(R Z4969 u106 106),Z1358,Z1358⟩,⟨Z2069,Z5519,Z2069,Z2069⟩,⟨(R u57 Z3022 57),(R Z6998 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4471,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R Z5213 u107 107),Z1574,Z1574⟩,⟨(R (R Z2294 u76 76) u106 106),Z5632,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨Z961,(R (R Z4786 u76 76) u90 90),Z961,Z961⟩,⟨Z1790,(R Z5341 u90 90),Z1790,Z1790⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5777 u106 106),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z334,Z3830,(R (R Z7764 u28 28) u52 52),Z334⟩,⟨(R u7 Z1141 7),(R Z4877 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z5439,Z1937,Z1937⟩,⟨(R u126 Z2807 126),(R Z6891 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4228,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1384,Z4995,Z1384,Z1384⟩,⟨(R u121 Z2126 121),(R Z5543 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3106,Z7041,Z3106,Z3106⟩⟩,⟨⟨Z771,Z4539,Z771,Z771⟩,⟨(R u127 Z1595 127),Z5240,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5665 u106 106),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3422,Z7241,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3666,Z7623,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z4806 u76 76),Z1051,Z1051⟩,⟨Z1845,(R Z5359 u90 90),Z1845,Z1845⟩,⟨Z2642,(R Z5807 u107 107),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z370 71),Z3868,(R Z7835 u52 52),(R u71 Z370 71)⟩,⟨Z1182,(R Z4927 u106 106),Z1182,Z1182⟩,⟨(R u7 Z1984 7),(R Z5465 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2866 127),Z6918,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z647,(R Z4283 u90 90),Z647,Z647⟩,⟨Z1447,(R Z5019 u106 106),Z1447,Z1447⟩,⟨Z2210,Z5582,Z2210,Z2210⟩,⟨(R u127 Z3244 127),Z7082,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z805 u76 76),Z4627,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1644,Z5263,Z1644,Z1644⟩,⟨(R u127 Z2430 127),Z5687,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3471,(R Z7281 u52 52),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3530,Z7439,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4736 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5293,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2490,Z5725,Z2490,Z2490⟩⟩,⟨⟨Z294,Z3750,(R (R Z7695 u28 28) u52 52),Z294⟩,⟨(R Z1099 u54 54),(R (R Z4839 u76 76) u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1865,(R (R Z5386 u90 90) u107 107),Z1865,Z1865⟩,⟨Z2695,Z5864,Z2695,Z2695⟩⟩,⟨⟨Z456,(R Z4027 u76 76),Z456,Z456⟩,⟨(R u121 Z1274 121),Z4954,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z5492,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R Z6972 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4392,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1535 126),(R Z5196 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2259,(R Z5612 u106 106),Z2259,Z2259⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z7516,(R u1 Z42 1)⟩,⟨Z909,(R Z4772 u76 76),Z909,Z909⟩,⟨Z1757,(R Z5322 u90 90),Z1757,Z1757⟩,⟨(R u121 Z2538 121),(R (R Z5759 u106 106) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3801,(R (R Z7746 u28 28) u52 52),(R u7 Z317 7)⟩,⟨Z1121,(R (R Z4861 u76 76) u106 106),Z1121,Z1121⟩,⟨Z1920,Z5419,Z1920,Z1920⟩,⟨Z2755,(R Z6542 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z519,Z4099,Z519,Z519⟩,⟨(R Z1365 u28 28),Z4979,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2078,Z5524,Z2078,Z2078⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7016,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4477 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1580,Z5217,Z1580,Z1580⟩,⟨Z2310,Z5645,Z2310,Z2310⟩,⟨Z3380,(R Z7186 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3641,(R Z7590 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5345 u90 90),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2602,(R Z5789 u107 107),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z342 7),Z3837,(R Z7780 u52 52),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z4883 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z5446,Z1957,Z1957⟩,⟨(R Z2821 u120 120),Z6895,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z620,Z4248,Z620,Z620⟩,⟨Z1389,Z5000,Z1389,Z1389⟩,⟨(R u46 Z2141 46),(R Z5547 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3119,(R Z7058 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z777,(R Z4567 u106 106),Z777,Z777⟩,⟨Z1606,(R Z5248 u106 106),Z1606,Z1606⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5670 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3428,(R Z7248 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z247,Z3691,Z7637,Z247⟩,⟨Z1058,(R Z4811 u76 76),Z1058,Z1058⟩,⟨Z1849,(R Z5366 u90 90),Z1849,Z1849⟩,⟨Z2646,Z5819,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z396 1),(R Z3973 u76 76),(R Z7846 u52 52),(R u1 Z396 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4932,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1992 7),(R Z5469 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2888 56),Z6924,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z653,(R Z4297 u90 90),Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5024 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2243,Z5590,Z2243,Z2243⟩,⟨(R u127 Z3254 127),Z7086,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z809 u76 76),Z4635,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1655,(R Z5270 u106 106),Z1655,Z1655⟩,⟨(R u127 Z2441 127),Z5698,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3501,Z7299,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R Z7451 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z869,(R Z4740 u76 76),Z869,Z869⟩,⟨Z1720,Z5299,Z1720,Z1720⟩,⟨Z2500,Z5730,Z2500,Z2500⟩⟩,⟨⟨Z298,Z3756,Z7713,Z298⟩,⟨Z1103,(R Z4843 u76 76),Z1103,Z1103⟩,⟨Z1894,(R Z5393 u90 90),Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6130 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4059 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),Z4958,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2044 56),Z5499,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z704 u110 110),Z4425,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1546 126),(R Z5200 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2264,(R Z5618 u107 107),Z2264,Z2264⟩,⟨Z3327,(R Z7133 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3611,(R Z7523 u28 28),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4776 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1762 u106 106),(R (R Z5330 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2547 121),(R Z5764 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3809,(R (R Z7752 u28 28) u52 52),(R u71 Z322 71)⟩,⟨Z1126,(R (R Z4866 u76 76) u106 106),Z1126,Z1126⟩,⟨Z1924,Z5424,Z1924,Z1924⟩,⟨Z2764,(R Z6694 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4199,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1372,Z4983,Z1372,Z1372⟩,⟨Z2083,Z5528,Z2083,Z2083⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7023,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4484,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,(R Z5225 u106 106),Z1584,Z1584⟩,⟨Z2336,Z5655,Z2336,Z2336⟩,⟨Z3386,Z7204,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3647,(R Z7594 u28 28),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R Z4794 u76 76) u90 90),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5350 u90 90),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2610,(R Z5794 u107 107),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z362 71),Z3858,(R Z7810 u52 52),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z4889 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1969,Z5452,Z1969,Z1969⟩,⟨(R u56 Z2829 56),(R Z6899 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z629,(R Z4268 u90 90),Z629,Z629⟩,⟨Z1393,Z5006,Z1393,Z1393⟩,⟨Z2151,Z5560,Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z7068,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z783,(R Z4583 u106 106),Z783,Z783⟩,⟨(R (R Z1630 u30 30) u64 64),Z5252,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u46 Z2370 46),(R Z5675 u107 107),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3441,(R Z7253 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z270,Z3712,(R Z7643 u28 28),Z270⟩,⟨Z1070,(R Z4819 u76 76),Z1070,Z1070⟩,⟨(R u68 Z1853 68),(R Z5371 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2652,Z5826,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3985 u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R Z4939 u90 90),Z1210,Z1210⟩,⟨(R u7 Z1997 7),(R Z5475 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6930 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u46 Z659 46),Z4319,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1476,Z5032,Z1476,Z1476⟩,⟨Z2247,Z5594,Z2247,Z2247⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7091,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u1 Z817 1),Z4651,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R Z5275 u106 106),Z1659,Z1659⟩,⟨Z2459,(R Z5709 u106 106),Z2459,Z2459⟩,⟨Z3509,Z7325,Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,Z7379,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4675,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5283 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2469 46),(R Z5715 u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z287,Z3722,(R Z7680 u52 52),Z287⟩,⟨Z1076,(R Z4830 u76 76),Z1076,Z1076⟩,⟨Z1858,(R (R Z5377 u90 90) u106 106),Z1858,Z1858⟩,⟨Z2660,Z5839,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z430 65),(R Z3995 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4944 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2016 71),Z5482,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6941,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z679,Z4371,Z679,Z679⟩,⟨Z1490,Z5040,Z1490,Z1490⟩,⟨Z2252,Z5603,Z2252,Z2252⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7102,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7491 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z877 20),(R Z4745 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1735,(R Z5315 u90 90),Z1735,Z1735⟩,⟨(R Z2506 u110 110),Z5745,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 Z308 7),Z3778,(R Z7728 u52 52),(R u7 Z308 7)⟩,⟨Z1110,(R Z4852 u76 76),Z1110,Z1110⟩,⟨Z1902,(R Z5401 u90 90),Z1902,Z1902⟩,⟨Z2735,(R Z6342 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4071,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4964,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2058,(R Z5511 u106 106),Z2058,Z2058⟩,⟨Z3018,(R Z6994 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z714 7),Z4439,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1556,Z5209,Z1556,Z1556⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5627,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3339,(R Z7150 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R Z7555 u52 52),(R u65 Z67 65)⟩,⟨Z943,(R Z4782 u76 76),Z943,Z943⟩,⟨Z1773,(R Z5336 u90 90),Z1773,Z1773⟩,⟨Z2560,(R Z5772 u106 106),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z3827,(R Z7760 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z4872 u76 76) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,Z5435,Z1931,Z1931⟩,⟨(R Z2771 u125 125),Z6888,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z553,(R Z4216 u106 106),Z553,Z553⟩,⟨Z1378,(R Z4992 u106 106),Z1378,Z1378⟩,⟨(R u57 Z2100 57),Z5536,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7037,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4523,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,Z5236,Z1591,Z1591⟩,⟨(R (R Z2346 u110 110) u125 125),Z5661,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3415,Z7227,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3661,Z7613,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R Z4803 u76 76) u106 106),Z1044,Z1044⟩,⟨Z1829,(R Z5356 u90 90),Z1829,Z1829⟩,⟨(R Z2634 u52 52),(R Z5802 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3863,(R Z7825 u52 52),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1172 71),Z4924,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1976 u110 110),Z5460,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z2862 127),(R Z6907 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z641,(R (R Z4276 u90 90) u106 106),Z641,Z641⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5015 u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2198,Z5568,Z2198,Z2198⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7075,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z799,(R Z4603 u107 107),Z799,Z799⟩,⟨Z1638,Z5260,Z1638,Z1638⟩,⟨(R Z2426 u63 63),Z5682,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3449,(R Z7270 u52 52),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3525,Z7428,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4704,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5288,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,(R Z5720 u107 107),Z2487,Z2487⟩⟩,⟨⟨Z291,Z3732,(R Z7690 u28 28),Z291⟩,⟨Z1088,(R Z4834 u76 76),Z1088,Z1088⟩,⟨(R u68 Z1862 68),(R (R Z5383 u90 90) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2664,Z5848,Z2664,Z2664⟩⟩,⟨⟨Z446,(R (R Z4012 u76 76) u106 106),Z446,Z446⟩,⟨(R u57 Z1242 57),(R Z4948 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2022 71),Z5488,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2951 121),(R Z6957 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z686,(R Z4384 u106 106),Z686,Z686⟩,⟨(R Z1498 u125 125),(R Z5193 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2256,(R Z5609 u106 106),Z2256,Z2256⟩,⟨(R u126 Z3303 126),Z7112,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3579,(R Z7510 u52 52),(R (R u65 Z34 65) u67 67)⟩,⟨Z883,(R (R Z4768 u76 76) u90 90),Z883,Z883⟩,⟨Z1750,(R Z5319 u90 90),Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R (R Z5755 u106 106) u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3786,(R (R Z7739 u28 28) u52 52),(R u7 Z314 7)⟩,⟨Z1115,(R Z4857 u76 76),Z1115,Z1115⟩,⟨Z1911,(R Z5408 u90 90),Z1911,Z1911⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6394 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z515,(R Z4088 u107 107),Z515,Z515⟩,⟨(R Z1362 u28 28),Z4971,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2071,Z5521,Z2071,Z2071⟩,⟨(R u57 Z3032 57),(R (R Z6999 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4473 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u63 63),Z5214,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2295,Z5633,Z2295,Z2295⟩,⟨Z3375,(R Z7165 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z4787 u76 76) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1791,(R (R Z5342 u90 90) u106 106),Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5779 u106 106),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3832,(R Z7765 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z4878 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z1939 46),Z5443,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4231,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1385,Z4996,Z1385,Z1385⟩,⟨(R u121 Z2128 121),(R Z5544 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3115,Z7042,Z3115,Z3115⟩⟩,⟨⟨Z773,Z4548,Z773,Z773⟩,⟨(R u127 Z1597 127),Z5241,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5666 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3424,Z7243,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3670,(R Z7625 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1053,(R Z4807 u76 76),Z1053,Z1053⟩,⟨Z1846,(R (R Z5363 u90 90) u106 106),Z1846,Z1846⟩,⟨Z2643,(R Z5809 u107 107),Z2643,Z2643⟩⟩,⟨⟨Z387,Z3875,(R Z7838 u52 52),Z387⟩,⟨Z1184,Z4929,Z1184,Z1184⟩,⟨(R u7 Z1986 7),(R Z5466 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2868 127),Z6919,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z649,(R Z4284 u90 90),Z649,Z649⟩,⟨Z1461,(R Z5021 u107 107),Z1461,Z1461⟩,⟨Z2212,Z5587,Z2212,Z2212⟩,⟨(R u127 Z3245 127),Z7083,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z806 u76 76),Z4628,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1649,Z5266,Z1649,Z1649⟩,⟨Z2431,Z5689,Z2431,Z2431⟩,⟨Z3472,(R Z7285 u52 52),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,Z7440,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4737 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z5294,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2497,Z5726,Z2497,Z2497⟩⟩,⟨⟨Z295,Z3752,(R Z7703 u52 52),Z295⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4840 u76 76) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,(R Z5390 u90 90),Z1871,Z1871⟩,⟨Z2700,Z6030,Z2700,Z2700⟩⟩,⟨⟨Z459,(R Z4028 u76 76),Z459,Z459⟩,⟨(R u121 Z1276 121),Z4955,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2036 56),Z5494,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z701 u110 110),Z4399,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1536 126),(R Z5197 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2260,(R Z5613 u106 106),Z2260,Z2260⟩,⟨Z3321,(R Z7129 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,Z7517,(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4773 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1759 u106 106),(R Z5323 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2541 121),(R Z5761 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3803,(R Z7749 u28 28),(R u71 Z318 71)⟩,⟨Z1123,(R (R Z4862 u76 76) u106 106),Z1123,Z1123⟩,⟨Z1921,(R Z5421 u106 106),Z1921,Z1921⟩,⟨Z2757,(R Z6550 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z531,Z4107,Z531,Z531⟩,⟨(R Z1366 u28 28),Z4980,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2079 u120 120),Z5525,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3046 121),Z7017,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4479 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,Z5218,Z1581,Z1581⟩,⟨(R Z2321 u61 61),Z5648,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,Z7189,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3642,(R Z7591 u28 28),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z969 u67 67),(R (R Z4791 u76 76) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1814 u67 67),(R Z5346 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2605,(R Z5790 u107 107),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z343 7),Z3839,(R Z7792 u52 52),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z4884 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,Z5447,Z1960,Z1960⟩,⟨Z2825,Z6896,Z2825,Z2825⟩⟩,⟨⟨Z621,(R Z4255 u90 90),Z621,Z621⟩,⟨Z1390,(R Z5002 u106 106),Z1390,Z1390⟩,⟨(R u46 Z2143 46),(R Z5549 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3120,Z7060,Z3120,Z3120⟩⟩,⟨⟨Z779,(R Z4568 u106 106),Z779,Z779⟩,⟨Z1614,(R Z5249 u107 107),Z1614,Z1614⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5672 u107 107),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3430,(R Z7249 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z267,Z3692,Z7639,Z267⟩,⟨Z1060,(R (R Z4816 u76 76) u106 106),Z1060,Z1060⟩,⟨Z1850,(R Z5367 u90 90),Z1850,Z1850⟩,⟨Z2647,Z5821,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z398 1),(R Z3975 u76 76),(R Z7848 u52 52),(R u1 Z398 1)⟩,⟨(R u56 Z1197 56),Z4935,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u7 Z1993 7),(R Z5471 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6925,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z654,(R Z4299 u90 90),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z5029,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2244,Z5591,Z2244,Z2244⟩,⟨(R u127 Z3255 127),Z7087,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4643,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1656,(R Z5271 u106 106),Z1656,Z1656⟩,⟨(R u127 Z2443 127),Z5700,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3503,Z7300,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7470,(R u65 Z22 65)⟩,⟨Z871,(R (R Z4741 u76 76) u106 106),Z871,Z871⟩,⟨Z1724,Z5301,Z1724,Z1724⟩,⟨(R Z2501 u110 110),Z5732,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u7 Z302 7),Z3757,Z7714,(R u7 Z302 7)⟩,⟨Z1105,(R Z4844 u76 76),Z1105,Z1105⟩,⟨Z1897,(R Z5395 u90 90),Z1897,Z1897⟩,⟨(R (R Z2715 u84 84) u120 120),Z6154,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4060 u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1282 u90 90),Z4959,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2047 56),Z5501,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z705,Z4427,Z705,Z705⟩,⟨(R Z1547 u90 90),(R Z5201 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2268,(R Z5619 u107 107),Z2268,Z2268⟩,⟨Z3328,(R (R Z7135 u28 28) u52 52),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,(R Z7524 u28 28),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z915 u90 90),(R Z4777 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1763 u106 106),(R (R Z5331 u90 90) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2548 121),(R Z5766 u106 106),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3822,(R Z7754 u28 28),(R u71 Z324 71)⟩,⟨Z1127,(R (R Z4868 u76 76) u107 107),Z1127,Z1127⟩,⟨Z1925,Z5425,Z1925,Z1925⟩,⟨(R Z2766 u125 125),Z6884,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4204,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1373,Z4984,Z1373,Z1373⟩,⟨(R u57 Z2086 57),Z5530,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z7025 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4488,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1586 127),Z5227,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2339,Z5656,Z2339,Z2339⟩,⟨Z3388,(R Z7213 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3649,(R (R Z7595 u28 28) u52 52),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R Z4795 u76 76) u90 90),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1818,(R Z5352 u90 90),Z1818,Z1818⟩,⟨Z2611,(R Z5796 u107 107),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z363 71),Z3859,(R Z7813 u52 52),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z4896 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1971 u110 110),(R Z5454 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2831 56),Z6900,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z631,(R Z4271 u90 90),Z631,Z631⟩,⟨Z1427,Z5010,Z1427,Z1427⟩,⟨(R u46 Z2154 46),Z5561,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3203 126),Z7069,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z787,(R Z4584 u106 106),Z787,Z787⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5253,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z5676 u107 107),Z2401,Z2401⟩,⟨Z3443,(R Z7254 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z271,Z3713,(R (R Z7650 u28 28) u52 52),Z271⟩,⟨Z1072,(R Z4820 u76 76),Z1072,Z1072⟩,⟨(R u68 Z1854 68),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2655,Z5828,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3987 u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z4940 u90 90),Z1222,Z1222⟩,⟨(R u71 Z2007 71),(R Z5476 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6935,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z663,(R Z4332 u106 106),Z663,Z663⟩,⟨Z1478,Z5034,Z1478,Z1478⟩,⟨Z2248,Z5596,Z2248,Z2248⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7093 u52 52),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u1 Z823 1),Z4652,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R Z5277 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z5710 u106 106),Z2461,Z2461⟩,⟨Z3510,Z7332,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40940 ok40940)
