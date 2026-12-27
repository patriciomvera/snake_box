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
private def s11946 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 860289795624386718) (lf 3391851) (lf 112156629172300)) (node (lf 11879587985) (lf 114912791167120) (lf 112155286732824) (lf 96768163708966)) (node (lf 12819095707) (lf 15772475619) (lf 1035913683047972892) (lf 12819095707)) (node (lf 1351106279510458404) (lf 16577781943) (lf 126450683002932) (lf 1351106279510458404))) (node (node (lf 10000375941) (lf 97926090784102505085681668) (lf 3473785) (lf 119853210615892)) (node (lf 46731190542357) (lf 53332287348821) (lf 5637668888) (lf 15972810840)) (node (lf 15235113123) (lf 13208400242012121219142) (lf 837764094328520748) (lf 15235113123)) (node (lf 16040452267) (lf 3449251) (lf 1026920777310175286) (lf 16040452267))) (node (node (lf 1400971) (lf 48933703852041) (lf 100064618610742) (lf 1053962166686449754)) (node (lf 18143619768329) (lf 1794139) (lf 125351037141016) (lf 18143619768329)) (node (lf 6912663591) (lf 130857656139978) (lf 94566053740588) (lf 6912663591)) (node (lf 12282388643) (lf 3211559) (lf 102260353433658) (lf 12282388643))) (node (node (lf 1695889) (lf 112713499443340) (lf 85767544340504) (lf 720904)) (node (lf 1286173) (lf 696349) (lf 1026906483658752028) (lf 1286173)) (node (lf 58827831877675) (lf 1666396739890462770) (lf 102261024309300) (lf 58827831877675)) (node (lf 1414164371814629402) (lf 3350935) (lf 128649974677568) (lf 1414164371814629402)))) (node (node (node (lf 1597573) (lf 5570601027) (lf 3408241) (lf 112158239785036)) (node (lf 5570207763) (lf 102157552558725185994768402) (lf 125351036878872) (lf 11140792358)) (node (lf 53328528777241) (lf 15772442787) (lf 981870487116922908) (lf 53328528777241)) (node (lf 95119232770189) (lf 25233924184) (lf 128649974775860) (lf 95119232770189))) (node (node (lf 13221666949) (lf 112713432342661) (lf 3219847) (lf 125351037239380)) (node (lf 10470203538) (lf 66526963769431) (lf 128649974513688) (lf 10470203538)) (node (lf 3557138469) (lf 9076870068535266394278) (lf 94564442964012) (lf 3557138469)) (node (lf 401453) (lf 3383707) (lf 100062001283126) (lf 401453))) (node (node (lf 95118293082253) (lf 120410282221763) (lf 109960223260744) (lf 128650914381920)) (node (lf 48929945329673) (lf 122060489244874) (lf 6443155480) (lf 48929945329673)) (node (lf 127005875364007) (lf 1957999) (lf 1026915279752134700) (lf 127005875364007)) (node (lf 169328347856932) (lf 3260715) (lf 102262635135034) (lf 169328347856932))) (node (node (lf 1695879) (lf 13893198023) (lf 1053928081825431576) (lf 87970862596116)) (node (lf 87971467575436) (lf 122610177917086) (lf 819740900531290140) (lf 87971467575436)) (node (lf 102815948431523) (lf 1859795) (lf 125351036977204) (lf 102815948431523)) (node (lf 104466155454634) (lf 3522881) (lf 125351037239360) (lf 104466155454634)))) (node (node (node (lf 1335443) (lf 14161584323) (lf 3539313) (lf 1035940071327137868)) (node (lf 12013707411) (lf 48933972369429) (lf 100061195714584) (lf 127555160703024)) (node (lf 10805821596) (lf 1603336999258325028) (lf 85769960816668) (lf 10805821596)) (node (lf 96768634421388) (lf 1958111) (lf 100061195796534) (lf 96768634421388))) (node (node (lf 1368199) (lf 56630687899719) (lf 85763786211339) (lf 125352379449428)) (node (lf 84023517546408279781031942) (lf 53332287332425) (lf 1035937872303685656) (lf 84023517546408279781031942)) (node (lf 55528894341157) (lf 15638249700) (lf 918828887621337132) (lf 55528894341157)) (node (lf 11879694480) (lf 3162383) (lf 1026920777310273590) (lf 11879694480))) (node (node (lf 112711552966797) (lf 8043708269824413548682) (lf 125353386082400) (lf 82469277843464)) (node (lf 120407194837147) (lf 794715) (lf 126450683084824) (lf 120407194837147)) (node (lf 8486322024707295297670) (lf 16040943823) (lf 100059853537332) (lf 8486322024707295297670)) (node (lf 34638307581975) (lf 3391797) (lf 102262635233338) (lf 34638307581975))) (node (node (lf 7600842271574581133446) (lf 8781650092566125297862) (lf 94563771711512) (lf 720658409657204758)) (node (lf 2214846487) (lf 1859683) (lf 85768349941788) (lf 2214846487)) (node (lf 129205167055019) (lf 8121147495) (lf 112156629106740) (lf 129205167055019)) (node (lf 1564735) (lf 3277139) (lf 918844280784126024) (lf 1564735)))) (node (node (node (lf 872488965) (lf 15235342531) (lf 3375481) (lf 6443155540)) (node (lf 14161240211) (lf 5704818709) (lf 1035927976698888216) (lf 13556711498)) (node (lf 11208532131) (lf 127558718603428) (lf 94564442865708) (lf 11208532131)) (node (lf 12819243183) (lf 16040845503) (lf 918834385984782390) (lf 12819243183))) (node (node (lf 352267) (lf 1646665) (lf 9060483096) (lf 125351037239382)) (node (lf 819742003734659206) (lf 66526426865689) (lf 1053954470104891416) (lf 819742003734659206)) (node (lf 125355869642914) (lf 1630363545429098570) (lf 94564443127852) (lf 125355869642914)) (node (lf 3959857203) (lf 3277083) (lf 102260219052090) (lf 3959857203))) (node (node (lf 1187979) (lf 112713566560397) (lf 85765396856856) (lf 11140382728)) (node (lf 120409073868947) (lf 794709) (lf 774704904257503260) (lf 120409073868947)) (node (lf 3288637449) (lf 24696717360) (lf 100062001020980) (lf 3288637449)) (node (lf 1107989974220161190) (lf 3359031) (lf 119852807913536) (lf 1107989974220161190))) (node (node (lf 5436088337) (lf 6510223433) (lf 94566053412888) (lf 91270471270436)) (node (lf 10805829783) (lf 15504023779) (lf 85767679016988) (lf 10805829783)) (node (lf 8633913991695816810634) (lf 7986798647) (lf 125351037141044) (lf 8633913991695816810634)) (node (lf 35738356211759) (lf 3424613) (lf 109959216545864) (lf 35738356211759))))) (node (node (node (node (lf 1106053) (lf 175926223028272) (lf 3441003) (lf 1026932871938080844)) (node (lf 14027071633) (lf 114912656949392) (lf 5637570584) (lf 7305703377987562766374)) (node (lf 14966579355) (lf 15504007363) (lf 1053928081825890332) (lf 14966579355)) (node (lf 1351106279510458380) (lf 206716307161176) (lf 119853210615860) (lf 1351106279510458380))) (node (node (lf 11074117765) (lf 125907571876035) (lf 3506553) (lf 1026940568519524436)) (node (lf 46732801155093) (lf 48934106603593) (lf 5771886616) (lf 46732801155093)) (node (lf 8338730055520019054755) (lf 13208400242012121219110) (lf 837764095133827116) (lf 8338730055520019054755)) (node (lf 16040452263) (lf 3482023) (lf 1035927976699134006) (lf 16040452263))) (node (node (lf 1663115) (lf 128107132035269) (lf 102263641866298) (lf 119854821277786)) (node (lf 48929945346057) (lf 122610245066907) (lf 126450682986520) (lf 48929945346057)) (node (lf 88859811120685952352403462) (lf 130857656139946) (lf 94564443144236) (lf 88859811120685952352403462)) (node (lf 12282388627) (lf 3424553) (lf 981886979388637242) (lf 12282388627))) (node (node (lf 1695883) (lf 114362968211596) (lf 85768349646872) (lf 1900552)) (node (lf 18143888187405) (lf 630813) (lf 1053928081825628188) (lf 18143888187405)) (node (lf 90068884478223274941366282) (lf 2023651) (lf 5637668916) (lf 90068884478223274941366282)) (node (lf 1414162721943142426) (lf 3375425) (lf 8053751872) (lf 1414162721943142426)))) (node (node (node (lf 1204359) (lf 5033746499) (lf 3441009) (lf 112156629188684)) (node (lf 1812127763) (lf 14698569923) (lf 128649974415384) (lf 11811881008)) (node (lf 53330676293661) (lf 1876069) (lf 1026906483659112476) (lf 53330676293661)) (node (lf 96768634470564) (lf 2023663) (lf 8053850164) (lf 96768634470564))) (node (node (lf 188423) (lf 125907571875973) (lf 3416479) (lf 126450683084884)) (node (lf 10000416900) (lf 53332287348761) (lf 918844280247222296) (lf 10000416900)) (node (lf 3020201989) (lf 9076843046387410583718) (lf 900814489111822380) (lf 3020201989)) (node (lf 4362477613) (lf 3178765) (lf 1035927976699150390) (lf 4362477613))) (node (node (lf 112710479126669) (lf 129206375243971) (lf 9060401236) (lf 9932275720)) (node (lf 1269787) (lf 122060489244826) (lf 128649974693912) (lf 1269787)) (node (lf 819750800901554310) (lf 7449960551) (lf 1035922479141093420) (lf 819750800901554310)) (node (lf 169328347856916) (lf 3391789) (lf 102261024538682) (lf 169328347856916))) (node (node (lf 1433759) (lf 14966972615) (lf 85769960259608) (lf 720657310145576980)) (node (lf 86321998758028) (lf 6510288977) (lf 837755298235498524) (lf 86321998758028)) (node (lf 129204227498147) (lf 1859763) (lf 109956934729780) (lf 129204227498147)) (node (lf 104466155454618) (lf 3547567) (lf 126450683084864) (lf 104466155454618)))) (node (node (node (lf 1597587) (lf 15235326147) (lf 3359091) (lf 1053954470105055308)) (node (lf 14161191059) (lf 5973385285) (lf 100061329932312) (lf 12751405118)) (node (lf 10805821584) (lf 195719848296484) (lf 819749693805723692) (lf 10805821584)) (node (lf 3154468903) (lf 1958079) (lf 100062001102902) (lf 3154468903))) (node (node (lf 1630343) (lf 98531217821735768159698950) (lf 109960223064088) (lf 126451891093588)) (node (lf 86871553228934) (lf 66526963769429) (lf 112155823800344) (lf 86871553228934)) (node (lf 125905692565667) (lf 15638249672) (lf 918828888426643500) (lf 125905692565667)) (node (lf 11879678096) (lf 3227925) (lf 1035927976699232310) (lf 11879678096))) (node (node (lf 6346382602072256233604) (lf 8634058124478159274122) (lf 126452897726560) (lf 10737680392)) (node (lf 102814874558611) (lf 745557) (lf 8053850136) (lf 102814874558611)) (node (lf 3288653861) (lf 16040943791) (lf 918834384642424884) (lf 3288653861)) (node (lf 11437512784544503578662) (lf 3424565) (lf 112155823800384) (lf 11437512784544503578662))) (node (node (lf 1140957193) (lf 1712209) (lf 94564442800152) (lf 6494001593950499291158)) (node (lf 4228128799) (lf 6913040483) (lf 1026906483658850332) (lf 4228128799)) (node (lf 129205167022243) (lf 8121147479) (lf 5772050484) (lf 129205167022243)) (node (lf 35738356244535) (lf 3490133) (lf 918844281589432392) (lf 35738356244535)))) (node (node (node (lf 1409392645) (lf 14161633475) (lf 3408249) (lf 125351037157460)) (node (lf 1220629) (lf 12544182333624451366932) (lf 100063611633688) (lf 13959364688)) (node (lf 11476967587) (lf 125909249589412) (lf 819749694476828716) (lf 11476967587)) (node (lf 16040468655) (lf 135255903944894) (lf 100061330178102) (lf 16040468655))) (node (node (lf 614411) (lf 48933703852103) (lf 9328918552) (lf 128649974775894)) (node (lf 18143619768341) (lf 66526963769417) (lf 112158239719448) (lf 18143619768341)) (node (lf 125355399856260) (lf 1630363545429098538) (lf 1026915279752036396) (lf 125355399856260)) (node (lf 3557187603) (lf 3178785) (lf 102261024358458) (lf 3557187603))) (node (node (lf 1187975) (lf 114912724033677) (lf 819740897712504856) (lf 11811553288)) (node (lf 6862900449933387776138) (lf 794701) (lf 85766202359836) (lf 6862900449933387776138)) (node (lf 162730942447652) (lf 974947) (lf 1026920777309929524) (lf 162730942447652)) (node (lf 1107989974220161174) (lf 3522871) (lf 6443139136) (lf 1107989974220161174))) (node (node (lf 10805715085) (lf 114912858317001) (lf 100059182432280) (lf 96768029491236)) (node (lf 12819112095) (lf 15772459235) (lf 981870486714220572) (lf 12819112095)) (node (lf 8633913990596238000266) (lf 7986667575) (lf 128649974677556) (lf 8633913990596238000266)) (node (lf 35738356211743) (lf 3457381) (lf 109959216627784) (lf 35738356211743))))) (node (node (node (node (lf 1204357) (lf 175926223028256) (lf 3457387) (lf 1035940071327039564)) (node (lf 14027202705) (lf 1728595) (lf 5771788312) (lf 792724799788285990)) (node (lf 1318945) (lf 15504007331) (lf 85769960718364) (lf 1318945)) (node (lf 1351106279510409228) (lf 25233924214) (lf 125351037239348) (lf 1351106279510409228))) (node (node (lf 13221601413) (lf 125907840311491) (lf 3539321) (lf 1053962166686400596)) (node (lf 46732801187861) (lf 66526426882133) (lf 6442975256) (lf 46732801187861)) (node (lf 1351717) (lf 131407277777095) (lf 8412553061706957799468) (lf 1351717)) (node (lf 1450033) (lf 3514795) (lf 1053942375477051446) (lf 1450033))) (node (node (lf 1155085) (lf 1663051) (lf 9060483136) (lf 125352379449440)) (node (lf 18143619751945) (lf 122610245001371) (lf 128649974677528) (lf 18143619751945)) (node (lf 100617059360931) (lf 130857655943338) (lf 94566053756972) (lf 100617059360931)) (node (lf 12550824099) (lf 3457321) (lf 102261024522298) (lf 12550824099))) (node (node (lf 1302663) (lf 6375989323) (lf 1026906483658555416) (lf 82473304375316)) (node (lf 2214830101) (lf 14967070927) (lf 819740898383806492) (lf 2214830101)) (node (lf 102816082665643) (lf 2023635) (lf 5771886644) (lf 102816082665643)) (node (lf 105015911211163) (lf 3408193) (lf 125351037157440) (lf 105015911211163)))) (node (node (node (lf 1335431) (lf 13356277955) (lf 3457393) (lf 981896875395989580)) (node (lf 10134659219) (lf 14698569875) (lf 100059853537304) (lf 15570698288)) (node (lf 53330676293657) (lf 195719848542276) (lf 1035913683048071196) (lf 53330676293657)) (node (lf 96768634470540) (lf 2023647) (lf 837769591886659638) (lf 96768634470540))) (node (node (lf 319495) (lf 125907840311429) (lf 3383707) (lf 128649974775892)) (node (lf 10470203524) (lf 66526426882121) (lf 109956934729752) (lf 10470203524)) (node (lf 6778363941) (lf 9076870067985174806694) (lf 900814489917128748) (lf 6778363941)) (node (lf 532529) (lf 3195149) (lf 100063611895862) (lf 532529))) (node (node (lf 95118293049477) (lf 129207314784459) (lf 9060483156) (lf 81369766199304)) (node (lf 85232590831888008332066826) (lf 122060489179290) (lf 8053768216) (lf 85232590831888008332066826)) (node (lf 1035923583015338118) (lf 7449960527) (lf 1053936877919010860) (lf 1035923583015338118)) (node (lf 169328347742228) (lf 3457325) (lf 981886979791339578) (lf 169328347742228))) (node (node (lf 1695903) (lf 16040714439) (lf 94561490010136) (lf 9932832788)) (node (lf 87971467526284) (lf 6510288929) (lf 837755299040804892) (lf 87971467526284)) (node (lf 129205167038635) (lf 1728691) (lf 112155823800372) (lf 129205167038635)) (node (lf 104466155389082) (lf 3342661) (lf 128649974775872) (lf 104466155389082)))) (node (node (node (lf 1597603) (lf 13624729795) (lf 3391859) (lf 112158239883340)) (node (lf 10403111059) (lf 5973385237) (lf 100062001020952) (lf 114362497499206)) (node (lf 10805805200) (lf 128108474179749) (lf 94563637559340) (lf 10805805200)) (node (lf 11879702699) (lf 1827007) (lf 900819987475267638) (lf 11879702699))) (node (node (lf 106507) (lf 927851487757353094) (lf 9060384792) (lf 128650914381908)) (node (lf 100065692762246) (lf 53332287332377) (lf 112156629106712) (lf 100065692762246)) (node (lf 125905692565637) (lf 15638233288) (lf 94563772039212) (lf 125905692565637)) (node (lf 1466419) (lf 3277077) (lf 1053942375477149750) (lf 1466419))) (node (node (lf 7526974222789667537028) (lf 1679437) (lf 128651921014880) (lf 87966836064264)) (node (lf 120407060603027) (lf 745549) (lf 6715389547731715719196) (lf 120407060603027)) (node (lf 2617548809) (lf 24696963152) (lf 100061195714612) (lf 2617548809)) (node (lf 11437512784544503578646) (lf 3473717) (lf 112156629106752) (lf 11437512784544503578646))) (node (node (lf 2214731789) (lf 5436448841) (lf 1026915279751708696) (lf 10067050518)) (node (lf 6375596055) (lf 7181475939) (lf 918820091528314908) (lf 6375596055)) (node (lf 6862972516324592599178) (lf 8121147447) (lf 119852807913524) (lf 6862972516324592599178)) (node (lf 35738356244527) (lf 3375461) (lf 109957605916744) (lf 35738356244527)))) (node (node (node (lf 2483200005) (lf 15235375299) (lf 3424633) (lf 128649974693972)) (node (lf 29139004465171) (lf 48934106488855) (lf 102261024309272) (lf 14898937944)) (node (lf 11476983971) (lf 127558718357668) (lf 819749695819005996) (lf 11476983971)) (node (lf 11745452199) (lf 3260675) (lf 981884780365381686) (lf 11745452199))) (node (node (lf 1155211) (lf 44535120453641) (lf 6442876935) (lf 8053850198)) (node (lf 13745439023113) (lf 66526963769369) (lf 5772050456) (lf 13745439023113)) (node (lf 125355869642884) (lf 1630361895557480490) (lf 1035922479140995116) (lf 125355869642884)) (node (lf 3959873587) (lf 3211553) (lf 918836584202731578) (lf 3959873587))) (node (node (lf 1302673) (lf 114362968260804) (lf 85766202163224) (lf 13288128520)) (node (lf 8043492070650799079562) (lf 794653) (lf 85767544537116) (lf 8043492070650799079562)) (node (lf 162730942431240) (lf 974899) (lf 102260219002932) (lf 162730942431240)) (node (lf 9076653868811560468630) (lf 3359035) (lf 125351037141056) (lf 9076653868811560468630))) (node (node (lf 11879456909) (lf 114912724066449) (lf 4295393304) (lf 11006574628)) (node (lf 14966595743) (lf 15369789635) (lf 85768350105628) (lf 14966595743)) (node (lf 8633913991695749628042) (lf 2023655) (lf 8053751860) (lf 8633913991695749628042)) (node (lf 12819325111) (lf 3539301) (lf 112155958083660) (lf 12819325111))))) (node (node (node (node (lf 1335429) (lf 175926222913568) (lf 3285391) (lf 1053954470104957004)) (node (lf 1543675923) (lf 5839167571) (lf 6442876952) (lf 1044931881713664038)) (node (lf 35736342732825) (lf 15772442819) (lf 85768350122012) (lf 35736342732825)) (node (lf 97318390292645) (lf 206716307161176) (lf 126450683084852) (lf 97318390292645))) (node (node (lf 11074183301) (lf 125907840344261) (lf 3187075) (lf 119854821228628)) (node (lf 83418980732527781374738436) (lf 48934106603545) (lf 125351036977176) (lf 83418980732527781374738436)) (node (lf 55528894275619) (lf 131407277777063) (lf 94563637657644) (lf 55528894275619)) (node (lf 4362477613) (lf 3547567) (lf 100063611879478) (lf 4362477613))) (node (node (lf 81000833945388945089052676) (lf 120410416455883) (lf 109960223162440) (lf 126451891093600)) (node (lf 48930482233365) (lf 120410684874907) (lf 8053751832) (lf 48930482233365)) (node (lf 127005875298467) (lf 129207784521898) (lf 981879283209945132) (lf 127005875298467)) (node (lf 12550824083) (lf 3522857) (lf 1026922976333430842) (lf 12550824083))) (node (node (lf 1433735) (lf 14027448523) (lf 1035913683047514136) (lf 675621313871790100)) (node (lf 87971467575444) (lf 14967070879) (lf 819740899725983772) (lf 87971467575444)) (node (lf 129204361732267) (lf 2023603) (lf 6442975284) (lf 129204361732267)) (node (lf 102816351084699) (lf 3440961) (lf 119853210615872) (lf 102816351084699)))) (node (node (node (lf 1335435) (lf 13624713411) (lf 3482023) (lf 1026932871938179148)) (node (lf 10403094675) (lf 119860928987282) (lf 900819985864507416) (lf 891809489148756016)) (node (lf 87046200935750735069642768) (lf 195719848542244) (lf 1053928081825988636) (lf 87046200935750735069642768)) (node (lf 95119165653132) (lf 2023615) (lf 837769592691966006) (lf 95119165653132))) (node (node (lf 1237127) (lf 918844288368394372) (lf 85763786211335) (lf 8053850196)) (node (lf 47832447000599) (lf 66526426882073) (lf 109957605818392) (lf 47832447000599)) (node (lf 6778429477) (lf 128108608659657) (lf 900814491527741484) (lf 6778429477)) (node (lf 11879694508) (lf 3244301) (lf 981884780768084022) (lf 11879694508))) (node (node (lf 112710479093893) (lf 129207314768067) (lf 9060483158) (lf 10066509832)) (node (lf 102815008792731) (lf 120410617757850) (lf 125351037239320) (lf 102815008792731)) (node (lf 1035927981531652230) (lf 16040943847) (lf 94566053838892) (lf 1035927981531652230)) (node (lf 1499191) (lf 3375413) (lf 1026922976333529146) (lf 1499191))) (node (node (lf 1695919) (lf 16040845519) (lf 94563637493784) (lf 87970996813846)) (node (lf 2214846491) (lf 6510223393) (lf 85767544635420) (lf 2214846491)) (node (lf 102816082649251) (lf 135255098540210) (lf 112155958018100) (lf 102816082649251)) (node (lf 102816283967642) (lf 3260743) (lf 8053850176) (lf 102816283967642)))) (node (node (node (lf 7158066364012550996100) (lf 14161600707) (lf 3252619) (lf 119852807929940)) (node (lf 12013756563) (lf 48933972254741) (lf 1026920777309929496) (lf 13288276038)) (node (lf 2886000675) (lf 127558718603460) (lf 94563771777068) (lf 2886000675)) (node (lf 11879702695) (lf 16577847519) (lf 918834385179476022) (lf 11879702695))) (node (node (lf 221195) (lf 1035937878814244998) (lf 119855827861528) (lf 119853210615894)) (node (lf 100066162565254) (lf 66526426865737) (lf 1035940071326973976) (lf 100066162565254)) (node (lf 94569074278532) (lf 1925227) (lf 981879282807242796) (lf 94569074278532)) (node (lf 3691421747) (lf 3277079) (lf 100063611977782) (lf 3691421747))) (node (node (lf 81605370723245044590002182) (lf 5436448843) (lf 9060679776) (lf 11006148616)) (node (lf 120409073885339) (lf 745501) (lf 774704903452196892) (lf 120409073885339)) (node (lf 3288653833) (lf 24696963120) (lf 100061329932340) (lf 3288653833)) (node (lf 11437512780695877238806) (lf 3522869) (lf 5772050496) (lf 11437512780695877238806))) (node (node (lf 3288604689) (lf 6510223437) (lf 1053936877918584856) (lf 10738139168)) (node (lf 10805829787) (lf 7181492323) (lf 918820092333621276) (lf 10805829787)) (node (lf 8633859947400709554314) (lf 7986798679) (lf 6443139124) (lf 8633859947400709554314)) (node (lf 35738356244511) (lf 3391845) (lf 109957605933128) (lf 35738356244511)))) (node (node (node (lf 4630683653) (lf 1613893) (lf 3449251) (lf 8053768276)) (node (lf 29139004497941) (lf 52232641372183) (lf 1026922976333217816) (lf 1900632)) (node (lf 12013887651) (lf 61029808136231) (lf 819749696624312364) (lf 12013887651)) (node (lf 12819226795) (lf 3326211) (lf 100062001266742) (lf 12819226795))) (node (node (lf 1269899) (lf 48933166964745) (lf 9060483124) (lf 1026940568519573594)) (node (lf 48929945346069) (lf 66526426767385) (lf 6443139096) (lf 48929945346069)) (node (lf 1368103) (lf 131407411765419) (lf 1053936877918912556) (lf 1368103)) (node (lf 12550856883) (lf 3277089) (lf 918836585008037946) (lf 12550856883))) (node (node (lf 1433745) (lf 114362968260748) (lf 900805692213133336) (lf 13959299080)) (node (lf 8043618172539877081226) (lf 696397) (lf 85768349843484) (lf 8043618172539877081226)) (node (lf 1400875) (lf 811059) (lf 102260353220660) (lf 1400875)) (node (lf 1414164371814629418) (lf 3391803) (lf 126450682986560) (lf 1414164371814629418))) (node (node (lf 14026940557) (lf 114912791199944) (lf 109955995041816) (lf 15570599972)) (node (lf 10671579287) (lf 15369789603) (lf 1026906483659014172) (lf 10671579287)) (node (lf 1417261) (lf 2023607) (lf 6443155508) (lf 1417261)) (node (lf 12819325087) (lf 3457383) (lf 981896874993287244) (lf 12819325087))))))
set_option maxRecDepth 524288 in
private def p11946 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x72a390c22d026a0c6a38fc22d04c5118e05180a508c51c760ca81b08e370424253444780d2111a38cc10d08b117e608e819d02f9138615882b3054217e225ec2a9097903d615e84e0803701d400d40b181ea02c206ec10301b91c5e06b82cc8e2b035c389c2cb06da07ba0ecc1bf03b11ba6097830e82770044002813a88d70bec18c429786b20a5c1c44143822e050a22fc46108be0adc23546c186de082c34ac305002d0a0e08e8282860f0c1c12583408cbf197c2ed82a50bdd197e15082a90bc519760b6818a889b0a9c15582af0c5d112e1b882f30dd20e121b0c361089a0aa4225436185660a9422740e386c20e1200dc01b01c50ef61d08388826f04dc18d423b851e0dba034c0690475038e07183bc814f006c03a80a6874b10841c4424182c21a9a11fc3a5071108f6360838482af1a240ab868a847700cc11d8241047e08f434d42418d2e090434a423b80661974330823b0cbd1c4606b81bf03d51bd61bf86f48e1f04bc21f423988360f8c36c4069847201a2386c38306c30d8420c470b85f20c62384c33506660be418d430d85e60c32383c3e30399029e07180a68e0b09341a0470380a2098a380c3ad08351b163628388875f019402d81130ca5029e02383af014d10e621c82d90869194e0178652877706dc1dd46ff835a081a37ec12f083f107c37dc6dd039119be220814108a5194e33786530c9600bc05d864e8ca700bc329866f8cde030406286648cdf19a405e866e8df3035c07346f787c6072a37ac031005e07f40df81dc8cf7055c0aa867a8de7113c16c844a8de300cc01886ef85f20caa034c06900b60a0210ec21d06dd1bb602d8059041e00a400b41438326050a375c0270635138608683fb0711122624484e108ca028c27f44e1813e029426044898912138405085788dd3106c1fb830c8dcf0bd4186420181f60802372c24d04c11b8617c86e086730d2c17b83388dc701440c643eb87d6102a370c32f062d1b7e0e583d7084a0e1a36ec3e107a91b6e0db809f03951b660db81ca8daf00f401f80ea8dab04a41e8c1b707a11b4e17a830e874f02ac07541d583aa0e141d384248d6f0a0412f448b833a04740a6411f823e04841b7442d838a0dbc09081ee88571abc1c2431185ea0c4214fc29f06750f9e1ab82978746108200fc01f052d0806020819f00e1079604b80de83670c0c1c0836e81ff03fc04a80b8820304040f2819f040106be0d9805f035d0f4e1e983e6884f0144076441f85e60c3a056c2f306c102a60568005015110760128259041e08ba20bc05101ae03aa209c16d03dd103e17d8340880f0934164440581ae0b2a201c2ff002d0ffe17f82fd002d0fee2458204876f07c4102416382da0d0a01dc1b903c500e601d803902c50a7e20e840282c70bd419e40b180560a7c0b183b701610b0e180834081bb0b0c06e4021804202aa10cc3090da5085e10c821706dd021604281b0877b043c023823307790ece17d8346875f0ecc1d741df8372077a1fcc28704250eee0e483e307ca080a1dac05707750a5e14b80a684cb0ed41ce421386c20f3a105c21304220dba0b1c2650415033601c8162806f00dc0664143805a050a058c02b0161011e01a80468787107c1e143eb883e0fe21e5c42b07950ece20b83b280af109c02b43e987d60fa21ebc3eb07ad0f1e1f583c687e3103c20243ed881e0ffa1f0c40f07f50d862168360877f0f841f64289880e0a221cfc407077d0d86209836085130fc41444001873e00021cec39d00010a0e020828284d3010435b4251808609420a5c031029505460188150829b00c40a6414f8062053a0bec04102f905d6020817482ef01040bb4179808205e20bdc04102f502e601780b880ab00f402a4053807a014a06ec03f01b9036e01f80da846f00cc11b4215842a09a2352c0310d491b4e18380168d8f0f541e6c40f07990ee636383b88da3063c03e81b08d9f04bc35846b380821aca135c26b06591b360cd81b0876b101c1da43b188220fac1f4820684a7010c12940578762015a20ac42b082a0d82059c02f01f202ca02ec06b00b90eb621583ac8d97069c10346c987d20e241f5842487bf10ac1ef46c7880e0f2202ec05d03611b160dc86c089c7009c055448b883a0f9a1f9c3f3091615ec05084e287e70fcc04f80a30a050fce26280a508d10f161ea80b5881e0f12046c02f011a02d21d2c3a507e510a61a48328884706b4101441d883e10721eec1b903950ea610183a907b910360dc81c8816f00bc05b4401885a0f721e8c1c90d7e0e121d6c3d1039108ce21483ac8417082c14f823287b7099c03843bb8776043a09ec42b080104e609c800702790e8e1d1840c81bf00fc06f43a7874e0f6a1d2c3a508451b0e02582628d771aec1ee46c183961afe20d83e388560f421d0c41d07420f9c10143a987520f8a1ecc42d07b11af62a482d90a751aee21684188d7307ac0f681c502ed0f4e20f83d28d6f067c0ba4283833a05da12ec24d04b909fe13f806105051ad60028013045d0fbe0f581ef0082046c0cf8176846b00cc11a43b787de101c1db4269806609a411a411581260a3a088c11500ba0442359c1a102f11ac61c2830f0d5f106c1fbc42b07ed1ab61b982af070d037604c80dc8d570dd41c346a983560d62353c1bd03e6077a352c11d033a0542351c1ab0301) (ReplayFast.packedGroup 6 0x8402580070eb6035c38a40078042012c2bf828701f60a941b9858905ea14642ac86ab08360b7c1f58415000e15c207dc6490a9e18f42c58131042616dc3ad80d70161012e316862f0a7215dc0258618800f06d4003402185b2111c270802105a20e3431284fd0c2e012e09882f506e61ac2010c44709c2035c3ad82d501ae001c1b682cf0086101417381c7038a0de401080fb0096020c131c6ed04c50b5616a83ac800f035c00344e18a8215f409885370356138229bc0d7086913863ad85a7077608740f883d503da0f34264c15f0301111e2f185d70ac6149c2f0865f06e604c421bc38308671abc369442d85720a942644213836e0bd4143821286f70b4c31f421386f6084c10e43f985a6151a1f5c71505a604c431b85af043a0dec1fc43b1836e1cf21d3c2d105b214da1bcc113004103ee073807b00d603ec35c4323825e09f2172c2d905a2188a13ec21d0dba1b4a123c6fb0da507be1d88358833f0fac1ac400f85b215ea006c2f706f20d2c0a08322800f091c007875703de07ac003800d0022067c0ff83a6848f0b9412382cc84f709ec13e402181ce008407440d98136036220ec1ad052d0ebe0d48356851f0a3c1c6c2d905a215d2147c57705a6160a138c1ab06ad00560088015051d036610f80d880c70e340318271075b0b6416d856c871b018c13883878aee0b7c2b8429f871a0a7a138c271070e018c1c6c2d905b618221c3c27100c60a7e31782df0c2909c613880d700c61d6c14f82d905ab0b5415482db0bf90b5606b82db0a62174c2cb81ab036e0dd414d429f80c609c406b875b053e0b7c2d485330baa182c2cc81ab054a06dc14d429f84e2035c3ad85a90a72176c30c859f035606dc14d844d097d0a6e1c386df084a026c1f4874d01cd09c6031823e84cf0a94305423f8c1a08fa12dc007002a08ba11fc2d505b60b442ff42378be20b6c2fa41d185661d420b7c29f070904de027871e82430024027822d04cd04560d4818081b308fc14d40b9836e0dd40e940b185b217ea043c2d905a6179a031c06301ae021c1ca81eb03da0db41b581c700820b3c216804f045a1bac075408781b21c5a031c137044a089c1168087022a016405c875d0bee02c40088121075a0cca02cc03d0086016403186b68173111c16c874881631d742fb81e9071e1382043c137044e021c1d780690865021e112822d0dae188411380ff0eba17dc00884e106fa0e341c7838b046e10dc3b081e90172033c0b7825b01da044c3a3866d0cea1a64349869d0d2e1a84344808703a20c7c058425b8096107412d827100e118860fe837f086e07622fdc2d30c851386008828f0c4110de018828307df1d740f440ff81fe138425684c7089a187a07fc3ef0ea203fa21ac2d10c4d0fbe30c862f055a17d2007c03f001e1d5a151c0830d8504de09b826707de013c025800b00ca02ac089843481ff17ec151863c817303fc05c806b0d710fbe13383ef007a013c1b3838f0e4e07a221ac653086e0b4c21a43ef84ce0fbc01e804f0c4217da393c72700ce05bc2fb43ef86d20db4147831b01a60fba09bc01500120bf409b433b85ee0d2c19d4485890a121c157857e890b0af415484848ec307ac0f680410eb91d7e01f804103d912b615e82a9057612b20e8c1f103a207a414186888bef1d7400b80d30ead0afe3af82af057e17da3afc4af055a13223aec1c5038e005a03dc0e701d601ec089426784ce0982392c1ab040516a61b983750b5110b606b8249071a0e5421687250d71076e1b6836503fa076a310c1c505fe0dba0e4c129039109b6195832904da08d216ac62105aa18021d3c3a700e11d6e0df81fd03d51b060df81fd03d1143e094821c8a07143c16c82dd0a05143e31682e10a1d189616c82d10c490eb61be86c086bf1ac420d835f07591d661ae86fa8e0f1c1c1c4475783de07ac0cf817686231abc1c1420184020c42393c72702ed16762ce82d10b3d13f629b82d10a7113ee27d82d105ae13f227dc62105ba13ea1d0c3a1070910ae21586e68eab06943a6450985c21422393c2ff0e4d190616982d90c81142616982d90a111c360db870c8ea704b4358471585a60b642c1460d85a60b7c16c860c87f306dc1fc440385b213a21dbc105076d0bce17983710d61096618e8319045a100a100c6dd0399036606c824701ae1c54165836906da0fbc0f5831b033e0964116817701d20e9c00682008ea30a9415b85f68e031c04355474f870e106c1fb83e306220a640e643a780960e9a3a6c105040d042e0858107090d18e61b88384843b06dc0e4421b8436087227bc2a5056618e227ac4f70e9a13d416d84fc8e9b0b74171860089ef0b7c16c82e109ed1d2e0d2818a81b30a3406c82ca836706fc0d9474980d21122380c1b70e011d1e03082528e8b042c08384ce84cf094c13382628e371c6c2794743832a05f2398c06b00da1cc201dc3df019600ea3a0c2d10bb51cfe113870284fb09f4038473d8146072a39dc703034a09cc14b4739834a081a39bc1fd0e6d038e17b837101c51cde1bf839a8e6b0df417c832c8e670df419641218242046c18c473182fa0054129472f844e1b82396c08305011cae38083888e530bd437446c98d92081a383c70708350c861e98206846308c4190472782360c6a392c067002d02b61bb80ac845308a4131472387ae)) (q (ReplayFast.packedGroup 6 0x7cc0a5432785b2137a18fc1b9025e091a124c31f05c20b6427841a38572132a0a8c6a502a2068c01840db8492036a07ec0fd0225051e0d2827306b1003e00785888247051c09142c987ce0e12057c2af015d04c6098841e84c309241128260846b09341a3834506d20e4416441898102044a08dc2dd09ad043e03f836903b903c6078810e80a70bec03f833f0dca046c011818900a5053e193814e842f085c11a42bd804e008c07542b582c20cea155c2ab0afd0a860b6818e838711340e182b9057a18620e1c44d0c7a113415a861e81930fac26984c705421332061c1bf038502f605e80c30cca032432740c3818602fc32543eb87d610b425f43eb856612f21cbc4b3096a0acc25d425d87d60d0a0e9c59905be167a0bbc1b703a6106c356407f849a0d1a029c05300be01fc12e817685e30bc417082dd0c5d02c605884350c5d0cfe17d831a83d70e5c1b7417d83d605f2194c11f02f90c06180833f06510f6e02480ec87a30ae415e8628878b156428f81310b610d8635586bb0d4d00f601e8041031d016602c82270a550d7e373842b07fa0d74391435b86b613b416c84ea86b70b7417085c481b7004c14582cf01b60b22195c6e909b50c7e2ed82dd09dd0c4618886e685e3141416c851085ab0b7416c84fe8397010402183b280fb05b432e8055831e01f402a409d837602740e542ab84f215aa14ec37507a10a6e2c2812d0a3108ce09781290a910786119804683b70dd41fd41d986020d0a0b7c2f7069605ba0e8c3c5088d06d60f986a70406057c3a5402f89a6121c017813f099d056e0988170827f04bc0b8402f89a606d4397802f05f212fc385812506fa07441c48421016a0e8c14d815b06ae04fc21441b5896a0b7c25f402f8536134c19782bf071210841d184af005e12d413a8358805f12940da84d308760be419782bf071210941f4841b07c60df4243820303e212fc14e868b037206dc0d7849d092a1c840ec86c103b6051c0c3802f044a1c220dac4d305f20cbc15f8389084a0fa420d83e306fa0dbc0da81e1096a0a6c2528487097e0a760e4820708e6072c082809b084e118a14dc1ad09490786269832f057e12bc13a841d0949067e0cf8312834306840be419d8d4e07cc1d4414b837a078206dc10301b500b608e819d029500ae015802d03ad077612682ce829f068c0a741d381461bda0b8c17106b60a6a0b8c35f0709030603680aa814b14cc16c8530812b0c3c16a4067849e0b22017c02f0ec2025400b406582e20594003405b81ee00fc04183da80630bec1a1400b80ce0f92001c6f3087200c4155806500b600bc0058003022602ac060406787be019a034c0a50db1019e0dc81e0806706f40f981d28063019c21f80690892115c0198031065e114409781dd08aa0bd436986cf07fa0dd41eb8441081a1bd422141dd80ce0d3c0ee403386fa019a018c457087e019c019803106561bc41788451025e0d840e341dd806200cc033873508a2115c1b0852f03ba1102033c44500b6019c0d88453053a115c1b8838508420e8c1b0831e853b115c02d8067036200c422281ad00661a0c01786730a6a0a742274535888a114c1b8838508420e8c02d8067036206b40188685063f06b4019868f063e0d5a297c445035a016c03381b1061600c40e7852f08aa14d433783310d0d14d6019803106021cca297c37505ea1b3c21f41dd806600c401783810a5e0cb41b581dd03e20e2421283e908461112297c34f08aa0bd438781c68a13014413044fb8a1213ea190c32107b900a6014822e87f70fec1c240bd8cda198405e86748a5700f40218260846f08dc16c82df0be514a617f8133063113de07b80de89c303b4074808f09c5070e0e180de81a7005c069876089970af430044ad82c206021e9c12907a511e602184788947149c16c8528871b03541c64479841e005a060c4790cd61934060866688f311e432880c50ce111e605d80bd0ca90f4e39283d308190b2e06882ca82af055c330447187020e941b7446f821a1b2a049c0930cae19ec33c42bf895a0afa223c12902b510ce094840c880b14b4159852a874b070420242b18a5e153c158854081270e9404944058386005a1f5c1a302990f86344867d02aa19821d2c15902a619621ccc05104bd024e340867b0cb501b6048809306dd0186030806d02250e3614682ca86f307cc1dd419b85f605b41a1819b01ae1c4c1cc81ec833708fc17d816d068e010c1a180510e421b8c125818f033604cc0d8805b0102005c06980e8867b0cf4152833d0572128a181c303054a0ae4265433d8bae0abc250430f861e0a9415c8470861f14d4157846e8607187415784c485ab15042a282a708f109160af8245067902be057867484630d2c11841ff83fe033c0f5429b8eb20c3a109c3030d29080617a8752838f03ec187406383561aa41778206800f001c03182130c520dec0e380070426018c31485850bd2152406b875b09ee16a410085b08427071c003806305b2177429d82e501ae1d6c30d85a106e60aa42bc8201836e06ac14d41c7800e018c0e2c64505b218c207dc3e10749012e219838880430b4c2d740078042012c07d8007038e1d6c06b812f0c820b4c0e283730c6d071e0e3854d0c7616d409882a50e01071e2d482f5038a04c42a1851f054a0a1c38641c58e9e0a4c14a8200800f) (ReplayFast.packedGroup 6 0x4a438340a3814200bc05180a9071210941f485130d9604342ac40a9871210941f4841b07c6001c05486cb086604342c740a98152147a051c5510a3604a438380a30b210286050802f07d5028605b80a1005e0e2421283e90172039420e86ff022e09cc082810d0b6604dc21382f906fa0302072c0a90b3102e616d81ad083a0bfc13a85b30212165205bc0a1005e0e2420d83f7016e15642ad82f5038e1b9c16d8125043e119205bc389084a0fa403c85b10153043437f40a1805e02362c982d90b2101e617a812f038d00be046802f01420dd41c1842507d210641ec84210746106c1f1807905ba121c36c80e50dfd01e622c8431085e1bfc05b81ad083a0bbc03c81fb03f203d41ab40a185761172046c02f022202a4226402f8142023405c802f035e06b4345402f86ea0e0c21283e908420fb420d83e3001a107401782730e7e03e4084c32f0d3d00be084802f04ee09e423f8439095504262688279096103e62688277096d02e604684a505b2128205bc375043a02e41d0408d816e03e40508375070610841f6800d083a023424885810e5e0aaa07cc0b7011a159205bc375070610941f4841b07be0f8c07c83b1016e143c37f810d0a7102de36c809b043a049421c81b5047e107437f8355016d03e61ba838308360f8c07c83390a1e149a07cc3750706106c1f183b10db208742ed82db013604942e9842701030a6c040828681eb0d341da40af831e1d0c0c840a1815e0284231813f08b20b7424340a1815e04441ba838308360f8c1fb80a9014203d417e84890cd103d609f810b0ced02860548111048a090417a832b0e5204242b180a10cd102de2de82770b8902be05780b706ea0e0c21283e9083604f407c8201027e03d423640f9899e107417786fe81eb04fc07c848705b6120205bc0af070e03d409f80b6870f0dd41c1842507d206b4103810d070e0fe431443878706106c09e813f01f20e1a057c3750706106c1fb80af094e1ca423e40af86ea0e0c20d83f7015e1ca405b42418bd21ca42b340f586ea0e0c21283e908360f7c003824101ea149423785ce880b1c0c2098398816f0dd41c1841b016e023424382d9090502de05b8572815f02bc2f24147828e0a6a1b0c60705b618b21acc477076214fa146c27905190ce616c856707621292188c2d90ba903d61b081f301ea152215dc2dd0949090623a8241093d095e19c8257051909162b486db09e505de0ad851c81f310dc17a8311024a087c12240b7827a0f7c21b82f506220b7c092821f0ade09140038452815f17740bb8568811b02bc05b808d01f21132085c10b0575045e08b835905fd0fbe20284e485fb116c3a2871b0bd1096615b825881fb020c07e42b785fa1142158c2b705610dde3af83ee84630ddc11844918ade0b6c2bf4245850e091428444658aa61cec14d445b89e61194086850a880b13a4086845a85771c6426f42b7880a0adc15d853888f30d940c944738b420b642d842d18b860b442e240218b3a0b64010447185ca18a21fcc2d90b0a0fe4267446389820b84232443f86fa000a133c2df04cd037606e836e855310fc15982a90b35115e22b82d905c2143222bc62b05ba1402229c00f0aca157c28b82410aad11162f482d90bb9110e1b88452887f125415c859e880710fc221860e87a30f4422243ad875a0e1a0e9c40303a511562da82d90b49100e16d82d90b2d0fae201859f05ba139a16ac2d507d618a2229c37306ea16aa201c2e108050d860b0836087f30dd40db80a305721b7a1d3c3a707f213f2228c225062d094601883b306a209420a6c48b02991126011802701d909b617c86ef041a09b2193c32709ba0b742bb41978892184416f862a829b05340cb818a84cf0acc133425d89160972227c5c105521712226c6610cda031433b444985b20b6c30243b7876e1c42222c4cf05661302221c2df0c510b4e16982d90b990c9e1708326876f0edc37c444183fa1c4221fc2db05b2180a1f5c2d505c2142a05cc1530171093e127834085870144074417b87d60b0a08fc11f02f510ee0b0800e84270df4109836e85ef0bdc0754147828e1c0a21cc21d0db2049421ac09b085110b612683468853109c3aa829a86db069414d404b82e2012c00742178da2062a0c9c36906da085a001c003032505be001816e8427000c109441f800611c21ffc00307fd0fbe00183ee80b7000c02d40d38006034a209c00308f10e9600183a484f7000c13d43fd80061d7212cc00304b101c60018070802f000c00b43fb835a041e083820687d7085419643938006014421387030a12016c075436b84060d660af81a50dc50a1e028818e815b0a1c0564355820a1be2033c00302de019c00b42198006086217bc4f701d90206040871c84630bdc118423d813e08f21a5c34b04e10bfe1b8834b05910b160db8358853701440c8428d86960d520b6c34f0e65058e0b6841303da0dac1c9816285170bfc08c831884670acc28a41c384660a6a061c08f058a030c0f480de8193070c064419386de05be146828b002d045e1b8816e819b045c0c980cc86130c240b58342831b05b40c642b7856e0acc29642a787d60a9c24d82a509250a9e15382b90b590fae248859b055e169a10bc2170659002e065800a87cf11ac113833286b30dd411e4347869e0b0a19dc32f0e15002e00582048297))) (q (q (ReplayFast.packedGroup 6 0x19402d40e78b6e0b642d340e5833207a2071c0610e5901ce03981e10781034e137826a81a314a400b813504b103361a480c385f61c1205ec08703560e9a05dc11904b902de112822d074901c607f80708167087c37240af8c6a0b6432440a584e6067a051c5df05b217aa045c08b0a720b8426c40a1825a04bc015409f8496142204bc58b05b215f204ac5e305b217ba045c2d90235021e043808a80ef178416c85ec809f013c114406782d60a1a014c00100920c2c014807f024a019c03b8485053a0aa203bc051012a093437280770731025603f813b00a2138427180eb05ee033c0c4818c80ff014404082870536109c074816702d6021404781b104c6097a03bc2430d3d019e19a80a8805300a40008077049a0d1c1c4841b07be0c2c09c800100920cc433f81c305b201f4033807f0a29022e3a085d880ff10941f484210746158c031857680cf056c2518001066e0124070830b00fe0b641e280670a4501fe0008521017e05da03ec0d7021101de1d3815b051d00a618582a9090a00a414e406f83460e5a02ac05501a5019e1ba838508320f6420d83df058a07cc01986a7021a076c1d080cd017601dc1e4839f01e101560b98376809304fc1934043860a019a020c103018500b61ae840907c60722014c1c3025a04bc1194025880604fc1d64015802a0be401e831b067600b4020802506760be418d86b5068e083c01480ff04fe1a6c05b844d016602f2012c25b070202bc012806f045e01540c5820d009206c436681490659010600a82f906360cec35a802d008206fc1c082f90085010622084f4807b005401e82bf00f900f619781af0cfe1a3419781590cc500560648015012e00b200ac015067e00f200ac015007b010401e830e80830e2420d8421027a0e8c04a819704ae022c1a580a4807b02540cb81a905fd0056016837f008208ac11184f503960bec1d2836f00fa01fc077803d002a039201ec1cb03fa00f203fc441061e038c1d6819700fe10ca03ec1af00f9010607c80ff0712106c210813d07da0e8c02040978cfa19840aa8689022e0532037c38104b608bc108820d036617e40d0832c80cf0704091404d87020a0c0bc86b3023e01bc0c94041812a08dc0cb8257013d00f60b9803c805b00b40e9403d8456088c069402d847e000404b8375005a0e1421283e9007a0eb405082390136010408286ff0679010607380ed07b60354068804d00ce0c240204097875a0dd436a802f805e043a049c53f05b2153203fc6bf0c7101f633e866102b21a2a016c00108d60cfc01680a3044e042c199405f849a1c1403f816b002e05bc1678407012e07aa016c001067e024c03e8127005a0cec2218385084a0fa4071833d00be0aa2093c0a1000101f603e8025054102860a2846a805b000423582fb024e0284016816c8127000423580a30125051605183e0824f03e400041178916051410b4093835e024a088c085058e0e62085c2fb06fa0d3c085817a80e30ccc348406786a60d44038404180ce0e44020410f8a720b6c298410d86ea06f40ea402d869e00b40ec410b8062103c197802d0601042612681dd059a0da41c88704820f0f9c19f40f9866611aa07ac1a90591010e021831a81df094410783b281cb05d4134806b00de0d4c174839a81730b9c16540b7816e02e2021c20b0475010602180410432093c00b40bf829602fc35340e3889e0a9415985ca81170c442e9403781de022c01b83b90199036e16c85ce818f16ec16c85b881830b7c2e240bf82be032c087405580aa062a05cc4ab04ee12ba05bc27904ea12d2054c0ff0d3d028e016814f0061028610a8325081d010e1a183450086086204fc28d0462182a04ec1bf01b60e9204ac36105be0b6430940898112174c16d85da81130b6416f85d480f30be421f406988e20b941bd405f83e6108a01cc05f02f900be16c82df0a6500ae28a82d90a31007e16d85bc803b157416c8560801b1c2418e400180020c0c0174001805e0a9c0178001012a12141ba86d4800301e40178089090a0dd41c2842107da106c1f181b7053a1b6409280010912007403480ff06760034261401d88be118419d829101c6119a000c375070a106c1f186d9053a007420c83d9036e00ac09e82f5007210ac093801f05c2105404e82e305ae08241ce800105120efc1568220811301e401782af05720dd42b984f9036e08f203cc02f00f2027c050401f803a0e1420d813d05ea00e42158127082a02241048265003d028605084830566121a050c375070a10941f4841b07c61b6421c8397052a0b6c25f409f805e01e42428375070a10941f4841907b2106c1f181b7043a1b6405f80c703ae054c1034079867a00be0178455005e0dd41c1841b07c601e4050809f08ed028601780790952028423483750706106c1f184c500d2003a050c00f098a0dd41c1842507d2106c1f1843905be12e203cc3750706106c1f1802f00f2003c1f986d880f301e41ba838308360f8c017800f0a1e0d6203cc02f001e01e41ba8383084a0fa420d83e3005e10e41d88360813f143c0074079805e0dd41c1841b07c6003c1d885e0805f00bc04f848d035a0bfc24c841d00f2125c084849504f2123a03cc07908f5027e01780a10146027c1c4842507d202a40d386cb020e0fba054c3fb09a9027e05180a1005e139428d8551013e) (ReplayFast.packedGroup 6 0xe141c4837300de099c16d861880170f8c14f83ad081a049400a80248007002411f82c101120a7c001802d01c200040e9833706ea0e1420d841907be0f64005801f03e60434353814b006600dc0ed400b81ae058a004c003005a002401582d9007202c404a802f0b4e025c00585c900fa035c20b80430c6900be01c802b05b2000c04a8009012e00bc00681b9012a02c4004802d025e06b412380530c6900e60158003001200b40288039007e04940b8848507121abc01d403f80120b6401f813f0ac500fe016829b034a00fa01cc02d010e0a3c0b8804f007d00ae0018009007200a4016809501ce00ac073809501620024016807d01ae105c04b864900870b0c04d827d020a1b6409283e305360f9439c40398006002401c80430c9202c40168441001a0c7c04b40438c5e02c4004802d00a201f4372800d043e010c1fa842d012e18f407c81b90159010e058830d085a03e201cc003008600e42dd80870bb6002401680510ace012c2f6804d05320a4c362404d86be1b9c14a80fa80971b94216821f089617aa021c009005a110409f828e8073000c0048039027e007201cc003001200b40288043051e05c409280388087000c1bf802d0012010c02c804d024a0bcc2c3842d090a012a02cc171024a0136143829b032a01fc19440438006002409f8285005a014424285770712106c210842507ee0e8c1f4803b024a051c06c842880770c4c059804a801300b40048445038a00ec02180590b9e01342c24059805a00242208068809b00b400483d103720e24362872b01d21092021c03b005a00240e2844500d20004239807d0b9e002c2c2403b805a00240e2844500d20b6401d800108e601f42e3800b0af100ee16c802d00120714222806900760a6c0d2804307120ef421281f107d21c4421485c701361b142bc404387a2071201dc02d00120b6401d8578807f00fc17782eb0d9100fe14b82ed03dd00ee092802d0012071403484410b8e06e41e8872a80730a1c01c815f013610a4075803b07c900e61ee83cf080206e4143829b02be06940f1832101960414161402f853e02c401680d7082e1c44161809b03e2041410283e507c604bc0e6402b801a025c005c1f3001500362e482d90ba1000e01784a300be1af402e802b005a0e9c02d80390006089c370803f06e20e1420d83e3081a04940064003874e00bc016805b00ba128c02f86bd005600e40dc82b10e560494001800d807e01740178107035a0bfc049400386fa10b417c800100b20034026822d016e010c001405f80ba04fc015405d8a820b642a7405b80fa001a029c05100fe093437281250732087c052401f803e03042df401f85b2007a027c12506d9012616982d0807f152c16c853c8073148416c8522805b0c9c01683eb09ea13ec0db803905aa1bf41918457085a140a01cc02d07d613d427d824905e206b41ba8001019a0b22016c249035a013c12482f109f613d401f82d500b201241bf805b0e5e00b4112822d062a02dc001841f0086047401c80ff06e60ef416481f10692034c1cd402d864e0dfc27a805905e213ec029831b0a060174045802d01de0d241ad81bf0eb6037439b405d82661c8404e807880b70bc427a84fb08ae0ccc17f822700a6140a027c24905e213ec27a803f05aa01641bf81ad00920c6418b822d016e089c0018133051609b40d7807080930bec17c850305fe115a01fc04905e100e601c82d905c2141a01cc4f905ba1862009c1c9039a06ec0d383e9078e1c94365801302b9006e09481a70812102c20883cb07c60f0c1f48185039207340ae87250d9606ec009c0c501e6029c16c801a8023158c16c85668013002421382c3011e004427182868023004c00484270586023c008803f00a200e402d822504c2142410d81e70e62079201cc009084e0b0c0478011007e0a6c01c812107fe0c6c112801702d2013a01cc29b032a00241618427011e004c00880d702220ca2009c009084e0b0c047803f06ca0d9c1b187210026096418d82270071013e02e80de8027004c00484270586023c008803f00a2016c11282610a12013c39880de809f002421382c3011e00fc02d82b70266004c1b1872106ce0d940b280cf009e00e6109833280270d8c39083670012109c161808f007e014414386e30266016c02e840504c2021407280de8013004c17d8009002201b401c838b068500e600982fb0102061c02f870301c61cbc05d803880bf020411383150151004600882fb0e42072c02d8067002d0046112809e8013002402880eb01ee004c0e582fb0e42066c02f82f703ca004404c836f06fe0df40a88189007303240ab401380a2016403080830012094c009813700d614a4068816f01aa0e3405c80eb072a0624089809100721b8a035c703062a0202009c05901fa0e3408140098026002411282a3022601ac055839281070e6404180ec8207016c04040ed87321424113828081d304941f484348017002c04d83dd079e0f8c20083e506d6077a005c051084e03ac082800a80830dfc1cd80ed068a0104074404f84f6013c20240f98c8e0b6431940f5845a0cfc09040f1835205040e8850e80cb069c032402d81ea00b41d740ef83520192069c0d308f1019609484ad0d8e10ca02dc1350266005a013c55905b21552011c53b025215e2002c023004e001422482bd05ee)) (q (ReplayFast.packedGroup 4 0x10b408a801f02be04c41d984728047003c046401f801e168c16c85b28037069c00d835680330f4c147401380ee0094008400f801e025c00a8003012a02c4015801301f210b403280ae8027000c09480b100560254001802d081a0f541f183cd07e20e8c1f281ab0d460ad413886cb040606140af80af008a0d2408281f10081003e00a8255000605fc01680e100260a3c02d801d0022069c00c841b084210941e583a307d2080c36581f7003e07d4092812b004600bc0078161030600d403a8047075609c4031834d087a015a017c42d020d007e20d83cb005a0054001817f051e016c00e8181095a057c11a800e803312141c44013802a0954001817f005a03840948013010e016c063840d07ae109419e8388802704a40d38013070a18e41ae81c907aa02d41e6844702ba06040c28143003201ca009c1a70252106c21283cb07c6004c0c2401580060a7c1d68129003e00540e9401f800602240d3823f005a143c1bc83bb07aa007c0f883cd01ae13240f64015811208fc001817f005a056c00a84030836109401e83e307d204940e6840d01360edc00f4023800605fc05081c305b2008a015c00302fe00b414f805b0019009607780028017163416c858e8013036c2e34003805a002411f80030882002400f8009002a002c20d4015853e) (q (ReplayFast.packedGroup 3 0x160058015000605fc016800500b6005c004800f003900260018015000a002406180170692095400d4017802a0014001842d0016028c078801080130054002842d0016000c00481bd001e028c22281310021002600a8005000605fc016805b0016073c0048029001900160058003010e001402481f30031001600581cf002a00b4058802900d2005c0028030802f000c0bf800b016202f41ba8349059100160b982fb03960c1c1a0800507fa015400b81ff02020e3c036807a800b03d40028136801f06ac0f983a9017d002e0078027001e00b400a800302fe008402d800b0372008c0328129039211541ea824d079a) (ReplayFast.packedGroup 1 0xb000600b40bf8005000e00240e780010019002600280130012000c00581f307a50026008800b000a000c0d5843b0339)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11946 : (runProg 5 (evenMask 217) (s11946,get4 s11946 0) p11946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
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
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have u108 := (R (R (R (R (R Z2291 u76 76) u106 106) u107 107) u112 112) u124 124)
  have good : Claims4 f s11946 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z1600 u96 96),Z3803,(R (R Z5710 u106 106) u112 112)⟩,⟨(R u71 Z368 71),(R (R Z2081 u112 112) u120 120),(R (R Z4788 u76 76) u90 90),(R (R Z7578 u28 28) u92 92)⟩,⟨(R u71 Z745 71),(R u121 Z2544 121),(R Z5016 u106 106),(R u71 Z745 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z3059 121),(R (R Z5385 u90 90) u107 107),(R (R Z1098 u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z66 65),Z1734,Z3862,(R (R Z5761 u106 106) u112 112)⟩,⟨Z453,Z2243,(R (R (R Z4828 u76 76) u96 96) u106 106),(R (R (R Z7765 u28 28) u92 92) u108 108)⟩,⟨(R u65 Z856 65),(R Z2634 u52 52),(R Z5225 u106 106),(R u65 Z856 65)⟩,⟨(R u71 Z1171 71),Z3333,(R Z5467 u106 106),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1836,(R Z4342 u112 112),(R Z5819 u112 112)⟩,⟨Z551,Z2295,(R (R Z4862 u76 76) u106 106),Z551⟩,⟨(R u20 Z926 20),(R (R Z2766 u118 118) u125 125),(R (R Z5275 u106 106) u124 124),(R u20 Z926 20)⟩,⟨(R u121 Z1276 121),Z3500,(R (R Z5542 u106 106) u107 107),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1975 u110 110) u118 118),(R (R Z4741 u76 76) u106 106),(R (R (R (R Z6844 u28 28) u68 68) u92 92) u108 108)⟩,⟨Z652,(R u62 (R u46 Z2367 46) 62),(R Z4946 u90 90),Z652⟩,⟨Z1032,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5333 u90 90) u112 112),Z1032⟩,⟨(R (R Z1470 u30 30) u61 61),Z3613,(R (R Z5613 u96 96) u106 106),(R (R Z1470 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u1 Z1668 1),Z3827,(R (R Z5715 u106 106) u124 124)⟩,⟨(R u1 Z396 1),Z2105,(R (R Z4793 u76 76) u90 90),(R (R (R Z7593 u28 28) u92 92) u108 108)⟩,⟨Z771,(R u121 Z2551 121),(R Z5029 u112 112),Z771⟩,⟨Z1108,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5399 u90 90) u112 112),Z1108⟩⟩,⟨⟨(R u65 Z70 65),Z1751,Z3868,(R (R Z5768 u106 106) u112 112)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z2248,(R (R Z4834 u76 76) u96 96),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u20 Z875 20),Z2661,(R (R Z5240 u96 96) u112 112),(R u20 Z875 20)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z3341,(R (R Z5474 u107 107) u112 112),(R u56 (R u20 Z1195 20) 56)⟩⟩,⟨⟨Z287,Z1902,(R Z4486 u112 112),(R (R Z5848 u112 112) u124 124)⟩,⟨Z561,(R (R Z2342 u110 110) u125 125),(R (R (R Z4869 u76 76) u107 107) u112 112),Z561⟩,⟨Z961,Z2825,(R Z5292 u112 112),Z961⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3522,(R (R Z5549 u106 106) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),(R u71 Z2016 71),(R Z4747 u76 76),(R (R Z7072 u28 28) u92 92)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2449 u107 107) u112 112),(R Z4959 u112 112),(R (R Z702 u94 94) u110 110)⟩,⟨Z1054,(R u121 Z2961 121),(R (R Z5346 u90 90) u96 96),Z1054⟩,⟨(R (R Z1495 u94 94) u125 125),Z3619,(R (R Z5632 u96 96) u112 112),(R (R Z1495 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1694 65),Z3832,(R Z5733 u112 112)⟩,⟨(R u65 Z421 65),Z2140,(R (R Z4803 u76 76) u106 106),(R (R Z7728 u52 52) u108 108)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R Z2585 u54 54) u58 58),(R (R Z5040 u112 112) u124 124),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u128 (R u127 Z3245 127) 128),(R (R Z5433 u96 96) u106 106),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1773,(R Z3975 u76 76),(R (R Z5777 u106 106) u124 124)⟩,⟨Z519,Z2253,(R Z4844 u76 76),Z519⟩,⟨Z882,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z5258 u106 106),Z882⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z3382,(R Z5488 u112 112),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩⟩,⟨⟨Z293,Z1919,(R Z4650 u112 112),(R (R Z6760 u68 68) u108 108)⟩,⟨Z629,(R u62 (R u46 Z2351 46) 62),(R (R Z4884 u76 76) u112 112),Z629⟩,⟨Z969,(R u127 Z2865 127),(R (R Z5314 u90 90) u96 96),Z969⟩,⟨Z1358,Z3564,(R (R Z5570 u112 112) u124 124),Z1358⟩⟩,⟨⟨(R u71 Z333 71),Z2024,(R (R Z4775 u76 76) u107 107),(R Z7198 u108 108)⟩,⟨(R u7 Z710 7),Z2507,(R (R Z4984 u96 96) u112 112),(R u7 Z710 7)⟩,⟨Z1064,(R u57 Z3020 57),(R (R Z5366 u90 90) u112 112),Z1064⟩,⟨Z1553,Z3703,(R Z5653 u106 106),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u65 Z1701 65),Z3858,(R (R (R Z5754 u106 106) u107 107) u112 112)⟩,⟨(R u65 Z431 65),(R u46 Z2154 46),(R Z4808 u76 76),(R (R (R Z7755 u28 28) u92 92) u108 108)⟩,⟨(R u65 Z840 65),(R (R Z2608 u118 118) u122 122),(R (R Z5201 u90 90) u112 112),(R u65 Z840 65)⟩,⟨(R u71 Z1163 71),(R u127 Z3257 127),(R Z5457 u112 112),(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1818,(R (R Z4022 u76 76) u112 112),(R (R Z5796 u107 107) u112 112)⟩,⟨(R Z545 u107 107),Z2258,(R Z4855 u76 76),(R Z545 u107 107)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2740 u54 54) u61 61),(R (R Z5270 u106 106) u112 112),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z1242 57),Z3446,(R (R Z5511 u96 96) u106 106),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z318 71),Z1957,(R (R Z4735 u76 76) u90 90),(R (R (R Z6808 u28 28) u68 68) u92 92)⟩,⟨Z644,(R u62 (R u46 Z2360 46) 62),(R Z4930 u112 112),Z644⟩,⟨(R u20 Z982 20),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z5320 u90 90) u112 112),(R u20 Z982 20)⟩,⟨(R Z1389 u92 92),Z3572,(R (R Z5609 u96 96) u106 106),(R Z1389 u92 92)⟩⟩,⟨⟨(R u7 Z343 7),(R u56 Z2047 56),(R (R Z4782 u76 76) u124 124),(R (R Z7491 u28 28) u92 92)⟩,⟨(R u71 Z736 71),(R u121 Z2535 121),(R (R Z5012 u106 106) u107 107),(R u71 Z736 71)⟩,⟨Z1073,(R u57 Z3033 57),(R (R Z5376 u90 90) u106 106),Z1073⟩,⟨Z1558,Z3778,(R (R Z5678 u107 107) u124 124),Z1558⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3805,(R Z5711 u106 106)⟩,⟨(R u71 Z369 71),(R (R Z2082 u112 112) u120 120),(R (R (R Z4789 u76 76) u90 90) u106 106),Z7581⟩,⟨(R u71 Z746 71),(R u121 Z2547 121),(R Z5017 u106 106),(R u71 Z746 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5390 u90 90) u112 112),(R (R Z1100 u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z67 65),Z1741,Z3863,(R Z5762 u106 106)⟩,⟨Z456,Z2244,(R (R (R Z4829 u76 76) u96 96) u107 107),Z456⟩,⟨Z859,(R Z2635 u52 52),(R Z5228 u112 112),Z859⟩,⟨(R u71 Z1174 71),Z3335,(R Z5468 u106 106),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1856,(R Z4394 u112 112),(R (R Z5821 u112 112) u124 124)⟩,⟨Z555,Z2334,(R (R Z4863 u76 76) u106 106),Z555⟩,⟨Z943,(R (R Z2767 u118 118) u125 125),(R (R Z5278 u107 107) u112 112),Z943⟩,⟨(R u121 Z1277 121),Z3510,(R Z5543 u106 106),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z1976 u110 110) u118 118),(R (R Z4744 u76 76) u112 112),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u92 92)⟩,⟨Z663,(R u62 (R u46 Z2368 46) 62),(R Z4948 u90 90),Z663⟩,⟨Z1046,(R u121 Z2955 121),(R (R (R Z5342 u90 90) u96 96) u106 106),Z1046⟩,⟨(R (R Z1472 u30 30) u61 61),Z3614,(R (R (R Z5615 u96 96) u106 106) u124 124),(R (R Z1472 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u1 Z1672 1),Z3828,(R (R Z5718 u107 107) u112 112)⟩,⟨(R u1 Z398 1),(R u121 Z2126 121),(R (R Z4795 u76 76) u90 90),(R (R (R Z7693 u28 28) u92 92) u108 108)⟩,⟨Z774,Z2560,(R Z5036 u112 112),Z774⟩,⟨(R (R Z1124 u94 94) u118 118),(R u128 (R u127 Z3242 127) 128),(R (R (R Z5401 u90 90) u112 112) u124 124),(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1754,Z3875,(R (R Z5769 u106 106) u112 112)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z2249,(R Z4838 u76 76),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u20 Z876 20),Z2663,(R Z5248 u106 106),(R u20 Z876 20)⟩,⟨(R u56 Z1197 56),Z3372,(R Z5476 u107 107),(R u56 Z1197 56)⟩⟩,⟨⟨Z288,Z1903,(R (R Z4554 u106 106) u107 107),(R (R (R Z6738 u28 28) u68 68) u92 92)⟩,⟨Z599,(R (R Z2344 u110 110) u125 125),(R (R Z4872 u76 76) u107 107),Z599⟩,⟨(R Z964 u84 84),(R u56 Z2826 56),(R Z5293 u112 112),(R Z964 u84 84)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3528,(R (R Z5552 u107 107) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z2021 71),(R (R Z4749 u76 76) u124 124),(R Z7078 u108 108)⟩,⟨(R (R Z703 u94 94) u110 110),(R u46 Z2465 46),(R Z4969 u106 106),(R (R Z703 u94 94) u110 110)⟩,⟨Z1056,(R u121 Z2962 121),(R (R Z5354 u90 90) u107 107),Z1056⟩,⟨(R (R Z1496 u94 94) u125 125),Z3620,(R (R Z5633 u96 96) u112 112),(R (R Z1496 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1695 65),Z3833,(R Z5734 u112 112)⟩,⟨(R u65 Z422 65),(R u46 Z2147 46),(R (R Z4804 u76 76) u107 107),(R (R (R Z7737 u28 28) u92 92) u108 108)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5193 u90 90),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u7 Z1141 7),(R u128 (R u127 Z3246 127) 128),(R (R Z5436 u96 96) u112 112),(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1791,(R Z4002 u76 76),(R (R Z5781 u106 106) u124 124)⟩,⟨(R (R Z541 u76 76) u107 107),Z2254,(R (R Z4849 u76 76) u106 106),(R (R Z541 u76 76) u107 107)⟩,⟨Z897,(R (R (R Z2717 u84 84) u120 120) u124 124),(R Z5261 u112 112),Z897⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z3415,(R Z5489 u112 112),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩⟩,⟨⟨Z294,Z1923,(R Z4654 u112 112),(R (R (R Z6783 u28 28) u68 68) u92 92)⟩,⟨Z631,(R u62 (R u46 Z2354 46) 62),(R (R (R Z4887 u76 76) u112 112) u124 124),Z631⟩,⟨(R u20 Z971 20),(R u127 Z2866 127),(R Z5316 u90 90),(R u20 Z971 20)⟩,⟨(R Z1363 u28 28),Z3566,(R (R Z5598 u96 96) u106 106),(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),Z2030,(R (R Z4777 u76 76) u112 112),Z7216⟩,⟨(R u7 Z713 7),(R u57 Z2509 57),(R Z4985 u96 96),(R u7 Z713 7)⟩,⟨Z1067,(R u57 Z3021 57),(R (R (R Z5373 u90 90) u106 106) u107 107),Z1067⟩,⟨Z1554,Z3713,(R Z5656 u112 112),Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u65 Z1703 65),Z3859,(R (R Z5755 u106 106) u107 107)⟩,⟨Z440,(R Z2160 u58 58),(R (R Z4811 u76 76) u124 124),(R (R (R Z7759 u28 28) u92 92) u108 108)⟩,⟨(R u65 Z843 65),(R (R Z2611 u118 118) u122 122),(R Z5209 u96 96),(R u65 Z843 65)⟩,⟨(R u71 Z1165 71),(R u127 (R Z3263 u125 125) 127),(R (R Z5464 u106 106) u107 107),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1823,(R (R Z4024 u76 76) u112 112),(R (R Z5798 u107 107) u112 112)⟩,⟨Z547,Z2259,(R (R Z4857 u76 76) u124 124),Z547⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2741 u54 54) u61 61),(R Z5271 u106 106),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z1245 57),Z3469,(R (R Z5514 u96 96) u112 112),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z319 71),Z1963,(R Z4736 u76 76),(R (R (R Z6829 u28 28) u68 68) u92 92)⟩,⟨Z646,(R u62 (R u46 Z2362 46) 62),(R (R Z4939 u90 90) u96 96),Z646⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R u57 Z2939 57),(R Z5321 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1390 u92 92),Z3579,(R (R (R Z5610 u96 96) u106 106) u112 112),(R Z1390 u92 92)⟩⟩,⟨⟨(R u71 Z362 71),Z2057,(R (R Z4784 u76 76) u90 90),(R (R Z7512 u28 28) u92 92)⟩,⟨(R u71 Z739 71),(R u121 Z2538 121),(R Z5013 u106 106),(R u71 Z739 71)⟩,⟨Z1074,(R u57 Z3034 57),(R (R Z5378 u90 90) u106 106),Z1074⟩,⟨Z1559,Z3780,(R (R Z5691 u112 112) u124 124),Z1559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3806,(R Z5712 u106 106)⟩,⟨(R u71 Z370 71),Z2083,(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z7584 u108 108)⟩,⟨Z758,(R u121 Z2548 121),(R (R Z5019 u106 106) u124 124),Z758⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5397 u90 90) u112 112),(R (R Z1102 u30 30) u54 54)⟩⟩,⟨⟨(R u65 Z68 65),Z1744,Z3864,(R Z5764 u106 106)⟩,⟨Z459,Z2245,(R (R (R Z4831 u76 76) u96 96) u112 112),Z459⟩,⟨Z864,Z2645,Z5229,Z864⟩,⟨Z1182,Z3337,(R Z5469 u106 106),Z1182⟩⟩,⟨⟨Z247,Z1871,(R (R Z4442 u96 96) u112 112),(R (R Z5841 u112 112) u124 124)⟩,⟨Z557,Z2336,(R (R Z4864 u76 76) u106 106),Z557⟩,⟨Z954,(R (R Z2769 u118 118) u125 125),(R (R Z5283 u107 107) u124 124),Z954⟩,⟨(R u121 Z1279 121),Z3512,(R (R Z5544 u106 106) u112 112),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z327 71),(R u7 Z1992 7),(R Z4745 u76 76),(R (R Z7043 u28 28) u92 92)⟩,⟨(R u46 Z665 46),(R u127 Z2441 127),(R Z4953 u96 96),(R u46 Z665 46)⟩,⟨Z1051,(R u121 Z2956 121),(R (R (R Z5343 u90 90) u96 96) u107 107),Z1051⟩,⟨Z1487,Z3615,(R (R Z5619 u96 96) u107 107),Z1487⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u65 Z1689 65),Z3829,(R Z5725 u112 112)⟩,⟨(R u65 Z415 65),(R u121 Z2128 121),(R (R Z4800 u76 76) u96 96),(R (R (R Z7695 u28 28) u52 52) u92 92)⟩,⟨Z777,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5037 u112 112),Z777⟩,⟨(R (R Z1126 u94 94) u118 118),(R u128 (R u127 Z3243 127) 128),(R Z5421 u106 106),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1757,Z3881,(R (R Z5770 u106 106) u112 112)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z2250,(R (R Z4840 u76 76) u107 107),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u20 Z877 20),Z2665,(R Z5251 u112 112),(R u20 Z877 20)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z3373,(R (R Z5479 u107 107) u124 124),(R u56 (R u20 Z1200 20) 56)⟩⟩,⟨⟨Z290,Z1905,(R (R Z4562 u106 106) u112 112),(R (R Z6744 u68 68) u108 108)⟩,⟨Z621,(R (R Z2345 u110 110) u125 125),(R (R (R Z4874 u76 76) u107 107) u124 124),Z621⟩,⟨(R Z966 u84 84),(R u56 Z2828 56),(R Z5294 u112 112),(R Z966 u84 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3531,(R Z5559 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z2022 71),(R (R Z4768 u76 76) u90 90),(R (R (R Z7133 u28 28) u92 92) u108 108)⟩,⟨(R (R Z704 u94 94) u110 110),(R u46 Z2467 46),(R Z4972 u112 112),(R (R Z704 u94 94) u110 110)⟩,⟨Z1058,(R u121 Z2963 121),(R (R Z5363 u90 90) u106 106),Z1058⟩,⟨(R (R Z1497 u94 94) u125 125),Z3641,(R (R Z5634 u96 96) u112 112),(R (R Z1497 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1698 65),Z3835,(R (R Z5736 u112 112) u124 124)⟩,⟨(R u65 Z424 65),(R u46 Z2149 46),(R (R Z4806 u76 76) u112 112),(R (R Z7749 u28 28) u92 92)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z2602,(R (R Z5198 u90 90) u106 106),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u71 Z1158 71),(R u128 (R u127 Z3247 127) 128),(R Z5447 u112 112),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1813 u107 107),(R (R Z4010 u76 76) u106 106),(R (R Z5784 u106 106) u124 124)⟩,⟨(R (R Z543 u76 76) u107 107),Z2255,(R (R Z4852 u76 76) u112 112),(R (R Z543 u76 76) u107 107)⟩,⟨Z909,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z5268 u106 106) u107 107),Z909⟩,⟨Z1235,Z3417,(R Z5490 u112 112),Z1235⟩⟩,⟨⟨Z295,Z1924,(R Z4658 u112 112),(R (R Z6789 u68 68) u108 108)⟩,⟨Z632,(R u62 (R u46 Z2356 46) 62),Z4922,Z632⟩,⟨(R u20 Z973 20),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z5317 u90 90) u106 106),(R u20 Z973 20)⟩,⟨(R Z1364 u28 28),Z3568,(R (R Z5601 u96 96) u112 112),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 Z336 7),(R u56 Z2042 56),(R Z4778 u76 76),(R (R (R Z7253 u28 28) u92 92) u108 108)⟩,⟨(R u7 Z723 7),(R u57 Z2512 57),(R Z5002 u106 106),(R u7 Z723 7)⟩,⟨Z1070,(R u57 Z3022 57),(R (R Z5374 u90 90) u106 106),Z1070⟩,⟨Z1555,Z3775,(R (R Z5665 u106 106) u112 112),Z1555⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u65 Z1704 65),Z3860,(R (R Z5757 u106 106) u107 107)⟩,⟨Z446,Z2198,(R (R Z4819 u76 76) u112 112),(R (R (R Z7763 u28 28) u92 92) u108 108)⟩,⟨(R u65 Z849 65),(R (R Z2612 u118 118) u122 122),(R Z5212 u106 106),(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z3323,(R Z5465 u106 106),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1825,(R (R Z4285 u90 90) u112 112),(R (R (R Z5800 u107 107) u112 112) u124 124)⟩,⟨Z548,Z2261,(R (R (R Z4859 u76 76) u106 106) u107 107),Z548⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2744 u54 54) u61 61),(R Z5272 u106 106),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z1248 57),Z3470,(R Z5532 u106 106),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1971 u110 110) u118 118),(R (R Z4738 u76 76) u96 96),(R (R (R Z6841 u28 28) u68 68) u92 92)⟩,⟨Z647,(R u62 (R u46 Z2364 46) 62),(R (R Z4942 u90 90) u106 106),Z647⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R u57 Z2941 57),(R (R Z5330 u90 90) u106 106),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1393,Z3589,(R (R Z5611 u96 96) u106 106),Z1393⟩⟩,⟨⟨(R u71 Z363 71),Z2069,(R (R (R Z4786 u76 76) u90 90) u96 96),(R (R (R Z7527 u28 28) u92 92) u108 108)⟩,⟨(R u71 Z740 71),(R u121 Z2541 121),(R (R Z5014 u106 106) u112 112),(R u71 Z740 71)⟩,⟨Z1075,(R u127 (R u121 Z3055 121) 127),(R (R (R Z5380 u90 90) u106 106) u124 124),Z1075⟩,⟨(R u127 Z1592 127),Z3783,(R (R Z5708 u106 106) u107 107),(R u127 Z1592 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3823,(R Z5713 u106 106)⟩,⟨(R u1 Z389 1),(R u57 Z2086 57),(R (R (R Z4792 u76 76) u90 90) u112 112),(R Z7586 u52 52)⟩,⟨Z770,(R u121 Z2550 121),(R (R Z5022 u107 107) u112 112),Z770⟩,⟨Z1103,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5398 u90 90) u112 112),Z1103⟩⟩,⟨⟨(R u65 Z69 65),Z1750,Z3866,(R (R Z5766 u106 106) u124 124)⟩,⟨Z462,Z2246,(R (R Z4832 u76 76) u96 96),Z462⟩,⟨Z873,Z2646,(R (R Z5237 u96 96) u106 106),Z873⟩,⟨(R u20 Z1193 20),Z3339,(R (R Z5471 u106 106) u124 124),(R u20 Z1193 20)⟩⟩,⟨⟨Z269,Z1899,(R Z4474 u106 106),(R (R Z5845 u112 112) u124 124)⟩,⟨Z559,Z2339,(R (R (R Z4866 u76 76) u106 106) u124 124),Z559⟩,⟨Z958,(R (R Z2770 u118 118) u125 125),(R Z5285 u112 112),Z958⟩,⟨(R u121 Z1280 121),Z3515,(R Z5545 u106 106),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z2007 71),(R Z4746 u76 76),(R Z7049 u108 108)⟩,⟨(R (R Z701 u94 94) u110 110),(R u127 Z2443 127),(R Z4956 u106 106),(R (R Z701 u94 94) u110 110)⟩,⟨Z1053,(R u121 Z2957 121),(R (R (R Z5345 u90 90) u96 96) u112 112),Z1053⟩,⟨Z1490,Z3616,(R (R Z5625 u96 96) u112 112),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u65 Z1692 65),Z3830,(R Z5732 u112 112)⟩,⟨(R u65 Z418 65),(R (R Z2131 u106 106) u107 107),(R Z4801 u76 76),(R Z7714 u108 108)⟩,⟨Z780,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5038 u112 112),Z780⟩,⟨(R (R Z1127 u94 94) u118 118),(R u128 (R u127 Z3244 127) 128),(R Z5424 u112 112),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1760 u106 106),(R Z3973 u76 76),(R (R (R Z5772 u106 106) u112 112) u124 124)⟩,⟨Z503,Z2252,(R (R Z4842 u76 76) u112 112),Z503⟩,⟨(R u20 Z879 20),Z2695,(R Z5256 u124 124),(R u20 Z879 20)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z3375,(R Z5481 u112 112),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩⟩,⟨⟨Z291,Z1914,(R (R Z4594 u107 107) u112 112),(R (R (R Z6754 u28 28) u68 68) u92 92)⟩,⟨Z628,(R (R Z2346 u110 110) u125 125),(R (R Z4883 u76 76) u112 112),Z628⟩,⟨(R Z968 u84 84),(R u127 Z2862 127),(R (R Z5296 u112 112) u124 124),(R Z968 u84 84)⟩,⟨Z1341,Z3563,(R Z5566 u112 112),Z1341⟩⟩,⟨⟨(R u71 Z332 71),(R u71 Z2023 71),(R (R Z4774 u76 76) u106 106),(R (R Z7192 u28 28) u92 92)⟩,⟨(R u7 Z707 7),(R u46 Z2469 46),(R (R Z4981 u96 96) u106 106),(R u7 Z707 7)⟩,⟨Z1060,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5364 u90 90) u107 107),Z1060⟩,⟨(R (R Z1498 u94 94) u125 125),Z3647,(R (R (R Z5636 u96 96) u112 112) u124 124),(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u65 Z1700 65),Z3854,(R (R Z5753 u106 106) u107 107)⟩,⟨(R u65 Z430 65),Z2151,(R Z4807 u76 76),(R (R (R Z7750 u28 28) u92 92) u108 108)⟩,⟨(R u1 Z823 1),(R (R Z2607 u118 118) u122 122),(R (R Z5199 u90 90) u107 107),(R u1 Z823 1)⟩,⟨(R u71 Z1161 71),(R u127 Z3254 127),(R Z5454 u106 106),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1815 u107 107),(R Z4018 u76 76),(R (R Z5789 u107 107) u112 112)⟩,⟨(R (R Z544 u76 76) u107 107),Z2256,(R Z4854 u76 76),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z911 u84 84) u90 90),Z2719,(R Z5269 u106 106),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z1239 57),Z3427,(R (R Z5492 u112 112) u124 124),(R u57 Z1239 57)⟩⟩,⟨⟨(R u7 Z317 7),(R u46 Z1926 46),(R (R Z4666 u112 112) u124 124),(R (R (R Z6796 u28 28) u68 68) u92 92)⟩,⟨Z635,(R u62 (R u46 Z2358 46) 62),(R Z4927 u106 106),Z635⟩,⟨(R u20 Z976 20),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z5318 u90 90) u107 107),(R u20 Z976 20)⟩,⟨(R Z1365 u28 28),Z3570,(R (R (R Z5608 u96 96) u106 106) u107 107),(R Z1365 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R u56 Z2044 56),(R Z4780 u76 76),(R (R (R Z7449 u28 28) u92 92) u108 108)⟩,⟨(R u71 Z733 71),(R u57 Z2518 57),(R Z5005 u112 112),(R u71 Z733 71)⟩,⟨Z1072,(R u57 Z3032 57),(R (R (R Z5375 u90 90) u106 106) u112 112),Z1072⟩,⟨Z1556,Z3776,(R (R Z5673 u107 107) u112 112),Z1556⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1712,Z3861,(R (R (R Z5759 u106 106) u107 107) u124 124)⟩,⟨Z452,Z2207,(R Z4820 u76 76),(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108)⟩,⟨(R u65 Z854 65),Z2632,(R Z5215 u112 112),(R u65 Z854 65)⟩,⟨(R u71 Z1169 71),Z3327,(R (R Z5466 u106 106) u112 112),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1827,(R (R Z4286 u90 90) u112 112),(R Z5817 u112 112)⟩,⟨Z550,Z2262,(R (R (R Z4861 u76 76) u106 106) u112 112),Z550⟩,⟨Z917,Z2761,(R Z5273 u106 106),Z917⟩,⟨(R u121 Z1274 121),Z3472,(R Z5535 u112 112),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1974 u110 110) u118 118),(R Z4739 u76 76),(R (R (R Z6843 u28 28) u68 68) u92 92)⟩,⟨Z651,(R u62 (R u46 Z2365 46) 62),(R (R Z4945 u90 90) u112 112),Z651⟩,⟨Z1023,(R u57 Z2946 57),(R (R Z5331 u90 90) u107 107),Z1023⟩,⟨(R (R Z1469 u30 30) u61 61),Z3591,(R (R Z5612 u96 96) u106 106),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2077 u112 112) u120 120),(R (R Z4787 u76 76) u90 90),(R (R (R Z7529 u28 28) u52 52) u92 92)⟩,⟨(R u71 Z742 71),(R u121 Z2542 121),(R Z5015 u106 106),(R u71 Z742 71)⟩,⟨Z1076,(R u127 (R u121 Z3057 121) 127),(R (R (R Z5383 u90 90) u107 107) u112 112),Z1076⟩,⟨(R u127 Z1595 127),Z3789,(R Z5709 u106 106),(R u127 Z1595 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11946 ok11946)
