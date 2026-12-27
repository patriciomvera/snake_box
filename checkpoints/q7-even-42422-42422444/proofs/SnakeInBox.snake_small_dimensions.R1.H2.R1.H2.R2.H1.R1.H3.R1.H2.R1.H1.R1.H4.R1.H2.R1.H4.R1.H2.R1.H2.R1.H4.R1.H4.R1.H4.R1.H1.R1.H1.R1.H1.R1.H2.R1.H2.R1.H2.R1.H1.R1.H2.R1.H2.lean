import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s13516 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126451891093604) (lf 155653) (lf 155653)) (lf 1333091880732508196) (lf 1053968771877191842) (lf 85768349745180)) (node (node (lf 81000834017446539126980612) (lf 7674638249566820237332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1515702) (lf 3293453) (lf 12482773032)) (node (lf 117108525670547) (lf 8486430125394151096454) (lf 3408249) (lf 112162668904500)) (node (lf 86321998758028) (lf 114912858317001) (lf 119860458258443) (lf 14631256160))) (node (node (node (lf 1597603) (lf 108863462883376) (lf 1597603) (lf 1597603)) (lf 97318390292645) (lf 15638249672) (lf 85769960456220)) (node (node (lf 1187979) (lf 1044925284241145888) (lf 1187979) (lf 1187979)) (lf 105015911309471) (lf 3162407) (lf 116554944118824)) (node (lf 12282159251) (lf 128107132035269) (lf 918820090991050763) (lf 954875276826345524)) (node (lf 35736342732825) (lf 186922882998340) (lf 15704612984) (lf 14630551616))) (node (node (node (lf 13221601413) (lf 7674566185375712411656) (lf 13221601413) (lf 13221601413)) (lf 11745452199) (lf 16040911023) (lf 900805693824106524)) (node (node (lf 5435957261) (lf 7305703376888051138596) (lf 5435957261) (lf 5435957261)) (lf 15235342531) (lf 3277119) (lf 94564711301164)) (node (lf 101715094462601) (lf 8634058124478159274122) (lf 128654403534859) (lf 15704293428)) (node (lf 11476983971) (lf 66526426865737) (lf 83567179104280) (lf 119860190183496))) (node (node (node (lf 79791760605869320014209030) (lf 101164197281800) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 12550824083) (lf 16040845503) (lf 94562295316520)) (node (node (lf 10134659219) (lf 936849889374634032) (lf 10134659219) (lf 10134659219)) (lf 112713432342661) (lf 3490133) (lf 954857685445673004)) (node (lf 120409073901723) (lf 7449731143) (lf 116560715481099) (lf 954873084648259656)) (node (lf 11544076450) (lf 1827035) (lf 918817894920978456) (lf 116554944217172)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12349177868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 129204361732267) (lf 1892455) (lf 774704901304713244)) (node (node (lf 112710479093893) (lf 6493992586751244533782) (lf 112710479093893) (lf 112710479093893)) (lf 105015911276699) (lf 3260687) (lf 15704997928)) (node (lf 702645114753925252) (lf 48933703852103) (lf 3506553) (lf 12483067956)) (node (lf 6375612447) (lf 114912656949392) (lf 128657088217099) (lf 12483068000))) (node (node (node (lf 2483101701) (lf 1507416) (lf 2483101701) (lf 2483101701)) (lf 96768634470540) (lf 131407411962059) (lf 819740902141902876)) (node (node (lf 1695889) (lf 127555698163744) (lf 1695889) (lf 1695889)) (lf 860289795624386718) (lf 3309867) (lf 14630715432)) (node (lf 18143619768341) (lf 1663051) (lf 3489988619) (lf 128656551280692)) (node (lf 53330676293649) (lf 14295908500) (lf 83566373699608) (lf 15704293440))) (node (node (node (lf 73735) (lf 1044925282630533128) (lf 73735) (lf 73735)) (lf 1450033) (lf 24696717360) (lf 918820092602056732)) (node (node (lf 3288604689) (lf 127555698196516) (lf 3288604689) (lf 3288604689)) (lf 55530505150531) (lf 3522881) (lf 900822191598796844)) (node (lf 720660063086346376) (lf 1495239061920104460) (lf 112155286732811) (lf 15704457268)) (node (lf 15235113123) (lf 53332287234073) (lf 83569326587928) (lf 954875277900152908))) (node (node (node (lf 221195) (lf 127552476348424) (lf 221195) (lf 221195)) (lf 169328347742228) (lf 3260675) (lf 94564442800168)) (node (node (lf 10403111059) (lf 108863999901766) (lf 10403111059) (lf 10403111059)) (lf 918844288368394372) (lf 3514795) (lf 119858310938668)) (node (lf 8043618172539944263818) (lf 16040730831) (lf 12483067915) (lf 128656283746376)) (node (lf 56628540153895) (lf 1827023) (lf 128657491427352) (lf 116556286427220)))) (node (node (node (node (lf 1335429) (lf 10738139168) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 128108608643271) (lf 1053936881274028060)) (node (node (lf 7526974222789667537028) (lf 7305703369191469744150) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 104466155389082) (lf 3293463) (lf 6711410728)) (node (lf 954848893111279748) (lf 44535120437257) (lf 3416479) (lf 112155286831156)) (node (lf 12819112095) (lf 14295916691) (lf 14630715403) (lf 15704998008))) (node (node (node (lf 4630683653) (lf 1044912088490803208) (lf 4630683653) (lf 4630683653)) (lf 3154468903) (lf 130857655943338) (lf 119859250954268)) (node (node (lf 1302663) (lf 1044949473497317408) (lf 1302663) (lf 1302663)) (lf 175926222913568) (lf 3506477) (lf 8053882920)) (node (lf 48930482233367) (lf 129206375243971) (lf 8053391371) (lf 128657088217140)) (node (lf 88521290481808) (lf 14899888326) (lf 83569594925080) (lf 918844281589432392))) (node (node (node (lf 1122439) (lf 7010555456314998652936) (lf 1122439) (lf 1122439)) (lf 4362477609) (lf 15168323762) (lf 119857237229596)) (node (node (lf 10805715085) (lf 7674638259462424887334) (lf 10805715085) (lf 10805715085)) (lf 55531042054213) (lf 3162439) (lf 128655344107564)) (node (lf 1269787) (lf 114912724033677) (lf 9060483124) (lf 1053952276181876790)) (node (lf 24741763391493) (lf 122610245001371) (lf 900822190256619544) (lf 128657491853388))) (node (node (node (lf 1269899) (lf 127555697999884) (lf 1269899) (lf 1269899)) (lf 101717107957911) (lf 3449251) (lf 112155286732840)) (node (node (lf 1220629) (lf 15570763864) (lf 1220629) (lf 1220629)) (lf 12027628456416746422278) (lf 3457383) (lf 128654403960876)) (node (lf 1279039888305635348) (lf 14966972615) (lf 14630256651) (lf 112162669101132)) (node (lf 819750800901554310) (lf 1585320401457315872) (lf 128653061816344) (lf 15705260132)))) (node (node (node (node (lf 1335435) (lf 12349390886) (lf 1335435) (lf 1335435)) (lf 1351106279510458404) (lf 131407143526599) (lf 954848888547082268)) (node (node (lf 253969) (lf 101165136805910) (lf 253969) (lf 253969)) (lf 35738356211759) (lf 3440925) (lf 954875276826345512)) (node (lf 10256632912558071889926) (lf 128106595147973) (lf 128653062103064) (lf 15703998516)) (node (lf 14966579355) (lf 14698569923) (lf 15704293387) (lf 112156897542208))) (node (node (node (lf 11074084997) (lf 828744803935240200) (lf 11074084997) (lf 11074084997)) (lf 11879702699) (lf 16040943847) (lf 85768618377244)) (node (node (lf 1695919) (lf 1044926384021225508) (lf 1695919) (lf 1695919)) (lf 14161584323) (lf 3473717) (lf 918828887084269612)) (node (lf 48930482233353) (lf 129207314768067) (lf 918828887084204043) (lf 14630715444)) (node (lf 11208532131) (lf 122059885166742) (lf 7822194189957278826520) (lf 954873080219074632))) (node (node (node (lf 1122313) (lf 1044931879700398088) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 25233924184) (lf 128653330251804)) (node (node (lf 11879587985) (lf 127554489614374) (lf 11879587985) (lf 11879587985)) (lf 112713432342723) (lf 3342663) (lf 7822338316140471222316)) (node (lf 102814874558611) (lf 114362968211596) (lf 8053489675) (lf 14631256128)) (node (lf 55528088969221) (lf 120410617757850) (lf 7822320290746845429784) (lf 112158239916108))) (node (node (node (lf 42333143965709) (lf 6493992585651732906004) (lf 42333143965709) (lf 42333143965709)) (lf 855785096552530086) (lf 3227913) (lf 6711312424)) (node (lf 46731190542357) (lf 13893181639) (lf 3482023) (lf 128654404157484)) (node (lf 88521223397525) (lf 5436448841) (lf 8053587979) (lf 116560715579476)) (node (lf 26940786663461) (lf 15504007363) (lf 85766202261532) (lf 15704293472))))) (node (node (node (node (node (lf 548869) (lf 15704457316) (lf 548869) (lf 548869)) (lf 1400875) (lf 23891583044) (lf 85768618180636)) (node (node (lf 95118293082253) (lf 101165002588180) (lf 95118293082253) (lf 95118293082253)) (lf 12416630936) (lf 3162383) (lf 112162668904488)) (node (lf 117108525703317) (lf 1646665) (lf 3424633) (lf 116560715481140)) (node (lf 87971467526284) (lf 114912724066449) (lf 128656551280651) (lf 14631256164))) (node (node (node (lf 7158066364012550996100) (lf 114361021104176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 97318390292621) (lf 1908966) (lf 7822239228152575868956)) (node (node (lf 1187975) (lf 1044926383752790048) (lf 1187975) (lf 1187975)) (lf 12819325111) (lf 3211559) (lf 128657088217128)) (node (lf 12282224791) (lf 128106595131529) (lf 119857236639755) (lf 119860458258484)) (node (lf 53328528777241) (lf 186922882998292) (lf 702645107438092312) (lf 14630715456))) (node (node (node (lf 11074183301) (lf 720650713075810312) (lf 11074183301) (lf 11074183301)) (lf 12819226795) (lf 7449747505) (lf 900805694092541980)) (node (node (lf 2214731785) (lf 7674638258362913259556) (lf 2214731785) (lf 2214731785)) (lf 15235375299) (lf 3350935) (lf 94566053478444)) (node (lf 101715631349909) (lf 1679437) (lf 94566053412875) (lf 8053882932)) (node (lf 12013854883) (lf 48933972287513) (lf 918817891967991832) (lf 128656283009096))) (node (node (node (lf 7379382255801213173892) (lf 127555697967112) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837769598262853778) (lf 15973728446) (lf 918828887084204072)) (node (node (lf 10403094675) (lf 1071957878195994672) (lf 10403094675) (lf 10403094675)) (lf 117111478853765) (lf 3318163) (lf 954857685714108460)) (node (lf 120409073868947) (lf 7449862223) (lf 116560715931732) (lf 119860190724168)) (node (lf 11074289796) (lf 14967070879) (lf 954846690329395224) (lf 128657088315476)))) (node (node (node (node (lf 1106053) (lf 114358605185036) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 196819964190790) (lf 7527046286976412385308)) (node (node (lf 112711552835717) (lf 1044925283570057238) (lf 112711552835717) (lf 112711552835717)) (lf 105015911211163) (lf 3162391) (lf 12483231784)) (node (lf 954848893111279762) (lf 44535120453641) (lf 3539321) (lf 15704997940)) (node (lf 6375858207) (lf 1745107) (lf 116557293224020) (lf 15704997988))) (node (node (node (lf 4630585349) (lf 1900728) (lf 4630585349) (lf 4630585349)) (lf 95119165653132) (lf 131407411765419) (lf 900822190525055004)) (node (node (lf 1302667) (lf 7674737335355692335136) (lf 1302667) (lf 1302667)) (lf 175926223028272) (lf 3391789) (lf 6711672872)) (node (lf 13745439023113) (lf 120410416455883) (lf 12483354664) (lf 119860995194932)) (node (lf 87045020344130017658339344) (lf 117112082825364) (lf 83567179005976) (lf 8053882944))) (node (node (node (lf 188423) (lf 6494001586253917896712) (lf 188423) (lf 188423)) (lf 35737416605737) (lf 1859795) (lf 1053954473460334620)) (node (node (lf 5436088337) (lf 127554355396644) (lf 5436088337) (lf 5436088337)) (lf 55531042021443) (lf 3547567) (lf 918836590108311596)) (node (lf 828746454143238280) (lf 1495237412451287052) (lf 116557292929076) (lf 900819985864589366)) (node (lf 1351717) (lf 66526963769369) (lf 83569595023384) (lf 1053958874728136780))) (node (node (node (lf 352267) (lf 1044925282898968588) (lf 352267) (lf 352267)) (lf 1499191) (lf 3293443) (lf 94564711235624)) (node (node (lf 12013723795) (lf 127556637884486) (lf 12013723795) (lf 12013723795)) (lf 954873085387358340) (lf 3391845) (lf 119858310971436)) (node (lf 8043618171440365453450) (lf 13893198023) (lf 12483354744) (lf 109963646009416)) (node (lf 88858040197222780681601030) (lf 1826975) (lf 119856968957976) (lf 1035944470581657684)))) (node (node (node (node (lf 1597573) (lf 96768029491236) (lf 1597573) (lf 1597573)) (lf 8633859947400709554314) (lf 131407277777095) (lf 102265050791964)) (node (node (lf 7527046280383705464964) (lf 7674638250666331865110) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 102816283967642) (lf 3326231) (lf 15703998504)) (node (lf 1237015) (lf 48933166948361) (lf 3383707) (lf 116553870213172)) (node (lf 14966595743) (lf 1794259) (lf 9060515936) (lf 954873077803057216))) (node (node (node (lf 4630814725) (lf 6493920521460625080328) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 129207784521898) (lf 102265051185180)) (node (node (lf 1695879) (lf 127554086961184) (lf 1695879) (lf 1695879)) (lf 4765294659) (lf 3375413) (lf 126451891093544)) (node (lf 48929945346057) (lf 129207314784459) (lf 94561490010123) (lf 116556286296116)) (node (lf 88521156264080) (lf 14899888278) (lf 128653061324824) (lf 918844283200045128))) (node (node (node (lf 1237127) (lf 7231916385199915925512) (lf 1237127) (lf 1237127)) (lf 11879694508) (lf 25233924184) (lf 85768618639388)) (node (node (lf 11879456909) (lf 1044931881713664038) (lf 11879456909) (lf 11879456909)) (lf 55531042086981) (lf 3211591) (lf 94564711399468)) (node (lf 1270031589404983306) (lf 114362968260804) (lf 6711312395) (lf 954863183003811894)) (node (lf 55528357437477) (lf 122060489244874) (lf 102264782749720) (lf 112156897706060))) (node (node (node (lf 1400971) (lf 127552744783884) (lf 1400971) (lf 1400971)) (lf 105015777091751) (lf 3482023) (lf 116553870114856)) (node (node (lf 29139004465171) (lf 1044949475913236548) (lf 29139004465171) (lf 29139004465171)) (lf 98531217785703672605851654) (lf 3285391) (lf 94566053838892)) (node (lf 1279039888305635340) (lf 16040714439) (lf 6711410699) (lf 128656552181836)) (node (lf 1035923583015338118) (lf 1585320401457250336) (lf 83570937593880) (lf 14630715492)))) (node (node (node (node (lf 1597579) (lf 15570616358) (lf 1597579) (lf 1597579)) (lf 1351106279510458380) (lf 127008828350631) (lf 119857236836380)) (node (node (lf 647185) (lf 127553415872534) (lf 647185) (lf 647185)) (lf 35738356211743) (lf 3473693) (lf 119860458258472)) (node (lf 10256632915856673923078) (lf 110514274869385) (lf 128653062135832) (lf 119860189790260)) (node (lf 14966579351) (lf 14698569875) (lf 9329115236) (lf 128656551280704))) (node (node (node (lf 13221568645) (lf 1044917586049024008) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 16040943823) (lf 85769960554524)) (node (node (lf 7600842271574581133446) (lf 828759099465662500) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 15235326147) (lf 3506485) (lf 954857684640104492)) (node (lf 84122774184073) (lf 8043708269824413548682) (lf 954857684640038923) (lf 6711672884)) (node (lf 11476967587) (lf 53332287332425) (lf 774702705234247704) (lf 119860189986888))) (node (node (node (lf 40134926082057) (lf 8781442887394336833544) (lf 40134926082057) (lf 40134926082057)) (lf 12282388643) (lf 1958111) (lf 85769960849436)) (node (node (lf 14027202705) (lf 127555698245674) (lf 14027202705) (lf 14027202705)) (lf 117111478853827) (lf 3391821) (lf 918828888426643500)) (node (lf 120407060603027) (lf 5436465223) (lf 12482773003) (lf 12483067968)) (node (lf 29140078338053) (lf 999919527894007962) (lf 900803494800850968) (lf 1035940072535146572))) (node (node (node (lf 42334217805837) (lf 6494001592850987663380) (lf 42334217805837) (lf 42334217805837)) (lf 855785096552530070) (lf 3260681) (lf 8053489704)) (node (lf 46732801155093) (lf 15503794375) (lf 3539313) (lf 900819985864507444)) (node (lf 86322065875085) (lf 6510223437) (lf 119860189790215) (lf 116560715612244)) (node (lf 22542605918217) (lf 15504007331) (lf 918820090991149084) (lf 8053882976))))) (node (node (node (node (node (lf 548883) (lf 128658296471654) (lf 548883) (lf 548883)) (lf 10994466657705893576714) (lf 23891583012) (lf 128653329760284)) (node (node (lf 112711552868493) (lf 6493974572352735019030) (lf 112711552868493) (lf 112711552868493)) (lf 12416630936) (lf 3211535) (lf 116560715481128)) (node (lf 117108257235077) (lf 44535120453701) (lf 3449251) (lf 14631256116)) (node (lf 2214846487) (lf 114912791199944) (lf 112158239719435) (lf 15705260218))) (node (node (node (lf 872488965) (lf 11811881008) (lf 872488965) (lf 872488965)) (lf 96768634470564) (lf 15638249672) (lf 981884784794320924)) (node (node (lf 1302673) (lf 1044931881311010848) (lf 1302673) (lf 1302673)) (lf 12819325103) (lf 3309863) (lf 14630518824)) (node (lf 6715326495144419672198) (lf 128107132035209) (lf 128653329661963) (lf 112156629106740)) (node (lf 53330676293661) (lf 186922681532436) (lf 702645112806801432) (lf 15704260672))) (node (node (node (lf 13221666949) (lf 1044923083607244808) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 24696963152) (lf 1053952274437046300)) (node (node (lf 3288473609) (lf 1044931881579446308) (lf 3288473609) (lf 3288473609)) (lf 8338874188302428700867) (lf 3408193) (lf 7379517379178834346028)) (node (lf 101715094446217) (lf 44535388872717) (lf 12482674699) (lf 128658296324148)) (node (lf 15235080355) (lf 66526426865689) (lf 954846689523826712) (lf 109959216627784))) (node (node (node (lf 900803497552822404) (lf 1044942874816839688) (lf 900803497552822404) (lf 900803497552822404)) (lf 20669964324) (lf 3195139) (lf 954857684640038952)) (node (node (lf 12013707411) (lf 127556503666756) (lf 12013707411) (lf 12013707411)) (lf 117111747289221) (lf 3440993) (lf 1053958872580653100)) (node (lf 6862900449933387776138) (lf 14027448523) (lf 14631256075) (lf 109963645812808)) (node (lf 94569074278532) (lf 14967070927) (lf 1053958871238475800) (lf 116556286394452)))) (node (node (node (node (lf 1138821) (lf 12349243412) (lf 1138821) (lf 1138821)) (lf 129204227498147) (lf 196819964190758) (lf 981879287236100124)) (node (node (lf 112711552966797) (lf 6494001593950499291158) (lf 112711552966797) (lf 112711552966797)) (lf 104466155454634) (lf 3227927) (lf 116553870213160)) (node (lf 954846693886673028) (lf 48933166964745) (lf 3187075) (lf 12483231796)) (node (lf 10805829787) (lf 14698586323) (lf 14630551563) (lf 12483231844))) (node (node (node (lf 2483134469) (lf 13959364688) (lf 2483134469) (lf 2483134469)) (lf 96768634421388) (lf 130857656139978) (lf 918836589034569756)) (node (node (lf 1433739) (lf 891800693055733792) (lf 1433739) (lf 1433739)) (lf 175926223028256) (lf 3440941) (lf 8053850152)) (node (lf 48929945346069) (lf 129206509478091) (lf 116553870016523) (lf 116554675683380)) (node (lf 88521290514584) (lf 117112082825364) (lf 954846689523728408) (lf 126451891093568))) (node (node (node (lf 319495) (lf 1044926382142177288) (lf 319495) (lf 319495)) (lf 3288703017) (lf 1859763) (lf 954848889621086236)) (node (node (lf 5436219409) (lf 7231916401692590342182) (lf 5436219409) (lf 5436219409)) (lf 46734412161093) (lf 3178821) (lf 954865387127341100)) (node (lf 828750302635278472) (lf 114912724082885) (lf 116553870114827) (lf 100063611715638)) (node (lf 55528894275619) (lf 66526426767385) (lf 128653061423128) (lf 119860458422348))) (node (node (node (lf 614411) (lf 1044926382410612748) (lf 614411) (lf 614411)) (lf 170428463505430) (lf 3318163) (lf 94566053412904)) (node (node (lf 12013756563) (lf 114361558040656) (lf 12013756563) (lf 12013756563)) (lf 954875284410613892) (lf 3457381) (lf 128657491591212)) (node (lf 8043618172539877081226) (lf 14966972619) (lf 12483231755) (lf 954875283671515212)) (node (lf 88859811120682653817520134) (lf 53332287299617) (lf 128653061783576) (lf 14630551648)))) (node (node (node (node (lf 1204359) (lf 12349374500) (lf 1204359) (lf 1204359)) (lf 8633913991695749628042) (lf 131407277777063) (lf 85766202359836)) (node (node (lf 7527046286980976582794) (lf 792716003695263766) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 855786745484361882) (lf 3277083) (lf 8053588008)) (node (lf 84022336846697872777953286) (lf 48933703852041) (lf 954846692946640920) (lf 14630256692)) (node (lf 10671579287) (lf 1728707) (lf 15704260619) (lf 119860189790272))) (node (node (node (lf 9463472261) (lf 828743704423596040) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 1071985919098699946) (lf 128655343976476)) (node (node (lf 1433759) (lf 1071984265401319456) (lf 1433759) (lf 1433759)) (lf 13356277955) (lf 3391797) (lf 15704457256)) (node (lf 18143619751945) (lf 120410416439491) (lf 102266124468235) (lf 14630518836)) (node (lf 2617548835) (lf 14094483606) (lf 83570937102360) (lf 954873078608461896))) (node (node (node (lf 1368199) (lf 7305703361494888349704) (lf 1368199) (lf 1368199)) (lf 11879694480) (lf 3080313) (lf 85769960816668)) (node (node (lf 14026940557) (lf 8781442903887011250214) (lf 14026940557) (lf 14026940557)) (lf 97926681079912863791333380) (lf 3227975) (lf 94566053576748)) (node (lf 102815008792731) (lf 114362968260748) (lf 15703900167) (lf 100063611977782)) (node (lf 29139809902597) (lf 122060489244826) (lf 102264782913560) (lf 128656551444556))) (node (node (node (lf 1663115) (lf 828744804740546580) (lf 1663115) (lf 1663115)) (lf 105015777091735) (lf 3178761) (lf 14630158376)) (node (node (lf 46732801122323) (lf 127556502880324) (lf 46732801122323) (lf 46732801122323)) (lf 12027736546106405347334) (lf 3408241) (lf 94566053871660)) (node (lf 1279038238836817932) (lf 1712209) (lf 15703998471) (lf 112162669264972)) (node (lf 1035927981061849222) (lf 1585320401054597152) (lf 128653061980184) (lf 126458467909734)))) (node (node (node (node (lf 1335443) (lf 12349472816) (lf 1335443) (lf 1335443)) (lf 1351104630041640972) (lf 131407143297191) (lf 85768618278940)) (node (node (lf 647215) (lf 6493992592248802672672) (lf 647215) (lf 647215)) (lf 1432179319744348190) (lf 3490077) (lf 119860995194920)) (node (lf 10268893331) (lf 128107132035271) (lf 774704900767711243) (lf 128656282812468)) (node (lf 14966841503) (lf 1744981) (lf 15704580216) (lf 116554944118848))) (node (node (node (lf 10000375941) (lf 828750301493461000) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 16040943791) (lf 7527172387765978988572)) (node (node (lf 1187857) (lf 7010555471708161441828) (lf 1187857) (lf 1187857)) (lf 13624729795) (lf 3522869) (lf 119858310578220)) (node (lf 101715094462613) (lf 8634004080183119200394) (lf 119858310512651) (lf 15704260660)) (node (lf 12013838499) (lf 66526963769429) (lf 774702705502683160) (lf 1035947774485250120))) (node (node (node (lf 79791760533807327459983364) (lf 891813890416492552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12282388627) (lf 1958079) (lf 1035913684256079900)) (node (node (lf 1204243) (lf 882806693846089776) (lf 1204243) (lf 1204243)) (lf 117111747289283) (lf 3457357) (lf 918828888695078956)) (node (lf 120409073885339) (lf 6376005711) (lf 112162668904455) (lf 12483231808)) (node (lf 55528894341157) (lf 1826911) (lf 1053952274168610840) (lf 119860995326036))) (node (node (node (lf 80999653353768227677749252) (lf 7231916391796985692180) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 828762948696850582) (lf 3195149) (lf 954863182198259752)) (node (lf 46732801187861) (lf 15503777987) (lf 3252619) (lf 12482773044)) (node (lf 87971467575444) (lf 6510223433) (lf 119860189790219) (lf 128657089052756)) (node (lf 26940786663433) (lf 15772442819) (lf 954848888546983964) (lf 126451891093600))))) (node (node (node (node (node (lf 548899) (lf 9127526408) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 195719848296484) (lf 85769960357916)) (node (node (lf 95118293049477) (lf 828750302432985110) (lf 95118293049477) (lf 95118293049477)) (lf 1515672) (lf 3244303) (lf 12483035176)) (node (lf 117108525670533) (lf 40136939708425) (lf 3473785) (lf 12483035188)) (node (lf 4228128799) (lf 114912791167120) (lf 119860995194891) (lf 14631256184))) (node (node (node (lf 1409359877) (lf 15570698288) (lf 1409359877) (lf 1409359877)) (lf 792728653582860428) (lf 1908936) (lf 819740900799725596)) (node (node (lf 1433745) (lf 936849888300892192) (lf 1433745) (lf 1433745)) (lf 12819325087) (lf 3457321) (lf 15705260072)) (node (lf 1253401) (lf 936859236700815496) (lf 85769960259595) (lf 112156897542196)) (node (lf 53330676293657) (lf 14295908548) (lf 774702701744554008) (lf 8053850176))) (node (node (node (lf 13221798021) (lf 6493992579054663139336) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 24696963120) (lf 900805695434719260)) (node (node (lf 5435957257) (lf 882806693040783396) (lf 5435957257) (lf 5435957257)) (lf 1613893) (lf 3440961) (lf 819749696624312364)) (node (lf 101715631349897) (lf 1495239061920104516) (lf 4295393291) (lf 126451891093556)) (node (lf 12013887651) (lf 66526963769417) (lf 119856968400920) (lf 128656283205704))) (node (node (node (lf 106507) (lf 1044949471886704648) (lf 106507) (lf 106507)) (lf 20669964308) (lf 3227907) (lf 119858310512680)) (node (node (lf 14161191059) (lf 936857586492899398) (lf 14161191059) (lf 14161191059)) (lf 7822338331541218279556) (lf 3490145) (lf 954857687056285740)) (node (lf 8043492070650799079562) (lf 14027448519) (lf 14631256203) (lf 109963645845576)) (node (lf 11544076420) (lf 14967070879) (lf 954846691940007960) (lf 128657088348244)))) (node (node (node (node (lf 1204357) (lf 114359947362336) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 196819494158374) (lf 774704904525938716)) (node (node (lf 6346382602072256233604) (lf 7231916392896497319958) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 104466155454618) (lf 3277079) (lf 6442975272)) (node (lf 954848892909928580) (lf 48933703852101) (lf 3219847) (lf 109955995140148)) (node (lf 10805829783) (lf 14295916739) (lf 14630838392) (lf 126456320426086))) (node (node (node (lf 4630618117) (lf 1900632) (lf 4630618117) (lf 4630618117)) (lf 7449485359) (lf 130857656139946) (lf 954865386053599260)) (node (node (lf 1695883) (lf 936836689329520672) (lf 1695883) (lf 1695883)) (lf 1441187619047604256) (lf 3457325) (lf 15704293416)) (node (lf 18143619768329) (lf 120410282221763) (lf 9060483112) (lf 116554944118836)) (node (lf 88521290514576) (lf 14295793812) (lf 83569326489624) (lf 7822338331533634011208))) (node (node (node (lf 581639) (lf 828759097586614280) (lf 581639) (lf 581639)) (lf 4362477613) (lf 1728691) (lf 954848890963263516)) (node (node (lf 9731940489) (lf 7305703377987562766374) (lf 9731940489) (lf 9731940489)) (lf 55530505183301) (lf 3195205) (lf 102266124927020)) (node (lf 828750302635262088) (lf 112713566560397) (lf 14630158347) (lf 7822320307239519846454)) (node (lf 29140078370853) (lf 122610245066907) (lf 83570937200664) (lf 119860458455116))) (node (node (node (lf 1155211) (lf 828759097855049740) (lf 1155211) (lf 1155211)) (lf 170427993604118) (lf 3326211) (lf 4295393320)) (node (node (lf 14161240211) (lf 127557308973136) (lf 14161240211) (lf 14161240211)) (lf 1630279) (lf 3359079) (lf 94564711661612)) (node (lf 1286173) (lf 16040714443) (lf 14630838336) (lf 119860459159628)) (node (lf 88859811120685952352403462) (lf 1585320401457315920) (lf 83570937561112) (lf 15705260128)))) (node (node (node (node (lf 1204363) (lf 107763145932836) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 128108608413863) (lf 918820090991247388)) (node (node (lf 7527046286980775231620) (lf 8781442895090918227990) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1564735) (lf 3391773) (lf 119860189790248)) (node (lf 10256524826167014998022) (lf 114912455614661) (lf 119856969080856) (lf 6711410740)) (node (lf 12819095707) (lf 1728659) (lf 8053850123) (lf 109959216431168))) (node (node (node (lf 10000343173) (lf 6493929528659879837704) (lf 10000343173) (lf 10000343173)) (lf 7449600047) (lf 1957999) (lf 900805692213428252)) (node (node (lf 1695903) (lf 6494001601647080685604) (lf 1695903) (lf 1695903)) (lf 13624713411) (lf 3424565) (lf 94562295382060)) (node (lf 48929945329673) (lf 129207314800843) (lf 94562295316491) (lf 15705260084)) (node (lf 2886000675) (lf 14899789974) (lf 774702702281457688) (lf 1053958874459701320))) (node (node (node (lf 1630343) (lf 7674638242969750470664) (lf 1630343) (lf 1630343)) (lf 11879678096) (lf 25233924184) (lf 1035913683048103964)) (node (node (lf 11879456905) (lf 127555698212902) (lf 11879456905) (lf 11879456905)) (lf 97926681115941660810297348) (lf 3260743) (lf 981894681472860204)) (node (lf 120407194837147) (lf 112713499443340) (lf 15703900171) (lf 112162668904512)) (node (lf 55528894308389) (lf 122060489179290) (lf 83570937298968) (lf 112158239883340))) (node (node (node (lf 1155085) (lf 828750302298767380) (lf 1155085) (lf 1155085)) (lf 101717107859607) (lf 3211529) (lf 6442876968)) (node (node (lf 29139004497941) (lf 127557308186704) (lf 29139004497941) (lf 29139004497941)) (lf 13490512067) (lf 3457393) (lf 1035922480349102124)) (node (lf 1279039888305586188) (lf 6510223439) (lf 15703998475) (lf 119860996030548)) (node (lf 1035927981531652230) (lf 15772475619) (lf 102265050693660) (lf 15705260152)))) (node (node (node (node (lf 1597587) (lf 107763951239216) (lf 1597587) (lf 1597587)) (lf 1351106279510409228) (lf 1071983720075411622) (lf 128653329858588)) (node (node (lf 81605370723245044590002182) (lf 828752502127362080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 105015911309487) (lf 3178785) (lf 116554675683368)) (node (lf 12282175639) (lf 128106595147913) (lf 102265050595339) (lf 109959216431156)) (node (lf 1318945) (lf 48933972254741) (lf 15704457227) (lf 128657088217152))) (node (node (node (lf 11074117765) (lf 7305631303900850290696) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 16040911055) (lf 7822320292945868685340)) (node (node (lf 1140957193) (lf 7231916400593078714404) (lf 1140957193) (lf 1140957193)) (lf 14161600707) (lf 3359031) (lf 94564442865708)) (node (lf 101715631349911) (lf 8634058124478226456714) (lf 94564711235595) (lf 8053850164)) (node (lf 15235063971) (lf 53332287332377) (lf 774702706844860440) (lf 128657491820616))) (node (node (node (lf 79791760605864921497911300) (lf 936849886690279432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12550824099) (lf 1827007) (lf 94561490010152)) (node (node (lf 1543675923) (lf 891813893100847152) (lf 1543675923) (lf 1543675923)) (lf 117111747322053) (lf 3391829) (lf 981901278542725164)) (node (lf 120407194820755) (lf 7449747535) (lf 112162668904459) (lf 918844287629230152)) (node (lf 55528894275589) (lf 14967070927) (lf 900803496411463704) (lf 128657491918932))) (node (node (node (lf 81000833945388945089052676) (lf 7305703368091958116372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 855784546461073558) (lf 3244301) (lf 1035927976698888232)) (node (lf 117108257235091) (lf 15503843527) (lf 3375481) (lf 109963645616180)) (node (lf 87971467575436) (lf 6510223377) (lf 954875276826345483) (lf 116560715776084)) (node (lf 26940786647049) (lf 15772442787) (lf 119857236738076) (lf 15704457312))))))
set_option maxRecDepth 524288 in
private def p13516 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x269627b845885cf252417349a3849e0ac2476c30b11d9239e18a88e69343057412c828e909b112c1da41f983f221324cfc28904c52676199842c933702341ac49998a02265e25a8264932b094415842f385660bca4c9c05700a60ed2443c1d7080a13b6276826490ef015c029885987160ed2094c129107104d642c812f026a21d242cc8770256221a0fcc1f910b126460ae817c89af015402982a304b209fa02dc05b1079000e23d84d706160bc4001805c931f0e9c086498d806a033c031437386e60c0221ac3f70869262e1a782b706750b0e16184508147028c05082b7008a008a4c4c32b07bd24a6494845888530dbc21482c30679261e4a38500930b0e2c228498387260f4c4a683b893030b444a3497f86660d5a4bec4b704cd25ee046822885db003c176421f83a6092c10f497985a6100a4bbc267097a25d62858452844f01bc0398969044d13b627684b892e703dc133497180ea01c44b6496f80de01c40bf496d871a0f624b5c4ed080502b611480ad014209524b4c00d0032078a271c50108a913661c3835487b701d403883da804b009402e84e309b1259e22a84ff097e09b247ec8fd08a51236246826692cb01d4038856707b70e4c1f083da92c709040e081f292c308ec4b041c7838e07242284961837207ca062c0c5018e230a4afc957017601c4149495d888e11cc28344fb89f60bc24adc0430219256611e82a892af01cc12180ba92ab0fe4228494d86d6253212bc1970516090c154425384ae029c12944c7896e131a4a9c08d0305254627584048223038c0b2410b8222003c085494f871a0e9a4a6c2bd0601252e239844892930e341d4494789d6100a1a5c2d3069525161c683ac92870e2c1d5494187160ea249cc20f05250e8e49c83a2927f0ccc1e9493d823e0eca49dc15d07a924e6270850908a524de2808452926b0b1c2014933820e0eb2498c3bd07460e8407882c703060d640cf837507e924be1c683d2925b0574495c39307a924a627b82ac924f093c10d417581fa05d2492c20f085d248e107828c86930dec1a4492180d2019c0b9c1a502e524660208090860f0fdc21642f380560c1c17984fb89f601721efc3df095f0e4c1e944a5832a03a40b243cf879e12ba060c0c1005e0d1404040ef82ca05a407783d285830ffc25242bf85820afc22848fb89860bc2289c38b074d144606d82548a1f038409e81088337066c092450d8716246203ec025017e01f227ec265096a131415544f98366078a278c02105d113a6237834305a90186274806089030acc17942bb81c20492102c0e708a101f603e848104090ae615d82b908a113a623a81d509a9104602b8410816b036405a44db830a248208bc185022d120e1ad848289b3019c26c405f8092017a02ec04900b90186024806083d701340f5408180ce02020a9c06902a50bce02782f280fb019c03e42f1809e0bc217ac04f05e907b602681ec83df01340f741198096046208dc04b02350456025811480ff019c03f44cb8a22136a255c5110955125e288849688cf13f4233409f8a1a027a264c4cb099112f626584bc89cf13a427344e189d2138224ec4e9093913be27c84f089bb13e426e44ed89f213b2267c51309dd11be28784ce801311bc004446988d20022233c46700110cee03a833a812f01bc04b409380de024a0f8c05503e10cf603a833c83eb01540fa41f380aa07ca0fbc05503ed08560398214842701cc109430180ae0c02092c0530249018e0288062812301bc048408f80de023a04ac06f012912be03888fa82cf01c40b3416580e205920b5c07102d512961fe802288cb13e4257429d88ca0a72235c00908d61292490c0df0252045248fc0d304a90bb600f82ec923b038c011491b83ae23fa48ac2fb076908fe11f825489f7127c23a44f389f6132c26482b0867f01d419f434180ea0d0226cc0250101130605482548907012418582f2822f01240978116813f120c04f446588ca027a244c049025e046a232c48909e613020d5c009013e06ac23241bb837608a2261c4c309b11216242809e8a0b13dc158450382860a1a271c47908fd081603582048953092c15844818952138c24044f789ee131a235c4e308d5129e25c84f9094d13de282850289bf144426f447989fa11e226ac04b022d1286132848d922a115223ec50f08f9121e243809e891713f426a41d989fa12320eac50d091507460e881d903aa1b0224ac4f3092911b623684a089a31434250449f8a1a13420d5c50f0909032606481ab013e13dc24f416980e205a2236c50d08e9079e23684a483c3078400881e689ef1434241406580a20192239c47309ed05b6038816c92330b7c1d341c5838607142284917823e09f248ac501096b144425a44718a0611c426382aa9227092415549118366008a487c1a7055912fe28984be921b0694156490b8716242608183a8920f241c22844b78a0a12da483c01d003e1002272c33306a50e26281850509c90e161c280a90711240615e8900920b135c247c4f3091d104618081bd88221142059c0af0166008a0d9c1bd037e11420d7c44b076502c605180b1035d06b60d980a5035902d612a80b5035d240e06c8254920301d41b5833a91ff115447ec4050a0213ae28884ea91f703bc0b348f9871e0e4401147d7849e112210cc24f04310de61bc837d0fad) (ReplayFast.packedGroup 6 0x143e1c58941074e0114287493d871624f24e5c045074d0f5607180e707a919ee358867b03ba19b24d4c1cf03a61d0a379c01d02111b9e00d82e881df065c14580ee86cb0d94509459d80f616fa120c00f003e0ba20f8c021003e167203fc02d00fd07060e0824103e1063e50a818f02f91b861c583b284df0d8c1af83ee8097012c026826e8b770ccc1ec45b98dc216ec1de85b8877f1b9c37983bf0b7d1b861e583c50dc1252e47c83a691330ce41e94593872e0ed2257c3e1095d1546108820702f114be1fb8924819b03341584389877a0e2202bc05700a613ee1c983e1077111ae226827c883b14bc2a888870b25091e492820f140107ae20e8246822f06d423581ea800b0e7c16b4003862200ac02e4001825e000c185848f022e001400084fa9107252c22a432b86560f4a3e1c7c30f6e0f1c3f1412b91062184095889892eb01bc03a8356927704841da836d0765033e090827c8127033c04943df87a60f641ef8199017523660c6816c907b060c0bf80e312b502ce1ed80b3004504d6465886903f62362094c135107a04a441a491780e201cc149490f80ea243a13cc27914420a1a25ec15b097903a60ca80e90249243e15b80228bb317643b283c10ef117661de85d8913f047c48b827b102b09140f9436d86e20c021a9c32f06a502ce1cd815b01660cf61b683d881670f4c1ea833d02b602ca3f2c15707a9176e1e184508403073c10045d9878e1d821e1c25b04ba008a123c24703e50eee1dd85d907961ed21ddc3c5077a176a0c9c19314290bde1e183bb05ee1f923ffc39704ba114237cc8f9004604041d445a1811a0d522cec2630571081607282048327064c0be451b88a203ac1da45198d5a07a43fe44bd87360f52091c1230771066e1da819b076112de37b81dd0e8d0f261538155051d05e60bc8a2b096e1fc20bcc1790e7a1ffc37881e583ba12820bcc17904c2097c2278a2b03ca0ea41d38103020e0f244e583cb05b6146428d8a18879316842ce85f500460f2416d87c683cb243c0f2892d12ea12f413281dd0dd9079648787f70df20774515817904b2097c227815d12760f641f2889f0206041c14181e51029227e1d68181069e0cfa0bcca2b02f212dc3f747a388a20fe61fc89a8880f0574147421385ba0eb20e4c0f1039105e65158179096e0e2c1d382c7080d05e65158179121612dc35e85c7079628d20e4c2c7075d05e60bc8941145505e65158179096e199c39c41799456040c14381e102f2084c14981c9130905e60bc815d113e1e8c0d385ea945728ac49687ef125a1bb45178a31077a28cc4874a358e6e28ce0ee8998946324b43fb4a2f925a1f7a516c3dd086e118a3d8c2d305a21ec2333c1d70ccd281e0e985a889e713cc224490f925a1cda263c90f098e099a1c1c2df140d0e061c08382945724b43f844078dda0774203496d82ba25b217bc3c90f710b161ca82f7058928a61ca8450944f288c512c041030109ce139828c86db0db419e4a2382fa060406880929443047c13f492d87c224b22efc1cb09410f0e1e183ba89b30ef41e083c50bb50f0e1df83c30f890eee2f785df0776179a057c06f00ea028405784d8943f2864146494b9296141a50ec37b0889286e147829100e628624b7c07100e60a42055c0a1015606c44b74a1984be09840114a1786fa1f5a50ac17d030203440d8434186820d5a25bc3e1096d284e15b833c93970f2c1e3890b0bb90b0e1b789cb0585284612c82a3051d283e12c82a30519283607e8266874b0e941334a0b839e0992504c02304be26aa503c103075d25f60788948893325f424c466983ba075c3344a0583ba075c336424385ca0d62109c293051e090c109466783ba199a501c1a513812806226828c93ff09644c249fd83a619c24fdc04505d11aae0e786aa93f30b1c07883ac853f096414f828c93ef0e344fac04700860eb214ac259052913b612484ec93e707740eb866093e30b441d044cf899e13fa489c297122513b60cf82b0880f13b420349ef877a27b607e83a293d700fc04849e9877a0e8a4f3c39b02c60f521d2c3a50975279615e836b067902a605280a893c70d941c3434186820d941ac438987120fc2161c36f05860d0248ec075074e0ea415b891c8153059c054801f068124ce172893293c3038c08449df834a27761be83f493b708e410a49d9877a24c422c4383870602ea4ebc0fb04cd27561ca80228a0b141422949d38546118a498c5010a12137c273893093a30e5c01147c3877a0f043e149cf84f627360ca80e902cd272e1ca83409333266422c49c9877a115a270c0fd02ef06940bb43a589c20e924e3c1250771270e07e89c2938b0e5c22849c3834a099c26382b093830ac427bc4f708a926fe00981e287130e2422c42e185c20d624dec23904a9031e0d281708007031c00149bb872624f226dc04b09b50f3e0cc83ce867f0cfc19e838d056e0eb24dcc15d07ad26de1bd83ee843b077410e44b782ba26b2256c06b00ce077410e84ad096e0992202c1d7080926d611d81f69367007400781e2837306e40fa409d813a0bd24d8c39307c20ec24d7c3e112551f6e3f582d30fb507ae0da823303d526b61c683d48223066408849ab88a20ae44d4c3fb0045122e107822485e3071411d81f281830acc1ad80c108fe122c17849a7930e1152238c47108b1)) (q (ReplayFast.packedGroup 6 0x52c22a85010a0e142c25584730992032c26c89250dae093c3eb89a305560dec1bb837f030e069411b8485085e11f4101821900fe086a065c4550a1613243ca857d0af60c143de869704a20aac1588827019609ac0f489b510350c160a687950f7e04ac29786d7049e0a761298826829b1f0421b814b8f2a2574128869682571bfc3b58763029a1d840a5838d0ba21d941e5897708a603c428083ad09960b1c1f0812a829b1da43b1839d0eca17644f784530c56140426f83a1058e1d9c1698a330ebe1b24046897e82971d8c3b0838d1212100a095c763071a1da4497893f06521d7c1828346821b23640c140cb830e2574441823706be032c14e40d985ba0e9a058c0d913790156078848c80a7072c47f4051914221140fd88a28017002c02884d70ad501462b780b104a2115428584c9001601540298051055502c600584d70a55015e275840480a30a5c13f844f13250056046822c80170a04005801500a221dc28a405180a2015c00a83df01e212342a54057802a162c028c05100a605341ef810301610056005805300a20054078814b00ae145a00ac01500ae163a00ac9e90839002e093805300a200540058877021a04aa2b7c0570add1aae4ce844b127d19a60228a248c03083c26ac9390522113422e8924899b0f944d643df80a2014c0a5430586fa0dec3af42d58cd21aaa017c345005e0c14159846d099a0b5208dc60102350bd617a84d48757241405f439f91f20eb216bc3df075500c61cf803105ad001601882b300090e6e449888507da2252098c39b02611cce48a839513a104c61cc8022822b061409881148cdb19b412786948c030d8417a436f83da0dbc492403f807e078a2abc2490c0104ce1ff820d085d01860998060870f083c1144289832e0a2450940a5814a02dc1c343e387fa0ffc1ef41af8aae06ba0afc15f07c624aa1a9c39307650b6616c835281b7036c1c34731833205a238cc38b074e024c38c893c8e530dec224471d84a2280a38cc2b506d91b9e1c5894101260f7c15a83a68c6b03841d9462188720c1a30fc735077a1caa30ec00d0dcd17364d289948aaf0db4426410f829a053c08e810e8aab03f424c89aa81f3155431080f901ee1cca2aac5e70b4a03f42e744a58e7618740d287168913000c31a80fd0ef9100e1c983e10805103e4a0840b90ee0f7a201c92b094a0eca1f8c16507b10f7e07f8105004502fe09880be86d30614244435181b60da21a7c0d506a1030618280c0864f0e4c1ef42ef80862442157c109021601144a7424580820adc1a782e8846b041c08083f883ef09140fb409f88b21404275897713f2100a02cc2d3077a2312001c7490e7a1d0439883bd0e6e1c2c1d180f11322204438c873d0e921d0439883bd08a601643a283a30e161424273873701e226444e587290a02137c1d082c707ea0dd4510861f01f217341be871d06fe0fc42aa855706ea0b1c229850b0992141c2778a2f064e201c1778003081e102c23a82350886027c15740598e921cf43a08731077a0e8c38584530a12139c39b80f11322272c394850109be0e8416383f506ea288430f80f90b9a102402c8811100e28be0a3882893231c6439e819f034a264430f47418e821cdc515c3e113622794497474187161d2439e850d074e1c741e38740945309241ba84489443266c0bc40598e8a0c4438e837500b20b1c17d83268e830b1c462874093ab04144e7c2e3075526ee50882590546273a4aec95d08a926ae07e817086d30da41c3498b87ce0f5c0cb8462866f0f7c19b80bb0fcb0f8c3f241b181b206c246bc3b501c2066a464c3e113750d6e1f08393127d00061ad800082d70e341998111075905960b2816b03320f4a04ac0d1012905f60bf803d02f921d6021803f0301039e07389d49073038c0b34835886608ac1b7898a8bc7083c11545b985ca0eb21e1c38b1282024c1d3810501fe0bf41e189aa826f007c0098108825b06640b6412b825604b443a8137107104b6099812d106913661fb842089030ff4514435d85be0eba0f6c20f0865062e1998432813f0d740c5809e80bf07b4014805e88db0d6c182848088370d7c11b84868273030c09c805c842b071c10a42f58926130c17a405f88da017a1e6c41b08a10d961b082f4869b0d341b243bb8106060a17bc2f7077613641e683c70bc5133e22a84cf081d0efe2dc83be817f061408d4025817e0092087c03d021d09ee143827a8d1f232446b81fb10c516ae14981970519168e2d585a28c03072c24545ab8b56069c0d185f88b571a3c0d086008b4716bc2d581a50b45284e07681648cdf19bc4f9869093970dec1fa443580ea01cc21a429580e601c415182949373008400f826284870214115822d0416036c1218022923324641058a1e9233008c0b18a1a8f6b083c24580918456034c04846ef81e6099a17cc2f90769046606f811883db06d40fd81ec8d5719dc39d81d30d7d19a633486ab0ddd19063da80fd0c81133624f84cc86a30d4448c494781b208b2323c0fd0c8d193e2e781dd0be5188632780fb0c41129e1fb842e8403129c100493787ee10e421748d38382107a088c3d902220f4a462c947126d22e6105829289e3004427841ff939625020fec333137107e60fe81f9109107f60ff81fd03f623120ffc8b903fe234a049c38b023e0ed201ac0350125) (q (ReplayFast.packedGroup 6 0x7f631f81fd0c850cfe4f18356867305741cc833907b102460488224866b0de42ba433184260cc41f88335067d068e0d181a10f4d16ce2f781a50bad0cc600f833907e10c4e1988432862314bc2d98326857f0afc1da42f7884e0bdc47840b7816e0eca187c3f713090aee18882bb06260c3c43342bb90ca0c5447940b7816e0aea2eec01f05d50c4647a88f7062221a22bac7b306f61f12197c32f0ae916ce19a80ba8aeb23a44768860870310bc218807502750dae02282ea86cf0d9c06d433d91de218c18888e4865f0cbc42f830910b90cbe18688e684fb205413e4239871a0cf415b83d8842b25541c0836a82b7005409582390429032625789af065e056c01140558192015400184550a0212d432340c980aa000c22a848d01e2140425a81790192282c2ba85b300aa000c22a8501096a123407880c9141618122d9ca0d0d4515d622a8501096a000c02a848d01e205e40648a0b0d4e000c4be848c81931bc430886ed13de252437240ad80e601bc056409f83d2206202ac003013e11542468501096a015406480fd0ced032632c84550a0212d40648002889f03c44a040c98c8a181204fc0c908aa140428584b50992027c2278002845f0ef41fa409f813e16cc3f7409f813e242c11783bd04df0a04414422f8fbe24b43be40c9813e242c3cf87a5077a114c2838473024e05bc2ba85770a12139c064879b0313023449840c986f628744e589b7089209bc117818901911716039806f04550fa616383e88b6712bc4f289b08207040c48b840b04be082c149c2930b5620e21f4c1cb07d111f604689d8867b0e3419e89ac813f027c23e85b30bca0ef42f645b388fa027c2f683c70bba143451585e888fb027c1e583c50fc601561c583a900aa000a150c5c5077a172204fc09f0b66114c28084b5000619142f8409f813e114c28084b5000625cc132860503ae0a8204fc09f08a6140425a800308fa191e3448a0b0da111f60bc809f8006114c28084b50c8e099c07889d70a1613242278677013e19143c5847d0fe1027e2298501096a275c33b86af0d4e0e3404f46778fce191435146478d26114c28084b50f52000c322c1d704c9190600a80b1025518f611589db045911863e4837b0fc1101e4cd83290b410fae4f9866f03a61ada1f4c46100290dde4d8894d095d0d1e1f583e8854319642f889730005090e4b7840683330a840cc400181860002109c38f0425045e41a842e81430284121404d809a045a19bc393066d04461c9811080bf07ec02f434192de0dda17ec96f068d0a96009808b008a0d020cdc01f05fa066a12bc2a7054a095a31bc677077a19ca315c7e70ff227bc32c45db8e760ef439745d9877a1dea2e8c52f072612f44e34407855a101a0cdc3950335163e07e82d3074915ae2b58224869f0d3c11640d181a208a22c5c43b067515f604283548af70f844c1456f927604222b5c9eb0451152e16d830487730e2c1dc452f87261f92295c6670ce9145e0ff80228a2b022c1a0428983fe0a2210dc21b07520e9c16e840a84370e3c10d840b05ca0eba01fc225007e08a2220c2a3134110fe220843f01751416127850489db0ce4216419984b2066414744d7939a09fa266c0f1128512ce1c5837e873b0e7438c43d587aa0aba242c43908c50306475887111de030447243e987d202ea086c10d030111f60ae896d099a180419f44619452266a227c26504ce072c20ec0f1073d07c60f882e887f30ccc310439f92a613b400a418f81d2063a005c00b073d0b5e00582d687c7002c39943df80160f8a1e1c00b0dcd0bbe00582ee846b002c11a433780160cda1cec00b0785039e00580e68703002c1fc437f80161e8a1bbc00b12310dae00585da8487002c12143538016252a1a3c00b143d02ce00580b2864f002c19343298016243a182c00b0df10b060058380855b002c50c428b80162822144c00b123909b6005895684af002c4af40bb801602ea011c00b0045086e00588f8843309443944203827624920fec2d30c79062e20c83b8825702341154113841e28040f6410f801605744b6833914350416082828b0b7504161998461086103be49f81fd08960ccc0c580ef07ad01fe08781050f8e1f0c03f8105021e1edc095892d0c8a000c07e8112820b043c03f810505ee0e4c1f089af119226c41e982bd06d60c0421c893704ae118a082c07f07c2080c21c810508c5080e210882e8263002c09888990045053609d8450821f043c4a4807e8277002c160410f80fe043c0954113800625dc3e3410f80160f844f3892f12e20e341d389b1008a0adc09d410582560a8c140812b05460a5c03f83e1020a1c7c37d83530226259a082c07f02560a9c151810507c220a41a982bb12920bda082c00b00fe0f6c1f08393025624b40a682a3052e080c0788267096612d425f84c505560ab4124819f049e043c4d783a701fe041449789b105120ae409dca091299043e1a9810f022609b43a8410f82560d4c089813b04da043c1c386c4840701fc095892d101a252410186470f71080e03f8949101a01fc1f0812b125a0a8c14b882906a6044c10183bd0c81080e4b3874e829b1c3c0a680f1091a1e5a0a6c70f02560a8c3a5829700fe24b44a486370f26283425984bf04da044c0a5c3e106a5032e21c852e80ff05343dd87950f7e15f42bd812b0f82) (ReplayFast.packedGroup 6 0x5ac05580a3039626cc089817f021a1434250815282ff0bdc1c589330366008a086c08d05060434199897f04221682086c0a313660234286883d12b60604086815503620e1a051c08d0c8204ac00a895302fe0824106851101c609541aa80a306b1084619088f082d707f4141816b084e20aa0b5c50d03fa05ac141882883fb0354485805506b6035410880d504de242c0fe4211811a015447f81cb0bc602343bb89d90f0107f602a835b03fa079430f41fd8dbe0ef437441d382ba1792082c4bd020907261c683e5065505ce08982ee82d70efc0f2815385420f141e5872c822700844df41118876091a087c15d021e041c334894481df079436640d580960154088811302a6115425081cb01e6035424680fd01e207944d382c7075e1b7a06ac50708e603bc06a415388aa079425085010a0e072c275847301e6183449a80d48227044c088805500960d6c24680fd01e2269c16383af0eed044e02a804b06b618c2088c04b00aa0444089835b08aa142c26488ff039603cc38a86bd1346069439a40d5866613944bf897506ea035422284370d56262c21883e50421044e08884550a0e11cc02580550c2a186c02986090fae0e644d3411180aa012c309870508aa142427389a7058e1c1c37e816b09ca06943818375045d03ce10785e301160214098806f055a0bf42d5825708760cb421840ef858e261a048c3f7087224dc17d88d280a70ccc0f68113089603ba025c0530013012c0048727012219243e989ef0f9210a43e74091809600243cc86490fa601544f787c9034a1dc402081110db9012e00480f3009618440a9404b81e6054c004804b008218cc0208009091a03dc3c180910ba5012e025800902e6044424680f112921baa0b9c1730012069424680f112921fb20b9c009091a03c44a4865082a7012c00484a509ee265433c411189ee268a079c0f3001218ac00140f381e600240258111091a03f423088830492093c3bd848b0dc5044639d84a50bb61812079c0090ca619341de84570a020e8432882cd03fa0e4c1f083b106f620b418e882e809f0964027409180820e2c4a4894f022207fc07f80910651012e004804b0e2e123407889490f41012e00486390f3a0c4438b40098012269c16385128013012c00480030c961f2c4f787d48013012c004817304b20a8c49180f302a61c4439087250d720ef40d2850482e7012c31681730e421c9418989c882e7246c24680fd0d31054e0f2848d01fa1b62079c60b0c2d013e49189130915012e4d382c70a26012c00481e51236013c1518259134e0b4c33289230d45012e02789a705a61c4c001861901e6012c39640f38492093c24586ba809f013c48d89a705a60134342404f934e0b1c16986350e0501364d381c90919012e0d2837b09e50026026804b0012015422a85010a1612d426486450e02013c2f1848b01a6092411f80f30555013e0e986b8809b012c004891b0e21012e00489a705a60b1c48d804c801300242fd805508aa140425a867103ca2834331869900821a0a004c15302e623fc0e681df134e123416382d3059e0b2407882990012115427f84bf0096013c34f89450d49002607881df00aa19f44a2841f001219fa14cc5fd128a17fa0b9c15300aa17e40f2858f0cc21a34020868082a7269c16382d30ce6253c33a40f3852e091a03cc3dd052e1212027c4550a16132428484e70a0e11cc28084b5092e1bbc0d28921121a11a4233829b053212540a9817300f20d142438a1d06c60fca026c4550a16132402a804d0c76013c07981a505620924245836f129e268c35e436f93460dba079c61b129e1862027c6430e59013638a894f0e25002607881cd03ca015422a85010a0e142c24b84ef099218fc31180f31242243402684cf081a013c1b088fb0011188e31189450c4918fe3638753008218fa310c3c70c41190e4a787348c7f1e044a287788c770c4c31ac94f0e09188616788c48c17079430543138c421c0a188c0fd0919006e00d831082630ff418940d9871e0362082c5f1026103be08280ee87ab0f544a442f185e209fa310c70100b21c9416989868c2312344be87f087b70f044f6436f8d7e1ae402c86ba83a7074c47f416783a61af2020c20f0f6a01041ed800f0026251419d844d02ce24e219dc1ed06de0cea302c4590a12139c4e545f180e201d41eb427384b20a8c1a0828f04e626ea214c40307c212bc4ff842913a50b5e1c582d68743137c1d045ed801e041c086456f871625040ff81370add035e06b822c8a37115428384730e51135e1cb851a80831ed402085e2851f135c147427392c609ca08bc20d022d17a62f4866c8033006400d840086e725341b984308317112c0c5846285770aec03f45e984a217a20b3c5ab02cd084610880ba89db21d4511443b887a10ec05d44a7895e0f84276441f87ee10e425386211202107a2f4c24d0da9129e21c81c1094d168e2d188a88b9b0ef42e645e5866616ec1eb844b08b626722e8c7fb0cb606943d545b3849a25722c5c44b07fa0ba41d645758b1610ca276c9e50ba10246106809087e310bc21883fd067504be4598869113621cc097802481cf008c073863487b71ed401e85e2859b0b34168864887b30e04039813b09da008a064c3db01910e66163837509c9068e0d18399034e19521ccc5d7034618ea1bcc5b30b49)))) (q (q (ReplayFast.packedGroup 6 0x16ec354848d0c6d00fe116803f010a09b2016c343039607e4028823d017602f40698049005a072c0028217026a0204012847f1076076408a41678396003c00e81f312c6029c11d808f045a00120a9c25d0242007c007801d002e102c2c9889f05f60baa0a7c265000505261e781ff13c20ea20a3c1c1136a08920a0c26712d612e205bc0b7028104de1fb819b0716250418781ff061208141568262811f089404740b7826e042c180836d071602da0a0c141021503ae07589c481c303840d78204827f04fc12041418716235a09fc01d002e086c164413b82b204c409d82fd08ba10ba026c5d50052174c47f81d7027e013416685b4809b16c4014804d0b6904fe1438828827b0f0446240b18162060a09cc0ed133d046e1fb8210820b0e340824119872a0afa082c01f0661037e28c8754819b0f6c00340bf8e76000404c873f134e115447f82c70a02072c27580cd0e4a25e405f40cd81e6000a062c2c705a602fe2898006813b0e2c0a9409b9372120204cc7890d0e221c383405f850e09f202ec43b040500a600185c700520d6c2e140298b9e17042e4837b0052220a024c86b10da07ec418403584b20a3a019c5e10b3a1692018c0d90a2d00be0d480cd07e900ae01e80e302f60422014c2510b51009e0438228800f1a7c39688870fc10006002800111fe08e2002c2d50656001412782510cbe000411c8007050e04141e58828800f07744d382d30626059c46480a2800b094c11c832b110613dc15882d507da2092000c23903c2094c12682570846109c2048001000e049c014828104d6001444e8503027e051c43c8889108e037c01383030232123c23d805d0132026c06282f5063a2302002c239000209340024029849a094c40e400783c20a1c45d800593820caa000c243049a08e40f0825300020a1c45d800507960b52002c5bd0b96073c2d8400184ae109c18184230812090c126823903c2094c017803300520a040028847000204e423a8477093e1344237802b111209dc09e8275116e21e445e823303de001c01888bf06420c644618483118100ae181824b027100060158027117e21e41908319027a230c460800111110016195800503a219ac0ed8678800b0c0c014819f081200d40a4827704ea0124061813900be11dc43d846f013a2344190831d119a001446740499066212c42881b5046607bc251846f0092215c04ec3ed05a901261818321063a214c0028854806b00d40d482d4806b0c0c014813d081200d4024811b106e216c42a8415017e212c2488493036a079c261809d03dd046e204813900be11d40ea811b082a02fc44b411b817e2232024c4090826105c42d805f11a900d61818029027a049c2048035106e061408d82fb10a900d609e81270606102409c805f08ea075401a81410092105c1b4888c82830d8405f82f3111d012609c847503aa012201ac1d5060604f418c803500930da44484035893e10241b240298812078445d884f0052030c09c805f08ea206424f8415082e238c1b288de8067067c0f0826b0502115445d814f109e141c285832b01e2012401480c3027211cc264848d08f20aac33c86c10aa6061c2d9841b0fad00be12b84270606108c204824d03c2094c1918325063e00bc140826b028100be45d88dd11c2237c019802f08da0acc43784d309d200d20a0c257084e0c940cf824d03c2094c0a0829d11120e6c16a429d84a6095c213831f049a0514192832308461024121829d09b6124c261881f104611b4410429d90fa21fc44083ab08d9095e126829c849711d40ea83688487093412988248473094c0f085e90496204a0eec9a7058e246c24684cd0cc905ce15b82e71201043e4b48172816708b411280870165031e3fe810f0cba031c3f581dd0f5a1e3c3a38257100a28344e184bb049212741c3807702ed031e3fa874703ba1eb4087865d0f1e090c4a4894f01e21ff424c80c702a2180411c424383ba1e3c029880483bb1bdc08781dd0e8e095c3d6810f0cba099c25a84c50486268c3d641dd8d661bdc087865d0f5a07742548243834a1ff20eec6f70e8e073c26284b5089e09a2087c7470f1e0d140bc87f50672057418586f71002077418a8297021e090c3ed88750cd2205a1a2c78f100a1fd419fc15d0c010c563d686f7096e093c27e430d8106251c1dd408985820224203430b900a1e3c0e987f486130044379428385060c2c420830910850c2e185830d115d0a0e455883f062a22b2125c67b049626a450286c284971ac44d486f48403282c1258200849b0a0c348824d0da50bc622682f086570fac3378717039e1b4a189c31313fa1ae2189c1e505ef246c33142cf927211340f640db81b608b2166c2cd07960f1434f42cd8b5a0ef42d7418d841208aa05cc0b9098106060c1818d03010b2600785dc85431084454429b84ba241a14cc64f0b7d0a0e128824f0cd506c645888b508862292058c22b016208b2068c0d10ad506360c681b084df1c5c0d385ca84af1fac07e865c82cf14ac333816684ab0cfc1c24105820a169c0eb85b6819f09740674247826e084a0a9c22f02a508fe0838669075908be08389ce84230ff40d741fd84b20a8c491417f87ca02ea082c1dd140d02ce106810480370cdc00d80b282d7021c2f641538a960d4a044c08905c10436106812a8147015406a81fd0506) (q (ReplayFast.packedGroup 6 0x24dc21a830707ee04cc110802301d608140078011843605cc26b400f850a06b403181290099003600e8013003200141c58011001a003c1318451061e007c2dc821b0059007e00c8013000a0074008800f04c60e2c228807f080613641c2801f0f0e002402382810679007e1c5803b006e0eb200ec013041e032c00c8005071600741ad80f3026206cc4fa82fd06e602bc10d830508be007c1dc401d8026083c26a8013003a24b40218019070a032c210800512160a14055821702aa00842268139067607b408882b71202020c0604021803a0564009892d0086242c055838b09020534024808713ea02c200fc20f139a24e41488261054e049200ec38b002601040d9801d135e0a24257401d8026083c00c838b07520e9c14989fb089a0adc0f64013800a0154002838b0026242c3fb84a7125a24cc0ad81b30191004e00989710fed004e0098791003a086c51587f6803b00641c58011003a008412f83a9020612cc1bb40138032001414281ad003e01d40028285035a007c022801300e200641c5824700b60194084802302ca0ebc0d981c7048a08aa032c24701d2007c0d6838b003a038c07683af08a21004032898902be13ec1f084af082210640c5834d12b206c2032c73102d2065c0c5405b848e01c40d6801f055a016c071894080b712cc150401380320e2c008800f002601d4172807301160d644fa80a104a9011600f81ad000a0a144d7804500b60064152807480b7011400f81ad000a0a1400c838b0b7201d2022c0050032007c0d68285008a1f1c032805b0d6901d61c28335114d017e0dd822c8033006428680050716017c03a80d500aa0ea4055809d020204cc021845b0a5e0494370407580be006403a87390e1a24b41f083d480eb144c163838b00ea050202fc0190a260b8c16d850d0716017c3a187ab0be61fec3c68075098e0a5c1a087f280bf017c246807581e20ea202fc029017e09bc39383cb0c09011602a85f4803300642894043804200c201fc11d139a008c194803e80630ffc01840199282006416d838b13aa242c286804307be103c1068133010211741a08402808701c403a803f859e259201ec1e3037e00c6106808080330e2c4ea84f91216143451580090fed005e01182ad117100160028017008e010c4a14017871613e4002c0170032242c00280090126144c15a838b023e00c448a89d504e61e42018c005003213c430e83c2800b006408f838b0a1a144c1d482e5000900660188017071600f42868941007e0404117851305b6011400c80231456071c5078784803300642284045807a00fc1c5822f1282040401885c506fd00fe4a0838b074e07fc02f403d87160ea401880170716011401f8011002600f431e89ff0802029c1e6828708d500fe0228031002e0e2c4c2808f007e071420083cd076900fe0478031008a018c002827f014e02ec0188985002e100417f838b037a0aec1c280a506ce00fa05dc0450062261404783fb035d029e0228858811f00c40228118800b1714018838b076a0ecc15a836d0716261410a8235000901162e2803107160484289804505720ba401181c70256017e00281088063144c02f825b04ba00c4037802305b60ad4049898d05ba0a1c1c2808e80630e2c02f825b04ba02b401182b5076a09c400b825900620b6c1c2809300ca023e197807e80630e2c01889690c7901ce1c5808b0b72010c31e405f871607fa00bc38b002e096c12e805f011e01cc03a832900460af4049898e80e7005c226825b04ba023c1c5842d086601cc01180a7056a116c1d840a7814e005c226843300e6023c12d825d00460b141ce40a7811e005c12e805f0716263a047c05f008a010c01e808f0a1a0d5c1ac832d01b5023e00b825900be010c0838403011d017e4a4801704b2017c030838b0b72250c023808e810315d42174061801a021c2f689f7061a063419b405f802e097412d844d0716017c2e2802301020ca415a843301260824030830d064e029c0c981231429029e12e8259025a048c0b64061802e096c12e805f0b8a008c04082b501261134194842d00c2084c12c8009020a06b43e0801f014e018c14140a786a20d3a031c98d01ae018a047c0090f0d020600b825b00be1714005406185b6250a02fc01704b6078a00bc017128100b61fe83ff00a2010c01b803d020e08ac0d684250059014601180ab0211005e00b838b021e17140ff814c802f03fc187801680930e2c48b8939041e102c071802b05de08aa016c28712c61a3c2d140258d2a181c0d286ac802f048412e801d00be09ea002c00f003a078c0128017000a042c16f8009003d009600b81210b260c6418b8005024200741cb891504ba017c0d687ff02420e5c48a801d0b26097413f82f103d606c200fc1a306f1005e002801f06d604842c9856f050e0e5c12e83cd019d001600f8017003a102c164801d001e078c090859306320c6c1cb82f90766005c00e800f07c6001400f840b024e054c0a182ed004a07cc4b180a70476023c1168000804b0d0c181812104ba037400e8279033a000410b888b11422124465803f030a030c012823d123e01240304005803a005c00f840b024e038c07883970242097406e800f04d6072c0a981450286164c073837105920c0c1f1831905da0d0c0b38279033a00b40028217007e08f448f812f0536) (ReplayFast.packedGroup 6 0x16022804101320ef400885c5005e006c124851b000a011e47e8770805f1dbc02c8782800b0ef422a850b09921424273850708e6146c3ab87010aba1dc4223802f08e20ac424681cd03be269c165844906be08dc0c380f50009004604c84550a0e11cc0088771008e1ca2008c4550a0213ac00889790d95011e367824f0eb5011602084550a0e11cc28084b5000e1ddc2b187030eda099439481cb049200ac00dc225003608b2021c1cb08aa140425a814e8083010c0228441008e1fc43ef8041134d011e0218045141e082c2a88a1102b209641e482950546115428484e70a0e11cc280808900fe011c0098033878200ca009c9810026001a023c043008a11043f8401386fa004a022c78b008a11542838473007501163c589a70efa0b4c3b9404382f20044368404185a61f42010c021007f176404c4025804a031c06f81e90e9a0694314403b91fe0fa44d340378e261a34443879c80670f1c003402b8ef603bc3814005800a06aa014c1b9028d007e03d84e080331f74188865080170004019802900161fb43c180190f9e1fc428d8557094100663c187f10bbe03ca005c07f0052006401d800b03fa1d6447f84f7091a269c0e580f1058e007c3bb805913de1dbc1cf8630803f03c42b3835d0096007c1d6400b8f0a0064005891b134e003434d82d30d39002e50782070416284412c82a312de00ac24689a7058e246c07880370016084c28a403b813207f43f740378d3a27bc2ff4033805200c635488870fe500ae1e48159011100a638d87390cea00a439180bf0e2a094428d40298e7219d4015861b017e00a422c83bd0a1a1caa014c7150e7219d401881a700520e0c3958189000100c628584c9132a1c52015c7150e3a02fa010c9990e11003e2eb85eb0be600a401085e10056179c16983a501e203e400785f50882057419f8285053213b451388c6805700ac496804c8057169401085ef005217d44a483d5029203c4157849902ee03940198939009900861ad85f4802b13d410c40058042138c01b8001001a001401d803f002a15fc2b080530b0e005601d803f0a16132425a8497000a00840348067002a072c01580310b1a153c2b2817504d2083c051852301e20a7c4bd890312a500c60e5800500a6265c2a2402b80d2125c00280670b0215240ba855f067e148200ac005004200540048581067e157a00ac0150b1a0014010802b0aca013c0514015800a0ccc02985450062023400a85a1031a144201fc4ab0056019c01f80410a76087c2964041807e12ac015806700d6010410e821f0a51010629c853300d214f424b800500ce05d429a81d30a3900fe255802b00ce01ac020403b895600ac033806b007600fc020c9270a7d00fe1a18041039600fa020c005004200242c6833f0ad100fe25a82650aa500ee010801d099600ec00280210a9a07942b081fd0a7500162cc803f0b06008402a80110b2a150402c8004807f165401080550b32000c0f28541007e14944f78004807f00842cc802b11fe072c27b841d091900160028588807701b4033834a8063125c034806702ea147a015c547005600c201bc455004100ae015855b03fa15da015c547005600c629b84ad0ae500ae2b9802100aa03542ad833f0ae100862bc80210a4e019c035802b0a86249c01884b08057167c2c8806d00ce00ac24d84dd0ada014c2c283490b2d00ae2bc80210056149a018c49d005724842cb40218ab200842a1859f0ada0cfc2c840218af2019c0358021005612e2016c939041e098414882a700b900ae23289268043282c298401f88960e441c6838f00860cec0b58022803b028c00e800700321ec409e807e803b006403f801d077a0b44462401d8032028c00e87af078e115c280872100ae1a6200ec621003201fa00dc0b30412020c1f3817e8033028c06a801d0032006c05f8007134e0b4c48d801f0f99006e00e80190042016402a80a301aa23fc22a81cb0a0e11cc2e2851b143a092421b822d09160894099808701061ddc104801a80430154051801d01aa008422a88ff0a0e072c2398701125a083c2458249088e10dc05c83f08043028c06a891b0d36007e4968682803b028c008801d05ee1ae200ec01d002203544d38059058e144c366892d0dbd007605180110db603144d34013888a28b41f74011842e0002007c5d501f61dfa006c019000a004c00e809b001a242c007801101d2007c0c08061011a088c2c589370af6020200fc011001a242c00980ab000a007404d838b020e0404015805105de08341154011801a242c00980ab000a007404d838b047e26bc008810100a20bbc08680308023242c00f400f801a242c00980ab000a007404d838b001e004411f89af0086008c080801f831e064c3704011802600344858005003a026c1c5801f00220eb200fc107020200ac02f80508023003c0068013000a007400c806103e1003e006838b002a24cc27c400d8026007c187800d000a006400e809b001e089c1fb84390266008c18380e5026e008c00882d6803f004c0078227000a007404d838b0806007c28989410042102a00fc005003200b2007c0050032003c00f802d871602dc1d4401f8716004c289801d001e100c010800d000a026c00c894101c2007a010c1b307fe045a00fc09b04c600fc08d8450801f144c00680050026007404d80190872))) (q (ReplayFast.packedGroup 5 0x7244a780d903fe04fc20189b105160c02004c7e90026174432d8743001226ba009c92d0f1900463c6800b925a001a004c1510aa9001e000800700621ce2003c00d000b001c02a800b000a0a8c12c827912c6283a002c005000e115428084b50039001e00280110012001c01b86a10e3a1932004c01100120014005801305020c4431386570c72180c0f48201013e18cc30781f703ea070c491401380220024002801b013227bc3194011800a035400d80990022001406a801b08aa140425a80090c8a1a12008c00913de001406a84550a0213ac004800103fa10142fb4009817e001400486790e5e12942e687168013000400280d503fa00241ad8704801300240e5801080170014005807f002e115428484e70026000c32c8033019a27bc4ef80368027005c02a800b00fe004c22a85010016260403f4017801601fc019801708aa140426f801913e2004e01b800708aa1424273850708e61404019800506fa004c1fa82a3034a18ba00cc4550a12139c005807f006600140108019017e12944ee402180660014003803713be193200cc017000a002c03f8033074603f400c860f03fa18ca00cc0050c72194c22a850708e6285a00bc017000a0354005807f006626640e5800907f2006200bc00501aa002c03f8033017e12943978717125201e41c4400b802e0244002800b00120784002800b0012072c00b81fd002323fc0084017800a002c02180088017001400b84550a0212d400e800b00010076385848904cd002e002801700aa0a8c12c829514220a34103820b00160074002801700aa002c1518259051a081c14a89d303320b041aa8085068d002e1518259051a082c1038a11052a0c0c01089d307a2002a010c021058210fc04280a905b2058c170802280430584161401d804200740b08195006a07ac1db4021854609641468207052a066400ec2c10afa10fa00bc30307f2002a002c005003a000402a816f042e0cfc10780cb00420e1c115896108460a0405681131366236c4388819046206dc03e8863007200f409d8016804301bc0418087005a05640aa805c803b0004002801d007e001402a802b007617c400e84530a0212d40178041004e10f401081cb0456020c19b4021803a0082013c4bd08c610bc1c0844b004e1f944ac4041897a10ac104820d08c60f641548197032205f2017c0550be20f5c1e98157089610b421d8709133200bc133403b87c200aa017c1cb01e20c32015c005003a1e0a002c041000a006e0fe8000800b001422a850708e6006c015803b0ef5006e002809908fa0002002c045000a072c04c83bd008e011400281cb01320164008c4a10e11) (q (ReplayFast.packedGroup 3 0x342002c005001e0264006801103ae004c4a88014800f001c1ad8002800b00140044017800a0092009c0050eb90046002870c801f00143ba400d800a1a2a001c00500121ad44438002800b001400680008013002400787430022196c07b87ab034212640b88151135e001a004c0131216174432d80130ff600243ec837b002e0e1400686f5101e01ec04a880a802f004c32d80090fb200341c586f513aa01ec04b80071012143c0a540138ff61d0c3d587e90026004432d80fd093205dc3c6807710060e1c12489c28027004c008865a80271d0c07e80090fb21fec3d586f50932007a004c59b000e004c004850d071a) (ReplayFast.packedGroup 0 0x380010006001400581fd0196083c01484230502206400b88a9016a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13516 : (runProg 6 (evenMask 217) (s13516,get4 s13516 0) p13516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h84 h90 h107 h108 h114 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s13516 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5855 u114 114) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z992 u28 28) u52 52),(R Z2556 u114 114),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z270,Z7123,Z270,Z270⟩,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z3378,(R (R (R Z5102 u29 29) u84 84) u96 96)⟩,⟨Z473,Z1814,Z3859,(R (R Z5329 u29 29) u90 90)⟩,⟨(R (R Z703 u94 94) u110 110),Z2057,(R Z4523 u45 45),(R (R (R Z5559 u29 29) u45 45) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u61 Z6507 61),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1103,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u71 Z318 71),(R Z7409 u52 52),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1591,Z3498,(R (R Z5151 u84 84) u114 114)⟩,⟨(R u107 Z535 107),Z1856,Z4079,(R Z5363 u90 90)⟩,⟨Z770,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R Z4716 u53 53) u124 124),(R (R (R Z5626 u45 45) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6788,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1167 71),(R u127 Z2869 127),(R Z4995 u112 112)⟩,⟨⟨(R u7 Z338 7),Z7515,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u65 Z1701 65),Z3610,(R (R Z5202 u90 90) u114 114)⟩,⟨Z580,Z1923,(R Z4239 u53 53),(R (R (R Z5404 u53 53) u90 90) u114 114)⟩,⟨(R u65 Z849 65),Z2256,(R (R Z4786 u90 90) u96 96),(R (R Z5685 u45 45) u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z6844 u28 28) u108 108),Z166,Z166⟩,(R u121 Z1280 121),(R u127 Z3257 127),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R u65 Z415 65),(R Z7692 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1751,Z3713,(R Z5270 u112 112)⟩,⟨Z641,(R u7 Z1996 7),(R Z4383 u29 29),(R Z5522 u29 29)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R u127 (R u107 Z2439 107) 127),(R Z4857 u124 124),(R (R Z5768 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u61 (R Z6063 u28 28) 61),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1053,Z2613,(R Z4921 u90 90)⟩,⟨⟨Z291,Z7204,Z291,Z291⟩,Z1485,Z3386,(R (R (R Z5111 u29 29) u53 53) u84 84)⟩,⟨(R Z487 u90 90),Z1823,Z3863,(R (R (R Z5334 u29 29) u90 90) u114 114)⟩,⟨(R u7 Z714 7),(R (R Z2082 u112 112) u120 120),(R Z4575 u53 53),(R (R (R Z5566 u29 29) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u61 (R Z6555 u28 28) 61) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1126 u94 94) u118 118),Z2757,(R Z4964 u124 124)⟩,⟨⟨(R u71 Z322 71),(R (R Z7451 u28 28) u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1600 u96 96),Z3524,(R (R (R Z5170 u45 45) u84 84) u124 124)⟩,⟨Z547,Z1871,(R (R Z4127 u84 84) u90 90),(R (R Z5369 u53 53) u90 90)⟩,⟨Z778,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z4752 u84 84) u90 90),(R (R (R Z5639 u53 53) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6804 u52 52),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z5006 u114 114)⟩,⟨⟨(R u7 Z342 7),(R (R Z7529 u28 28) u52 52),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1718,Z3619,(R Z5223 u29 29)⟩,⟨(R Z594 u108 108),(R (R Z1948 u46 46) u54 54),(R Z4271 u90 90),(R (R (R Z5413 u53 53) u90 90) u124 124)⟩,⟨(R u65 Z856 65),Z2260,(R (R Z4792 u90 90) u112 112),(R Z5711 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6879 u52 52) u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z3323,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u65 Z424 65),(R (R Z7750 u28 28) u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1761 u114 114),Z3763,(R (R Z5285 u45 45) u112 112)⟩,⟨Z649,(R u71 Z2013 71),(R (R Z4399 u29 29) u114 114),(R (R Z5528 u29 29) u53 53)⟩,⟨Z926,(R u127 (R u107 Z2444 107) 127),(R (R Z4879 u45 45) u53 53),(R (R Z5777 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u61 Z6335 61) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1064,Z2642,(R Z4933 u53 53)⟩,⟨⟨Z295,Z7241,Z295,Z295⟩,(R (R Z1497 u94 94) u125 125),Z3428,(R (R (R Z5121 u84 84) u96 96) u114 114)⟩,⟨(R Z492 u90 90),Z1831,Z3875,(R (R Z5341 u90 90) u96 96)⟩,⟨(R u71 Z739 71),(R u121 Z2119 121),(R (R Z4643 u45 45) u124 124),(R (R (R Z5582 u29 29) u53 53) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6729 u52 52),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1141 7),(R (R Z2769 u118 118) u125 125),(R (R Z4971 u29 29) u45 45)⟩,⟨⟨(R u71 Z327 71),(R Z7481 u52 52),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3533,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩,⟨Z553,Z1903,(R (R Z4183 u84 84) u124 124),(R (R Z5378 u53 53) u90 90)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z4762 u84 84) u114 114),(R Z5656 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u56 Z1200 56),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5030 u45 45) u114 114)⟩,⟨⟨(R u71 Z362 71),Z7583,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1726,Z3642,(R (R Z5231 u29 29) u53 53)⟩,⟨Z599,Z1963,(R (R Z4286 u90 90) u112 112),(R Z5450 u53 53)⟩,⟨Z876,Z2336,(R Z4814 u29 29),(R (R Z5728 u45 45) u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6999 u28 28) u52 52),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1370,Z3333,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨Z440,(R (R (R Z7764 u28 28) u52 52) u108 108),Z440,Z440⟩,(R Z1787 u43 43),Z3789,(R (R Z5294 u53 53) u112 112)⟩,⟨(R (R Z675 u30 30) u46 46),(R u71 Z2021 71),(R (R Z4439 u45 45) u96 96),(R (R Z5536 u29 29) u114 114)⟩,⟨(R Z964 u84 84),(R (R Z2477 u46 46) u64 64),(R (R Z4890 u53 53) u114 114),(R (R (R Z5824 u45 45) u53 53) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u61 (R Z6411 u28 28) 61),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1098 u30 30) u54 54),Z2651,(R Z4942 u90 90)⟩,⟨⟨(R u7 Z304 7),(R (R Z7253 u28 28) u108 108),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1558,Z3454,(R Z5138 u84 84)⟩,⟨(R Z517 u43 43),Z1847,(R Z4034 u53 53),(R (R (R Z5348 u53 53) u90 90) u96 96)⟩,⟨(R u71 Z746 71),(R u121 Z2126 121),(R (R Z4679 u53 53) u114 114),(R (R Z5602 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6754 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1158 71),(R u127 Z2862 127),(R (R Z4985 u96 96) u114 114)⟩,⟨⟨(R u71 Z332 71),(R Z7499 u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1694 65),Z3568,(R Z5197 u90 90)⟩,⟨Z564,Z1914,Z4211,(R (R (R Z5395 u45 45) u90 90) u124 124)⟩,⟨(R u65 Z840 65),(R (R u107 Z2241 107) u123 123),Z4774,(R Z5670 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z6837 u52 52),Z141,Z141⟩,(R u121 Z1274 121),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5043 u53 53) u114 114)⟩,⟨⟨(R u71 Z368 71),(R (R Z7628 u52 52) u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1739,Z3651,Z5258⟩,⟨Z631,(R (R Z1976 u110 110) u118 118),(R (R Z4307 u90 90) u124 124),(R (R (R Z5513 u29 29) u45 45) u96 96)⟩,⟨Z880,(R (R Z2346 u110 110) u125 125),Z4839,(R (R Z5741 u114 114) u124 124)⟩⟩,⟨⟨⟨Z262,Z7084,Z262,Z262⟩,(R Z1389 u123 123),Z3353,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩,⟨Z453,(R u107 Z1796 107),Z3830,(R (R Z5308 u53 53) u124 124)⟩,⟨Z679,(R u56 Z2042 56),(R (R Z4463 u96 96) u124 124),(R (R Z5544 u29 29) u112 112)⟩,⟨Z971,(R u121 Z2547 121),(R (R Z4908 u84 84) u96 96),(R (R (R Z5839 u53 53) u112 112) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5858 u53 53) u114 114) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1023,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z4915 u84 84) u114 114)⟩,⟨⟨Z287,(R (R Z7133 u28 28) u108 108),Z287,Z287⟩,(R (R (R Z1443 u90 90) u96 96) u124 124),Z3382,(R (R Z5104 u29 29) u84 84)⟩,⟨Z479,Z1818,Z3860,(R (R Z5330 u29 29) u90 90)⟩,⟨(R (R Z704 u94 94) u110 110),Z2069,(R Z4539 u53 53),(R (R (R Z5560 u29 29) u45 45) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u61 Z6515 61),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1105,(R (R (R (R Z2714 u84 84) u114 114) u120 120) u124 124),Z4956⟩,⟨⟨(R u71 Z319 71),(R Z7421 u52 52),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u127 Z1592 127),Z3500,(R (R Z5153 u53 53) u84 84)⟩,⟨(R u107 Z538 107),Z1860,(R Z4091 u45 45),(R (R Z5365 u45 45) u90 90)⟩,⟨Z771,(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z4733 u84 84),(R (R (R Z5630 u45 45) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6789 u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1169 71),(R u56 Z2888 56),(R Z4996 u114 114)⟩,⟨⟨(R u7 Z339 7),Z7517,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1704 65),Z3613,(R (R Z5206 u90 90) u124 124)⟩,⟨Z584,Z1924,(R Z4247 u124 124),(R (R (R Z5406 u90 90) u114 114) u124 124)⟩,⟨(R u65 Z851 65),Z2257,(R Z4788 u90 90),(R (R Z5689 u53 53) u112 112)⟩⟩,⟨⟨⟨Z189,(R (R Z6846 u28 28) u52 52),Z189,Z189⟩,(R Z1282 u90 90),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z5062 u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z7696 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1753,Z3756,(R Z5271 u114 114)⟩,⟨Z644,(R u7 Z1997 7),(R Z4384 u29 29),(R (R Z5524 u29 29) u45 45)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R u107 Z2440 107),(R Z4861 u112 112),(R (R Z5770 u53 53) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u61 Z6083 61),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,(R (R (R Z2634 u49 49) u52 52) u59 59),Z4926⟩,⟨⟨Z292,(R Z7213 u52 52),Z292,Z292⟩,Z1487,Z3422,(R (R (R Z5113 u29 29) u84 84) u124 124)⟩,⟨(R Z489 u90 90),Z1825,Z3864,(R (R (R Z5336 u29 29) u53 53) u90 90)⟩,⟨(R u7 Z725 7),(R u121 (R u107 Z2112 107) 121),(R Z4582 u124 124),(R (R (R Z5573 u29 29) u53 53) u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u61 (R (R Z6563 u28 28) u52 52) 61),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1127 u94 94) u118 118),Z2761,(R Z4967 u29 29)⟩,⟨⟨(R u71 Z324 71),Z7469,(R u71 Z324 71),(R u71 Z324 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3528,(R (R (R Z5172 u84 84) u112 112) u114 114)⟩,⟨Z548,Z1899,(R (R Z4134 u29 29) u84 84),(R (R Z5374 u45 45) u90 90)⟩,⟨Z779,(R (R Z2186 u108 108) u122 122),(R (R Z4755 u84 84) u96 96),(R (R (R Z5641 u96 96) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6807,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1193,(R u121 Z2961 121),(R Z5008 u53 53)⟩,⟨⟨(R u7 Z343 7),(R (R Z7562 u52 52) u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1720,Z3620,(R Z5224 u29 29)⟩,⟨(R Z596 u108 108),(R (R Z1949 u46 46) u54 54),(R Z4274 u90 90),(R Z5431 u96 96)⟩,⟨Z864,Z2261,(R (R Z4793 u90 90) u114 114),(R Z5713 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6957 u52 52),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1341,Z3325,(R (R Z5067 u84 84) u114 114)⟩,⟨⟨(R u65 Z427 65),(R (R Z7752 u28 28) u52 52),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1762 u114 114),Z3776,(R (R Z5286 u45 45) u114 114)⟩,⟨Z650,(R u71 Z2016 71),(R (R Z4414 u29 29) u124 124),(R (R Z5530 u29 29) u124 124)⟩,⟨Z938,(R u127 (R u107 Z2446 107) 127),(R (R Z4881 u45 45) u124 124),(R Z5781 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u61 Z6359 61),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1072,Z2645,(R (R Z4938 u29 29) u90 90)⟩,⟨⟨Z296,Z7243,Z296,Z296⟩,(R (R Z1498 u94 94) u125 125),Z3430,(R (R (R Z5123 u53 53) u84 84) u96 96)⟩,⟨Z493,Z1833,Z3881,(R (R Z5342 u90 90) u96 96)⟩,⟨(R u71 Z740 71),(R u121 (R u107 Z2121 107) 121),(R (R Z4650 u112 112) u114 114),(R Z5588 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6737,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1146 7),(R (R Z2770 u118 118) u125 125),(R (R Z4973 u29 29) u114 114)⟩,⟨⟨(R u71 Z329 71),(R (R Z7484 u52 52) u108 108),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u1 Z1663 1),Z3563,(R (R Z5185 u84 84) u124 124)⟩,⟨Z555,Z1905,(R Z4191 u90 90),(R (R Z5380 u90 90) u124 124)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z4764 u53 53) u84 84),(R Z5661 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6831,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R Z5036 u112 112) u114 114)⟩,⟨⟨(R u71 Z363 71),(R Z7586 u52 52),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1729,Z3644,(R (R Z5241 u96 96) u114 114)⟩,⟨(R (R Z625 u29 29) u45 45),(R (R Z1971 u110 110) u118 118),(R (R Z4291 u90 90) u114 114),(R Z5466 u112 112)⟩,⟨Z877,(R (R Z2342 u110 110) u125 125),(R (R Z4820 u29 29) u114 114),(R (R Z5732 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7032 u52 52) u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1372,Z3335,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z446,(R Z7810 u52 52),Z446,Z446⟩,Z1788,Z3823,(R (R Z5296 u112 112) u124 124)⟩,⟨(R (R Z676 u30 30) u46 46),(R u71 Z2022 71),(R (R Z4447 u96 96) u114 114),(R (R Z5538 u29 29) u53 53)⟩,⟨(R Z966 u84 84),(R (R Z2478 u46 46) u64 64),(R (R Z4892 u114 114) u124 124),(R (R (R Z5826 u45 45) u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u61 (R Z6443 u52 52) 61),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1100 u30 30) u54 54),Z2655,(R (R Z4944 u45 45) u90 90)⟩,⟨⟨(R u7 Z306 7),(R (R Z7288 u52 52) u108 108),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1559,Z3455,(R (R Z5140 u45 45) u84 84)⟩,⟨(R Z518 u43 43),Z1848,(R Z4036 u53 53),(R (R Z5355 u45 45) u90 90)⟩,⟨(R u71 Z749 71),(R u121 Z2128 121),(R (R Z4688 u114 114) u124 124),(R (R Z5604 u53 53) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6762 u52 52),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1161 71),(R u127 Z2865 127),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z7512 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1695 65),Z3569,(R Z5198 u90 90)⟩,⟨Z574,Z1919,Z4215,(R (R (R Z5397 u90 90) u112 112) u114 114)⟩,⟨(R u65 Z843 65),Z2253,(R Z4777 u112 112),(R (R Z5680 u45 45) u112 112)⟩⟩,⟨⟨⟨Z161,Z6838,Z161,Z161⟩,(R u121 Z1276 121),(R u128 (R u127 Z3245 127) 128),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R u71 Z370 71),(R (R Z7650 u28 28) u52 52),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1740,Z3672,(R Z5261 u112 112)⟩,⟨Z632,(R u7 Z1984 7),(R (R Z4371 u29 29) u96 96),(R (R (R Z5515 u29 29) u96 96) u114 114)⟩,⟨Z881,(R Z2347 u125 125),(R Z4842 u112 112),(R Z5745 u124 124)⟩⟩,⟨⟨⟨Z267,Z7096,Z267,Z267⟩,(R Z1390 u123 123),Z3355,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨Z456,(R u107 Z1799 107),Z3832,(R Z5315 u90 90)⟩,⟨Z683,(R u56 Z2044 56),(R Z4481 u45 45),(R (R Z5545 u29 29) u114 114)⟩,⟨Z973,(R u121 Z2548 121),(R Z4910 u84 84),(R (R (R Z5841 u112 112) u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5864 u53 53) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1044 u29 29),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z4917 u53 53) u84 84)⟩,⟨⟨Z289,Z7191,Z289,Z289⟩,(R (R (R Z1445 u84 84) u96 96) u124 124),Z3384,(R (R Z5105 u29 29) u84 84)⟩,⟨Z481,Z1819,Z3861,(R (R (R Z5332 u29 29) u45 45) u90 90)⟩,⟨(R u7 Z710 7),(R (R Z2077 u112 112) u120 120),(R Z4547 u124 124),(R (R (R Z5562 u29 29) u45 45) u53 53)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u61 Z6519 61) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1124 u94 94) u118 118),(R (R (R Z2716 u84 84) u114 114) u124 124),(R Z4958 u45 45)⟩,⟨⟨(R u71 Z320 71),(R Z7442 u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u127 Z1594 127),Z3505,(R (R (R Z5165 u45 45) u84 84) u112 112)⟩,⟨Z540,Z1863,(R Z4107 u53 53),(R (R Z5366 u90 90) u112 112)⟩,⟨Z774,(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z4749 u124 124),(R (R (R Z5634 u53 53) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6791 u52 52),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1172 71),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4998 u53 53)⟩,⟨⟨(R u7 Z340 7),(R Z7520 u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1706,Z3615,Z5210⟩,⟨Z586,Z1937,(R (R Z4259 u29 29) u90 90),(R (R Z5408 u53 53) u90 90)⟩,⟨(R u65 Z853 65),Z2258,(R Z4789 u90 90),(R (R Z5691 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z6861 u52 52),(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z3319,(R Z5063 u84 84)⟩,⟨⟨(R u65 Z421 65),(R (R Z7746 u28 28) u52 52),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1756,Z3760,(R Z5273 u53 53)⟩,⟨Z646,(R u71 Z2007 71),(R (R Z4391 u29 29) u45 45),(R (R Z5525 u29 29) u112 112)⟩,⟨(R (R Z915 u90 90) u114 114),(R u127 Z2441 127),(R Z4864 u53 53),(R (R Z5772 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u61 (R Z6131 u28 28) 61),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1056,(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z4929 u45 45)⟩,⟨⟨Z293,Z7216,Z293,Z293⟩,(R (R Z1495 u94 94) u125 125),Z3425,(R (R Z5117 u84 84) u96 96)⟩,⟨(R Z490 u90 90),Z1827,Z3866,(R (R (R Z5338 u29 29) u90 90) u124 124)⟩,⟨(R u71 Z733 71),(R u121 Z2115 121),(R (R Z4627 u45 45) u114 114),(R (R (R Z5575 u29 29) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u61 Z6675 61) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1128 u94 94) u118 118),(R (R Z2766 u118 118) u125 125),(R Z4968 u29 29)⟩,⟨⟨(R u71 Z325 71),(R Z7470 u108 108),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3530,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨Z550,Z1900,(R Z4151 u84 84),(R (R Z5375 u90 90) u112 112)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z2187 u110 110) u122 122),(R Z4758 u84 84),(R (R Z5645 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6816 u52 52),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u56 Z1195 56),(R u121 Z2962 121),(R Z5015 u114 114)⟩,⟨⟨(R u7 Z344 7),Z7580,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1723,Z3632,(R Z5225 u29 29)⟩,⟨(R Z597 u108 108),Z1951,(R Z4275 u90 90),(R (R Z5441 u96 96) u124 124)⟩,⟨Z873,Z2262,(R (R Z4795 u53 53) u90 90),(R (R Z5725 u45 45) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6969 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z3326,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z7759 u28 28) u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1763 u114 114),Z3780,(R (R Z5288 u45 45) u53 53)⟩,⟨Z651,(R u71 Z2018 71),(R (R Z4415 u29 29) u124 124),(R Z5532 u29 29)⟩,⟨Z941,Z2472,(R (R Z4885 u53 53) u112 112),(R (R (R Z5817 u45 45) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 (R Z6363 u28 28) 61),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1075,Z2646,(R (R Z4939 u90 90) u96 96)⟩,⟨⟨Z297,(R Z7244 u108 108),Z297,Z297⟩,(R Z1499 u125 125),Z3446,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩,⟨Z514,Z1836,Z4010,(R (R (R Z5344 u45 45) u90 90) u96 96)⟩,⟨(R u71 Z742 71),(R u121 (R u107 Z2123 107) 121),(R (R Z4659 u53 53) u112 112),(R (R Z5590 u45 45) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6738 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1148 7),(R Z2771 u125 125),(R (R Z4975 u29 29) u53 53)⟩,⟨⟨(R u71 Z330 71),(R Z7488 u52 52),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1689 65),Z3564,(R (R (R Z5188 u53 53) u84 84) u124 124)⟩,⟨Z557,Z1908,(R Z4199 u29 29),(R (R (R Z5390 u45 45) u90 90) u112 112)⟩,⟨(R u1 Z814 1),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R Z4766 u84 84) u124 124),(R Z5665 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u71 Z364 71),Z7587,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1735,Z3645,(R (R Z5245 u96 96) u124 124)⟩,⟨Z628,(R (R Z1974 u110 110) u118 118),(R (R Z4297 u53 53) u90 90),(R (R Z5492 u112 112) u124 124)⟩,⟨Z878,(R (R Z2344 u110 110) u125 125),(R (R Z4824 u29 29) u124 124),(R (R Z5734 u53 53) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7043 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1373,Z3351,(R (R (R Z5080 u45 45) u84 84) u90 90)⟩,⟨⟨Z450,(R (R Z7813 u52 52) u108 108),Z450,Z450⟩,(R Z1790 u43 43),Z3827,(R (R Z5301 u114 114) u124 124)⟩,⟨(R (R Z677 u30 30) u46 46),Z2030,(R (R Z4453 u53 53) u96 96),(R (R Z5540 u29 29) u124 124)⟩,⟨(R Z967 u84 84),(R (R Z2480 u46 46) u64 64),(R (R Z4899 u53 53) u124 124),(R (R Z5830 u45 45) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u61 (R Z6495 u28 28) 61),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1101 u30 30) u54 54),Z2658,(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u7 Z316 7),Z7400,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1579 u29 29) u63 63),Z3456,(R (R Z5149 u45 45) u84 84)⟩,⟨(R u107 Z523 107),Z1850,Z4055,(R (R Z5359 u53 53) u90 90)⟩,⟨(R u71 Z751 71),Z2136,(R (R Z4714 u53 53) u124 124),(R (R Z5611 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6783 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1163 71),(R u127 Z2866 127),Z4991⟩,⟨⟨Z334,Z7513,Z334,Z334⟩,(R u65 Z1698 65),Z3570,(R (R Z5200 u45 45) u90 90)⟩,⟨Z575,Z1920,(R Z4223 u45 45),(R (R (R Z5399 u53 53) u90 90) u112 112)⟩,⟨(R u65 Z845 65),Z2254,(R Z4778 u114 114),(R Z5682 u45 45)⟩⟩,⟨⟨⟨Z163,(R Z6841 u28 28),Z163,Z163⟩,(R u121 Z1277 121),(R u128 (R u127 Z3246 127) 128),(R Z5049 u124 124)⟩,⟨⟨Z387,(R Z7689 u28 28),Z387,Z387⟩,Z1743,Z3675,(R Z5262 u114 114)⟩,⟨Z635,(R u7 Z1986 7),(R Z4377 u29 29),(R (R (R Z5519 u29 29) u96 96) u124 124)⟩,⟨Z882,Z2401,(R Z4845 u53 53),(R (R Z5762 u45 45) u114 114)⟩⟩,⟨⟨⟨Z268,Z7120,Z268,Z268⟩,(R Z1391 u123 123),Z3373,(R Z5092 u84 84)⟩,⟨Z459,(R u107 Z1805 107),Z3854,(R (R (R Z5327 u29 29) u90 90) u96 96)⟩,⟨(R (R Z701 u94 94) u110 110),(R u56 Z2047 56),(R Z4483 u45 45),(R (R Z5547 u29 29) u53 53)⟩,⟨Z976,(R u121 Z2550 121),(R Z4911 u84 84),(R (R Z5845 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R u61 Z6015 61) u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1051,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z290,(R Z7192 u28 28),Z290,Z290⟩,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z3385,(R (R (R Z5108 u29 29) u84 84) u112 112)⟩,⟨Z484,Z1822,Z3862,(R (R (R Z5333 u29 29) u90 90) u112 112)⟩,⟨(R u7 Z713 7),(R (R Z2081 u112 112) u120 120),(R Z4559 u45 45),(R (R (R Z5564 u29 29) u45 45) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u61 (R Z6527 u52 52) 61),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1125 u118 118),(R (R (R (R Z2718 u84 84) u114 114) u120 120) u124 124),(R Z4960 u114 114)⟩,⟨⟨(R u71 Z321 71),(R Z7448 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u127 Z1595 127),Z3512,(R (R (R Z5168 u45 45) u53 53) u84 84)⟩,⟨Z546,(R Z1866 u108 108),(R Z4115 u124 124),(R (R Z5367 u90 90) u114 114)⟩,⟨Z777,(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4751 u84 84),(R (R (R Z5636 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6795,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1174 71),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z5000 u124 124)⟩,⟨⟨(R u7 Z341 7),(R Z7523 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1712,Z3616,(R Z5215 u112 112)⟩,⟨Z589,(R (R Z1945 u46 46) u54 54),(R (R Z4263 u90 90) u96 96),(R (R Z5410 u90 90) u124 124)⟩,⟨(R u65 Z854 65),Z2259,(R (R Z4791 u45 45) u90 90),(R (R Z5703 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6876 u52 52),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z3321,(R (R Z5065 u45 45) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z7749 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1760,Z3762,(R Z5275 u124 124)⟩,⟨Z647,(R u71 Z2010 71),(R (R Z4392 u29 29) u45 45),(R (R Z5526 u29 29) u114 114)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u127 Z2443 127),(R Z4866 u124 124),(R (R Z5775 u53 53) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u61 Z6331 61),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1058,(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z4931 u114 114)⟩,⟨⟨Z294,Z7240,Z294,Z294⟩,(R (R Z1496 u94 94) u125 125),Z3427,(R (R (R Z5120 u84 84) u96 96) u112 112)⟩,⟨(R Z491 u90 90),Z1829,Z3868,(R (R Z5340 u90 90) u96 96)⟩,⟨(R u71 Z736 71),(R u121 Z2117 121),(R (R Z4642 u45 45) u124 124),(R (R Z5579 u29 29) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u61 (R Z6695 u52 52) 61) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1139 7),(R (R Z2767 u118 118) u125 125),(R Z4969 u29 29)⟩,⟨⟨(R u71 Z326 71),(R Z7479 u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1630 u30 30) u64 64),Z3531,(R (R (R Z5179 u53 53) u84 84) u114 114)⟩,⟨Z551,Z1902,(R (R Z4162 u84 84) u112 112),(R (R Z5376 u90 90) u114 114)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z4761 u84 84) u112 112),Z5653⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6829 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u56 Z1197 56),(R u121 Z2963 121),(R Z5019 u124 124)⟩,⟨⟨(R u71 Z361 71),Z7581,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1724,Z3633,(R (R Z5229 u29 29) u114 114)⟩,⟨(R Z598 u108 108),Z1957,(R (R Z4283 u45 45) u90 90),Z5444⟩,⟨Z875,Z2334,(R (R Z4797 u90 90) u124 124),(R (R Z5726 u45 45) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6982 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z3327,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R u65 Z431 65),(R (R Z7761 u28 28) u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1765,Z3784,(R (R Z5292 u112 112) u114 114)⟩,⟨Z652,(R u71 Z2019 71),(R (R Z4438 u45 45) u96 96),(R (R Z5534 u29 29) u45 45)⟩,⟨Z943,(R (R Z2475 u46 46) u64 64),(R (R Z4887 u112 112) u124 124),(R (R (R Z5819 u45 45) u53 53) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u61 Z6371 61),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2649,(R Z4941 u90 90)⟩,⟨⟨Z298,Z7247,Z298,Z298⟩,Z1553,Z3452,(R (R Z5130 u45 45) u84 84)⟩,⟨(R Z515 u43 43),Z1845,(R Z4018 u45 45),(R (R (R Z5346 u90 90) u96 96) u114 114)⟩,⟨(R u71 Z745 71),(R u121 (R u107 Z2125 107) 121),(R (R Z4667 u112 112) u124 124),(R (R Z5596 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6753,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1149 7),Z2825,(R Z4979 u96 96)⟩,⟨⟨(R u71 Z331 71),Z7490,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1692 65),Z3566,(R (R Z5195 u90 90) u96 96)⟩,⟨Z561,Z1911,(R Z4203 u96 96),(R (R (R Z5393 u45 45) u53 53) u90 90)⟩,⟨(R u1 Z823 1),(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z4768 u90 90),(R Z5668 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6834,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z5042 u114 114)⟩,⟨⟨(R u71 Z366 71),(R (R Z7595 u28 28) u52 52),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1736,Z3647,(R Z5250 u45 45)⟩,⟨Z629,(R (R Z1975 u110 110) u118 118),(R (R Z4299 u53 53) u90 90),(R (R Z5510 u29 29) u96 96)⟩,⟨Z879,(R (R Z2345 u110 110) u125 125),(R (R Z4836 u96 96) u124 124),(R (R Z5736 u112 112) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z7072 u28 28),Z247,Z247⟩,Z1375,Z3352,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨Z452,(R (R Z7844 u52 52) u108 108),Z452,Z452⟩,(R u107 Z1793 107),Z3829,(R Z5305 u124 124)⟩,⟨(R (R Z678 u30 30) u46 46),(R u56 Z2038 56),(R (R Z4455 u53 53) u96 96),(R (R Z5543 u29 29) u45 45)⟩,⟨(R Z968 u84 84),(R u121 Z2544 121),(R (R Z4907 u29 29) u84 84),(R (R (R Z5833 u45 45) u53 53) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u61 Z6503 61),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1102 u30 30) u54 54),(R Z2665 u123 123),(R (R Z4948 u53 53) u90 90)⟩,⟨⟨(R u7 Z317 7),(R Z7401 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1590,Z3469,(R (R Z5150 u84 84) u112 112)⟩,⟨(R u107 Z529 107),Z1854,(R Z4067 u29 29),(R (R Z5361 u90 90) u124 124)⟩,⟨Z758,Z2151,(R (R Z4715 u53 53) u124 124),(R (R Z5613 u53 53) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6786,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1165 71),(R u127 Z2868 127),Z4992⟩,⟨⟨(R u7 Z335 7),Z7514,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1700 65),Z3572,(R (R Z5201 u90 90) u112 112)⟩,⟨Z578,Z1921,(R Z4231 u114 114),(R (R (R Z5401 u90 90) u112 112) u124 124)⟩,⟨(R u65 Z847 65),Z2255,(R Z4782 u124 124),(R (R Z5683 u45 45) u53 53)⟩⟩,⟨⟨⟨Z164,(R Z6843 u28 28),Z164,Z164⟩,(R u121 Z1279 121),(R u128 (R u127 Z3247 127) 128),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R u1 Z389 1),(R Z7690 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1749,Z3708,(R Z5269 u45 45)⟩,⟨Z638,(R u7 Z1987 7),(R Z4379 u29 29),(R Z5521 u29 29)⟩,⟨Z884,(R u107 Z2438 107),(R Z4847 u124 124),(R (R Z5764 u45 45) u53 53)⟩⟩,⟨⟨⟨Z269,Z7121,Z269,Z269⟩,(R Z1393 u123 123),Z3375,(R Z5097 u84 84)⟩,⟨Z470,(R u107 Z1808 107),Z3858,(R (R Z5328 u29 29) u90 90)⟩,⟨(R (R Z702 u94 94) u110 110),(R u56 Z2050 56),Z4515,(R (R Z5549 u29 29) u124 124)⟩,⟨Z982,(R u121 Z2551 121),(R (R Z4913 u45 45) u84 84),(R (R (R Z5848 u53 53) u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13516 ok13516)
