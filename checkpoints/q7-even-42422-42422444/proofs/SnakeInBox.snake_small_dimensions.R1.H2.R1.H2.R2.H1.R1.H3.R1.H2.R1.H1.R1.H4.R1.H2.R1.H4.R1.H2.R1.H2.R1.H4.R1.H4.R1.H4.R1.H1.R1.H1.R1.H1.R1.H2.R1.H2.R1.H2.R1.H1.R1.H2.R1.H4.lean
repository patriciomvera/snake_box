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
private def s12812 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7305793448880598712356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737416605737) (lf 3211543) (lf 16644522104)) (node (lf 1187975) (lf 106115691323553) (lf 3219847) (lf 7453151213295266594824)) (node (lf 1253401) (lf 6510223433) (lf 702645107706527768) (lf 666609716570521612)) (node (lf 53330676293661) (lf 123709957996704) (lf 119858981683240) (lf 720658409657204758))) (node (node (node (lf 1409392645) (lf 891803991590617126) (lf 1409392645) (lf 1409392645)) (lf 20669964308) (lf 3391789) (lf 14631370824)) (node (lf 3288473613) (lf 97926090784102505085681668) (lf 1116976279532273688) (lf 7305604282303086018568)) (node (lf 6789122479188201341064) (lf 186922681532436) (lf 1008889885857513496) (lf 7674593209172499939340)) (node (lf 11476983971) (lf 131407277777095) (lf 954863182198259756) (lf 7674728322658879438870))) (node (node (node (lf 581639) (lf 107764488273988) (lf 581639) (lf 581639)) (lf 136901614297241) (lf 3195205) (lf 81373255860236)) (node (lf 14027202705) (lf 48933703852101) (lf 425995) (lf 7305658325498614562824)) (node (lf 1286173) (lf 66526963769429) (lf 1035947771264024600) (lf 7010438369321756573716)) (node (lf 1035927981531652230) (lf 15168323762) (lf 1008922871206674476) (lf 7305658338692754096160))) (node (node (node (lf 1155211) (lf 127556637098054) (lf 1155211) (lf 1155211)) (lf 106115691405471) (lf 3457383) (lf 5682227753418909384712)) (node (lf 46732801155093) (lf 1495239061920104460) (lf 1035937874518523976) (lf 7305766411889671651336)) (node (lf 4228128799) (lf 15101321423) (lf 7822239228152575868956) (lf 7305658332095684329492)) (node (lf 1351106279510458404) (lf 3449251) (lf 622644) (lf 936836689329520672)))) (node (node (node (node (lf 1335429) (lf 828759099599880230) (lf 1335429) (lf 1335429)) (lf 105564995960976) (lf 3162395) (lf 8486457142587358347328)) (node (lf 1302667) (lf 5033746499) (lf 100064618266635) (lf 6051207670890045292552)) (node (lf 18143619768329) (lf 123159329751184) (lf 954846689523728408) (lf 7305586270103599759372)) (node (lf 106113677910173) (lf 1859747) (lf 119859652853800) (lf 738672808166719510))) (node (node (node (lf 10000343173) (lf 792726998811541546) (lf 10000343173) (lf 10000343173)) (lf 170428463505446) (lf 3424565) (lf 1035951066443415628)) (node (lf 3288604689) (lf 954873085387358340) (lf 9060122664) (lf 828750301493461000)) (node (lf 1269787) (lf 14295908500) (lf 900803493190074392) (lf 792710506137124876)) (node (lf 15235113123) (lf 16712016103) (lf 1523756) (lf 936831191771381782))) (node (node (node (lf 1630343) (lf 114361558040656) (lf 1630343) (lf 1630343)) (lf 136351858475160) (lf 3539277) (lf 114359276273686)) (node (lf 10134659219) (lf 114912455614661) (lf 1008906381149601846) (lf 6494019600652427411464)) (node (lf 18143888187405) (lf 66526426865689) (lf 85765396955164) (lf 693635712381304852)) (node (lf 26940786647049) (lf 25233924184) (lf 123159932829740) (lf 7305703374689027883040))) (node (node (lf 1155085) (lf 12953575583) (lf 3457393) (lf 6272523563778688778248)) (node (lf 702645114753925252) (lf 14027448519) (lf 1008922873824018516) (lf 882780299661443080)) (node (lf 10805829787) (lf 1827023) (lf 109961632350236) (lf 101165002588180)) (node (lf 11879702699) (lf 3227913) (lf 15033172020) (lf 747687704002871332)))) (node (node (node (node (lf 1597575) (lf 1044931881713664038) (lf 1597575) (lf 1597575)) (lf 12886352016) (lf 3522845) (lf 14631305280)) (node (lf 1695879) (lf 15235326147) (lf 819738704125280280) (lf 7010438362724686807048)) (node (lf 48930482233365) (lf 14698586323) (lf 1116976278524985368) (lf 7674539165976971395084)) (node (lf 123708011454621) (lf 15638225093) (lf 123151745384488) (lf 7305703369191469744150))) (node (node (node (lf 11074117765) (lf 7674728336952530599984) (lf 11074117765) (lf 11074117765)) (lf 105015777091735) (lf 3359031) (lf 123159530176596)) (node (lf 10805715085) (lf 8486430125394151096454) (lf 109960223064104) (lf 6272631650169745866760)) (node (lf 120407194837147) (lf 14967005335) (lf 981884784525885464) (lf 7674737324360576057356)) (node (lf 11074289796) (lf 1957999) (lf 119859652853804) (lf 720660608680460314))) (node (node (node (lf 7379382255801213173892) (lf 891817185730150462) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 105015911211163) (lf 3318163) (lf 114360350015526)) (node (lf 10403111059) (lf 936859236700815496) (lf 136351925198968) (lf 7305703361494888349704)) (node (lf 88521223397517) (lf 122060489244874) (lf 102265050726428) (lf 7305631310497920057364)) (node (lf 10994466657705893576714) (lf 1949918) (lf 1117015860944044076) (lf 936849888300892192))) (node (node (lf 86321394720901) (lf 1581121) (lf 3375481) (lf 5682263782215928414216)) (node (lf 954848892909928580) (lf 14966972619) (lf 1117009264881107028) (lf 909801897425715208)) (node (lf 12819095707) (lf 1585320401457315920) (lf 136349911810076) (lf 7674728321559367811092)) (node (lf 11745452199) (lf 3293453) (lf 900819986133090358) (lf 7231916400593078714404)))) (node (node (node (node (lf 1597603) (lf 7305793449980110340134) (lf 1597603) (lf 1597603)) (lf 12550824099) (lf 3162407) (lf 1035937872303718472)) (node (lf 7600842271574581133446) (lf 1613893) (lf 954846692946640920) (lf 5903651732698609958920)) (node (lf 101715094462613) (lf 14698569875) (lf 900803493190008856) (lf 7305631306099873546252)) (node (lf 8265006124671624741008) (lf 1892455) (lf 16643981352) (lf 936849887629803542))) (node (node (node (lf 1105927) (lf 1044943977012838448) (lf 1105927) (lf 1105927)) (lf 855785096552431766) (lf 3473729) (lf 16644784248)) (node (lf 11879456905) (lf 40136939708425) (lf 126452897726504) (lf 738665111585325064)) (node (lf 120409073868947) (lf 14094483606) (lf 1035911484024651800) (lf 6051207677487115059220)) (node (lf 88859811084653856798556166) (lf 202317522141232) (lf 954873077803057196) (lf 6125057710773940551712))) (node (node (node (lf 106507) (lf 891820484265033796) (lf 106507) (lf 106507)) (lf 102816283967642) (lf 3490145) (lf 11811881008)) (node (lf 14161240211) (lf 44535388921925) (lf 1116998269764829248) (lf 882806691161735176)) (node (lf 86321998758028) (lf 999919527894007962) (lf 819740897712701468) (lf 6493992585651732906004)) (node (lf 26941055131685) (lf 3162371) (lf 954868679756480564) (lf 7674728328156437577760))) (node (node (lf 85771370446980) (lf 1441187619047604256) (lf 3473785) (lf 6493920521460625080328)) (node (lf 10256524826167014998022) (lf 1712209) (lf 1035951068658057312) (lf 7231790286609372577804)) (node (lf 14966841503) (lf 1585320401054597152) (lf 123151745122344) (lf 936830092259754004)) (node (lf 16040452263) (lf 3178773) (lf 954868686601748544) (lf 1044931881579446308))))) (node (node (node (node (node (lf 1106053) (lf 7674737337554715590692) (lf 1106053) (lf 1106053)) (lf 3288703017) (lf 3227927) (lf 981894682815037504)) (node (lf 1302673) (lf 106115288670369) (lf 3416479) (lf 7674512142180183867400)) (node (lf 18143619768341) (lf 101553310987325458780586000) (lf 6715317487938654404632) (lf 6051207673089068548108)) (node (lf 53330676293657) (lf 15101198496) (lf 14631256104) (lf 1044923084546768918))) (node (node (node (lf 4630618117) (lf 1044943976341749798) (lf 4630618117) (lf 4630618117)) (lf 169328347742228) (lf 3440941) (lf 8486511190180933402696)) (node (lf 5435957261) (lf 14295802051) (lf 85770967089180) (lf 6051252706886319079432)) (node (lf 720660063086346376) (lf 1531272257522401300) (lf 10200907800) (lf 765688908372852748)) (node (lf 12013854883) (lf 131407143526599) (lf 1008906378532012076) (lf 882787996242837526))) (node (node (node (lf 1122439) (lf 936857586492899398) (lf 1122439) (lf 1122439)) (lf 136902151184537) (lf 3211591) (lf 84671790792716)) (node (lf 1543675923) (lf 44535120437257) (lf 1138740) (lf 7674593206973476683784)) (node (lf 18143888236565) (lf 53332287332377) (lf 14630977560) (lf 675621313871790100)) (node (lf 26940786663461) (lf 25233924184) (lf 1035944469373550636) (lf 747685504979615776))) (node (node (node (lf 1269899) (lf 999913472794493008) (lf 1269899) (lf 1269899)) (lf 12953575611) (lf 3285391) (lf 5903588682303826657288)) (node (lf 46732801187861) (lf 5436465223) (lf 13422878792) (lf 855758701897170952)) (node (lf 2080595991) (lf 1843423) (lf 119859250954268) (lf 7674593213570546450452)) (node (lf 3288719403) (lf 3482023) (lf 1035944469373550644) (lf 127554086961184)))) (node (node (node (node (lf 1597573) (lf 7305703377987562766374) (lf 1597573) (lf 1597573)) (lf 12886352046) (lf 3195163) (lf 9150539929242110165056)) (node (lf 1695883) (lf 13356277955) (lf 702645113813434392) (lf 6124994647185017716744)) (node (lf 48930482233367) (lf 1008921229322158224) (lf 119856968302616) (lf 7674521151578461880332)) (node (lf 106113677893785) (lf 15504007363) (lf 1008911876090232872) (lf 747680007421476886))) (node (node (node (lf 11074084997) (lf 936842186887659562) (lf 11074084997) (lf 11074084997)) (lf 170427993604118) (lf 3473717) (lf 15033172044)) (node (lf 5436088337) (lf 12027628456416746422278) (lf 100064618266664) (lf 7305631303900850290696)) (node (lf 10404098780955983101962) (lf 117112082825364) (lf 1035911484024455192) (lf 7674701295563557027852)) (node (lf 8338730055520019054755) (lf 15638257865) (lf 136351925076012) (lf 127553415872534))) (node (node (node (lf 40134926082057) (lf 127557308973136) (lf 40134926082057) (lf 40134926082057)) (lf 1116998273120780440) (lf 3244369) (lf 114359544709146)) (node (lf 10403094675) (lf 128106595147973) (lf 116560715898964) (lf 7305676339897124077576)) (node (lf 1279039888305635340) (lf 66526963769417) (lf 954848888546983964) (lf 6051252713483388846100)) (node (lf 1333091880732508196) (lf 2040040) (lf 1785900) (lf 7674638256163890004000))) (node (node (lf 80999653353768227677749252) (lf 12819325111) (lf 3482023) (lf 6493884492663606050824)) (node (lf 7822122132367603810436) (lf 14966989007) (lf 1035944471588290644) (lf 7674737322161552801800)) (node (lf 10805829783) (lf 1826975) (lf 8486457122796149047324) (lf 855765298966937620)) (node (lf 11879702695) (lf 3178765) (lf 16643981364) (lf 1044926384021225508)))) (node (node (node (node (lf 1335435) (lf 891813892429758502) (lf 1335435) (lf 1335435)) (lf 12550856883) (lf 3178785) (lf 8486511185782886891584)) (node (lf 1433759) (lf 13624729795) (lf 102264783036440) (lf 7305586267904576503816)) (node (lf 48929945329673) (lf 1794259) (lf 83566373732376) (lf 693631314334793740)) (node (lf 123708011454617) (lf 1908933) (lf 14227767336) (lf 7674638250666331865110))) (node (node (node (lf 13221601413) (lf 882802289893998640) (lf 13221601413) (lf 13221601413)) (lf 105015642841239) (lf 3309887) (lf 136353669906516)) (node (lf 11879456909) (lf 1646665) (lf 116557292929064) (lf 6493992579054663139336)) (node (lf 102814874558611) (lf 14161600663) (lf 12483493912) (lf 891789697939456012)) (node (lf 56628540153895) (lf 131407076245678) (lf 1008911876090232876) (lf 6125057707475405668378))) (node (node (node (lf 900799099506311300) (lf 1044943977952362558) (lf 900799099506311300) (lf 900799099506311300)) (lf 104466155454634) (lf 3408225) (lf 12349472816)) (node (lf 12013723795) (lf 1044949476249747592) (lf 900825487650652224) (lf 7674638242969750470664)) (node (lf 720662262378037388) (lf 122060489244826) (lf 900805692213264412) (lf 720657310145576980)) (node (lf 837765199679471754) (lf 1949886) (lf 16643981356) (lf 101165807894560))) (node (node (lf 702640716170477700) (lf 35738356162593) (lf 3408249) (lf 5903624711100845686792)) (node (lf 954848893111279748) (lf 14966972615) (lf 1785867) (lf 936823495189987336)) (node (lf 14966579355) (lf 1585320401457315872) (lf 109955994976296) (lf 882786896731209748)) (node (lf 12819226795) (lf 3162383) (lf 981901279213813814) (lf 7305703376888051138596)))) (node (node (node (node (lf 7158066364012550996100) (lf 7674728331454972461094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550824083) (lf 3424553) (lf 8486457146985404858440)) (node (lf 1187857) (lf 42336097181763) (lf 119856969080856) (lf 6051225685288554807304)) (node (lf 101715631349911) (lf 1744981) (lf 83567984345112) (lf 7674566187574735667212)) (node (lf 1335331) (lf 61029808136231) (lf 109955995041836) (lf 101165136805910))) (node (node (node (lf 73735) (lf 936845485422542896) (lf 73735) (lf 73735)) (lf 855784546461073558) (lf 3506497) (lf 126458870415456)) (node (lf 14026940553) (lf 48933703852103) (lf 136348502523944) (lf 1044925282630533128)) (node (lf 8043492070650799079562) (lf 14899789974) (lf 8486457120597125791768) (lf 6124994653782087483412)) (node (lf 127005875298467) (lf 24696717360) (lf 116553870311468) (lf 6493992592248802672672))) (node (node (node (lf 221195) (lf 936856480538820676) (lf 221195) (lf 221195)) (lf 1564735) (lf 3514795) (lf 114361960628286)) (node (lf 1220629) (lf 44535388921869) (lf 954873081225707592) (lf 891813890416492552)) (node (lf 87971467526284) (lf 1826911) (lf 900805692213329948) (lf 738671708655091732)) (node (lf 26941055131661) (lf 3195139) (lf 119859652853812) (lf 882793493800976416))) (node (node (lf 253969) (lf 175926222913568) (lf 3506553) (lf 828743704423596040)) (node (lf 12282175639) (lf 53331750395977) (lf 15033491552) (lf 7305577262904345001996)) (node (lf 1318945) (lf 123710025113761) (lf 126450682658856) (lf 828750302432985110)) (node (lf 16040583343) (lf 3195157) (lf 119859653853248) (lf 891813892295540772))))) (node (node (node (node (node (lf 1138821) (lf 891802892078989348) (lf 1138821) (lf 1138821)) (lf 4362477613) (lf 3277079) (lf 109964048269376)) (node (lf 1433745) (lf 106115624206496) (lf 3383707) (lf 666607517547266056)) (node (lf 13745439023113) (lf 123159329751240) (lf 7379400274593406222360) (lf 6272568601973985820684)) (node (lf 87045020344130017658339344) (lf 1892579) (lf 1523752) (lf 6272631657866327261206))) (node (node (node (lf 2483200005) (lf 936839987864404006) (lf 2483200005) (lf 2483200005)) (lf 1499191) (lf 3375413) (lf 123158724870216)) (node (lf 2214731785) (lf 14295834821) (lf 954848891969896476) (lf 6125039683181291503624)) (node (lf 828746454143238280) (lf 117112149942421) (lf 1116976278525018136) (lf 828759097855049740)) (node (lf 15235080355) (lf 1044962122311188646) (lf 109963645616172) (lf 7674737329858134196246))) (node (node (node (lf 1237127) (lf 108863999901766) (lf 1237127) (lf 1237127)) (lf 105565532897432) (lf 3227975) (lf 114359142055956)) (node (lf 1812111379) (lf 48933166948361) (lf 900819990092513334) (lf 747672310840082440)) (node (lf 18143888236557) (lf 66526426865737) (lf 8486511163792654336024) (lf 7231817312605183361044)) (node (lf 22542605918217) (lf 3080313) (lf 14227767340) (lf 828759099197227040))) (node (node (node (lf 1400971) (lf 127557308186704) (lf 1400971) (lf 1400971)) (lf 12953575607) (lf 3375473) (lf 6051162634893771505672)) (node (lf 83418980732527781374738436) (lf 5302214727) (lf 13422911560) (lf 7305793433487435923464)) (node (lf 4228112407) (lf 1827035) (lf 981890282352541724) (lf 747678907909849108)) (node (lf 3288719399) (lf 3178761) (lf 14227767348) (lf 828753601907441700)))) (node (node (node (node (lf 1204359) (lf 7674638259462424887334) (lf 1204359) (lf 1204359)) (lf 11879694480) (lf 3473693) (lf 1008926176184107072)) (node (lf 1302663) (lf 13624713411) (lf 83571943735320) (lf 6493929528659879837704)) (node (lf 48929945346057) (lf 123159329702032) (lf 1008889885857480728) (lf 7231817308207136849932)) (node (lf 123705863938201) (lf 15504007331) (lf 1035933474257109032) (lf 6494019608349008805910))) (node (node (node (lf 13221568645) (lf 936849889374634032) (lf 13221568645) (lf 13221568645)) (lf 105015777091763) (lf 3506485) (lf 1035947775290556500)) (node (lf 5436219409) (lf 13893165251) (lf 12483354664) (lf 7674566185375712411656)) (node (lf 10404098780955983101962) (lf 14295793812) (lf 819738700165857304) (lf 7674728317161321299980)) (node (lf 1351717) (lf 136904835915977) (lf 900825483422728236) (lf 7231844337501482516506))) (node (node (node (lf 79790579942186610048679940) (lf 7305793463174249873470) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 136352328261784) (lf 3391829) (lf 96768029491236)) (node (lf 12013707411) (lf 128106595131529) (lf 14631256203) (lf 828759097586614280)) (node (lf 1279038238836817932) (lf 53332287234073) (lf 10469310492) (lf 828750302298767380)) (node (lf 1333091880732491784) (lf 2039992) (lf 136354072559660) (lf 792721501253402656))) (node (node (lf 81000833945388945089052676) (lf 12819325103) (lf 3539313) (lf 7305541231908302716936)) (node (lf 954848893111279762) (lf 16040730831) (lf 14227767307) (lf 891787498916200456)) (node (lf 12819112095) (lf 1843297) (lf 1008926173768187932) (lf 7305793440084505690132)) (node (lf 12819243183) (lf 3195149) (lf 7822284278442500816950) (lf 765702102512386084)))) (node (node (node (node (lf 1335443) (lf 936849888703545382) (lf 1335443) (lf 1335443)) (lf 12282388643) (lf 3211553) (lf 123158187999296)) (node (lf 1695903) (lf 14161600707) (lf 900803497418096664) (lf 7674521149379438624776)) (node (lf 48930482233353) (lf 1728707) (lf 819738698689380376) (lf 6493974566855176880140)) (node (lf 8264866511433774596240) (lf 1908901) (lf 123159932829736) (lf 792716003695263766))) (node (node (node (lf 11074183301) (lf 7674737344151785357360) (lf 11074183301) (lf 11074183301)) (lf 855785096552530086) (lf 3408193) (lf 15034171488)) (node (lf 14026940557) (lf 44535120453701) (lf 14630838312) (lf 828752500516749320)) (node (lf 120407060603027) (lf 14899888326) (lf 981890282084106264) (lf 936825694213242892)) (node (lf 30239724199971) (lf 24696963152) (lf 1035933474257109036) (lf 6493992588950267789338))) (node (node (node (lf 900803497552822404) (lf 936853182003937342) (lf 900803497552822404) (lf 900803497552822404)) (lf 104466155454618) (lf 3440993) (lf 107763951239216)) (node (lf 14161207443) (lf 981897982089117834) (lf 119859653435456) (lf 792708307113869320)) (node (lf 87971467575444) (lf 122060489179290) (lf 954848888547016732) (lf 1044923084412551188)) (node (lf 95668988559498) (lf 1818814) (lf 954863182198259764) (lf 7305766425083811184672))) (node (node (lf 79174300680324) (lf 175926223028272) (lf 3424633) (lf 6051198663690790535176)) (node (lf 1237015) (lf 16040714439) (lf 1785995) (lf 1044949471886704648)) (node (lf 12819095703) (lf 1585320401457250336) (lf 116553870049320) (lf 891794095985967124)) (node (lf 16040452267) (lf 3244303) (lf 1008926175513018422) (lf 7674638258362913259556)))) (node (node (node (node (lf 1409359877) (lf 882796792335859750) (lf 1409359877) (lf 1409359877)) (lf 837769598262853778) (lf 3457321) (lf 116561655005256)) (node (lf 1140957193) (lf 46734143692867) (lf 1008889888475185176) (lf 6125012661583527231496)) (node (lf 101715094462601) (lf 48933972254741) (lf 954846689523761176) (lf 720652912099065868)) (node (lf 2617548835) (lf 196819964190758) (lf 116553870114860) (lf 855766398478565398))) (node (node (node (lf 188423) (lf 127555160703024) (lf 188423) (lf 188423)) (lf 106115288719513) (lf 3522881) (lf 136354475212896)) (node (lf 11879587985) (lf 44535120453641) (lf 116557292929076) (lf 828753600028393480)) (node (lf 8043618172539944263818) (lf 122059885166742) (lf 116558433779736) (lf 6493929535256949604372)) (node (lf 1035923583015338118) (lf 1859795) (lf 123151745384492) (lf 738678305724858400))) (node (node (node (lf 352267) (lf 936857580050448454) (lf 352267) (lf 352267)) (lf 11732417495893667069982) (lf 3539297) (lf 13959364688)) (node (lf 29139004497941) (lf 42336231399437) (lf 119860190306376) (lf 936849886690279432)) (node (lf 2214846491) (lf 15101321435) (lf 1035913683047710748) (lf 6494001592850987663380)) (node (lf 24741897609229) (lf 3252619) (lf 12885426228) (lf 7674737335355692335136))) (node (node (lf 81605370723245044590002182) (lf 106115691389105) (lf 3539321) (lf 7010429355525432049672)) (node (lf 12282159251) (lf 5436448841) (lf 15033171979) (lf 7453151215494289850380)) (node (lf 35736342732825) (lf 15101313232) (lf 136347495268392) (lf 7305631311597431685142)) (node (lf 1450033) (lf 3227925) (lf 13423296584) (lf 936849888569327652))))) (node (node (node (node (node (lf 1204357) (lf 936838888352776228) (lf 1204357) (lf 1204357)) (lf 4362477609) (lf 3293463) (lf 119859652952128)) (node (lf 1695889) (lf 4765294659) (lf 83571943604235) (lf 5903633718300100444168)) (node (lf 48929945346069) (lf 114912791167120) (lf 8486204919017992585240) (lf 6493929530858903093260)) (node (lf 87046200935750735069642768) (lf 1859779) (lf 954868679756480552) (lf 6493992586751244533782))) (node (node (node (lf 9463472261) (lf 127554489614374) (lf 9463472261) (lf 9463472261)) (lf 34638307581975) (lf 3391797) (lf 1785932)) (node (lf 3288473609) (lf 14295801989) (lf 10469212171) (lf 6493974564656153624584)) (node (lf 828750302635278472) (lf 14295908548) (lf 819738698689445912) (lf 7674638245168773726220)) (node (lf 12013887651) (lf 1071983720075411622) (lf 116560715481132) (lf 891795195497594902))) (node (node (node (lf 1368199) (lf 111063023157322) (lf 1368199) (lf 1368199)) (lf 136352328261814) (lf 3457357) (lf 9932832788)) (node (lf 1812127763) (lf 48933703852041) (lf 954863185621057590) (lf 1044926382142177288)) (node (lf 15944730714125) (lf 48933972287513) (lf 123155503644696) (lf 7305604288900155785236)) (node (lf 26940786663433) (lf 25233924184) (lf 1117009263874179116) (lf 7231916398394055458848))) (node (node (node (lf 1663115) (lf 1071971067906162768) (lf 1663115) (lf 1663115)) (lf 12953575599) (lf 3408241) (lf 6124949611188743929864)) (node (lf 117108525703317) (lf 14027448523) (lf 622603) (lf 7674728314962298044424)) (node (lf 6375596055) (lf 14967070879) (lf 7822320292945868685340) (lf 792714904183635988)) (node (lf 4228243495) (lf 3211529) (lf 1785908) (lf 7305658340891777351716)))) (node (node (node (node (lf 1335431) (lf 792724799788285990) (lf 1335431) (lf 1335431)) (lf 105564995960976) (lf 3490077) (lf 1035947773948379200)) (node (lf 1433735) (lf 14161584323) (lf 83571943833624) (lf 828744803935240200)) (node (lf 18143619751945) (lf 1745107) (lf 10200875032) (lf 7305604284502109274124)) (node (lf 106113677893777) (lf 1908963) (lf 116553870311464) (lf 7231916392896497319958))) (node (node (node (lf 10000375941) (lf 7305793455477668479024) (lf 10000375941) (lf 10000375941)) (lf 101717107957911) (lf 3522869) (lf 14631469140)) (node (lf 9731940489) (lf 15503843527) (lf 105562176487464) (lf 720650713075810312)) (node (lf 102815008792731) (lf 14967005383) (lf 7822239225953552613400) (lf 882782498684698636)) (node (lf 29140078370853) (lf 16712016073) (lf 954868679756480556) (lf 7305631313796454940698))) (node (node (node (lf 684626317392527492) (lf 7674737351848366751806) (lf 684626317392527492) (lf 684626317392527492)) (lf 105015911276699) (lf 3490133) (lf 96768163708966)) (node (lf 14161191059) (lf 128107132035209) (lf 1523723) (lf 7231916385199915925512)) (node (lf 1279039888305586188) (lf 66526963769369) (lf 85765396987932) (lf 7231844334202947633172)) (node (lf 1400875) (lf 16040845503) (lf 15033172012) (lf 891813892027105312))) (node (node (lf 81000834017446539126980612) (lf 7084410014100092207262) (lf 3252619) (lf 5534689829625983565832)) (node (lf 954846693886673028) (lf 13893198023) (lf 14228217940) (lf 1044943974328483848)) (node (lf 10671579287) (lf 53332287299617) (lf 14631010332) (lf 7453367392674450538516)) (node (lf 16040468655) (lf 3244301) (lf 8265006136212335362102) (lf 828759099465662500)))) (node (node (node (node (lf 1597587) (lf 101166210547750) (lf 1597587) (lf 1597587)) (lf 12282388627) (lf 3244321) (lf 136352327729216)) (node (lf 1695919) (lf 15235342531) (lf 83571944030232) (lf 675614716802023432)) (node (lf 88520954929301) (lf 1728659) (lf 864774695634173976) (lf 7231844329804901122060)) (node (lf 8265006124671624773776) (lf 15637979301) (lf 1785896) (lf 891813891356016662))) (node (node (node (lf 13221666949) (lf 891809489148756016) (lf 13221666949) (lf 13221666949)) (lf 855785096552530070) (lf 3440961) (lf 1117015867520909408)) (node (lf 10805715081) (lf 48933166964805) (lf 123154362794024) (lf 7305649318299359805448)) (node (lf 120409073885339) (lf 14899888278) (lf 7822320290746845429784) (lf 5903633724897170210836)) (node (lf 88858040197222780681601030) (lf 24696963120) (lf 1116998268757737516) (lf 936833390794637338))) (node (node (node (lf 900803498022609030) (lf 7674737355146901635140) (lf 900803498022609030) (lf 900803498022609030)) (lf 104466155389082) (lf 3473761) (lf 114361021104176)) (node (lf 12013756563) (lf 113263322349706) (lf 12885426187) (lf 1044931879700398088)) (node (lf 87971467575436) (lf 120410617757850) (lf 10469343260) (lf 6125057704176870785044)) (node (lf 102266058326154) (lf 15973728446) (lf 1523764) (lf 7305793446681575456800))) (node (node (lf 85771571798154) (lf 175926223028256) (lf 3449251) (lf 6124985639985762959368)) (node (lf 84022336846697872777953286) (lf 16040845519) (lf 136354072682616) (lf 127552476348424)) (node (lf 14966579351) (lf 12986944728738332016672) (lf 14630092840) (lf 7674755343157132083220)) (node (lf 12819226791) (lf 3260687) (lf 14631223350) (lf 792723700276658212)))) (node (node (node (node (lf 2483101701) (lf 7674737338654227218470) (lf 2483101701) (lf 2483101701)) (lf 20669964324) (lf 3309867) (lf 1035947774485250120)) (node (lf 2214731789) (lf 46734412161093) (lf 1035911486239457304) (lf 6493947543058389352456)) (node (lf 101715094446217) (lf 186922882998292) (lf 119856968335384) (lf 738667310608580620)) (node (lf 11476967587) (lf 128108608643271) (lf 864791188308672556) (lf 7305793441184017317910))) (node (node (node (lf 319495) (lf 936856486981271620) (lf 319495) (lf 319495)) (lf 136902151184567) (lf 3547567) (lf 96766150443016)) (node (lf 14027071633) (lf 48933166964745) (lf 1105972) (lf 7231871349203642138632)) (node (lf 8043618172539877081226) (lf 53332287332425) (lf 1008926173499752472) (lf 828744804740546580)) (node (lf 1035927981061849222) (lf 1728691) (lf 119860995194924) (lf 6494001599448057430048))) (node (node (node (lf 614411) (lf 1044949476047454278) (lf 614411) (lf 614411)) (lf 106115691405495) (lf 3359079) (lf 5460866824533992112136)) (node (lf 46731190542357) (lf 44535388872717) (lf 1008916276754251848) (lf 101164197281800)) (node (lf 2214846487) (lf 15101321435) (lf 10469408796) (lf 7231871355800711905300)) (node (lf 26941055082509) (lf 3260675) (lf 954873077803057204) (lf 891800693055733792))) (node (node (lf 1187979) (lf 106115691389089) (lf 3187075) (lf 7231790284410349322248)) (node (lf 6715326495144419672198) (lf 6510223437) (lf 1117015861950873696) (lf 7674512144379207122956)) (node (lf 53328528777241) (lf 15101313184) (lf 116553870114856) (lf 7674566193072293806102)) (node (lf 35737416622125) (lf 3162391) (lf 15033909344) (lf 7305766427282834440228))))))
set_option maxRecDepth 524288 in
private def p12812 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf3411f8243009201140068003093e1ea419c83cb061e03bc3bc8105075212423a6c3ad0615127e0488081114a0c2a248c48d093e1242354c74d0d5219ec022804302061a3a354c0450e9a010c354474d8e9a0424087873e8e9b1d34082877a895f12dc0c184ae918709c445e46d783861b5a460c13702a922fe26f84950306134a24fc1b3093d22f60478081041d128e1318284891f128c24748bb808e0114135821304751fbe0e381c50fdd22e626281b309c122de0e3848c874b0124023838507491fee02480430db607143fd44b9875212e245ac09101020c2a44fc047008a099411c4051850e0adc0204027804e02bc02843a381160ac20f1c2f5056101760f1805c846709fc129411786c6109423788970e3a227c1be811704660c3c19a832707460b22252c0450086064c091448f89161264071848e894722d425180e1094922d606f80dd097922ce18783c0805300a402a48b184ca0f52457c31306a2084419e407982ae05540178074806700cc03c489f861e227a1aac47d0785019e033806306be0d520d8c06700c606c243ac875021a089c3b248758cfa04343b5406180c2018c0ab41b186220d5a002c005002606c238ec36306fd133643a822086b3051c38e41a980ce018c266831306ca0d620d3c1a703520f020b6c16d013122a60f4820c8df3011445442db85b60b6437c424b9156092a456c3b707c611e2455c245079922a6024833a914f0bd41e84035806a03ba44fc363066d0f7601e83dc84230bbc44f417182e209440f9826e83a709440e9420b84220214105443788ea10da079c25f0426094a076c0f3000e03b2452c3af0795228e18883269143090c1e6489f85260ac244ec0b500e9226e188832886570c3c1954897861e0ca218fc897063d226607d8336912f113c23d83c2912b0e241c3801a91270c441a84891826e0c4c1a9488f83f60f52445c36507a9221e02f805905fe0b8243ec05b00b206040a5440d888e103241bc007036112161ff83ea8907120c41b82c5105d120e15c82bf106512061898350859b00b416640f782ca089c07b406f8146008c16f806e87470e8c1e0447f86c60df214bc22f052b0a5c14a83c083db07b413e847e85d30ba41584419861e0c9a01fc19d003e106401f447f8182083a0f7c1ef07a511be1b183d482ef05dc07f43f587fe0fd2235c17904dd118e0f68179111510560c3806d07da1052230c3fd07dd116e1fd80e4881321f40c3405d83b60172202c36f030d000643d840500010fc6058830681f303e41f2429188120fe2007c00f0361057613781fb07a104b606480fe819f033c1e040c7818e057409683ea81f30ffc07c405d80d60fc402e428f85220a3c1e0443f806201d2212c36307a110261ff887a873f10c4212412d881204b2155c049073d06de0af888e81f3057c07c404d858e118a01dc03b009900fe01f81b680df0164037412d80b604b2035c05900d5010602082aa837300fc0dc40f7807a03da036c05900d91086241842087fb11bc1fe407d88fe01f21ecc47f07b110f621f843c885f10fc2174411887e104222cc45b08b1113e22d844e881f116c207445f88d61182223c46b088d1106242845e87b712041ed43df89021102000c3df00010f6e1ed800087b30f64000412b814a00ec09540c582ba0312027c0af004e013a0f8c06503e1074e03281d280f3018403c407580c201d216bc06705ad06fe02381be837b011c0de41c1808e07020eac06503a9075e03281d68563012415840ff808a03fa028c04300a1015e021805680e70184039407780c201da029c04300a5036603180d88277018c09d48778232221a0e8c04502d6046c07f412b83a2013208bc16b008a045c43b40c580b603140a1812a88d3029c2344451801a005c158443388a210ca204c47f0811223e061810301ed15460a38550911b010c0158052911703041758098911309cc0c2446d88da10fc21e827a812f021c04b820c81f300ec08480f8883f020c049820c87e7042420f407d87e601f200fc03b038a007c0264887819221fa442c031033e06c20e8c87d0309017602e81d08837080413d43e187c2106a20fc03b014a057c0c280f70806105a1f8c41f08a20fc220ec42b08d61072441c20704e91136241844c91030644142487f808a05d411880fe90fb105c1f4c46f07d111a601f81c708d121ee01e80f890f3087c43ac875078911a600e804c87db12041f6444588de11121fbc3f700f9100e237840287ef0fdc20280f687ff11fc1ff441988d21062209c47f0831013e021804e8817120420543f58826061a09ec06302790f7603e83f507ba100c07c4877819203fa234c47f07c90fee24083fa80ab010c02a43e387c611a211bc00b003206c209fc063027d069611e80fb042a08da0d1c1a3034a0f0243ac473084f120c2134873847e0f32218c485086121c618780e7065110a6214827707c30f8421b486f83220e0a23bc25504ae08640ea447588ee10a20e9c1f303a507c60f881d488ab0f0c1b8830d88ea11dc22a4305860a021c18646ef84c60952231c2bb0ddd10162318404873f0ac41cf83c08117022c048801a90db0ef419b486b810202340cb42cd80860b3402942e7817a0a0c10742d580ce0a3416a42c985d20124164828b05610b5617382d4878f0d3c1e340d981b204ea434c2050775) (ReplayFast.packedGroup 6 0x11434981070186058c43d840107f601ec336814101ca009412886b68523048c44b849884a3020421f407b808601240228693018601ec35081630522198a03dc0210086012402286930186011c360808f011a003409d813f028203941fc83fd07fe0fbc07b887b0dc201ec0af825100d61aac36581db05ce1b421a5c049008a226c19d835d009a13a41a584f08cc700840a380e4882b052420a43ad8042027c1d644098212102401d466184fa22f227cc2bf056e1b6214cc29909930d6c37c444d8092113426482bf057a2122264c845058e210a262c043098a132415d86f4898b0afc26244c980861bda262c2bd10c912c60488081060d12be0fe81c7098d113602480430db61b7c15d86dc85330a641a2c3630df10c8e008800305510a66248844d0962013427f82b30122020402184e9068a12bc14c86e9056a132214cc4b1009a13fc274834505320c8c1e444af8962013427f84e9068a1134159809101020af426284af0122020402383970616209425bc4b7100d131615c82bd05660244040830b10b51136258804d09fe0acc04880810092010c226849109d20d14376885905861312226c4b1089a124417c804d09fe012402184e9068a13e425c444d8962024404082b3061601240238043103e1134375465f844e213a27cc6ed089b11341cb84b709f112e60248047104212e440f44f9900a0b1c401444d90be0b1c430432388e6113419144b7838a12da258c36d0961132618586f2896312c4159809101020c2c26444eb877a0ce226dc6d70d8d1326180804d0086132437944b3811e020410644b1860212cc15f845509660afc15c84b106020acc02680910102011c185882510b60e5c40381c5097512ce18082b3009a12cc264c34b067e124427844b38122020402484c489630c0425884b2898b0c2c42e44b38566024404080490616217a258c2bf06020acc0488081095f0c2c43244ab90860ae441f44a9856622d21d6c1490759127e24f87af028e1c6224fc14902861c3a24ac049008a1df4082875088c31184339865f028a19c2230c4610cc6051c34c44618292050c33043ad80da1184072420f808a010c354404d879612bc1078873095212ac26d804d075a011c0228043001a000c1d78495098a0f34264849f0f1609fc08284f910e912be25583ad05f2012402186ad0961083e26d84a90956013425783cb0efe02340408199011e127c0e383af117e083c3e644af811a02040cc8045001a000c24684af0f0204143d544a98956136c026808d0102010c1e584a903321abc1d788be8953010c006800309d61234254849101de12cc070868489d721cc02380430f061b12255c4db008601341d68047079a0f2c3f3887309561b1426484eb096d12ae4398049008e011415e87e30f4e208413f87c310a2012c11384aa8fcf023404081990fc61f0c04680810332010c35780450d2e0034001810309f21a123f1c7c30092011415e87a702121f7a3e1c30109391eae27c875289b701341d68049008a0ce418983cd048609041e584db096913ae1d783010961136e024804709b613ac15e84c9104113ae023804309921b1226dc08f0102011c26483af09a6083c103880e809b0124022804d09d60cea026c3ad009a137426d82f90092010c35644dd84820f32026c3ad05f2012402186ad09ba01341d644e1840e09ea026c0490086132402684c503660e9427044c987521e0c18084c889bb0eb417c804900861ab425c8049008a0ce418984dc8d5b0ebc16944c78092011c02186c10fce072440544b98092011c02182bb058e1b021d6c3cd0df20eb43568241098e12e226fc049008a0ce2263c4eb0796131c04780810092011c02184df075e1b0c40f820f057e203410384d289d70d9425a44c78f06131c1d484c9067e124427544c7873206cc264833f0922131a3c1c3a9075e22e225cc3cd0d5a090437c83cb075a0ebc25c47558386071436a439b809201143d4885d044e0e6c42a83cf10cd12e61e58091011e02040248047008a010c107830b0de61ea4412885d1076071c255822710aa0f3c433839b0971136e3c1849109b51ab61d686ad0ea91e0e24e849509220cfc24c47558eaa0f2c248849d09320cfc3bfc3af09291d5602187c3091a023c0408755038e1dfc26f820f10751dfe0478081041e20f23aac047104a137c41346ad811a0eb40408199008a010c00680030f561dfc356810b022213e433746ad8efe0114021800d00061ab434384df020e13e43aa477f808a043408a877f09be1e0a3d5c8c50f561f8426f87e28f57011408487a909be1eaa462c0430f871bcc26f86f68ef7071c08987588e9b1a340838678893f011c02280430d8a1e2c08487c2875b0f34023824307960eb424f84df104913e624880ee89bf0244040877a893f0124022800d00060ce4248831301de126c02380450086127c34581130e75127e0238043021a041c33b43ad87960f3411f8243093e0eb4248c049008a0c3c19c43ad89220eb426d849d09320cfc24a44db89b60d1c1a184de89b713a41a684da892312443a684c9068613ac0d984c6899313240d984f88e9b12dc1a184b2893f0f34021849f0e9a1bca3bdc3af06151d3602280430d2e08fc1218091011e0124006800306720f2c18780ef0d0a1d3424881030d5e09fc1d983d28e9b0244040874c893f)) (q (ReplayFast.packedGroup 6 0x92e0fa83d2847f063c1424213842609ac129423581c60882095c0e3025608820f9c1af043d02f610280bc83e3172c3088627040a0bfc32b41ed87620eda03dc01b043201ea0f5c21907120f020f3c0db113507961c683c083c7096412a81f303a906e606d8220836f00540ea40f3816201ca020c21301e6097c11f8041046906860708504829f01a40a7419d8682038c18f419386820c7a09cc31902720d4a095c12b0859061e14982ef05ad028605083728023004426941678022138a0a8c017001603ba0a5c0e10441050621482208257113c190412181c6060405ec221086e09ea050c30d0791007e054801e803b027c00e405d81420172053c313113101e605e80a680db02d4184405f831a0dfa02dc02100d90166260805f0256111c224841109e6052c253812108ae0d6c273805b00b20bfc1ba817b0282190c03c80b50c95052e02d8059029a036c071889b09d904ae279812b09cd050609b84ce8257221c090c35f09f9017e090805f0256133a02fc4e7094e135c02f84fd110e103443e405f89ce016c02f805906fa0dfc17c817b05c210340a5412b912213ca090c4cf01f3098c1ea40f787520f2a072c26507a502b60f581c0814f0a0c0cb40a5852a0ba2051c27f049502761898365066900e601c83590f6101ee1e0828f00df0e3400d40518742078a020c1a103e100fe068887e80770b0416f802301460b8c1438051088611141ef844b05420d0c1814025850e0b8c03783ef088a0102008c0450022009401d82bf05660af425887a88077011402182b30d2e0aec2588694803f052401d401d80421052008c2990186009406d804700220afc15c82bd020a007c07284c5104a216c00e84a5117a20ec0538469038e07941f283ff08260e5c403803f033a06e40b3839b10c5007600f802500220af415f80e5053200741c1809d00f620ea04ec047104a041445b40398292050c389401f8992009400f803900220afc14c8105057a030c00e80db008e0114021804d0942048c0bd837708ba10f42548825013a1364259883b08d20f941ff80f704ed02760238825050620ec0e384ba8073013427f401f85660244040830b0022009415e82b9057e012402284c510b60cec1ad8455008e20941cb84b680230094021801105760adc07281870dcd004614c802501b60acc0228043003e0274091803905c60b9437986f10922004424c86e9053e125a01cc01f00860a6406d8045013a048c24386af008e1b1400e8039044e1b8c05280430532036c02281230de60c041c1849c814b057c02380430d8a030c0f686d503ca02a41ee4039890e057c02180c3011e020401c80a507ee02a410686d4814b011c02186c503ca079c36a86610dc502760a8847f011a010c14c801d0186007c01281510de60b8c15a86e9013a02040cb8199056621c4191409d808e010c3628039050609fc36a86e303ca02b4113816507ee121c11e848880fb09ec1bc84590875007e021802505320acc04680810202040c35781870dd20ad4379801f0282066200fc0db116a0cb4095401d8532010c00e801f020a041c36f401f804a0114021868f057e1e6a00ec043003a00940c384f90dbd007600e80a5014e027401282bd056612cc416872501f21f1200ec025057a0124023801d01ca12ac40a884b003e0e5c3fe401d889a064c0a883e507fe0f9c14c801d004a0afc06d82b3008e011402180390242121c12887d30f36205c00881b702be030c42382e5051201f2128c299008a0f941ff8025057a1f443cc820982be06d6061887a80fb01f41ed416782ce21ea03ec1b500f9064e01282b9057e2102012c025030f061c14c40118022000c16a889b0551061e15980db0022000c44b82a881f302441f8403b83be01aa012c03b004a01240a880f882c7081413d4151895205061bd86f88257064c0c8848e81f303e416382c510ad03e642c82c310b901ee14188bc8077009414c804900761f3c03d87c9009201143be80c3008e1f0406d8495011e020433087d502ca079c11380f7080e10cc12e8271041101ee14c80250076012406d80470f82071c24a8043008a048c246403b804a012402280e500f604ac01d815f0f4a0b1c3d3403b804a0a640878049008e011401d881f0f4a20d406180f88077009414c810f014a0074024804705860c040c3841707d200ec0b1814108d220641cb8822828301244178397107104ae03d8025014a0a6400e804901b60204023804502820544180812b10261e5c0af840902b610fc3fd412b811e0204095827d041104ae14c802500f6054416180e509720b1c12880c3118604aa128c049008a1e9a095c10f003a01240af83f30256089c0e2884d10a60e5c3ff415180f6039401282990092011c0228843103e1e9406188bd04e209f432f83f2828301ec0128299021e036c022804302a101ee0728299010201240018141029201ec039873080f70a640a08025058e0524024807b0e6503e607c846882c712bc02484c7038a1fca0a8c1230915003e001800e81cb0acc258407b8102000c03940258092010c14c86db004a1bb2036c149013e01b2012c04300920acc0088003004a0c6c18e82a90dc900960218049008a1a4c08380db011a00341a5807b0cda0094350813b02a20a42012c04300920114349810701b60d2c03d866d0102000c03980430092) (q (ReplayFast.packedGroup 6 0xaec15b86e683f707ec11482c505821baa114c857058e1b920fdc1fb10b107de0fb81c0828b099c2f582290bd20bd42f28341063e175c1e1847b08b2179c06d8279028a178213cc2790bba08a42f4817b030223042af42f58bce0bb61b2809d030e224a150c3050cb9099e2f383cb06ca02741b9826705ea0e841d942798bce08f42eb422986c608a2132c8ad078908a61ea84c3097e0c841bf837d07a205b6176816c83f707ec42e41d986be0f420d2c2ed061504c61b3813082f30f6c0ec87048243087414a40fb8672032417040e5813a0dcc0bc88a2814f0f7c07280a704520d0c07d88a1034a0ebc2cd81210aa60db400885a4834b0d0c0d285168453029c1ef83af0b71029e05383410b7e029c1a082290b5e0d9407c85a68453029c1a080e5078a11e423e83e3087a0edc1dd85bf07620dbc1b2827904b60f5a0dec1810541029e1b682650606039410586530b9a029c12340e587be03940de836d04520c241a082658b9a16ac11ec36501f108a6072834107be06f4103857c814f0d9405341bd868603ec0d28207075e15ca0d2c8a1075e16b207dc3af0a3103961ef85b9069616bc1d7857506da0c0c1f285c30452168411e80e504ca03ec0d281bc8453171c1e28471086211e422f81b30452096c1ce83b107a50f961ef83ab0b710f7e19f85c487b701a40ec878503be1e321bdc37b07b6037c071852a87b714ec06e85e2876b05741ea43a585fa0a821cdc39b074a1a9c0e287be874b07240e186a487371eec35181c70f710b96015805485270a4c1db40e9802e002c07442cb85ca0b2c39f81130d1d0b2e08681070cf507ee0ee82c30dd905b60fd816c82f30a2c165417582ea05e21c6c2cf00ad0b2e165805083bb077437482bd10b5077615a82b90de5076e0868113022a1cda0ecc1db03ba076438341db8e06076c3c343098b5e16cc1a085b686070c0c184438b87160e342aa80e10a9d0e3606e80df0b390e2e28e850101c6144a16dc2db0ee10b6616c877705ba1bfa16cc2df05b21bf21c4c00b05610dee283856b01c215721bcc0b900ad051617f8378807300e40a24319893e0c621bbc37706f619940ec866a86f7076c0ee86b286ef19a435881df0d91087600c801704390dce1b283d086b3149c1abc52f01c6140a055c40301c6105c05541b583220dfa0b2c1650369072e20e81ca86ab0ec41da4353858620ca1a8c35109b61aea1a8c351038e07143fc43518fd60724408434b840e15d2196c3d108c60f4a191c03701d107c60f883b286430df405f837e828f0c840a381430e2d0c8638681490f590c6618c86fa828b1c043a481450ea50c763a281450e9d0c663a881450e8d042618c811502121e5218cc31d0d19092618c811504910c7608586d486331ae40858688815702ac20241f983f20702186c3bf066d0c0e181852106821472184c5c70ba20d0c2924303869e0d242e042fb86ca12020d1c1a3037d0bde11e889e82b305641b9424982121e22050c3410141083e124820e85e70124022831306ca0cf2178c3bf0671007e010801e8413040c10442a9838a1dea133c88f07a1092e01b82a883eb0f4c0fa824b04ae035c09d409984d2099c04c42e58ed21b7c082879a805b00b402a40fd81fa0ce40f5833682b706440ad416982d204fa065c15b02ae032c01a416f82de20a439481dd0fed05be0b781d903be1c8a0b7c71f03b61fb209ac13505c903460b780d101fd0bbe00a8836821f043c3a9868502121d0a087c2d70d2e043c3c042d78206041435741eb85e60ac2045c319026a022c0f5835681170d441a982d7026a022a098c13106a508be177876a819f033c35a87ef0fc9072e0d781ca82f305e419d4217845e0ce210ac215042d08e604a82b0819f08e40674217842e006a0dec1f9037908e60e481c30d7903ee07d823885df1e7408286e2819f20243f786cc819b0334067429f85f60a7a173c1ed07710b9618c8352853f0a7c19f885a85c30ce40bb8334826f04dc1ab42d5831a1c7202fc36300be11ba051c26308dd017e1e6805f01460dfa125c26d0496094a037c38b00dd0a96082879480fb060c03e42a188da0eea14cc20510d20a4e0f68274850f06cc1ce41f185ee0f52017c02f01dd07b61f184388267096c0f683d2825f081410185888083080c1db401180220f2c00881f1050e010409b825080830ebc18283a90082094413180f9025e04cc1e988a106d203fc1d981f90c4e0bfc32485f70cb6089c32841f180ca07c2148c2070aed07c6008828707960ebc182820b03e10a2610283b6850f0a1c12881370c690a1e00883cb075e0c1410585cf0c561854312820505fa195a13bc44108c9097610282030b150946131825083d70bc416b401180ca179c31c863500220d042e58355085e087c0d7859682b30d6c1ea40b182aa056405880748113002400c82a880ff180c14f860680cb0d944484011802218ba031c20303c1018610c8252802301fc20c82a7054a0a8c438830f03d6004412e806300c2098c03240118122004413183d307260222032c25504ae019410c425f86b603e20ccc06300ca095a044c08f074a0eca03fc27108320a9c151887100c20c3c0f5849104b9018603f80890332018212ec219003604cc0f142198432086c00d425184ae019412841e9860221a20eac1e903a90946131847704ae) (ReplayFast.packedGroup 6 0x76e19782aa806b033401a410d82260aa4086873a821f043c0ed820f03f60444343420f83b60b5c339403b841e1e443c9870700761e3a107c10b0f961c543e3803b0f91042608481588327064c28141fd845e0bd408981070d2107e602b8267016e0e0a0fac1f703f20f4a03bc2fd00ed07c60a38039056e0c620aac0d101fe086c12a403f90ee00fc0aa41ed802e04ea078c01701e10676440886f033a06d20ecc2050695075617e8036838b075413e8252815b02b414241bd840e06f20a3c147063a19020bbc17710fe0f520dcc1eb061906c614a8338834f07ac158817582ea0cda0b1c52d036614e20a5c163029505360a681a7058a0b1c41841a78da60b04367414d829a1b520d0c38306fe067606082eb060d06561628460832706cc283418b85b20b6c3b741878cea070c33b4175812a04b20b6c30105fa16420b3c6c1056e1afa0b1c1630d860b1440d4163858e0b0435f415982b21d5435c81c70fed0566407838d0fd1041608281c7032504163b281050f1505361a9883a82971b1440e82c3104905060a086c305761b020a0c2bf058e207a075c0eb0d8904e63628821057a2092075c81d05722082071c2c5057e120c0e48800813b02ec02b4043811e03aa006c14510f202740d784cd008600342a680e30b2502760a284cd01b6010c2ab80e30139010e0218139028a0f142398427029904e60a283c5099a036c2398427002204e40f98141029605141e28473084e133406d813903e615320a5c2350b2505061e28473084e051426680db002204e40f98597028a079c26641398b9e155c2e5819d1136171204ec8970b89010e16a809d008604e429e83410a8e003c2a1413980860bb42a14043813a0d3c1a4800d09de010c318400d861e0ca40068144813b0f0c2398427013a143c0a08522813b0f0c2398427028a052c04e813903e6164a0a6c58503e616a204ec3c308e6109c04e8144828307cc0a241398a46052c2e24077860216f2036c06d00ee156a073c38501cd022e00b808a8127024c0fa40618332018209ac3c1051e0c94125413186c611bc13f8380825306240ba828480e7002c03941238252053207ec191002103c618b80fc81d701ec45940e7870e09e2067c00700e902861898130813b06e444b4099834e075a048c1f107a501de03681a080df02cc03b4003800601ba047c00311290236001832c80c3000c03040818006026203dc003042901e600182188037000c00d406d81c6037c29440438006010a033c36511420c4c1ea8269116204d417d80ff030e0cf2026c0d310fd010e1b1816d084900de310888b006e187402186050bfa096c0a2804d0c4a05040088568809b18841af81d9000613940b64037806e226c31040378c4217f400183650272224c0d88311064e027401b828d0099003e001835f00ce003a026c07b042101261b28368808f058c0f68288808b081c13b8286808718841b280f90bf9003e0b681d880070d140268002801b036c266400380060bcc25a400382ce1244036808f010200340018043008a03ac247800f041a0712022c2f701cd010e036834501ce0244047808d008e0114021800d0006012405080cf01e2003c091807904fe0d441e983ab0765033e022806d04d902860468081032a124c006800301d6083a024c08d001a0bcc09d80e70092011417886ee80db033c073806d031605ec1a284fb02b21284050849882b3033c036817b068a13ec1db83c7069e11ec22c81588143097c050415981ce098c0ac40cf876e039c036817b068a033c13f84cb09f60d040fe40cf81ce062c0bd84fb048e12641a780ce848f13ec1a080e702f6033e0238043001e033c14081fd86060f22036c06d09a2039c0478081041a128a036c0e700da128c13183d3076207f4132406d868a0244046804900860034179813f02ae01b4168839305a507160238043048e071433b81c30cf107160e281c90eb9091e02380430eae19d40e38758832f1d7433c81c50eb1064e1528766831b1a2c0e18688822b044c086873c81cf039c0b341098736042408a810b0492070c345412786ee05bc086817881cf2294073412586ba22ba073c125049a039a092c0e7024a090409388bb09a1049e1cf818d040e0f1423e843d024a011c022812704e9063609288bb0959049e12d823b077e137a092c39d048e039e165812501ce124424c40e7831a039c0c9812506fa036c26684bc81cf0234040804500860df409380e7032d0636248818c832704941e684f100860114093837d01ce045c435412585960114021819301b60494179849a831b0114021818c83270f340c983b785e613da0c9c6f903260d8c27d418d831a049a165c101008a010c0068003092203bc165418d831a09b21cfc2f309a90e761a2804c871b0724362437d80860114092427784ee0eda115c39f04550dce0a98011027d09e613c886c86d30c4c19b4367814e1702190c41d0399014e0918053017202ec41d4229851608a4158431f851607aa181c30308f50c260c084e0860711640ac42f58cfa04343a042d7821619ba136c003001a010c136427983d613aa136c0f1024905761b1815c84cf02ec1c6416d87aa11fc0b6871c82830604071814084530da4453416d817e05b2045c015011507d613681f4804b0ad4012408b800e022a0fdc10705ad07760fd81dd057e)))) (q (q (ReplayFast.packedGroup 6 0x34c10e803905c1009e12c804d04ad002e06d83cd048600941c5816f02f201b40838145035e14cc01383bf061a0ce40f5800b00aa0ddc10181ee804f0f34119820d04b204c413c83c106260362012c30f06560ce418f8336802f21cc0fa802f004a005c1e6802704fa033c040402790e60f341218099004e0f2c1ca8186804f0de4016802700ae0154172809d010602dc00382e101fe0c4c06c803b006e07c40c9403b8076070c3a5875b02161ce200bc02f079a090c43980310116005a018c0e901da0ac40f5830f02e9005e1e688730062090c00b80ff03a20254158803f0241005e00b82ef0562025c0c340698106021c22880fe807308e407f4031805e08a401283cd10e600e4087827f050607f40c38105038e1a14337822700d200c4079406984221a0433f864105ba08dc1748683058217c201cc02f0452084401283cd048621cc0a2819300720a0c0c381ad044610b4207806900ee01ce11b82e880d305ec0a74039879a090c0a28873005e00940c98229042214cc0508017062a0ab414a8337044210b4207803900d2048c251827d00e500e643983cd0486064c01b80770072093c0b9828502760304092830a8073051c0ca8038814321cc1e682430452064c299803705d20ac40f581b9012a0cdc1b480d904b2095413e8187029a22140e3846080ef062c0b140738166095403981b8804b00bc1e68243004a01dc164828b0142032419140a1879a090c01686770eca1d8c163803680ef0f34121802d10e6026433b87650ec20afc01b4025805e0f341218077004a03ac01b409984ba03b2012c379004e00a4172809d0eba190401281df0ead01de03b808b80ae0154043838880ef00dc0a582e901d21d7c33b82c50ec901d61c883c0805f03dc017407182b204440c3404b821a056201fc41f041900be01788a510e60f3412181a7028a01c401f88a510e60f3412181a700e20c140a280670a8201d430d804b0496170a03ac3cd04860d0c07080750c32012c18081cc80eb0d0c1e6824305fe0734025861e80e32294051403f879a090c314815d060a151431882fd009603840a081cc806b21cc02f402f914a05141cc83cd048621cc0d3803f035e00bc01a815101f6032c0f5812d066d00d61e683990796090c439803501420e3c1e0808b05c203fc10881b9026e087201ac07110e60e640d18075006a0f34121887301a2054c027807701320a1443f82ef030e080408881588133107c05980cc80eb0f3443983990346090c13f82830312063c06a8077015a03fc0aa800705de01d40c381590132044c1bb40ad90e600d60738339066e0f040f58011043900be0a288a5007e21cc1cc83cd0486069c1de8317062602d4056827f0506064407e816901aa00bc01a81bf001202c201ac07704060412017c399006a03bc0178009037e075c0938076815b0e6418a80cb079a0c4c18b83bf077a21cc12181a7015a00a401a813501de00bc0048157027e00440e281b503a605bc1bb832f01c600da056c873079a0e640568315019602d4189831704860424038c071036902b60fb80ac80e30d84038410986e6013c087807680e321bc0ad830700e22272065c095083e0ac409440b5862e0f341218873066603fc20f812880ef0c1403b81b30a6101de01b8399027100fe4398399079a090c1e581a7006e00fc28e85150366028c2908301014e146c1828825053e02240df403f806e21cc1cc83cd04860f2c0d3804b007e16840d9807701460d9a03bc873079a090c0d385bb05fa01dc18288250de607dc06a407787960f34121887303f209340ce403f809621cc1e682430796069c1a380e100ee06440da886f06c207e40ce81a1007e0c1c05a80cb03ee042203bc30500ee0732012c7630c821d84012875e819f06640d440cd81a204b407f80cf02a5032606482790199020613e8081010a024208ac87303e903ae0758167058a0afc40c4105820a1d3436a4105822a0412086c187021a097c083818c830f065c0c381c9038e1d5a130c2490d3e070c34e425f821a1d3212ec30f01f500ee01d87cd0f2a040c3b3423f84ba15e2100c7bd0d46044c3a541cd8de600a43bc41838402012c0c181cd07c2106a09cc14b045204e20a0c34d068e18c206fc14101be03842a441b18362003c28541b1847e06c4452850d006e0c04284833f054108fe0d883cb01ca142a0d8c00d0a21028e05183cc815305840544131862a06c206ac379047e015a051c3cb08de109409880a301a9093613f81f70d4a1b14088810b0cee21dc345424b840606bc19081f282bb229431140d584d20f341b1846f02ba029443f80d5002e014419a40a586760c341d080a482bb1374450815c8437040c10d420d84c20a1206ec0df01ba1752040c097010107be16282c70fe20b243fa4081841a02040f742498d361ecc0e387b4848f003431c40a981522222117c2c5006d08ae15b8036843705241fa820884330f4423583d280db01b429b856701ba177a0a0c54b0afe03742844063835e018a08dc38107960f541e6811b028205ae118833a82830e041e5811b079a0cd419d831703a1046e02883cd002e0c5419b811b02d60a5c07f4139828204e20e9c1911102074c0ab41a7861e106419482a3034e03ea10ac1b3045607ca0e5c2030366072c0f9420f80c6108c23a81f283f7199433581c30ccd) (q (ReplayFast.packedGroup 6 0x52408180168097009c0444037804e023401b8049004a02243eb40378fbe016404487da803b000c05780b90176000439087350e4e1c2c1138273008201340354001800602ec322800900aa0404010814902c2000c05c80bb03360074044803102ca030c0008403006e105c054883080631ea43d2822b0f4100760b0804b003a1ea43c9804d04e60102014c02900c1000e01380870032000c1588089012e00c203dc083010a01f4048800380ae004c00a80090006022c0dd807b00c200e41d383cf02d5025e017830480f7022c0dd80090032004c03d8015000608ec1e0833107a9022e00880130012020c00c81e500f20034045408d80ae01dc04b4039810e021400c8013001200e4028808d07a201e4023409780ae02fc05b808700320ac41c98030812b0f5411683c080730e841e883d3055e08b4023400b801600e201dc00b0075024e005823e811b002c10c408b80160ed2040c00b02e1001e120800680ff002c30940418016010203ec00b04dd01de1d4800680eb002c105407380160912038c00b0b1901be00585b480db002c2d9406b801617ba034c3af000d019e00382cd010a0ea40e04065914a001a031c02706cd01861e6800680bf1374003400b8016001a021c00d07a9009e00388970016009c455830f079a04640068336804f10640038057114a0ea4078830f054e0a8c1c8804300260e8c01383cc80af0f2c003403f80ae00fc1f54037853600da02cc2b5006d015e14e8036809f0c0401b404d867e00da008c3130021011e14a81da805b027c10d400f859e0132000c03d000100361b28010800f00340168617001e001c300400f801a003a016c00d005a18f4007c00f0c7100b60068145008e15c40168633046a109c21a83090b3100b600681170c7a00340238571030209c431c81e70059011e0068601001a019431c403b8406081c2da4039840e167a019c2e7110500a608f8028806307741688036805f003c008402d828a174c05e8616804f085c1e04011809e18440a28039004e21c40088225005e091c138802d01ee07d4105863509ea00cc18082070062196419f862c805b00cc15982710b2a0c04016820b006b0c1432b401184e2091c01c801100661604103820b00be17cc2fa833f0cb100be123805f0071009e123801104e222aa008c0350022091c138802f0b9200b402c84dd0a3d00460088247040a00cc138820b006a165402381b10076009a023c20500ad00461238205006609c401c820b006a004402380578482194a023c033035e081429f81e908ce10840f081cf042614ca008c1af030600442ff403580660acc01a82468073003431c8039008e00cc159846f06c6109412d811b07620be414982990521011e019804f056615942ed8039022e010403f812a807300e402785fb0072011c02b856280b30d34013405780660c040de8582808f17fc01cc0390b2a051402381f30b91011e027860d040e10ac21383e3086a04cc4414039809e091c02385890bb600e41e583a90c1e072c2d840478ade00cc0c08597040e0e9431340398bee09ac006804f00ae016431b856d07a60ec42e4804709ba00e202cc0570ade0604019830104d6013c1ea835b06ea117421e802d04f5015e308804f8016091a026c0bb0349012e104848500b501261608036808b05b401b4041808a01041d880488083161c2d785d9008a0104233842100c6073c10985f880930f4c13585f8808b011430485ed0bb2161c0e585ae808b03dc006860a800f03e41288263047a0044049836b027606dc003400180b2000201fc05907b100ee285834d0b2900e601c817f02fa183201cc535030214fa01ac3cd08de0d8c21283cb0462029408d4033805e091a018c1b3040e0114327865107620232017c8a5006d00b609782910b61009e180807c804b0aec01b401780b2057c061820907ba100420183ed082e01ac0ff8184800f04f409d800700c207b412b400b80160514012802706da0f2c1e68243036221cc1d783a9006e0c141a68301005a00bc1958229002d00be0188098805b06c407680df0ef1009e1e583af01460f2c013863101ca1652013c3cd0636090c07681b101c20f2c1d78037068e191a012c00b004a00d40338594804b22941b683cd0486002c0d88037069a0c140b6865c802f0c3c17080250671002e07b88a5005e0f3412188730796005c06d811500160b941cb832b06f601b401381b3029601cc075402786b203742b080e10ab10096069803a80170f34121800b009e045406d887300de0564016837b07160094025814503960d5a012c027004a0e6a016c033065500961bd80250715009e079800703a1009606880f5022205140d7824902860854281400b81b60f34121800b05060de40138025021e00e40e78533079a09f412b825301ae0c340b980490275009e1e6800b04fa090c43980d1004e095c12a83bf01a60b8403488a8804f0f34005824310e600b41e68243079621cc20f80ff062e0e3c1e0400b81b60f34121800b039e009c0128039871605140d7820e804f0f341218873004e074443f8284804f21cc1e682430016009c068801501a6078a013c177002a075a005c115079a090c439800b01a2009c01c403b862e01d4195403981a2036c2998039000e01540ac811304c20ddc2a881fa8073074407f808300ae01c41cd402d877e) (ReplayFast.packedGroup 4 0x4c1ad835507a1000610286590c9a0e5c32a8069045e000431f4013809e0dc2008c04d0cb90036030800700e500260ec8040800f01840218231001a21b4030800d00220252002c0270081000e01d857b040a01c2000c88d000a08dc177802b0036000c000800900c2001c02a4001804e000c05d808d002e00fc00087e10fba08ac04487d8800300fc00180bb004e00a400b86450026008400480550106023401e819b0002052400a885500a61ea402e882b033e020440387b7018e007a00ac013000602ec0138029002e19140a4803f0042002402a8101010600f4044803102be030c104802d0802013422d401380c2006402b8087002600e41584013800602ec00b80af011a1c6c03d80270052191400a8083003200240098079005e1cd401e870b0412100420580c50e22015c398822b0e5a0e5c033808f03560074040872a802f020c00180af004e00a401e802f007e008c00b8641006e00941b781110e120514318815f0156082201fc07b00320024009807900ae021c028804707a100f600a80ff023a0182014c0290005008e00b8027006e0dbc012804901121e7c3b6815f0059005e01b8003001202bc05c809b0336012c0148055002e040402c87a70e661dd401e802305be030c02d803f0759005e3d1872f10b220cc17187730042))) (q (ReplayFast.packedGroup 3 0x1dc00383d10762000c019806e801f013c215842d07c6116400a400b84b6015c1ea835b07a60ec403b81f5028a0024027801308a6115c21383e3043e0ee40e181c9104a003c362400580ae01dc0038005009a01fa003c0070012051400581cb028a015c03a8203004e06bc0178001008201ac03280108017009c017805700ea002400b85a30016029c32c4017804e00240d9839903ea00bc03a8017008201b4032839903ea00bc026804f060a209200bc1b3040e193a008c04d0cb100260138075005e015c00b80110012163c17f80690069004602b8069005e0c140228010802f01d402b8591012601a40ea8034802b) (q (ReplayFast.packedGroup 1 0x6bc00040038006001e003805700ee18ea001c05f00ae01dc0a280090016013c00781f300060d6c009845d087a001c441806e8007051400481f300ae) (ReplayFast.packedGroup 0 0x194017800d00ae05140048003000a001c026806300ea)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12812 : (runProg 6 (evenMask 217) (s12812,get4 s12812 0) p12812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h84 h90 h107 h108 h114 h118 h120 h127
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u118 (R u114 Z2803 114) 118) 126)
  have u102 := (R u126 (R u118 (R u114 Z2815 114) 118) 126)
  have u86 := (R u126 (R u118 (R u114 Z2816 114) 118) 126)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s12812 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z7539,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1193,Z3424,(R (R (R Z5582 u29 29) u53 53) u117 117)⟩,⟨(R u71 Z319 71),Z1640,Z3868,Z6742⟩,⟨Z546,(R u56 Z2047 56),(R Z4734 u86 86),(R Z6897 u108 108)⟩,⟨Z774,(R (R Z2505 u108 108) u128 128),(R (R Z5094 u45 45) u84 84),(R Z7198 u108 108)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7614 u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z3528,(R (R (R Z5683 u45 45) u53 53) u117 117)⟩,⟨(R u7 Z337 7),Z1734,Z4042,Z6772⟩,⟨Z593,(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z4777 u86 86),Z6966⟩,⟨(R u65 Z849 65),Z2645,(R Z5212 u86 86),Z7267⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7744 u28 28) u108 108),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1430,Z3633,(R u61 Z6031 61)⟩,⟨(R u71 Z370 71),Z1829,(R (R (R Z4299 u53 53) u90 90) u117 117),Z6811⟩,⟨Z652,Z2254,(R Z4878 u45 45),Z7044⟩,⟨(R Z968 u84 84),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5270 u86 86),Z7416⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7828 u52 52) u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1582,Z3789,Z6715⟩,⟨Z456,(R (R Z1948 u46 46) u54 54),Z4494,Z6849⟩,⟨(R u7 Z713 7),(R u107 Z2432 107),Z4956,Z7100⟩,⟨(R (R Z1098 u30 30) u54 54),Z3333,(R (R (R (R Z5369 u53 53) u90 90) u102 102) u117 117),(R Z7479 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7578 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1229 u84 84) u86 86),Z3441,Z5612⟩,⟨(R u71 Z324 71),(R u1 Z1672 1),Z3915,Z6750⟩,⟨Z551,(R (R Z2080 u102 102) u120 120),(R Z4758 u84 84),Z6910⟩,⟨Z787,(R u121 (R u114 Z2542 114) 121),(R (R Z5119 u45 45) u84 84),(R Z7211 u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7639 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z3566,(R Z5733 u102 102)⟩,⟨(R u7 Z342 7),(R Z1760 u102 102),(R (R Z4126 u84 84) u90 90),(R Z6783 u28 28)⟩,⟨Z599,(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z4787 u90 90),(R Z6988 u108 108)⟩,⟨(R u65 Z856 65),(R u114 Z2694 114),(R (R (R (R Z5231 u29 29) u53 53) u86 86) u117 117),(R Z7283 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7759 u28 28) u108 108),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1444 u84 84) u90 90),Z3679,(R u61 Z6215 61)⟩,⟨(R u65 Z415 65),Z1845,Z4342,Z6818⟩,⟨Z663,Z2258,(R (R Z4905 u84 84) u90 90),(R Z7064 u108 108)⟩,⟨Z982,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5285 u45 45) u86 86),Z7437⟩⟩,⟨⟨Z247,(R u127 Z1589 127),Z3829,Z6719⟩,⟨(R Z487 u90 90),(R u71 Z2010 71),Z4562,(R Z6859 u108 108)⟩,⟨(R u71 Z733 71),(R u127 (R u107 Z2444 107) 127),(R (R Z4998 u53 53) u117 117),(R (R Z7133 u28 28) u108 108)⟩,⟨(R u71 Z1158 71),Z3353,(R (R (R Z5399 u53 53) u90 90) u117 117),(R Z7497 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7586 u52 52),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1234 u84 84) u86 86) u120 120),Z3458,(R (R (R Z5628 u45 45) u53 53) u117 117)⟩,⟨(R u71 Z329 71),(R u65 Z1695 65),Z3990,Z6755⟩,⟨Z559,(R u121 Z2115 121),(R Z4766 u84 84),Z6927⟩,⟨Z800,(R u114 Z2589 114),(R (R Z5141 u84 84) u102 102),Z7241⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7707,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1373,Z3572,(R (R Z5770 u53 53) u117 117)⟩,⟨(R u71 Z362 71),Z1814,(R Z4142 u84 84),Z6794⟩,⟨Z629,(R u107 Z2228 107),(R Z4805 u45 45),Z7017⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2825,(R (R Z5239 u45 45) u86 86),(R Z7303 u108 108)⟩⟩,⟨⟨⟨Z189,(R Z7778 u108 108),Z189,Z189⟩,Z1487,Z3756,(R u61 Z6431 61)⟩,⟨(R u65 Z424 65),(R Z1866 u108 108),(R Z4414 u29 29),Z6832⟩,⟨Z680,(R (R Z2342 u110 110) u125 125),(R (R Z4923 u29 29) u86 86),Z7075⟩,⟨(R Z1044 u29 29),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z5296 u86 86),(R Z7448 u28 28)⟩⟩,⟨⟨Z284,Z1606,Z3858,Z6732⟩,⟨(R Z491 u90 90),(R u71 Z2018 71),Z4582,(R Z6870 u108 108)⟩,⟨(R u71 Z745 71),(R (R Z2475 u46 46) u64 64),(R (R Z5052 u53 53) u117 117),Z7147⟩,⟨(R u71 Z1167 71),Z3378,(R Z5443 u102 102),Z7514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7605,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1279 121),Z3498,(R Z5658 u102 102)⟩,⟨(R u71 Z333 71),Z1712,Z4010,Z6764⟩,⟨Z575,(R u121 Z2128 121),(R Z4772 u86 86),Z6939⟩,⟨Z809,Z2613,(R (R (R Z5188 u53 53) u84 84) u117 117),(R Z7252 u28 28)⟩⟩,⟨⟨⟨Z88,(R Z7716 u52 52),Z88,Z88⟩,(R Z1392 u123 123),Z3617,(R (R (R Z5833 u45 45) u53 53) u117 117)⟩,⟨(R u71 Z366 71),Z1822,(R Z4170 u84 84),(R Z6802 u108 108)⟩,⟨Z644,(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z4854 u102 102),Z7039⟩,⟨Z940,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z5248 u86 86),Z7398⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7799 u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1498 u94 94) u125 125),Z3762,(R (R u61 Z6519 61) u108 108)⟩,⟨(R u65 Z431 65),Z1925,Z4462,(R Z6840 u28 28)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z2347 u125 125),(R Z4937 u90 90),Z7084⟩,⟨Z1077,Z3317,(R Z5342 u90 90),Z7463⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z1631 u28 28) u64 64),Z3862,Z6737⟩,⟨(R Z515 u43 43),Z2030,Z4654,Z6893⟩,⟨(R u71 Z751 71),(R (R Z2480 u46 46) u64 64),(R (R Z5066 u84 84) u86 86),(R Z7163 u108 108)⟩,⟨(R u71 Z1174 71),Z3412,(R Z5511 u29 29),(R Z7520 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7547,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u56 Z1195 56),Z3425,(R Z5590 u45 45)⟩,⟨(R u71 Z320 71),Z1649,Z3875,Z6743⟩,⟨Z547,Z2052,Z4736,Z6903⟩,⟨Z777,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z5107 u29 29) u45 45) u84 84),(R Z7200 u52 52)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7616 u52 52),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z3530,Z5688⟩,⟨(R u7 Z338 7),(R u114 Z1746 114),(R Z4058 u90 90),Z6779⟩,⟨(R Z594 u108 108),(R (R Z2162 u46 46) u58 58),(R (R (R Z4780 u53 53) u86 86) u117 117),(R Z6978 u108 108)⟩,⟨(R u65 Z851 65),Z2651,(R Z5215 u86 86),(R Z7268 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7749 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1439,Z3644,(R u61 Z6039 61)⟩,⟨(R u1 Z389 1),Z1831,(R (R (R Z4300 u53 53) u90 90) u117 117),Z6813⟩,⟨Z653,Z2255,(R (R (R Z4879 u45 45) u53 53) u117 117),(R Z7049 u108 108)⟩,⟨Z971,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z5272 u86 86),(R Z7419 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7843 u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u127 Z1583 127),Z3823,Z6716⟩,⟨Z459,(R u7 Z1984 7),(R (R Z4498 u53 53) u117 117),(R Z6852 u108 108)⟩,⟨(R u7 Z716 7),(R u127 (R u107 Z2433 107) 127),(R (R Z4971 u29 29) u45 45),Z7102⟩,⟨(R u7 Z1132 7),Z3335,(R Z5377 u90 90),(R (R Z7484 u52 52) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7581,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1230 u84 84) u86 86) u120 120),Z3443,Z5615⟩,⟨(R u71 Z326 71),(R u65 Z1689 65),Z3974,Z6751⟩,⟨Z553,(R Z2081 u120 120),(R (R Z4760 u45 45) u84 84),Z6912⟩,⟨Z796,(R u121 Z2547 121),(R Z5120 u84 84),(R Z7223 u108 108)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7678 u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z3568,(R (R (R Z5734 u53 53) u102 102) u117 117)⟩,⟨(R u7 Z343 7),(R Z1787 u43 43),(R Z4130 u84 84),Z6786⟩,⟨(R Z620 u29 29),(R (R Z2186 u108 108) u122 122),(R Z4794 u90 90),Z7004⟩,⟨Z859,(R u114 Z2695 114),(R (R Z5233 u29 29) u86 86),(R (R Z7288 u52 52) u108 108)⟩⟩,⟨⟨⟨Z161,(R (R Z7761 u28 28) u52 52),Z161,Z161⟩,(R Z1445 u84 84),Z3691,(R u61 Z6275 61)⟩,⟨(R u65 Z418 65),Z1847,(R Z4382 u29 29),Z6822⟩,⟨(R (R Z676 u30 30) u46 46),Z2259,(R Z4911 u84 84),Z7068⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z5288 u45 45) u53 53) u86 86) u117 117),Z7439⟩⟩,⟨⟨Z268,(R u127 Z1592 127),Z3830,Z6720⟩,⟨Z488,(R u71 Z2012 71),Z4570,Z6864⟩,⟨(R u71 Z736 71),(R u127 (R u107 Z2446 107) 127),Z5016,(R Z7141 u108 108)⟩,⟨(R u71 Z1161 71),Z3372,(R (R (R Z5413 u53 53) u90 90) u117 117),(R Z7499 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7590 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u121 Z1274 121),Z3469,Z5633⟩,⟨(R u71 Z330 71),(R u65 Z1698 65),(R Z3994 u29 29),Z6757⟩,⟨Z561,(R u121 (R u107 Z2121 107) 121),(R (R Z4768 u86 86) u90 90),(R Z6928 u108 108)⟩,⟨Z803,(R u118 (R u114 Z2598 114) 118),(R (R (R Z5153 u53 53) u84 84) u117 117),Z7243⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7708 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1379,Z3611,(R (R Z5784 u53 53) u117 117)⟩,⟨(R u71 Z363 71),Z1818,(R Z4150 u84 84),Z6795⟩,⟨Z631,(R u107 Z2230 107),(R (R (R Z4822 u29 29) u53 53) u117 117),(R Z7018 u108 108)⟩,⟨Z926,(R (R Z2874 u117 117) u120 120),(R Z5240 u86 86),Z7307⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7780 u52 52),(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R Z1495 u94 94) u125 125),Z3759,(R u61 (R Z6495 u28 28) 61)⟩,⟨(R u65 Z427 65),(R Z1869 u108 108),Z4422,Z6834⟩,⟨(R Z700 u110 110),(R (R Z2344 u110 110) u125 125),(R Z4925 u86 86),(R Z7078 u108 108)⟩,⟨(R Z1070 u86 86),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R (R Z5308 u53 53) u86 86) u117 117),(R (R Z7449 u28 28) u108 108)⟩⟩,⟨⟨(R Z294 u86 86),Z1614,Z3859,Z6733⟩,⟨(R Z492 u90 90),(R u71 Z2021 71),(R (R (R Z4635 u45 45) u53 53) u117 117),(R Z6874 u108 108)⟩,⟨(R u71 Z746 71),(R (R Z2477 u46 46) u64 64),(R (R Z5061 u84 84) u86 86),(R Z7148 u108 108)⟩,⟨(R u71 Z1169 71),Z3382,(R Z5465 u45 45),Z7515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7607,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1280 121),Z3510,Z5667⟩,⟨Z334,Z1713,(R Z4018 u45 45),Z6765⟩,⟨Z578,Z2136,(R (R Z4773 u86 86) u102 102),Z6941⟩,⟨Z811,Z2632,(R (R Z5196 u86 86) u90 90),(R (R Z7253 u28 28) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7723 u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1393 u123 123),Z3618,(R (R Z5843 u53 53) u117 117)⟩,⟨(R u71 Z367 71),Z1823,(R Z4182 u84 84),(R Z6804 u52 52)⟩,⟨Z647,(R (R (R u107 Z2240 107) u108 108) u123 123),Z4863,Z7040⟩,⟨Z958,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z5258 u86 86) u102 102),Z7400⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7808 u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1553,Z3763,(R u61 Z6583 61)⟩,⟨Z440,Z1928,Z4474,(R Z6841 u28 28)⟩,⟨(R (R Z704 u94 94) u110 110),Z2401,(R Z4940 u90 90),(R Z7091 u108 108)⟩,⟨Z1079,Z3319,(R (R Z5344 u45 45) u90 90),(R Z7464 u108 108)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3863,(R Z6738 u28 28)⟩,⟨(R u107 Z529 107),Z2041,(R (R Z4658 u53 53) u117 117),Z6894⟩,⟨Z758,Z2489,(R (R Z5068 u84 84) u86 86),(R Z7192 u28 28)⟩,⟨(R u71 Z1175 71),Z3413,(R (R Z5513 u29 29) u45 45),(R Z7524 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7548 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u56 Z1197 56),Z3427,(R (R Z5594 u53 53) u117 117)⟩,⟨(R u71 Z321 71),(R (R Z1656 u94 94) u128 128),Z3881,(R Z6744 u108 108)⟩,⟨Z548,(R (R Z2077 u102 102) u120 120),Z4739,Z6905⟩,⟨Z779,(R u121 (R u114 Z2535 114) 121),(R (R (R (R Z5111 u29 29) u53 53) u84 84) u117 117),Z7203⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7623 u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1341,Z3563,(R (R Z5689 u53 53) u117 117)⟩,⟨(R u7 Z339 7),(R u114 Z1752 114),Z4082,Z6780⟩,⟨(R Z596 u108 108),Z2171,(R Z4782 u86 86),(R Z6982 u28 28)⟩,⟨(R u65 Z853 65),(R Z2663 u123 123),(R (R Z5223 u29 29) u86 86),Z7273⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7750 u28 28) u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1441 u84 84) u90 90),Z3645,(R u61 Z6151 61)⟩,⟨(R u1 Z392 1),Z1833,Z4322,(R Z6814 u108 108)⟩,⟨Z654,Z2256,Z4884,Z7060⟩,⟨Z973,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R Z5273 u53 53) u86 86) u117 117),(R Z7434 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7844 u52 52) u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u127 Z1586 127),Z3826,Z6717⟩,⟨Z462,(R u7 Z1990 7),(R (R Z4500 u53 53) u117 117),Z6856⟩,⟨(R u7 Z722 7),(R u127 (R u107 Z2439 107) 127),(R Z4983 u45 45),(R Z7103 u108 108)⟩,⟨(R u7 Z1135 7),Z3351,(R (R (R Z5378 u53 53) u90 90) u117 117),(R Z7491 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7583,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1231 u84 84) u86 86) u120 120),Z3455,(R Z5625 u45 45)⟩,⟨(R u71 Z327 71),(R u65 Z1692 65),(R Z3978 u84 84),Z6753⟩,⟨Z555,(R (R Z2082 u102 102) u120 120),(R Z4761 u84 84),Z6924⟩,⟨Z797,(R u121 Z2548 121),(R Z5122 u84 84),Z7227⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7692 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1368,Z3569,(R Z5763 u45 45)⟩,⟨(R u7 Z344 7),(R u107 Z1802 107),(R (R Z4134 u29 29) u84 84),Z6788⟩,⟨(R Z621 u45 45),(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4802 u102 102),Z7011⟩,⟨Z864,Z2700,(R Z5235 u86 86),Z7299⟩⟩,⟨⟨⟨Z162,Z7769,Z162,Z162⟩,(R (R Z1446 u84 84) u90 90),Z3708,(R u61 Z6359 61)⟩,⟨(R u65 Z421 65),Z1860,(R (R Z4392 u29 29) u45 45),(R Z6829 u28 28)⟩,⟨(R (R Z677 u30 30) u46 46),Z2260,(R (R (R Z4917 u53 53) u84 84) u117 117),(R Z7072 u28 28)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R Z5290 u45 45) u86 86),(R Z7440 u108 108)⟩⟩,⟨⟨Z269,(R u127 Z1594 127),Z3832,Z6724⟩,⟨(R Z489 u90 90),(R u71 Z2013 71),(R (R Z4575 u53 53) u117 117),(R Z6865 u108 108)⟩,⟨(R u71 Z739 71),Z2454,(R Z5029 u45 45),Z7145⟩,⟨(R u71 Z1163 71),Z3373,Z5433,(R Z7508 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7592 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1276 121),Z3470,(R (R Z5634 u53 53) u117 117)⟩,⟨(R u71 Z331 71),(R u65 Z1700 65),Z4002,Z6759⟩,⟨Z564,(R u121 (R u107 Z2123 107) 121),(R Z4769 u86 86),Z6935⟩,⟨Z806,(R u118 (R u114 Z2599 114) 118),(R (R Z5165 u45 45) u84 84),(R Z7244 u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7713,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1389 u123 123),Z3615,(R (R (R Z5819 u45 45) u53 53) u117 117)⟩,⟨(R u71 Z364 71),Z1819,(R (R Z4158 u45 45) u84 84),(R Z6796 u28 28)⟩,⟨Z632,(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z4830 u45 45),(R Z7027 u108 108)⟩,⟨Z928,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z5242 u86 86),Z7309⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z7787 u108 108),(R Z191 u84 84),(R Z191 u84 84)⟩,(R (R Z1496 u94 94) u125 125),Z3760,(R u61 Z6503 61)⟩,⟨(R u65 Z428 65),(R Z1919 u102 102),(R Z4438 u45 45),(R Z6835 u108 108)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z2345 u110 110) u125 125),(R Z4927 u86 86),(R Z7080 u52 52)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z5317 u90 90),Z7454⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3860,Z6734⟩,⟨Z493,(R u71 Z2022 71),(R (R (R Z4636 u45 45) u53 53) u117 117),(R Z6876 u52 52)⟩,⟨(R u71 Z748 71),(R (R Z2478 u46 46) u64 64),(R (R Z5063 u84 84) u86 86),(R Z7154 u108 108)⟩,⟨(R u71 Z1171 71),Z3385,(R Z5481 u45 45),Z7517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z7608 u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1282 u90 90),Z3512,(R (R Z5668 u53 53) u117 117)⟩,⟨(R u7 Z335 7),Z1714,Z4022,Z6766⟩,⟨Z580,Z2151,(R Z4774 u86 86),(R Z6942 u108 108)⟩,⟨(R u1 Z814 1),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R Z5198 u86 86) u90 90),(R Z7261 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7728 u52 52) u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1426,Z3619,(R (R Z5848 u53 53) u117 117)⟩,⟨(R u71 Z368 71),Z1825,(R Z4274 u90 90),(R Z6808 u28 28)⟩,⟨Z649,(R (R u107 Z2241 107) u123 123),(R (R Z4864 u53 53) u117 117),Z7042⟩,⟨(R Z966 u84 84),(R u121 Z2961 121),(R (R Z5261 u86 86) u102 102),(R Z7407 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7823 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1574 u29 29),Z3764,(R (R u61 Z6675 61) u108 108)⟩,⟨Z452,Z1931,(R Z4482 u45 45),(R Z6843 u28 28)⟩,⟨(R u7 Z707 7),(R u107 Z2428 107),(R Z4947 u90 90),Z7096⟩,⟨Z1082,Z3322,(R (R (R Z5348 u53 53) u90 90) u117 117),Z7469⟩⟩,⟨⟨(R u7 Z317 7),Z1637,Z3864,Z6739⟩,⟨(R u107 Z535 107),(R u56 Z2042 56),(R (R Z4659 u53 53) u117 117),Z6895⟩,⟨Z770,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z5071 u84 84) u86 86),Z7195⟩,⟨Z1182,Z3415,(R (R (R Z5528 u29 29) u53 53) u117 117),(R Z7526 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7557 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u56 Z1200 56),Z3428,(R (R Z5600 u45 45) u102 102)⟩,⟨(R u71 Z322 71),(R u1 Z1663 1),Z3895,Z6749⟩,⟨Z550,(R (R Z2079 u102 102) u120 120),Z4746,Z6906⟩,⟨Z780,(R u121 (R u114 Z2541 114) 121),(R Z5117 u84 84),Z7204⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7628 u52 52) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1358,Z3564,(R (R (R (R Z5728 u45 45) u53 53) u102 102) u117 117)⟩,⟨(R u7 Z340 7),(R u114 Z1758 114),(R (R Z4107 u53 53) u117 117),Z6782⟩,⟨(R Z597 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z4784 u90 90),Z6987⟩,⟨(R u65 Z854 65),(R Z2665 u123 123),(R (R Z5225 u29 29) u86 86),(R Z7274 u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7755 u28 28) u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1442 u84 84) u90 90),Z3675,(R (R u61 Z6155 61) u108 108)⟩,⟨(R u1 Z398 1),Z1836,Z4330,(R Z6816 u52 52)⟩,⟨Z657,Z2257,(R (R Z4885 u53 53) u117 117),Z7061⟩,⟨Z976,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z5275 u86 86),Z7436⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7845 u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u127 Z1588 127),Z3827,Z6718⟩,⟨Z479,(R u71 Z2007 71),(R (R (R Z4539 u53 53) u102 102) u117 117),Z6858⟩,⟨(R u7 Z723 7),(R u107 Z2440 107),Z4992,(R Z7124 u108 108)⟩,⟨(R u7 Z1146 7),Z3352,(R (R (R (R Z5393 u45 45) u53 53) u90 90) u117 117),Z7494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7584 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1233 u84 84) u120 120),Z3456,(R Z5627 u45 45)⟩,⟨(R u71 Z328 71),(R u65 Z1694 65),(R Z3986 u90 90),(R Z6754 u28 28)⟩,⟨Z557,(R u121 (R u107 Z2112 107) 121),(R (R (R Z4764 u53 53) u84 84) u117 117),Z6925⟩,⟨Z798,(R u118 (R u114 Z2587 114) 118),(R (R Z5138 u84 84) u102 102),Z7240⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7705,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1370,Z3570,(R (R (R Z5764 u45 45) u53 53) u117 117)⟩,⟨(R u71 Z361 71),(R u107 Z1808 107),(R Z4138 u84 84),(R Z6789 u108 108)⟩,⟨Z628,(R u107 Z2226 107),Z4803,(R Z7012 u108 108)⟩,⟨Z875,(R u114 Z2706 114),(R Z5237 u86 86),Z7300⟩⟩,⟨⟨⟨(R Z188 u84 84),Z7777,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1485,Z3713,(R u61 Z6407 61)⟩,⟨(R u65 Z422 65),Z1863,(R (R (R Z4407 u29 29) u53 53) u117 117),Z6831⟩,⟨(R (R Z678 u30 30) u46 46),Z2261,(R (R Z4921 u86 86) u90 90),Z7074⟩,⟨Z1023,(R u127 Z3257 127),(R (R (R Z5294 u53 53) u86 86) u117 117),(R Z7446 u28 28)⟩⟩,⟨⟨Z270,Z1600,Z3854,Z6731⟩,⟨(R Z490 u90 90),(R u71 Z2016 71),(R (R Z4576 u53 53) u117 117),(R Z6867 u52 52)⟩,⟨(R u71 Z742 71),Z2472,(R (R (R Z5032 u45 45) u53 53) u117 117),Z7146⟩,⟨(R u71 Z1165 71),Z3375,Z5436,(R Z7512 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7593 u28 28) u108 108),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1277 121),Z3471,(R (R Z5648 u53 53) u117 117)⟩,⟨(R u71 Z332 71),(R u65 Z1701 65),(R Z4006 u102 102),(R Z6760 u108 108)⟩,⟨Z573,(R u121 (R u107 Z2125 107) 121),(R Z4771 u86 86),Z6938⟩,⟨Z808,(R u114 Z2602 114),(R (R (R (R Z5168 u45 45) u53 53) u84 84) u117 117),(R Z7250 u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7714 u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1390 u123 123),Z3616,(R Z5821 u45 45)⟩,⟨(R u71 Z365 71),Z1820,(R Z4162 u84 84),Z6799⟩,⟨Z635,(R (R (R u107 Z2238 107) u108 108) u123 123),Z4839,Z7038⟩,⟨Z938,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z5245 u86 86),(R Z7388 u108 108)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z7798,(R Z192 u84 84),(R Z192 u84 84)⟩,(R (R Z1497 u94 94) u125 125),Z3761,(R u61 Z6515 61)⟩,⟨(R u65 Z430 65),(R (R Z1920 u102 102) u117 117),(R (R Z4455 u53 53) u117 117),(R Z6837 u52 52)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2346 u110 110) u125 125),(R (R (R Z4933 u53 53) u86 86) u117 117),Z7082⟩,⟨(R (R Z1074 u86 86) u117 117),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R (R (R Z5336 u29 29) u53 53) u90 90) u117 117),Z7461⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3861,Z6735⟩,⟨Z514,(R u71 Z2023 71),(R Z4642 u45 45),(R (R Z6879 u52 52) u108 108)⟩,⟨(R u71 Z749 71),(R Z2479 u64 64),(R (R (R Z5065 u45 45) u84 84) u86 86),Z7158⟩,⟨(R u71 Z1172 71),Z3386,(R (R (R Z5484 u45 45) u53 53) u117 117),(R Z7518 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z7613,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z3524,(R Z5682 u45 45)⟩,⟨(R u7 Z336 7),Z1723,Z4030,Z6768⟩,⟨Z586,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R Z4776 u45 45) u86 86),(R Z6955 u108 108)⟩,⟨(R u65 Z843 65),Z2642,(R Z5209 u86 86),Z7265⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7743 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1427,Z3620,(R u61 Z5987 61)⟩,⟨(R u71 Z369 71),Z1827,(R (R (R Z4298 u53 53) u90 90) u117 117),Z6810⟩,⟨Z651,Z2253,(R Z4876 u45 45),(R Z7043 u28 28)⟩,⟨(R Z967 u84 84),(R u121 Z2963 121),(R (R Z5269 u45 45) u86 86),Z7412⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7825 u52 52),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1580,Z3784,Z6713⟩,⟨Z453,Z1937,Z4486,(R (R Z6844 u28 28) u108 108)⟩,⟨(R u7 Z710 7),(R u127 Z2430 127),(R (R (R Z4948 u53 53) u90 90) u117 117),Z7099⟩,⟨Z1088,Z3323,(R Z5353 u90 90),(R Z7470 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),Z1638,Z3866,Z6740⟩,⟨Z540,(R u56 Z2044 56),Z4666,Z6896⟩,⟨Z771,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z5078 u84 84) u90 90),Z7197⟩,⟨Z1184,Z3422,(R (R (R Z5568 u29 29) u53 53) u117 117),Z7532⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12812 ok12812)
