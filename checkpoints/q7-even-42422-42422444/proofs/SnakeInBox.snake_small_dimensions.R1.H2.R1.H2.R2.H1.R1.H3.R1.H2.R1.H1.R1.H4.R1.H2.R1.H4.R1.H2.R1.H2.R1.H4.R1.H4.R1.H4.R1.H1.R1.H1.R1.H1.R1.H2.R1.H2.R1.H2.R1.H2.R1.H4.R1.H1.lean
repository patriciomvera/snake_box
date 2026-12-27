import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s35236 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870490002604060) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 8043645193033766928412) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 9150449853951027707962) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 7453250300183650320406) (lf 7449927759) (lf 7449927759))) (node (node (lf 106507) (lf 102263641554996) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 954865381221548072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 1053965471529566280) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 891813892027105312) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 1116994970222805003) (lf 11879456909) (lf 11879456909)) (node (lf 1071953480082866342) (lf 981890283426496576) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1558297154224275482) (lf 101164197117960) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244331) (lf 7674737344151785357360) (lf 3244331) (lf 3244331))) (node (node (lf 101165808402580) (lf 128657893941344) (lf 101165808402580) (lf 101165808402580)) (node (lf 12684992669) (lf 126457528238132) (lf 12684992669) (lf 12684992669)) (node (lf 1859683) (lf 936825694213242892) (lf 1859683) (lf 1859683)) (lf 3490139))) (node (node (node (lf 1597573) (lf 100064886702120) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516225552) (lf 8486457122796149047324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 128106595147913) (lf 9150539925943575281722) (lf 128106595147913) (lf 128106595147913)) (node (lf 860209) (lf 1044917583902081046) (lf 860209) (lf 860209))) (node (node (lf 112711552868493) (lf 126450682724363) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 116561923440680) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 128658297159782) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3260685) (lf 936838887815807012) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 1008922876307046484) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 8560226073697495678984) (lf 14832853205) (lf 14832853205)) (node (lf 3391803) (lf 936857586492899398) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 954848888546983964) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557171377) (lf 1117019159478976564) (lf 106115557171377) (lf 106115557171377)) (node (lf 1851556) (lf 693635712381304852) (lf 1851556) (lf 1851556)) (lf 3457383))) (node (node (node (lf 1409392645) (lf 15704612904) (lf 1409392645) (lf 1409392645)) (node (lf 6644129827) (lf 105564659515432) (lf 6644129827) (lf 6644129827)) (node (lf 129207314768067) (lf 981896881838440512) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798647) (lf 7674593216869081333786) (lf 7986798647) (lf 7986798647))) (node (node (lf 647179) (lf 954863182198259719) (lf 647179) (lf 647179)) (node (lf 8633913991695749628042) (lf 128658296324136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698569923) (lf 9150621008329054142554) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 101166210547750) (lf 3277079) (lf 3277079))) (node (node (lf 10182981059645083369476) (lf 1117002668079775816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 112162400288820) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756454942) (lf 8191020978444014092300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178821) (lf 114355115524158) (lf 3178821) (lf 3178821))) (node (node (lf 1279038238836817932) (lf 1116987276057837596) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161600707) (lf 1053947878135300150) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 792714904183635988) (lf 128108608413863) (lf 128108608413863)) (lf 3449251))) (node (node (node (lf 581639) (lf 116559776374868) (lf 581639) (lf 581639)) (node (lf 94569074278532) (lf 126450682724392) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 9150620994035402981440) (lf 5436465227) (lf 5436465227)) (node (lf 17181819102) (lf 1044936278955327514) (lf 17181819102) (lf 17181819102))) (node (node (lf 1695903) (lf 864793392365174842) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 954863188104085558) (lf 3288719403) (lf 3288719403)) (node (lf 14966907031) (lf 5903651732698609958920) (lf 14966907031) (lf 14966907031)) (node (lf 3293473) (lf 1044928579018358826) (lf 3293473) (lf 3293473))) (node (node (lf 12282224791) (lf 1008922871206674443) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 954868679756480564) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315920) (lf 828750301761896460) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244369) (lf 8191291228506517274698) (lf 3244369) (lf 3244369))) (node (node (lf 8117288054694580748428) (lf 8043600157037493141532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106405347334) (lf 8486457137089800208438) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121032745) (lf 936830092259754004) (lf 8121032745) (lf 8121032745)) (lf 85771235524636)))) (node (node (node (node (lf 155655) (lf 1035913683047514123) (lf 155655) (lf 155655)) (node (lf 14966579355) (lf 9150449837458353291292) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 8265042167208377647162) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994831) (lf 792716003695263766) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155211) (lf 105562444922932) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 900825483422728232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 981901280690258004) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 1044936279357980704) (lf 3514795) (lf 3514795))) (node (node (lf 14026940553) (lf 112163071459339) (lf 14026940553) (lf 14026940553)) (node (lf 4362477615) (lf 112163609215048) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350171) (lf 1044936277747367944) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309873) (lf 8560226095687728234544) (lf 3309873) (lf 3309873))) (node (node (lf 1269787) (lf 128658296324107) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 1008922871206674484) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925347) (lf 6493929535256949604372) (lf 1925347) (lf 1925347)) (lf 3244383))) (node (node (node (lf 1597575) (lf 105557411561483) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 8486484144393913319452) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476249747592) (lf 1053965470590042170) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 974931) (lf 6272613645666841002010) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 15703900171) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 136353133035560) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 8486484175180238897236) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 112163608944712) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1008926174841929818) (lf 3959873587) (lf 3959873587)) (node (lf 15101305037) (lf 5903624713299868942348) (lf 15101305037) (lf 15101305037)) (node (lf 3162431) (lf 1044946176573243466) (lf 3162431) (lf 3162431))) (node (node (lf 6862900449933387776138) (lf 128653329760284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197695665) (lf 918836590779252790) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616103) (lf 720657308400746516) (lf 61029942616103) (lf 61029942616103)) (lf 3441009))) (node (node (node (lf 4630683653) (lf 100067101294603) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 119858310889512) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 8043735284817523802176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 206716307161176) (lf 765696603612069914) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 981884783653765174) (lf 1187979) (lf 1187979)) (node (lf 103915460059301) (lf 105564659515444) (lf 103915460059301) (lf 103915460059301)) (node (lf 48933972254741) (lf 1117021365481701472) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195163) (lf 91265371193382) (lf 3195163) (lf 3195163))) (node (node (lf 10537312389) (lf 119860458373131) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 128655074705460) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321435) (lf 5903633720499123699724) (lf 15101321435) (lf 15101321435)) (node (lf 3342661) (lf 1071984262045827134) (lf 3342661) (lf 3342661))) (node (node (lf 103914654638235) (lf 900805692213329948) (lf 103914654638235) (lf 103914654638235)) (node (lf 1017928978064261315) (lf 8265042165009354391606) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1071984270166999238) (lf 1044936278552674324) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3187075))) (node (node (node (lf 1630343) (lf 119858311290970) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 864791188308672552) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 128656552296520) (lf 5302214727) (lf 5302214727)) (node (lf 2105593) (lf 7453376403172240179226) (lf 2105593) (lf 2105593))) (node (node (lf 1140957193) (lf 112162669420602) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 128655075672118) (lf 3154468903) (lf 3154468903)) (node (lf 14899789974) (lf 693629115311538184) (lf 14899789974) (lf 14899789974)) (node (lf 3309861) (lf 936849889374634032) (lf 3309861) (lf 3309861))) (node (node (lf 12282224791) (lf 128657088217099) (lf 12282224791) (lf 12282224791)) (node (lf 1414162721943142426) (lf 128655745876020) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401054597152) (lf 747674509863337996) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391829) (lf 1071984262045827160) (lf 3391829) (lf 3391829))) (node (node (lf 8117414157133615890572) (lf 9150404801462079504412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893181639) (lf 8486484158687564480566) (lf 13893181639) (lf 13893181639)) (node (lf 15638257865) (lf 1071938082557329428) (lf 15638257865) (lf 15638257865)) (lf 837755301658050588)))) (node (node (node (node (lf 286739) (lf 1116978478555529244) (lf 286739) (lf 286739)) (node (lf 35736342749213) (lf 8486403079600620503068) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933166948361) (lf 981896881435787322) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 1071957876451164182) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 116557292929076) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 1035933474257109032) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223377) (lf 1117009269511618644) (lf 6510223377) (lf 6510223377)) (node (lf 3211529) (lf 1071944679626932256) (lf 3211529) (lf 3211529))) (node (node (lf 7674638256168252833928) (lf 981890281211904064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681310224) (lf 1035937877001551944) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245001371) (lf 936823494653018120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 114361557975102) (lf 3473717) (lf 3473717))) (node (node (lf 50031738740763) (lf 136355146457208) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 1008926169741606964) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007363) (lf 8781325800401094754324) (lf 15504007363) (lf 15504007363)) (lf 3375457))) (node (node (node (lf 1335443) (lf 13691314216) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 1053965468576776220) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175256455500754599946) (lf 918844288031850560) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 7453205266386399789082) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 136348770959412) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 128657088217128) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107586579) (lf 1053965472334872660) (lf 6107586579) (lf 6107586579)) (node (lf 3178773) (lf 792724799788285990) (lf 3178773) (lf 3178773))) (node (node (lf 46731190509587) (lf 981894678989979720) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824099) (lf 1035951071141085280) (lf 12550824099) (lf 12550824099)) (node (lf 14832738461) (lf 6493920523659648335884) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 1044949475108126800) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 864785696924631068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620096835744) (lf 1053944579600367670) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 108203214782563847118798918) (lf 6494001592850987663380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091))) (node (node (node (lf 11074084997) (lf 102266125246522) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 100059182432296) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849485) (lf 9150539929242110165056) (lf 121509793849485) (lf 121509793849485)) (node (lf 17181909176) (lf 792718201376342042) (lf 17181909176) (lf 17181909176))) (node (node (lf 1695889) (lf 1035927976698888203) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 119858310889524) (lf 103915728511117) (lf 103915728511117)) (node (lf 14765695186) (lf 5534689829625983565832) (lf 14765695186) (lf 14765695186)) (node (lf 3391773) (lf 891803991590617126) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 15705145483) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 112162668757044) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827035) (lf 6493947545257412608012) (lf 1827035) (lf 1827035)) (node (lf 3260743) (lf 999913472794427460) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186381) (lf 1008892084880834588) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953868501719538221060) (lf 954875283403079734) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1071983720075411622) (lf 1071938082557116436) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9060024331))) (node (node (node (lf 9740205138888510980100) (lf 15704883211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 981884780365135912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 8486457146985404858440) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 7674593220167616217120) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 981886979388424203) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 954865387127341114) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865737) (lf 828753600028393480) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 96762929332272) (lf 3260711) (lf 3260711))) (node (node (lf 10805764233) (lf 1117009263874179083) (lf 10805764233) (lf 10805764233)) (node (lf 103366643761306) (lf 981894675969933364) (lf 103366643761306) (lf 103366643761306)) (node (lf 123710025113761) (lf 792710506137124876) (lf 123710025113761) (lf 123710025113761)) (lf 3178841)) (node (node (lf 4228128799) (lf 7822257242551085383708) (lf 4228128799) (lf 4228128799)) (node (lf 8486430125394151096454) (lf 1053965470321606710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962027) (lf 6272586621870053474326) (lf 131407411962027) (lf 131407411962027)) (lf 864776894657298443)))) (node (node (node (node (lf 1106053) (lf 11543863336) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 128656551936028) (lf 53330676293649) (lf 53330676293649)) (node (lf 57729796874249) (lf 8043735281518988918842) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 1044917583901917206) (lf 7449944145) (lf 7449944145))) (node (node (lf 1206980094371930122) (lf 119852807651339) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 89464347790445215167578120) (lf 1008916274136809512) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 123709085556937) (lf 1117012568046501978) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326217) (lf 828753601907441700) (lf 3326217) (lf 3326217))) (node (node (lf 1812127763) (lf 1035933474257109003) (lf 1812127763) (lf 1812127763)) (node (lf 105564995961004) (lf 123158993928288) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253801626) (lf 891787498916200456) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408183) (lf 114361557975108) (lf 3408183) (lf 3408183))) (node (node (lf 102815008792731) (lf 837755296490520604) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 1035951066443415604) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638225061) (lf 6272586620770541846548) (lf 15638225061) (lf 15638225061)) (lf 3490145))) (node (node (node (lf 872488965) (lf 116557561364520) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 1117021360918298652) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 8486403099391829803072) (lf 129206375243971) (lf 129206375243971)) (node (lf 1728691) (lf 6272640667264605274138) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 864791193341919286) (lf 385041) (lf 385041)) (node (lf 6862972516324592599178) (lf 1117012562409111592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 1117021364676395092) (lf 14295916691) (lf 14295916691)) (node (lf 3326229) (lf 101166210383910) (lf 3326229) (lf 3326229))) (node (node (lf 46732801187861) (lf 1008916274136809483) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856916) (lf 136355146727544) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034719) (lf 7305577262904345001996) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473729) (lf 1044957171689521246) (lf 3473729) (lf 3473729))) (node (node (lf 15944730714125) (lf 981879287236476956) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644342851) (lf 7822284278442500816950) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643271) (lf 765693306419363860) (lf 128108608643271) (lf 128108608643271)) (lf 3252619))) (node (node (node (lf 738671712145571973) (lf 109962706092043) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 29139809902627) (lf 13690634280) (lf 29139809902627) (lf 29139809902627)) (node (lf 990906280989769868) (lf 9150566950839874437184) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105533) (lf 891813891624452122) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 1116992772206690358) (lf 1302663) (lf 1302663)) (node (lf 846773498580123788) (lf 136350985551924) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14765695124) (lf 7674512142180183867400) (lf 14765695124) (lf 14765695124)) (node (lf 3178785) (lf 1044936280029069354) (lf 3178785) (lf 3178785))) (node (node (lf 1252030385236402182) (lf 981901276059746388) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 136902151184567) (lf 128655343173684) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 7453178237092054122508) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195211) (lf 127550328864836) (lf 3195211) (lf 3195211))) (node (node (lf 121506840682637) (lf 6863008536317934354460) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151028807) (lf 128656552149046) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 891794095985967124) (lf 66527500755017) (lf 66527500755017)) (lf 85764591550475))) (node (node (node (lf 9731907717) (lf 136350985707640) (lf 9731907717) (lf 9731907717)) (node (lf 819750800901554310) (lf 1116992771199516712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 8486484168583169130568) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 792721501253402656) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 1035930178205564986) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1116994973712973882) (lf 16040468655) (lf 16040468655)) (node (lf 1549304248956297288) (lf 828759097586614280) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3424553) (lf 96762929381424) (lf 3424553) (lf 3424553))) (node (node (lf 12416458901) (lf 1117012562409111563) (lf 12416458901) (lf 12416458901)) (node (lf 12685107373) (lf 1117002666804314164) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714698912) (lf 101164465717260) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342681)) (node (node (lf 6375596059) (lf 9150422815860589019164) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 7379562422871689527354) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857655943338) (lf 8781343815899115896854) (lf 130857655943338) (lf 130857655943338)) (lf 954848888546885643))))) (node (node (node (node (node (lf 155653) (lf 1008892084880637959) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 8265006121918684200988) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 918844287629197370) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927727) (lf 792716002353086486) (lf 7449927727) (lf 7449927727))) (node (node (lf 221195) (lf 102258474123275) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 981886979388424232) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 9150593976835685220424) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 909828290536620064) (lf 3350935) (lf 3350935))) (node (node (lf 14026940557) (lf 1116994971498381370) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 1008911881190768704) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 891813890416492552) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 891809489148756016) (lf 3309867) (lf 3309867))) (node (node (lf 101165137297544) (lf 128657893621771) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356244535) (lf 15705145396) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 999876089399148556) (lf 6913024067) (lf 6913024067)) (lf 3539291))) (node (node (node (lf 1138823) (lf 102258474024971) (lf 1138823) (lf 1138823)) (node (lf 10625756967207516209168) (lf 1053958871506911260) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 128107132035209) (lf 8265123232001670463546) (lf 128107132035209) (lf 128107132035209)) (node (lf 663601) (lf 1071939182068957206) (lf 663601) (lf 663601))) (node (node (lf 95118293049477) (lf 126453166161972) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520702000933650442) (lf 119860458373160) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322190992) (lf 1117019165116268646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 828755801064947750) (lf 3326221) (lf 3326221))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 1035944474071318612) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 1044909887320686600) (lf 14832853197) (lf 14832853197)) (node (lf 3440955) (lf 108863999901766) (lf 3440955) (lf 3440955))) (node (node (lf 102815008776339) (lf 981870486713860124) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557171361) (lf 136355146301492) (lf 106115557171361) (lf 106115557171361)) (node (lf 1900708) (lf 6125039689778361270292) (lf 1900708) (lf 1900708)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 2483134469) (lf 2483134469)) (node (lf 11208532131) (lf 109962706092072) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1008918479602712640) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 747682206444732442) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 954863185621057590) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 136355146301480) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 1117021365079048282) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 999900283486847014) (lf 3293463) (lf 3293463))) (node (node (lf 10537312403) (lf 116561923858516) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 954863182198259764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312652513787934) (lf 8559955859918876213260) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195205) (lf 1071971067906097214) (lf 3195205) (lf 3195205))) (node (node (lf 1279039888305586188) (lf 819740897712701468) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15235342531) (lf 918844287360761910) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 8781442893991406600212) (lf 131407143526567) (lf 131407143526567)) (lf 3473785))) (node (node (node (lf 1122439) (lf 116559775957003) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 15703900200) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 1117021363334217792) (lf 5436465223) (lf 5436465223)) (node (lf 2097390) (lf 909811792090742810) (lf 2097390) (lf 2097390))) (node (node (lf 1695919) (lf 900822189384204346) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 981884785868357686) (lf 3288719399) (lf 3288719399)) (node (lf 14899888326) (lf 6125012661583527231496) (lf 14899888326) (lf 14899888326)) (node (lf 3326241) (lf 1071950177185234986) (lf 3326241) (lf 3326241))) (node (node (lf 1302679) (lf 1008922874092453972) (lf 1302679) (lf 1302679)) (node (lf 34638576050203) (lf 981890277923356724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315872) (lf 720652910354235404) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260753) (lf 1044949469739286608) (lf 3260753) (lf 3260753))) (node (node (lf 8117414157133615939732) (lf 8264961085922410414108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 1053958873251741750) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047028777) (lf 8560226080294565445652) (lf 7047028777) (lf 7047028777)) (lf 819740903148535836)))) (node (node (node (node (lf 155659) (lf 1035913685531148316) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 7822320292945868685340) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 8486403096093294919738) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411994799) (lf 8560081966206000955414) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1269899) (lf 109960223064116) (lf 1269899) (lf 1269899)) (node (lf 57727649128487) (lf 112163071459368) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 1008922878454530132) (lf 53331750412361) (lf 53331750412361)) (node (lf 3547567) (lf 1071957877122252832) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 954868683179196480) (lf 11879587985) (lf 11879587985)) (node (lf 35737416572945) (lf 954873083708735560) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510733373595) (lf 1071957875511640072) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375413) (lf 1044931877553242160) (lf 3375413) (lf 3375413))) (node (node (lf 50029859676187) (lf 1117019159478976523) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148527) (lf 1035944469373550644) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859779) (lf 675621312126959636) (lf 1859779) (lf 1859779)) (lf 3277151))) (node (node (node (lf 1204363) (lf 105562444922920) (lf 1204363) (lf 1204363)) (node (lf 12953329821) (lf 1053962170041843740) (lf 12953329821) (lf 12953329821)) (node (lf 127557309112456) (lf 9150593969139103825978) (lf 127557309112456) (lf 127557309112456)) (node (lf 974899) (lf 828750302701420570) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 15704612916) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 981901273039798312) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 1053962173799940180) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 792724798446108710) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 954873077803057159) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550856883) (lf 1035947772606201946) (lf 12550856883) (lf 12550856883)) (node (lf 15101304989) (lf 6051198665889813790732) (lf 15101304989) (lf 15101304989)) (node (lf 3244351) (lf 1071967774337515594) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 1116978477548240924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197630113) (lf 7822257256844736544822) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 7674566191972782178324) (lf 57731273252903) (lf 57731273252903)) (lf 3457393))) (node (node (node (lf 4630814725) (lf 100067101990966) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 123156845821992) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 8265096213702441074752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 206716307046488) (lf 7305676349792728727578) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 109962706092084) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 1117021365884354662) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244315) (lf 936839987327434790) (lf 3244315) (lf 3244315))) (node (node (lf 14295474325) (lf 123158993657952) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 1116992771199516724) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 5903651734897633214476) (lf 1843423) (lf 1843423)) (node (lf 3162439) (lf 936857579513495620) (lf 3162439) (lf 3162439))) (node (node (lf 86322065875085) (lf 112160655441948) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692867) (lf 8486403093894271664182) (lf 46734143692867) (lf 46734143692867)) (node (lf 1071984270166999206) (lf 1071957876316946452) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3219847))) (node (node (node (lf 1122313) (lf 123156845821963) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 900819985864507432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 1117004871196672072) (lf 6375989323) (lf 6375989323)) (node (lf 2105569) (lf 936833390794637338) (lf 2105569) (lf 2105569))) (node (node (lf 2214731789) (lf 954865384644313146) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 1116992774689718326) (lf 4228243499) (lf 4228243499)) (node (lf 122059885166742) (lf 828750301493461000) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162407) (lf 101166881636400) (lf 3162407) (lf 3162407))) (node (node (lf 10805764245) (lf 128657088667732) (lf 10805764245) (lf 10805764245)) (node (lf 102816351084699) (lf 1116998268757737524) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212113) (lf 7453250294686092181516) (lf 123710025212113) (lf 123710025212113)) (lf 3424597)) (node (node (lf 1302559) (lf 7084387479601361141788) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 1053962171786674230) (lf 15503794375) (lf 15503794375)) (node (lf 16712016073) (lf 8781695095570539806740) (lf 16712016073) (lf 16712016073)) (lf 837755296490422283)))) (node (node (node (node (lf 548883) (lf 1116978477548142603) (lf 548883) (lf 548883)) (node (lf 53330676293663) (lf 1053952274437046300) (lf 53330676293663) (lf 53330676293663)) (node (lf 57729259970569) (lf 1008918479200059450) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 1044917583901868054) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 116553870114827) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57727112224777) (lf 128655745876008) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502259728) (lf 1008926176989413466) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227913) (lf 891800693055733792) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 1008911878707740736) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 128656283631688) (lf 106114751783085) (lf 106114751783085)) (node (lf 120410684874907) (lf 74772696825864) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 12348751934) (lf 3506485) (lf 3506485))) (node (node (lf 85231410240267290920763402) (lf 94568469299228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893667069982) (lf 1035947767908483124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007331) (lf 5903651739295679725588) (lf 15504007331) (lf 15504007331)) (lf 3408225))) (node (node (node (lf 1597587) (lf 13691346984) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 9150593952646429409308) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 7822320312737077985344) (lf 120410416455883) (lf 120410416455883)) (node (lf 1666396739890462770) (lf 720660608680460314) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 139275) (lf 837769590141796363) (lf 139275) (lf 139275)) (node (lf 102816082649251) (lf 1117009263874179112) (lf 102816082649251) (lf 102816082649251)) (node (lf 1745107) (lf 9150593983432754987092) (lf 1745107) (lf 1745107)) (node (lf 3195157) (lf 8560081975002093977638) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122323) (lf 981894679258415176) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824083) (lf 128657894244448) (lf 12550824083) (lf 12550824083)) (node (lf 8265136760400524181660) (lf 828743704692031500) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375425) (lf 1071971072872398928) (lf 3375425) (lf 3375425))) (node (node (lf 1286173) (lf 900814493943660572) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 9150422830154240180278) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 828753600833699860) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859))) (node (node (node (lf 10000375941) (lf 105564659515399) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 102258474123304) (lf 15235113123) (lf 15235113123)) (node (lf 121510062301325) (lf 8265123235300205346880) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712007864) (lf 7453277323980437848090) (lf 16712007864) (lf 16712007864))) (node (node (lf 1302667) (lf 1035927979182309430) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 123156845822004) (lf 103915460010125) (lf 103915460010125)) (node (lf 120960574963860) (lf 5682263782215928414216) (lf 120960574963860) (lf 120960574963860)) (node (lf 3440925) (lf 936839987864404006) (lf 3440925) (lf 3440925))) (node (node (lf 10256632915856606773254) (lf 136353133158520) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101167352037526) (lf 954865381221548084) (lf 101167352037526) (lf 101167352037526)) (node (lf 1827023) (lf 828747003226963980) (lf 1827023) (lf 1827023)) (node (lf 3293511) (lf 1044949469739221060) (lf 3293511) (lf 3293511))) (node (node (lf 121506572230797) (lf 1035913683047710748) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463387459588) (lf 981896881167351862) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1908841) (lf 936830091722784788) (lf 1908841) (lf 1908841)) (lf 102263909990407))) (node (node (node (lf 79791760605864921497911300) (lf 15704883339) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360931) (lf 1008906378532012072) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 1053958874459701320) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 747685504979615776) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 981886982677020730) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 981886984891613242) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 7305658325498614562824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 1071953475719905328) (lf 3309863) (lf 3309863))) (node (node (lf 12416458903) (lf 1008926172627337306) (lf 12416458903) (lf 12416458903)) (node (lf 846779546229620890) (lf 1008916274136809524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890896033) (lf 101164465504268) (lf 123709890896033) (lf 123709890896033)) (lf 3211609)) (node (node (lf 6375612447) (lf 8043618171436002656284) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 828747003898052630) (lf 131407411765419) (lf 131407411765419)) (lf 864776899690758172)))) (node (node (node (node (lf 1138821) (lf 9328558120) (lf 1138821) (lf 1138821)) (node (lf 10625612834976808796176) (lf 1117004868243882012) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57730333745161) (lf 8265096210403906191418) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944113) (lf 1071939182068793366) (lf 7449944113) (lf 7449944113))) (node (node (lf 95117487743109) (lf 119856096297012) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940888539839889416) (lf 1035937872303685672) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912724066449) (lf 1035951073288568928) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 828759099465662500) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 1035933476740448320) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 15705145516) (lf 97318457409680) (lf 97318457409680)) (node (lf 990912328639266970) (lf 8560181037701221892104) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424567) (lf 12348751940) (lf 3424567) (lf 3424567))) (node (node (lf 120407194837147) (lf 864776894657396764) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028272) (lf 128657893621812) (lf 175926223028272) (lf 175926223028272)) (node (lf 1900770) (lf 6493947549655459119124) (lf 1900770) (lf 1900770)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 11543150632) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 1053952276852965440) (lf 129207314784459) (lf 129207314784459)) (node (lf 15168323762) (lf 828753601236353050) (lf 15168323762) (lf 15168323762))) (node (node (lf 647185) (lf 900819990092513334) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 1035951066443415592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1794259) (lf 8486511200076538052698) (lf 1794259) (lf 1794259)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391))) (node (node (lf 46732801122309) (lf 1035937874518523976) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 837769590141796404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312652513886286) (lf 7453151215494289850380) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3506497) (lf 114354578554942) (lf 3506497) (lf 3506497))) (node (node (lf 18143888187405) (lf 1008900885000749084) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 8043645207327418089526) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 828759098391920660) (lf 128108608643239) (lf 128108608643239)) (lf 3375481))) (node (node (node (lf 73735) (lf 109962706640968) (lf 73735) (lf 73735)) (node (lf 1315073083908046852) (lf 116553870114856) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 120960038027404) (lf 8486511185782886891584) (lf 120960038027404) (lf 120960038027404)) (node (lf 1810621) (lf 909828290133966874) (lf 1810621) (lf 1810621))) (node (node (lf 1433735) (lf 1116992771199516683) (lf 1433735) (lf 1433735)) (node (lf 846771849111306380) (lf 864791195556511798) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14967005383) (lf 666607517547266056) (lf 14967005383) (lf 14967005383)) (node (lf 3211553) (lf 1071950177185071146) (lf 3211553) (lf 3211553))) (node (node (lf 10256632915856606773254) (lf 981901276328181844) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 1116994970222805044) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 693631314334793740) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244363) (lf 130849266401348) (lf 3244363) (lf 3244363))) (node (node (lf 103914386137229) (lf 7084369465202851627036) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027628456416746422278) (lf 1117004869988712502) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500754985) (lf 8781541973183208931348) (lf 66527500754985) (lf 66527500754985)) (lf 94568469200907))) (node (node (node (lf 13490069641) (lf 100064618266676) (lf 13490069641) (lf 13490069641)) (node (lf 1035923583015338118) (lf 864793387331960872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 1053962172994633800) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 8560081971703559094304) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 128655343173643) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 900825490133680192) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 792708305771692040) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 1044931877553078320) (lf 3457321) (lf 3457321))) (node (node (lf 12416360585) (lf 1117012563684425818) (lf 12416360585) (lf 12416360585)) (node (lf 12685107357) (lf 116561923440692) (lf 12685107357) (lf 12685107357)) (node (lf 1153045214564941984) (lf 1044936278015803404) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359067)) (node (node (lf 4228112407) (lf 7379562406379015110684) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 7822284280641524072506) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207784521898) (lf 8560009908611962896406) (lf 129207784521898) (lf 129207784521898)) (lf 954848892238331932))))) (node (node (node (node (node (lf 286725) (lf 1008892084880637963) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 8486367050803601473564) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 7822320309438543102010) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648378493358686254) (lf 7305703369191469744150) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 352267) (lf 102263909990452) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1008908577555300392) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 1053968770064498760) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 101165807894560) (lf 3449251) (lf 3449251))) (node (node (lf 10805715081) (lf 900825487650652224) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 128655746760768) (lf 35737416622121) (lf 35737416622121)) (node (lf 1558295504352788506) (lf 936849886690279432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 8560199074089963962416) (lf 3244337) (lf 3244337))) (node (node (lf 101165808402568) (lf 1117015861950873696) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738356244527) (lf 136353133035572) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913024035) (lf 5682272796012252938260) (lf 6913024035) (lf 6913024035)) (lf 3162463))) (node (node (node (lf 1204359) (lf 102263909990440) (lf 1204359) (lf 1204359)) (node (lf 10805829789) (lf 9150539909450900865052) (lf 10805829789) (lf 10805829789)) (node (lf 114362699792520) (lf 9150566947541339553850) (lf 114362699792520) (lf 114362699792520)) (node (lf 7047094321) (lf 8781695096670051434518) (lf 7047094321) (lf 7047094321))) (node (node (lf 112710479093893) (lf 15703900167) (lf 112710479093893) (lf 112710479093893)) (node (lf 1342097980609806346) (lf 123158993305640) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1008921229322158224) (lf 136355146989688) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 7453250308979743342630) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 112163608395783) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 128657088938068) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 5534689831825006821388) (lf 14832853149) (lf 14832853149)) (node (lf 3506491) (lf 1044943977549987910) (lf 3506491) (lf 3506491))) (node (node (lf 120409073901723) (lf 1008892084880736284) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557105825) (lf 7084387493895012302902) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 6272613642368306118676) (lf 1892455) (lf 1892455)) (lf 3309935))) (node (node (node (lf 4630618117) (lf 11543150603) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 13691617320) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 128656552230976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1693419988264484952) (lf 8560036932408750424090) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647215) (lf 954863185889493046) (lf 647215) (lf 647215)) (node (lf 103915728511147) (lf 100067101294644) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 1053968771675111520) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 1044936279760633894) (lf 3326231) (lf 3326231))) (node (node (lf 14295408787) (lf 116561923440651) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 981884780365135924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1576312102422429726) (lf 8781316788803793485836) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227973) (lf 127550328864830) (lf 3227973) (lf 3227973))) (node (node (lf 88521223397525) (lf 837755296490618908) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 7822320307239519846454) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 101165002375188) (lf 127008828350631) (lf 127008828350631)) (lf 3506553))) (node (node (node (lf 1237127) (lf 116559776407636) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 136347495333928) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 981896882375311432) (lf 6376005711) (lf 6376005711)) (node (lf 2097374) (lf 84668301426714) (lf 2097374) (lf 2097374))) (node (node (lf 7600842271574581133446) (lf 112162669387834) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1008906383632629814) (lf 4228259887) (lf 4228259887)) (node (lf 14899888278) (lf 828747002958528520) (lf 14899888278) (lf 14899888278)) (node (lf 3195173) (lf 101166881472560) (lf 3195173) (lf 3195173))) (node (node (lf 1499287) (lf 1035944471588290644) (lf 1499287) (lf 1499287)) (node (lf 1414164371814629418) (lf 1008911876090232884) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457250336) (lf 720652912099065868) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342673) (lf 1071971067906162768) (lf 3342673) (lf 3342673))) (node (node (lf 8117414157133615939724) (lf 8486322014807327686684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113812943986883) (lf 9150539923744552026166) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500509225) (lf 8781587009179482718228) (lf 66527500509225) (lf 66527500509225)) (lf 819740897712504843)))) (node (node (node (node (lf 286731) (lf 128653329661963) (lf 286731) (lf 286731)) (node (lf 999887088878043286) (lf 8043681221830785957916) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 44535120437257) (lf 9150485882748046737466) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943823) (lf 8781442895090918227990) (lf 16040943823) (lf 16040943823))) (node (node (lf 1400971) (lf 13690634251) (lf 1400971) (lf 1400971)) (node (lf 57727112241161) (lf 954868679756480552) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223439) (lf 1035944476218802260) (lf 6510223439) (lf 6510223439)) (node (lf 3383707) (lf 87965494132768) (lf 3383707) (lf 3383707))) (node (node (lf 14027071633) (lf 954868679756480523) (lf 14027071633) (lf 14027071633)) (node (lf 4362477609) (lf 981894681473007688) (lf 4362477609) (lf 4362477609)) (node (lf 122610245066955) (lf 74772696776712) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 1071953475720118320) (lf 3391797) (lf 3391797))) (node (node (lf 50029725442067) (lf 1117019160754192486) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576148511) (lf 128657088217140) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 7674521155976508391444) (lf 1859747) (lf 1859747)) (lf 3318163))) (node (node (node (lf 1335435) (lf 109960223064104) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 9150566931048665137180) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 9150620990736868098106) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 720660606935629850) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 136348502523956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 1008922871206674472) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704933443) (lf 9150566961834990714964) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 7305703377987562766374) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 954873081225707592) (lf 1220629) (lf 1220629)) (node (lf 12282388643) (lf 128657491591258) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 6124985642184786214924) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 114361558040656) (lf 3277119) (lf 3277119))) (node (node (lf 8043618172539944263818) (lf 94568469397532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1153027620096901296) (lf 8043618185729653817398) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 65428391780423) (lf 828752501322055700) (lf 65428391780423) (lf 65428391780423)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 102266124582919) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 15704883240) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301387) (lf 8486457142587358347328) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303956185273) (lf 7453250302382673575962) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302673) (lf 1008906381418037302) (lf 1302673) (lf 1302673)) (node (lf 103915728511141) (lf 13691617332) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531272257522515988) (lf 5460866824533992112136) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293467) (lf 1071947978161815590) (lf 3293467) (lf 3293467))) (node (node (lf 14295408773) (lf 126457528238091) (lf 14295408773) (lf 14295408773)) (node (lf 101167352135846) (lf 864793387331960884) (lf 101167352135846) (lf 101167352135846)) (node (lf 15101321375) (lf 6125012663782550487052) (lf 15101321375) (lf 15101321375)) (node (lf 3211591) (lf 108857557303364) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186389) (lf 954848888547082268) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953868501719538221060) (lf 1053952276181876790) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1044962122311188646) (lf 936830091722735636) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 123156846174304) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 112162400288808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 8043735289215570313288) (lf 7449731147) (lf 7449731147)) (node (lf 2105537) (lf 6494001599448057430048) (lf 2105537) (lf 2105537))) (node (node (lf 3288473613) (lf 954865381221548043) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 900822191598796858) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 7674566185375712411656) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211559) (lf 1044936280431722544) (lf 3211559) (lf 3211559))) (node (node (lf 10134659209) (lf 1117009263874179079) (lf 10134659209) (lf 10134659209)) (node (lf 103366643826858) (lf 112163608395828) (lf 103366643826858) (lf 103366643826858)) (node (lf 123710025212065) (lf 765688908372852748) (lf 123710025212065) (lf 123710025212065)) (lf 3490133)) (node (node (lf 2214846491) (lf 7379535384781250838556) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 9150566945342316298294) (lf 15503777987) (lf 15503777987)) (node (lf 136355080093896) (lf 5903651740395191353366) (lf 136355080093896) (lf 136355080093896)) (lf 837755301926486044)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 9150485866255372320796) (lf 53328528777233) (lf 53328528777233)) (node (lf 57730333810761) (lf 128656552181818) (lf 57730333810761) (lf 57730333810761)) (node (lf 1076488969238724782) (lf 1071939182068744214) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9887580933094851559428) (lf 116557561364532) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 57727649128457) (lf 112163608395816) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858317001) (lf 1035947774753685594) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260681) (lf 8560226086891635212320) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 1008911876090232843) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1117002670294368328) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867210) (lf 1044909887320522760) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522869) (lf 127555697705022) (lf 3522869) (lf 3522869))) (node (node (lf 85232590831888008332066826) (lf 85765396955164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732412989545260630046) (lf 128657490919476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 6051225691885624573972) (lf 15772442819) (lf 15772442819)) (lf 3440993))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 1597603) (lf 1597603)) (node (lf 15101075617) (lf 1053968767111708700) (lf 15101075617) (lf 15101075617)) (node (lf 129206509478091) (lf 8043681241621995257920) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859795) (lf 8781370839695903424538) (lf 1859795) (lf 1859795))) (node (node (lf 139271) (lf 837769595577647158) (lf 139271) (lf 139271)) (node (lf 129205167055019) (lf 1008926169741606952) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698586323) (lf 1053968770869805140) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 8781442903887011250214) (lf 3227925) (lf 3227925))) (node (node (lf 29139004465157) (lf 1008916274136809479) (lf 29139004465157) (lf 29139004465157)) (node (lf 837769598262853778) (lf 1117015864433901664) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826911) (lf 666609714825691148) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 127555697705048) (lf 3408193) (lf 3408193))) (node (node (lf 18143888236565) (lf 112161730035740) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118569510) (lf 7674593213570546450452) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424627))) (node (node (node (lf 11074117765) (lf 105564659515403) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 105557411659816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120960239378634) (lf 8486484164185122619456) (lf 120960239378634) (lf 120960239378634)) (node (lf 140754200363192) (lf 792718202718519322) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1433739) (lf 128655074705419) (lf 1433739) (lf 1433739)) (node (lf 846773498580123812) (lf 126455380754484) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295908500) (lf 5903624711100845686792) (lf 14295908500) (lf 14295908500)) (node (lf 3490077) (lf 792726998811541546) (lf 3490077) (lf 3490077))) (node (node (lf 1252017190627065862) (lf 136353133035531) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 100617260679318) (lf 1008908577555300404) (lf 100617260679318) (lf 100617260679318)) (node (lf 1826975) (lf 693631312589963276) (lf 1826975) (lf 1826975)) (node (lf 3342663) (lf 1071971067906097220) (lf 3342663) (lf 3342663))) (node (node (lf 88521223348365) (lf 128653329858588) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459212463588810756) (lf 1008918478931623990) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 8121032807) (lf 1071938082557165588) (lf 8121032807) (lf 8121032807)) (lf 116557561364487))) (node (node (node (lf 9740205152082650513412) (lf 136350985674872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 127005875298467) (lf 1035927976698888232) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 9150539933640156676168) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 7305703374689027883040) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 1008908580441292858) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1008908582655885370) (lf 11879702699) (lf 11879702699)) (node (lf 1549291054346960968) (lf 7674593206973476683784) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326247) (lf 891809487940780080) (lf 3326247) (lf 3326247))) (node (node (lf 12416376969) (lf 1035947767908483083) (lf 12416376969) (lf 12416376969)) (node (lf 102816283967642) (lf 1035937872303685684) (lf 102816283967642) (lf 102816283967642)) (node (lf 141302345375905) (lf 101164465553420) (lf 141302345375905) (lf 141302345375905)) (lf 3227993)) (node (node (lf 2080595991) (lf 8264979100320919928860) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 9150620988537844842550) (lf 44535120453701) (lf 44535120453701)) (node (lf 130857656139978) (lf 7453178242589612261398) (lf 130857656139978) (lf 130857656139978)) (lf 900805696441352220)))) (node (node (node (node (lf 1204357) (lf 100064618266664) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652048) (lf 8043735265026314502172) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 128107132035271) (lf 8486457139288823463994) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449747505) (lf 891795195497594902) (lf 7449747505) (lf 7449747505))) (node (node (lf 95118293082253) (lf 123154362794036) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940892388331929608) (lf 128656282812456) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 123709085524113) (lf 128657894506592) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195149) (lf 101166076330020) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 128655745875979) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 136353133461624) (lf 105564995960976) (lf 105564995960976)) (node (lf 999919527894007962) (lf 936823495189987336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 127555697705028) (lf 3522871) (lf 3522871))) (node (node (lf 102814874558611) (lf 900805692213231644) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1117015860944044084) (lf 175926223028256) (lf 175926223028256)) (node (lf 15571108004) (lf 828747003763834900) (lf 15571108004) (lf 15571108004)) (lf 3539297))) (node (node (node (lf 2483101701) (lf 123154631229480) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 100067101294632) (lf 2885984291) (lf 2885984291)) (node (lf 129206509461699) (lf 9150485886046581620800) (lf 129206509461699) (lf 129206509461699)) (node (lf 8121147495) (lf 747682205102555162) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 900819990360948790) (lf 253963) (lf 253963)) (node (lf 8633913991695816810634) (lf 128657893621800) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728707) (lf 1053965472737525850) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 909828290939273254) (lf 3211543) (lf 3211543))) (node (node (lf 10182836931262867980292) (lf 1035937874786959432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347742228) (lf 864791188308672564) (lf 169328347742228) (lf 169328347742228)) (node (lf 12913153249393756454942) (lf 7674512144379207122956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522881) (lf 130849266237502) (lf 3522881) (lf 3522881))) (node (node (lf 1279039888305635348) (lf 1035922482765021212) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5570617411) (lf 8265006136212335362102) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777095) (lf 792714902438805524) (lf 131407277777095) (lf 131407277777095)) (lf 3408249))) (node (node (node (lf 188423) (lf 13691617291) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 119852807651368) (lf 11611185315) (lf 11611185315)) (node (lf 120960239378572) (lf 1053965470992695360) (lf 120960239378572) (lf 120960239378572)) (node (lf 17181671612) (lf 936849887898239002) (lf 17181671612) (lf 17181671612))) (node (node (lf 1695879) (lf 1116992772475125814) (lf 1695879) (lf 1695879)) (node (lf 846773498580074636) (lf 900819992575541302) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967005335) (lf 5903633718300100444168) (lf 14967005335) (lf 14967005335)) (node (lf 3244321) (lf 909820589123387434) (lf 3244321) (lf 3244321))) (node (node (lf 12282159251) (lf 1008922871206674439) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 900825483422728244) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 6125039685380314759180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178833) (lf 936857580050448454) (lf 3178833) (lf 3178833))) (node (node (lf 121506572181645) (lf 7379517370382741323804) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 8043735279319965663286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273269289) (lf 7674755343157132083220) (lf 57731273269289) (lf 57731273269289)) (lf 94568470110236))) (node (node (node (lf 900799099506311300) (lf 100059182432267) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 900822184887795752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 9150566955237920948296) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 8781442900588476366880) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 128655343837242) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 112163072344128) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 7305703361494888349704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 1071953475719954480) (lf 3162411) (lf 3162411))) (node (node (lf 12416458889) (lf 1035951068658057312) (lf 12416458889) (lf 12416458889)) (node (lf 12953559213) (lf 119860458373172) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564843680) (lf 1071957875780075532) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391835)) (node (node (lf 6375596055) (lf 918839887569354780) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 8043645209526441345082) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071985919098699946) (lf 8781370837496880168982) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 981870489734168604))))) (node (node (node (node (node (lf 548869) (lf 1008892087766876188) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 1053947876390469660) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 8043681238323460374586) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943847) (lf 7674638250666331865110) (lf 16040943847) (lf 16040943847))) (node (node (lf 614411) (lf 105557411659787) (lf 614411) (lf 614411)) (node (lf 57727112241189) (lf 1116994970222805032) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040845519) (lf 1117021363871088712) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 999900283084193824) (lf 3482023) (lf 3482023))) (node (node (lf 11879456905) (lf 900825487919087680) (lf 11879456905) (lf 11879456905)) (node (lf 3288719401) (lf 1116998272247857216) (lf 3288719401) (lf 3288719401)) (node (lf 122610379350219) (lf 101164197281800) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260721) (lf 936845485422542896) (lf 3260721) (lf 3260721))) (node (node (lf 101165808386184) (lf 1117015860944044043) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738356244511) (lf 981901273039798324) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892579) (lf 5903633724897170210836) (lf 1892579) (lf 1892579)) (lf 3211615))) (node (node (node (lf 1335431) (lf 105562176487464) (lf 1335431) (lf 1335431)) (node (lf 12953329823) (lf 8265123215508996046876) (lf 12953329823) (lf 12953329823)) (node (lf 127556839325832) (lf 8486511182484352008250) (lf 127556839325832) (lf 127556839325832)) (node (lf 1657385142991847472) (lf 6125039693076896153626) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112711552835717) (lf 15704580148) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 15705145384) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229187940496) (lf 8265123246295321624660) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211535) (lf 765703202024013862) (lf 3211535) (lf 3211535))) (node (node (lf 12013756563) (lf 112163608911944) (lf 12013756563) (lf 12013756563)) (node (lf 3557187619) (lf 1117009267364134996) (lf 3557187619) (lf 3557187619)) (node (lf 15101305045) (lf 5682263784414951669772) (lf 15101305045) (lf 15101305045)) (node (lf 3522875) (lf 936859785516154954) (lf 3522875) (lf 3522875))) (node (node (lf 120409073868947) (lf 1035913683047612444) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288670369) (lf 7379535399074901999670) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 828750302298767380) (lf 61029942616135) (lf 61029942616135)) (lf 3408241))) (node (node (node (lf 2483200005) (lf 11543863348) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 116559775957032) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 1117004870659801152) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 206716307161192) (lf 828755800259641370) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81605370723245044590002182) (lf 981884780365135883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 102266124582964) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369429) (lf 9150621011627589025888) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395))) (node (node (lf 117108525670547) (lf 119860458741850) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1008906378532012084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321435) (lf 5682272791614206427148) (lf 15101321435) (lf 15101321435)) (node (lf 3260741) (lf 130849266401342) (lf 3260741) (lf 3260741))) (node (node (lf 88521223397517) (lf 864776894657495068) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8043681236124437119030) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 101165002588180) (lf 131407143297191) (lf 131407143297191)) (lf 3539321))) (node (node (node (lf 1368199) (lf 119858310889483) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 837769590141796392) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 1035940077903855688) (lf 7449747535) (lf 7449747535)) (node (lf 1949918) (lf 936833390257668122) (lf 1949918) (lf 1949918))) (node (node (lf 1187857) (lf 112162668757003) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1035927981396901942) (lf 7449485359) (lf 7449485359)) (node (lf 14094483606) (lf 7674539163777948139528) (lf 14094483606) (lf 14094483606)) (node (lf 3227941) (lf 891813893100847152) (lf 3227941) (lf 3227941))) (node (node (lf 12282159251) (lf 1035944469373550603) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629402) (lf 1035933474257109044) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12986944728738332016672) (lf 828753600296828940) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375445) (lf 8781695128555888640080) (lf 3375445) (lf 3375445))) (node (node (lf 8117414155484147122316) (lf 1053942378832248860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512067) (lf 8265123229802647207990) (lf 13490512067) (lf 13490512067)) (node (lf 16712016103) (lf 999880487445659668) (lf 16712016103) (lf 16712016103)) (lf 819740903416971292)))) (node (node (node (node (lf 548875) (lf 128653330571292) (lf 548875) (lf 548875)) (node (lf 1318945) (lf 8265042150715703230492) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 954875283671515194) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943791) (lf 1044936278686892054) (lf 16040943791) (lf 16040943791))) (node (node (lf 1663115) (lf 13691346996) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 981890277923356712) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223433) (lf 128657089200212) (lf 6510223433) (lf 6510223433)) (node (lf 3178761) (lf 936836688792551456) (lf 3178761) (lf 3178761))) (node (node (lf 14027202705) (lf 954868683447631936) (lf 14027202705) (lf 14027202705)) (node (lf 3288670225) (lf 1008916279237279816) (lf 3288670225) (lf 3288670225)) (node (lf 122610245066907) (lf 891787497708224520) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 8781695110963702595632) (lf 3424565) (lf 3424565))) (node (node (lf 50031738724379) (lf 136355146301451) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 1117009263874179124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772475619) (lf 8559964871516177481748) (lf 15772475619) (lf 15772475619)) (lf 3342687))) (node (node (node (lf 1597579) (lf 109960491499560) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 8486511165991677591580) (lf 106113677893777) (lf 106113677893777)) (node (lf 1486230763019452426) (lf 1117021362931564602) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 811059) (lf 7305631313796454940698) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 136347495333899) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 1035944469373550632) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586627) (lf 8486511196778003169364) (lf 6107586627) (lf 6107586627)) (node (lf 3326223) (lf 7674638259462424887334) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465171) (lf 954873077803057163) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 1117012565899018330) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 6272559594774731063308) (lf 14832803997) (lf 14832803997)) (node (lf 3309887) (lf 999913478834339920) (lf 3309887) (lf 3309887))) (node (node (lf 8043618171440365453450) (lf 819749700650844188) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620096901280) (lf 8264979114614571089974) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 61029808136231) (lf 7674584206371291693076) (lf 61029808136231) (lf 61029808136231)) (lf 3506545))) (node (node (node (lf 10000343173) (lf 102266124582923) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 136350985551912) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 1053958873922830400) (lf 114912724082829) (lf 114912724082829)) (node (lf 17181909224) (lf 7674611231267590848538) (lf 17181909224) (lf 17181909224))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 116559775957044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 5682227753418909384712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375389) (lf 7674737338654227218470) (lf 3375389) (lf 3375389))) (node (node (lf 954848892909928580) (lf 15705145355) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101167352135830) (lf 900822184887795764) (lf 101167352135830) (lf 101167352135830)) (node (lf 14967070927) (lf 6272586616372495335436) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 114355115524164) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230805) (lf 981870486713958428) (lf 121506572230805) (lf 121506572230805)) (node (lf 1459205866317692932) (lf 9150485880549023481910) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071984270166769830) (lf 81369766543380) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3383707))) (node (node (node (lf 9740061023700435124228) (lf 126455380754443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 954863182198259752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 8265096218100487585864) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 828753601639006240) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957261) (lf 954865384912748602) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 112162669690938) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 828752500516749320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 96761587154992) (lf 3227943) (lf 3227943))) (node (node (lf 12416376981) (lf 1117009264881107028) (lf 12416376981) (lf 12416376981)) (node (lf 103366643826842) (lf 954873077803057204) (lf 103366643826842) (lf 103366643826842)) (node (lf 141302345490641) (lf 792710504794947596) (lf 141302345490641) (lf 141302345490641)) (lf 3539285)) (node (node (lf 2214846487) (lf 918836589034422300) (lf 2214846487) (lf 2214846487)) (node (lf 15503843527) (lf 8486511180285328752694) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962059) (lf 6125012669280108625942) (lf 131407411962059) (lf 131407411962059)) (lf 864776894657298439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543052299) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1035940074951065628) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 1117004870257147962) (lf 48933703852041) (lf 48933703852041)) (node (lf 909361) (lf 936831191234412566) (lf 909361) (lf 909361))) (node (node (lf 1206973497100812292) (lf 119855827861556) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 10920940892388331929636) (lf 954873077803057192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123709085573321) (lf 128657491853402) (lf 123709085573321) (lf 123709085573321)) (node (lf 3293449) (lf 8781695102167609573408) (lf 3293449) (lf 3293449))) (node (node (lf 1812111379) (lf 1008911878976176192) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 119860459044954) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867162) (lf 7674737322161552801800) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3359031) (lf 108863999754308) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897410068490) (lf 819740897712603164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1117012562409111604) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 6125012668180596998164) (lf 15772442787) (lf 15772442787)) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 116553870016523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 9150620974244193681436) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410282221763) (lf 8265042170506912530496) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 7453223280784909303834) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 864791188308672523) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 1035947767908483112) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916739) (lf 9150621005030519259220) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 101166210334758) (lf 3277077) (lf 3277077))) (node (node (lf 46731190509573) (lf 1008916276754251848) (lf 46731190509573) (lf 46731190509573)) (node (lf 169328347856932) (lf 1117019162968784998) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034767) (lf 666609715228344332) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440961) (lf 130854232637528) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236557) (lf 954857689472204828) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 918839889314185270) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 747678907909849108) (lf 131407277777123) (lf 131407277777123)) (lf 3473779))) (node (node (node (lf 11074183301) (lf 109962706608200) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 109955995041832) (lf 1351717) (lf 1351717)) (node (lf 114362968260748) (lf 1053962172457762880) (lf 114362968260748) (lf 114362968260748)) (node (lf 2105565) (lf 101165405028378) (lf 2105565) (lf 2105565))) (node (node (lf 1695883) (lf 128655075401782) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 15704883252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960574963860) (lf 6493920521460625080328) (lf 120960574963860) (lf 120960574963860)) (node (lf 3522845) (lf 101166478983210) (lf 3522845) (lf 3522845))) (node (node (lf 1252030384766599174) (lf 136353133191288) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953526455) (lf 1035930175722176564) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 122052099637316) (lf 3162443) (lf 3162443))) (node (node (lf 103914654638221) (lf 1116978477548339228) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630279) (lf 1035940076695896118) (lf 1630279) (lf 1630279)) (node (lf 7047274537) (lf 7674737328758622568468) (lf 7047274537) (lf 7047274537)) (lf 85764591550471))) (node (node (node (lf 9740205152083120300038) (lf 136350985551883) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 127005875364007) (lf 128655074705448) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448519) (lf 8265123239698251857992) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 7674638256163890004000) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 1035930175722176523) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 128655344107578) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248486494280) (lf 747672310840082440) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3408169) (lf 936845484885573680) (lf 3408169) (lf 3408169))) (node (node (lf 10805747849) (lf 128657490919435) (lf 10805747849) (lf 10805747849)) (node (lf 12953559227) (lf 128656282812468) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564942032) (lf 891813890684928012) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277145)) (node (node (lf 4228112411) (lf 1053944577855537180) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1117021362663129142) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857656139946) (lf 693636811892932630) (lf 130857656139946) (lf 130857656139946)) (lf 954848891969896476)))) (node (node (node (node (lf 1335429) (lf 100059182333963) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 8265096193911231774748) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 114912455614601) (lf 1053958873520177210) (lf 114912455614601) (lf 114912455614601)) (node (lf 860241) (lf 936831191771381782) (lf 860241) (lf 860241))) (node (node (lf 112710479126669) (lf 123154631229492) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940892388331913224) (lf 1117002666804314152) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1008921229322191048) (lf 1117015866581385312) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244301) (lf 1044936279626416164) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 981901278542774356) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305051) (lf 8191291192222633558024) (lf 15101305051) (lf 15101305051)) (node (lf 3359035) (lf 130854232637508) (lf 3359035) (lf 3359035))) (node (node (lf 120407060603027) (lf 112160655343644) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 128658296324148) (lf 175926222913568) (lf 175926222913568)) (node (lf 15571108004) (lf 693635710636474388) (lf 15571108004) (lf 15571108004)) (lf 3424615))) (node (node (node (lf 4630585349) (lf 126453166161960) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 102266124582952) (lf 2886000675) (lf 2886000675)) (node (lf 129207314800843) (lf 954875284074168384) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 7453232287984164061210) (lf 8121147447) (lf 8121147447))) (node (node (lf 385035) (lf 112162400952374) (lf 385035) (lf 385035)) (node (lf 8633913990596238000266) (lf 1117015860944044072) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1728659) (lf 9150593986731289870426) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927))) (node (node (lf 10182981046450943836164) (lf 1117002667811340360) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 900819985864507444) (lf 1499191) (lf 1499191)) (node (lf 1576312652513886238) (lf 666609716570521612) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3547567) (lf 108857557303358) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635340) (lf 128654404452380) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13624729795) (lf 8486367065097252634678) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 7674638249566820237332) (lf 131407277777063) (lf 131407277777063)) (lf 3424633))) (node (node (node (lf 319495) (lf 13691617419) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 123151745187880) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 17248936159) (lf 101165405241370) (lf 17248936159) (lf 17248936159))) (node (node (lf 1433759) (lf 864793387331960843) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 112162401255478) (lf 1433647) (lf 1433647)) (node (lf 14161600663) (lf 7674521149379438624776) (lf 14161600663) (lf 14161600663)) (node (lf 3277089) (lf 8560199070791429079082) (lf 3277089) (lf 3277089))) (node (node (lf 1237139) (lf 1008922873824018516) (lf 1237139) (lf 1237139)) (node (lf 136352328261814) (lf 112163071459380) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 6272613637970259607564) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211601) (lf 1071965570348023878) (lf 3211601) (lf 3211601))) (node (node (lf 6936696433977169445004) (lf 7822239228152575868956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736542807803314182) (lf 8265096208204882935862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8121032777) (lf 8781559987581718446100) (lf 8121032777) (lf 8121032777)) (lf 85765396856843))) (node (node (node (lf 1138699) (lf 100064886702132) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 112162668757032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 8486511190180933402696) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 101165807681568) (lf 3260675) (lf 3260675))) (node (node (lf 10805715085) (lf 1116994971229945914) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 954868685662224448) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275530) (lf 792708307113869320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195179) (lf 7453376415266868084784) (lf 3195179) (lf 3195179))) (node (node (lf 87970997764232) (lf 1035951066443415563) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953559197) (lf 123158993305652) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214430625952) (lf 76971720032268) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440987)) (node (node (lf 6375858207) (lf 7822284264148849655836) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 8265006138411358617658) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 828753600967917590) (lf 1957999) (lf 1957999)) (lf 981870486713761803))))))
set_option maxRecDepth 524288 in
private def p35236 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aa355c3eb09cd031e06386ab0f461e2c29e42a78dfe0a9a7bfc08d1efd4346031805100f9433e35580c6a19b108403e50cb821e11dc07250c9821e425623c80e48dd71bac04b46bf85f20c7235bc7a30d6d1aa602d80c700b61aa43dc86bf212a054a863c39904354316042815a8e9f031c35487b90e9e4272861c74b0d1d430602d80870d02427a85fc73f0e7a0e7a85ed069044142ee1dd8430a1730ba480150b78e9a1d663e58758a16b023417a80e4888f023c22346a580b6031c35287c90d1e01cc0029004a167031c35286a90f921ee4347874f00e2001c1ed444b811e112a858c06705ee0392857c40d092542b68278220a15707dc04190aa8de70d0437950ab823242a61a0815aa14f00e404b50a58aae150a851c0d10639424607984692121427e230805b0776427a850c05b213f10041ee509ba136031a84ec05b08020f8284dc6a9209a01ca357c6af018d055602d8154a133046c0a75097819a037c18d5095867e09e2849d04d0ec1424614a84070cfb016c33e508f8d4a031a802d00504d91ece3e687b30c65423602d8285007a01ba845c0f105120b8c379508980b600fc2098070a02307ac06680df07260e5c18e46f380b640dc3c686f304d600440029010a06f016c34b86c3206d421e02d81588e5b1e8c3965017818e405c1105085819a037c18e5083a05e1b2a80dc017018e406c33c47038f1a1c0a80fc08d203d1d163dc8744a103091416c47558e621d52375c6eb018d41fe02a82cb20fb091413046a78d4e031a2bac0c7092615d4352507ba0c20e7a83cc101062d024e02d80e9012601c483bd04d0d3d41d608c815285470d8c15147ab80ce1eaa839c085054541c614b906f8df61f0a836c10b074e418a245c48b0ac11c863e68720a0d7016c07881ef0436054c834d02f0db9419e085831ca0cb1d9439886a2a0c70bdc18e5045811204041679044a0c31efc39b505f85ee09e282ec7110df71eb437d46898d121db23d5c2f70f55416e25385628efb1f343be4fe7861a0e6a38fcfe70e3d1efe3e087be8d5b1ab406347698f9a1da282cc32506711a361cd868d0e3d415e19283368d671acc3e58690a0ab11ec072468381fa1a0a829c2a50dff031c80d86fe8dfb1f2437e50518f721bba827c6dd209b1ee4349504b80ba05520adc05d02b541263e7871ea08f3fa4323469d8f961a72822c055015540ee042805f047e40ec15286ed20871f2c37f502b80be40ea375c6a50f921a6a341c089009a02aa340c755018e1a0c35746778dd61bcc33b86810d1e1d4c81550418d52031a33ec0c70d4a1aa433b867d0d1e1d3c815d02b00e540fe3dc874ea07b1bcc3c68752a07708fc136503987760f8a81bc06f0006054a81ac0511f3140ce047903188ea0392816d02d018d40be3dc86bea05b1afc3dc86a882b7031c354867d0d7e056a384c6810e1140ae00383dca0531f2435d501580ba4052813c05d007a03c4812c06f2003031c800868ea01b4034375502383ea054a810c7c90dd51b263e586c8a03f0914160474b8f921d2a80ec0c70d5219f43a783daa0371f2c35350198db2087280bd0010db106b604581aca02b0464809c0c70d5219f435f81548d831b043d186f0a023054c037900f8d7640363e4868ea0171b6c804c7cb0d653e8e0478fa2a00f1a0437950058de6031c34086ac8363022c0d85003847e09aa0d8c123036140063e486a48f57090c13c46878d0e1eaa7ffc021006a09827fec08b03613fee1eb84e69ff30d5c0b2832d069d3ef6279848f0bbe3ef238ec52d09a11a2e345871c9fb33f6438f4ff7849a093c31d4fc186fe14c47e04ff58eda1924344c6890f893fce11980e49fe305941a84fef813e11722ecc63d0bb219127f6c18f03793fae29a848f0ac13f367e6871e9fd31ef4386c7cd0e191a163df86850e6e0e6a399c249006d1a3634687329fcf1a34399839c9fcb0e741a28fe38e661c5e3e787169fc3099c7694fdf842e0e727eec4b31fb714bc0a584d28e1f1c3c1ce86850e6d3f663e7870a9faf0c8c13383428f6b1ed4319476b8f821daa3bdc77b0f9e1b3a7eac1270c753f4e3c0879b0e493f463e7877a9f9f1dec7e6c7cf0f753f2e342871b06893f261b7837106620aea7e3c6d31f8b1f043874fc384a60bf415d4fc1845e027c0f24fbf86fe1972258c4ab09620f3400b87410f9219d27dec6451f771584253c7bf0f821e5224fc49f01a2129a7dcc247048a0dca7dbc24505920ae22b9c3bf0ae53ed6047847d077e112a7d9c37906e51ca63e487289f6319b47d7c37d0cb9346e20a83fd1a353eb63a88fab8f461b027d4c3f11f4f16e431d4fa581ae037401b4249848e092431d4fa388fe112a7d0c63509c9195633886548f0b1f243c24f9f8a5211727cec0cb01b208da7cdcb0706f230027ccc063084601f27cbc5711f2b11e42524f9381be08da7c8c063020e01f27c7c10b1f1b0e9c18e4f8b89261d2c2bac7c90eb915ce047847d088515be2ba85730cb915ae2b7856b0cb93e1e23b8f869f13018c23b841f07e13e1e20f84a49f0b14c47c1c3810cb93e06298865c9eff0bf415e4f7d84960ae27bdc5290cb91276090812903c5125e24b849d01c93de609481aa9eef1794279864a9eeb18fc3244f73896e12e401b4f7186520e0c1b24f6f84960bec1404f6d84ce0a5a7b5c48f193d) (ReplayFast.packedGroup 6 0x25348cf87830e4e466c4bf852910de1974041808506f246528d2c3790cb94686830839ca33f467c8d08974a34704e40e051a1a33625fc2a48664a33f466c4bf919f0106021c8c4850512ce12a4268519f8106021c28f85272341466e8cd919f101214c44a651a192ea46244b3519fa336020c04386650a6a467c3678fd10a0625d4291894ca33f020c04081c1114204e44b3852d1299466e8cf88f723362024041808510de3ec44508919064a46341b490490d9d467e32e837910dd467615885f6a33719741c0886ea3330da447b519785620db28cac8f71142464e1928368a323091415d518f841e0ec28c6c0830102462e10b81bea31312ac282518780be1d4c81f9007208200341365185811203fc0725183866a460600e82609f8314c47e0837f01ca02240f2517f8a46146a319c5b30f1e18ca891d123043544de0869136a2fb0eec203917b87ba45e68618072a12b081408690948f8301743e08fad02a50e3e1728399071d45de01f80f3052a104c03951758b1e17d28b9c2e507321ab4397838ea2e303b402286eaa2df14ac0f4516d807e0fec1ee916ba18601c28b4c04d0159459e17c847b0c29153e2a79165897614527bcc207024606a22bec50f1ef115e62be86570af1458e25d851f0a8e14528b0c11d040207140d4515f81de011404b515d821e0c6a8adc2490f451a4e2cb8692a2b314bc32e51578cde19728aac3c3078218ea153c08505d60d8c153500da01a09b28a9c3410d761b0413543ab88a6076405643a587560e9432e515188ee0fc28a7c4b309a1453625584fea2971a8404a51498aae1292846c23b211a40341355147821e0c728a2c4650ead450e1d0865ca28319ac2a58664a27f3f8c1cd513d8bf6203a80cd029203144ee2c4859aa2730be418d50a1a14201c289bc571046d44d63368662a26714b432e513186c60bac36386fd225e0044839512f86c607dc0c946e7847a1b9a896c58f0bf544ae259871ca253157c2495127876a0f6a892c21d2247025434e86daa24316242fd511f8d6a1a7a88ec6c70329446e01c806ea2330c941b24f9982123e6288bc52d09a544563479113a05243d2888c3370e1a1cd41cd510f8abe0872886d04b0d8209c200bcfab002d442e08181dd08a602b2884c20f02fd441e3ab86af0d1e1d54039800707b544163a183cea0d341a482551038dea1d541ef5101899204fa87fcfb904c143f60d9814ea0a702148295083a096420c0ca4027804e098287dc78b0a8543e61da83dca1ef15bc11b50f583ea046482550f3890a0392373c6e7054943c63ae8492a1df3eac82550ed824218ea875d02f209543360fc8756a19701bc860d00f204542ee3348650a15f19ac2a58660a1571c5c38550a788424342850c6910d3a0252848d02f02a5423e3788fab2045422e81e83dca077413439546a980ce1aa2375c0810dd5401602f9004896312bc2584fa980d23ea281cc0872121409e23490c08cef018433b4d1b83de409a377c05f0ddd0a8e04282a28f9f03d485747cd810e42ea3e5c4730a891f2617790aa8f8311ac81c40938102024a3dcc06921991ede03490ca8f6b07bc84547b188c642823d6c081214d1e96174903a8f47015c13047a1882e346a039c05b00e501be02d806e80eb016c03a407180b601c203bc05b00ed064e041819284d7017c13540978102025a152c085054906560418194832f020c0cb43df80c20f7a1eec06107b910be043842e87b701841ed43e380c20f8a1f0c06107c109c602f827084db017c136426f80be09ba0abc05d02ad056602e815882a701740a940958102025204cc081013110c604384308f3f1f043da479b8f821e7a38dc7c10e351be63e086f88da31f34368467b8f7219ea3bac7b90ee91ad63dc86b48eaf1f2484746758f9219d239fc7c90ead1cf639f873c8e4f1cfc39347158e7e1c5236bc73f0dad1e663cd87988f031e6c3c0476d8f361db236ac79b0da91e3e3d687a08cff1f3c33f47318e621e3a3bcc7310ef11d9639887648e931cc43a4478d8f1a1e92374c78d0dd11e2e3d1878a8eef1e8c3bb46df8f461b7a33cc7cb0cf11d0e3e587428dcb1f2c37246338f6e18ca33fc7b10c65005e33f80168cf719ec00b46798cf2005a33ac675002d43a61b181f705d60e3a85cc05f2171408e08c805d204543960f690e4a0bf019c82f4fc3811a3f0a7dbc08d1f6d3e1e0848f869f2f04347cb4443811e110a057c089015d09e60338278888b023c2224449811e1122140c067050109f6033827c84f7019c13d427f80ce09fa160c08d05810ae604682b88577023415d42bd811a0af27bec08d1ef90afe04682be87e301a41f840ad811202b2055c089015502c604480b080fb018c03e4f7981163de20d5c08b035506a604581a8835f022c0d74f9180a23e4281ac10920693dbe0338f6ea1cf19ac32e50e58106045c0da81928d27165401b43018c1e0c020f0c6930f721c1418841df83c2196c0ef46e78dce1c02871c2e501ee0e6418850e18ce60df47bd5075810a438235dc1f700be0d0483a4155823207d434787c90d760552870c7010549437e1bc8370a00740dc397c78d0e5d1bbe17781f706c6400c1ca86ef0f721caa363c7c90d8d1b9e3dc86e704b5437616d90db82020c7286cc3570639435e04582092191435617b831aa1a705b427346ff82ba)) (q (ReplayFast.packedGroup 6 0x48a40c78da11072258c44f84f10272349c6698e871b2600e40748071071a42b241cc18f1b42022c31f832923323fd43ea88951072199427084f31d0a333e047808900fe02340458135025e486c6a58d591a9a333c6a78d57042a477290dc08f00fe023404581bb1c5238c46708e271c5e03a48eec071047e0eec8ee4da18112022c90d8da09feb13bc7fa921ca45318fc19488070ff61f8425584ef1eea1ef438687b320ae489e2c0922584ae1682715d22319d6063c044808b1c56354c0dd8d9ca447022c4038963113e063c09c8d9ca4430d14324921f8d161f1a7e5c3671f961c8a90ec089011612ac27784cd243738cc0dd8d5aa43300ac00d814ea42f152c2bd49578706255a90ac08f011612ec28d50ab8cda1fca675c7fb09de33aa7f2c02b111e006c8a7814e92af19b44884917807223a603890770f59223e0c581510112022c4ab88e9111e195c32c89169d0f18fc194833921560d124adc95b09de25ca447c88f06fe08ac1d7491783ca05ac0f3488f9fba02240468ceb1d0e0e0416c82db1fca0c0c12b8e83122e19741cd85310e6a1c3482b888e918b231427788cc922f243c27789169fcb0224045852b045a0792743cceb1fba3a1c7f29213921e13bc8a089169fcb18fc194808901160e0c4818345041e1c640ef870d025a0ce44234e879fba2314277914111993a0e6e384ef121e0e0c4624dc7922e0e0c4664ceb811a022c72f8ed706c63c4a481c63f06520e0c7f248e992ae23a432c83811205255e044808b02e605bc0ef49038ca221e2474c0890116240c0b5817311d2079a481c0890116077c0f2816f11d3195c298865112ad062e044808b03161fb4474816f02d633ac48186510cae19640f246898d121332675c18b0fda23a444288b5064604b47ee88ef06721c543e38f7509de371a474c18b0fda23a41c0885091d3022404581e70a6223a2470c1391109062e470818b0cda33aa6b9c089011635e2675c8e1031623cc4818089011633ac11a816b11ea35cc6bc4ceb875e0df442848f38ce21942470cceb12060d7447988e099d722d431f8885064605bc0ba817301aa00b441282791d0e33ac66a83391d06368a743c825110a022474381b5036e0ce46668e831a593a1e41288851d0e33ae09c8cea9d0f022c742ccd30672365c741c715051a1f1c3234e819b3e06ec6aa4dc5836a06dc69a4d65837235926b9c4ef19d746cc47748f3805605bc0b988b501aa0224016808b104a09e419a86690cc64504332864f11ea137410b863b0b6e23e41338d5d1c4e06e46d1418b831642ec481418b91c222d4047808b11e6062c28ec4bb0aa21472479c1b301a603248a082368fa7395c6b981b91b89062e044921307120e0c0c588f2871335cc0db8e7e8317484c0c587d3011e022403f8389228223d410b8d611d0606e427e8da71d0e05b42708ceb1d0a3a0407484f3077611a480e5213811638ac72b82170706371e8a088f49af3371c72f81b91af1484617d824b04f5483e844920da01e054a905c2f72411094612882530c754826121827aa40f043c251431782160e9c18b52058b5e0f82901c4450896148c8cf5201810e11ac3ab51ff85de07fc82051fd874e0c628fdc10b23f308140724f1b9e36103479651f788ee12828fac245057147ce2558500a3df01948f7516ba2d60f6a8f8c4f90ef21a628f7c06909d147b62428660a3d7043407f8d3ca2f345e41f051e989fa10c28f3c06f00e2105c72a82891c8544060249100a3cb08fc15251e38bee3ed20ebc1d70cb91ace20884c90d6601c28f0c1150232349a359c6b3027d15b62b681d9046d477e0938ffca3bb19e4348501380ba404a875c1f521d61b2c0c951db847a41ca8ecc31506fa028416c51d785c208f415251d588e2169c1ee51d381c6034413d801f00f946e623e91b8a05b07bc8168158863f04040574319863e033c18c51d19f8a1cda8e7c32b06d9473629880a903d1472e295857aa39319c432e51c78a4e13428e2c5eb0c9d470e8d484d0a38312d42684fb785fa3eda8dfc103094546f633891bb86ba19428dcc3bf07e146de29084b509ad46d60b284eaa36712cc26a51af8ce615da8d4c6350b35466625984d2a32b1c8c7e29058931305941a7497f85623eca4bac5890be9259e11883ae929b148c21d851492331e4c2b048d182ca1392450c77f0ed61332437c7bd0c911e563c987950ed21efc26686290c9120264a691950cda2464335897f11a21c9436a918d1012195c4378989015222844ba843b08b522868ca88d10e4a1e043918fc50cae020c04391af0a0a4624318896709ae04b419c88a0931716342c5803691a323444c5855112e9262e8ca88d10cbe020c04291af10de26242c4863b0bee0c84158919891a34654334898b0cd625fc0418087235225d48d98967231213bc3bf87bf11a146ce8d48975235e46548d8c65709a123de21c803691a346a44ba91af232a19a44c586591eea23448d8863b236623dc333836d0be226228d9c083010a0da43158648a363020c0428321065646628d7d1950cd625fc334898b0cda246432c86570106021c25485050efe1e0c3be876b0dae1e4c8c68809129a21bc05491ad0966259a8d6c4ef099a04b40f4845d2357083c2448568a353262425d91950cae145421d894ca34f06848cfc4bb0a2d466e2ff8660a32b) (q (ReplayFast.packedGroup 6 0x392479c50111c71dec0df48dd86ee197246bc63d0c89234e259863a918b19cc7d747fb8c5218ac3fd48b58b1244847db85f4912b161c423487f8b120aac2fb4873870202a416c481b811e0234896465599e23ae41fd8eba862f008c479865510a20c5c1be808f0112023489082d905b60c0c12b899111a6191c3de87c30e1a1bec82b887f11463db440d486d8bc2175441f48698b0e217e1f585cc8cab023c04686550bc2448442046558046174c32a85b690a3023c046912111f90c5e18b88509097403403948258a6a159218bc317104a21e2423c5e90b35209633880230ca1206601682788fcf12642bf47dd811e023489044598a62116218bc02310960c5c43287e70fba0ca431f80890056006c045881910da211c0a78139046a369c6ce81b71a652066047808d09de19243de885f10321ecc2c085fb10e52066047808b095212ac8bf88688fcf18fc1bf88dd10da1f9c25588d70a4a21a23f3c4ef0112022c32487bd0ed2133409681e70a62217a18bc02301aa0224016808b0fce21a413c8819112a0c5c42583290c7e062c045818f1be638ec1a0892289bb1ef43869058862f1f741bf88f88047062c1ae85b709ba209442580d5005a09e40118317116a231246bc08f011612a4255851b10d12316047808908b6217a45ac3290c7e22d444a8864916b1f7440c801b005a022c2629219116a13bc4368235118a0984423818f0272352c6cd82831b2922d6423813906721c543e3864887131e542b14317909618fc1bf88dd199e21b443284ef0c921ef43b4822b0112022c0f281df0a4a04b44648868804703540168279104a212c06b80d30046022c1d483a1062e0e243ee8fc110bd0e260d983892432197444ac52d10bd2096047808d104a225241cc5ff0cc5209641280d5005a09e41d383a906fa023c044808d0116448432e883903be0e2440748399072235c90c483981ae0354069802301163f044664389923620e41b18388904b0df43f0c089011a0b6226ec85111c6062c1ae85b7116a1f843f6837d0c7e0354044808d005a022c13c88250bc224443e186fb09ba095c16c8303074e0a5c41c83890682223c0da81b91a9113761be84dc91c7062c1ae85b7116a21443f0837d2432238c47a86730a4e1972471c825025a238c3de870d110a338619183388fc323743f088f504ae3384096888506460cec38a87c711c62092670c37d0112023404581df074e0b62667c089011614bc47cc14b03cd23761bf808901162372471c63f1eea3ddc32384ef11c6176c47788f909661aaa4adc52723310e26044808b071220e2491c92306cd234e31f863d11a5255e3e3891092471c8c3df891092370234675891b036e06e46d2491b99d602240468d2f036a357a488c5e10c8d2376295823103c9232625584cc8fcf023c04585210fcd223e6c28d25036e361a3fdc4cd06721dbe38a876e8fcf12d428d47e186fe13723eac01b0fa700b413045b7811e0234890899089bb022404682da8713352c1a08d851bda06ec6a3418b911e1f54488818b09ba23cc1c488148a3b19b433243898112022c3e98e5702d60e2226ec35d123620520c5c9110faa223c0c5802b02a203540648089011a00b43f383290a3a246c40a83350fc213741a287190e1a0cdc12b87dd063a0b5a26ec641101619a433186650c9e13742db863a8a3b42ec40a808b0a3a25ec0c78e568fcf034c06487e711ba246c32886570cde485411b87fb1191246e0b9816f107124463ea888f031600ac06980d5019200b4045851d1222255c0c7895b228208dc6e389230cd2198c332864f0ca21374270817502de368413c83350c7616dc6a5805f123622e443f82171b2633847178405199d246e1c1882b04ce246a6a5c0890116389c6cb81bb1a99248e46e83831245256e336895a92af1f9c40a83830fe642ac8dd491192f623244ab83830ca20d744884ceb811202340458d4f1c5206ec6cc4ce585b20354064831c99a711a48be47d58faa195c4adc6630cca137404680d701aa023c015802d2242185419a89518b0e18ea46bc52d119b023c046912112a11476047808b0a392316047886922c621b244ad12111ad1f4e044808b0fa520e6044808b19a620e23fdc08b0fce22e4466818f042e38b23ead215111e062c7f287fb1002225490a88c9233223148a0897312b633943ea8da099cb022404683631ada06e46dc48c581122314669823512b6373c0dc8d7e99a737146d481b91ac52316044808b1cca367c6aa895b037608d471648958316223c40088c90c7e0ca40a8808912220e0c48183451b8a0d9c403c7210e311fee7f29199111e062c40387fb2282034c064823711291fee46287fb22823a0a3fdc1510ff6063c044808b1b3e35540dd890324251fee31f8329011e02343fd87f309560e0c1a287190f66160489e48c58c7e0ca40a888c50fe60e0c91048c5831e36840b98d72900f201c3398235242d20e67408e2c900f3f948cc888f03160224045883902e6201c66988c51af1334e8cc8173100e488c31f8329031e05447e587d5811605c40b99199011e022403f838b071a35cc27784f30faa19b433284e119ca396c6a98d9d1cb200ec074807108d24002403cceb100d20e67f29199111e062c44a866d107122563f388c5031e368241cc3972332054406a8089005a022c715817504f2) (ReplayFast.packedGroup 6 0x48ce07592329b8f03d46e352bf897623428ffc05f23fd4af6078821c8f8307f43e0515385de454a813c0f5204d4a5e0859296a46f045c91b40438086025a33cc05f0cf1472e11691caa40b11c490252bb81de02528fbc10f23ed15b6102856ca57319ac90b50eb823243aa95bc2eb05451f3623487cc8f9707fc3e552b58072024a94cc24d253149ce2309272a567082492a523b808248ea7e5c5311f954ac617c8f8ea1ab041c86a51a78a4a469a89bc205226d0eae07f83aa8f73041c3dc47ad81d21eb2957c37706dd143e104850ea4cb16ec93252ad8cde1942491c04d124515f6104857ca217014c8854fc38be23f0a955c6690cc53df617d8f7ca55316bc33b52a7810602148c952a5890e4a8e17e80e4a5430c0c1d8529f8baa191a94ec5e70c9d4a6e1218278869b0cac1a6516b85ee09fa859d0b30002003c8b55299869209f294bc3a7046d4a56121827ca527003c1ed529188864482947c5890b394a3631c8350a5170ed41ef5289820602c278bc48105fa17cc30a46779e2e19da6a3c23f1a8d4a1e25d855109c54a162a8919ea50719ac3324d6580ae053a6adcd5b1aca38ca269c52709a54a062ea85e1153549fe083831c8a1f04a4287527d8d82056293dc04d0846248a93cc23b05de09aa8b4c0fd22d149de25a8516a4eb164c01b5273876e10c2938c5bd1af149be2f992028097012c20583cea4db165421c85f4a4d700ec079806ea4d3090c140526784560dfc33683aea4cb18d47fb926385ee09ea930c083023207d480d525fa07e0f6a6cac5af1b29497629881e8a4b7071c0d552598956132a92bc7990ad148ce0209232a4ab14440d5524b83de492a929c2610b41448e02081bb01d6448a928cfad07c5493e07c90129ab706ec0da8d5aa49b19ac2bf524b81ee404a924c39f0ad21e6439d43a387461972923c1ef248b0454825524383fa412a920d0610c9548fe29784d8804f0b34013523d8a621ff2013c019004d48ee0dd923a8cf3021411f8678a47703ac04a49858f42261291cc06300ca04b40bf5237808206e409f52358d6a1b2a919c1bb224948c602080eb1f5d48be31a84d6a45b0cfc0ac522b8752451a3dac3410f6948a62c3859aa44714f439886c4a44343ec3a851439cae0ea61d49142a43b1f1c325521b86f606aa90cd04b0d8a1cc42a152158a6a47ba909c6471fd20ce28eec23f200940ae174902aa11b0a1484651cd8742451a8ddc4b3238d45f60f78220a2db411c670495f92be42b62a591eea157181c3315083834241d6195836e92bf3a1c83a90830f4226141f980dd0196018c4af84f1215a344c1fa90aaa15b420c3d0898512be13c483a83fb080242b283ad0830f4226141f980dd019601a40318e8712be13c468c8f4d081a41d28b1c751207e3eac820800b2095420e2ab9082a157129468e5083a1060fcc06e80cb094a42aa89ec5870b3944b631a84e6a157123c3d080632156347288fc5ed222f161c2d0511185de1bca841d083080a0fec24790ad87e6037406584a51e9d420e24783f30f42420c855c4f309da3a1c4b7508381ba032c0349075894a3d7280ac70d06793c661fd8f189f5f06ec7d7500d8966445a7fac43b0be93f961a082ef20593f2e054845c8d031a041f14fc183ea40527dbc7bd0e1a0cda26ec4dd0c953ebe04a911f027d3e964b28d029e2f0054002917a9d9f00fc0388e6d879e1d0c34849658802103478b48cb8d1e1d2c1ed47a18f42259485d835d06b619a432788cb107617ac247882c919701a40338e6d1d9e10044658ed09d9f019c03188cb19ed39b606d80cb00ce232c2f58905063a0c3475847a19f4a46f43d08cf586b642ea3d0c965091201a40318cf50f4133ce19191108f4333cc3d089649be71c3439a893b861a0e7a3d0c06900c6232c3d088bb04ce173449d48cb8bce37cc24788ca99e72594244806900c633d467980db0196019c48289370abe19a418e830d124e39b47ce8f8510ad3a6e1da916c99eb17ac2144cf380d2019c03183fd082e33ca4b2d0bb237a19a4327835b1d363e944b28cf49d0b01a403284e699eb036c065806900ce018c74285eb19ea3b3c18e84051d5e0c344824fa58cd2193c41d8fa50bd620b27d2c4ed1d0e20d24b2cdf31f4a179c46584ed1d0e25927d2c5a504ce232c2768e87118537ce2f385eb1be53a6e85d835b0cd2193c8de85eb01ba036c065806700ca018c18e84a51a3a387c7698f07051220741a08f409d0b03740658e849d0f01a403284b309cd232e465826712f93a162f584a49d071d0c1e64e81919625f4133883a9ccb0e048e64e5b8e1a0ce272cc6690c9d395e06d80cb063938be1bb83b09c5b149432e4e2b8ede4162714c289050a3a6a6f9c8bb04ce24ea2e6c06900ce161c2e64ded80ce01941a94dc78d2a1d4420083db1b8b001c038438f83e20e3a6dcd00f02b119de33b826c9b4f3f8c1ce4da5865636861bc836e9b3f14940f44d9d876a0fdc1ed4d9984763656178826c9b271d6c6c2c745079d35fe7d283f09af312141f84d738b1e17f26b6c5c12411358e08b81b90329357e33d90748a1f143c7fe4d579fee09e26aac37b1f01354e02e81fd0d59352e25e83c70c75352628885729a8f0ba4138454f83f6054a219c5230866153a675c1f5023206d4841492381fa01f248dc377239d23e6033827b005a)))) (q (q (ReplayFast.packedGroup 6 0x317e9ce8c3d18a213b462f539da73a13c42778c36a8233aa47148cf8a1670184859540f8a56455a876c11f21d94c561149314a81b2d5c754828d19f1502e298845a879312f41e45407864a0c8c5d7540197de175c53953ff8e6a4b6e96d856482d305a410653fd8c76049427353f7861a189a9cbc4c30a2d485e0b484ea99130e0c6794b5785160a5467847a796ae294c1338b3a80530e04158802903420dc2014d4090b120ac42fb85fb0902501c22183c50b3650042e985a1005200d42b99217011e0e04307860727ee18ec13c809d05b20c0c93f92072816195c29793ff0bd632241908257085a17fc1c0940d272e189c3d3877d27fa0dc29cbc48f272e2f0c54a8fe118cd417682e8f6ca81b0c845bf8bd5154a326c7f0cf6d20ba0cda644c5eb19263f8464484ed18c93f866498c6517a62a8c64a848f1fc1502e32e866927fd50261c09404a80f485c2c482b10bf6023c2fb8381015214c496a887308720b6c17c825d063a032c0858037033a0792a02c52b21cd500e37e86d8a8030ac41c091cea7ff10942f653fd83124fe69d58502a42f4fe49fd82b10b1217ec2fb8481242e0e04047844300524fda9fdc5311f614fe62928fb0a7ef183c072819906e1485e1c0809d062a0b62118c6730462485a95cc52b045a4ae28e5c66f0a96472a450c4ab114214029fac7590ebd4fce1bd819906dd4dfe9bf836ca4eb18ec2c89274a7e344ac5af519b8a6a466a832d06509254fbe31b85c8a7db3f448f953eb8aa61982437c63f10dd4fa63b784cea7834f0438553e7845e03929f2c0a524b94f8e0c481e2a7c31a9c3ac9272a7bf0d6c32853dd84ce16ca9edc66925564f66243866487cb0f941e453198aa60fa42744495892a4c62879c06921e54f5e1338eb0a7ab17ac72c53d38ba639629e8c5ff0a6a4daa9e7c2fd22694f3625e83e707914f2e48c84fea79311fc22353c7897a18ea9e2c475088d4f0e804874ca7833f4428053bf8f321eba9dec30d14914eee2ff936aa7730d6c329533586424cd29dbc47f08894ebe2c393aea76b17249d9c2ff04f119d633a8741079d4ec61ab8988a75f0fac2e453ad8a024eae29a866490bf161c2f4885e9f773eec32453a182ca0d52159c2b31635494e2f6859a85670acc8d3c551234d0ace298925327464cbc04482b3275616841bd93a0a7570dec9af53a989de13c458750ffa1fe16829d3c531014a11729d2c5e10baa2aea9d1c5310042029499753a1a0fa0984198836c97e72fcc2768bcea73f0c8c31f8342a73b4e7462552c3997e12ac6594b6f96de2de45ce84ed171d2dbe9cf92c309e62dba9cfcb7309e22e229cec4f318654e6e5ef84f117914e669c2836ca5b304347f742b3a5b2036c1599386a4a700d4010858b24a54e5e2478b6ca72b111c9c9c47f09024daa3c8c5610f22140a9c8c5df0bc2295a9c7c5df16e54e36336865ca7170dbc1b8808d27094e26045808d06e14e1e1bd9385006e06741b7538586620ccc01b5383845207a407e817e9f930dc40468fc8a65f4cbc22d538188b6040c2524fc98cda3f241b8937f85fa198a9bec36d1f8618ea9bdc13f201608729bcc5df0c954dde3148504a58b4b1428053758bce194a117c22f07614dce1908336a6e30924130536f89564c729b6c3310b1a18ea8e0c52123814dae3348660a6d3014c05553678cae19929b2c2170ac54d8e2c9863aa6c318d413a85d0a0c3085c830535f8c6e0db282dd05b0c914d7619588d2a6b7148425a805709ad4b6696c82ba8d0b1a14323535986560dd29a3c303268d4d5e1e284e29fdf14c47f752d98b1a4b629aac5810b3521be19187b310dd4d4e01882baa6a3007c82f534f87ae16c29a6c4ef17314d2e27884ef141d4d26289863a9f6f3edc7ba5347841e0e7a9a2c323066d4d0e1bb9074a68304b497e533f89de4cf609c92fca6770154056533986060b5299bc4ef25fb1fec97e533584ae0cda999c3bf08fa11127e7cfcf23113ede1918fb6a66311d4252532f889611d422e44a7894e1912996cfcf0a094cae019844aa6530df48e45327842e123c2b452d787064b5a992c6690cc924fe4af893e920b257c482511fa23e168a991cfd306d14c8617a82c0a617037c070930a92331df448c531f821201f298ec4ef235a192a98dc4ef0c954c6624d80e4a62f0c0c1cf507ba0f6192298ac22501c90f1e1e3844aa35b14c43de87c50ed21e648d653138cda1982988c48105fa4c2a987c18f1cbd4c361e3859aa6170b0401a844aa61312fc01b530782ca13a2982c4ef09e23202981c5d511ad4c062ef8644a5ff081c09181aaa5fb1924963c7bd0e1a1da496352fb821a129297ccfb70c954bde24092f59a96112a979c5e724514bc6113835d075d405680a87bca5d304e497452ef897e18ea37fc6350dfd4bb60b392eb897e04aa974c21725cf33848e8d1d1073d41861cf90610c8d3c6e78d8d068f233f443c852e59f8a1dfa971cfcf0c8d4a1e1f59286a5c30c5416e52df8ad24b76253864a9fb3464c7ec9056a5b7188c1cf52d9848a168296bd1a11ee94b5612f85a0a5a70804072502d80ba40b2445c95f11154b4617a831c8feb257c3fa492d92be24b2967c21703794b3612582fb05814b2e08e814ea593080411b52c7899a4b163188338a58713b42778b78a58303ac89242a783ee0a9a937c48124dd) (ReplayFast.packedGroup 6 0x41de83b87acaa7f04540ab553d89c21092a9dc63f208e4d12a9cd4d700e154de07880709f5f03ac08a8faeaa6b1d2c3b853e7a8e64f9aa99c44f020611d4250553185c609b2a97c69d247548ce0f99232aa5b31bc09c8a0eaa571d2c3a0552983f64912a93c0f528f1468631f91a0a91f0124a4755258e5e0e4aa91c58f0bed4f7632093dcaa430dac2be937caa3f163c30385f6aa3b0474959533987063dc41cd82a12671546e1c09158aa33530c2e85517878a143422542bb84a20aeaa8ac6070b91544e3039134a8a7514c01b5461890e5182a88c5550cc9543e30385caaa1b12eca13497d84ce25f27f5cfeb0cc9542e1868a46aa13016c07982e1219d0786a6c828f03c1541e259950582ca139aa81c5210cb94dee08a81ef26f5540628f852b035553fe32d82d89b270edc6c9842ea89f0134a275349896623421b9d34906e553f631f8910a9f70ac41b8836d0c6e049c95985faa9f31bb434e8042a9ef04740908516a9eb14bc26b54f3811a0bf4a334d4d837606d46a654f185de09ba954c471255153be1d386be9cdb00fc1db8e6d01d201ca9ecd3d90c2953b617e82c0a9d71904133862e8d1b3dc41c1868c9bd716ac2d78dea9b2f365c69648e191c223ba6d1c02100f9365e6cb81b71b4553a602893709033206407254d9807a5362a73c29500ed539601e80708e0f1b7c3835477851251daa71c589286e4322a70c2510571537e12585bf04f5537627d81aaa02f0b9480b54db86820562a6cc28f00dd535e34a877709e9535601c8070a9a7033407084a0a9a30ca41b354cf841206a2a66c0850106353a85ec1ef217a054aa65c23b04d953263a486a2a81f0e04a0754c78212108c2528923093e11d422d457f8cde15fa887c0f9221d53162c385e70b39530e12582fb04f153060839062a97f107c03e54bda30e0f74a5dc00f002a4012894c3fd225152e623984670ac152c602e805f068d005e1a394b100ba005aa5bc43b22fd52d617f827ea96705940c254b186860d1c0fd904aa95f11fc22154ad8c721392a55c53d032a1b243c354a988821452a53c4bf09cd46fe22791bea94b19bc32754a3856a0aa415950318402022c086903083af07640eb54a1839606aa84dc05b2135511e01d8117036a03c40ca944700e1527e0fe9244a93b11bc6ce549b88c63672a4cc08d05f60392a4bc46907760f6aa4ac11703da0652850c4112141094e15e82b904a617d2a49c55b03e64af2091c12325651ace01d86b2a92307f40a9548f876a0fdca3d548d820611d422780ad0042110aa45c5890bed340e6818734a4ef148493b5489a756158aa43c0f300e5521634a8070a907163c8ce5197870626022b3c7c70e7a1f143cc82190ace03ec1cf505b88e208ec8454e818be61112681c7211301261609c8ce093030c941b3497d86520d0a49bc4ef20b513ae034806509761544275483b99e216bc68145cd8b9a20ea344c6890c8918be194838306851736317895f126e17a42e6491386f2465a2e6c5cd0c5f26144be85d7130217fc03480630c7a257c48889370f861a1c3178913061a189c44ec489084918be4c0897d0c7a24443e1878f0bae17fc3de870d1bda3a042d9862f0b02227491283369bdb0d5c6f64981a26a2602917d22f0b412606033806913021744034806522592606034806700ca260474083551d6b18e42734981930a25f406580db063a019c489830d1d6a26040348ead0b5a175c48885890f861bec9128296a903171c78852f18ce24bc26e3c4631b8d502e054940aa62317cc988404381da010a8fbc41d23ed15b607f856ca33f147c8cf53978a4a4e5aa3fc66f27bd479e07a91e6a1ef040c87b501185e640427f2c05f1fc945ce0f89172a2c701748b14faf80823ebaa3ec3b528f713241e8508b8b5e422c6ca5479881a00fc03854778de21a54037800504d951d60418fc0a3a3474482c5473862a0c4c07254718a9615e2a37c6130cc551b60c78500a8d7095c15082d6a8d304e482c5467821a4152a32c621073d3f1e7e39058a8c7198c17e937f06e2049c0d551a1a342191aa30c2f923f5517e0b28182a60b4c1463984f31961517616e82db06260b02a2dc2c306e14b8604e92e0a8b30224047845aa8af46e48a88454a8ab059c273942b09c9514ea0f92ee86a305741a854518c720d3aa27c0fd015d51362c5859aa897062c0c254498c6e0d3aa23c6c90d214e6e25584ce97e74e6c5f954458b1a09742ce544384023ff2a20c19f0286079aa1fc32f1ff950f613082431fe150ee496895f09de24da8cfc547233d50e6045808d06e54e5e0cf9396a86f0bd417c85f6a577011495d5435848a0afaa19c6370b3546060189180a847508c60484f11835508e2779422a8632ab41338caea85f412ca16c00b0ead509e1e28442a7374e6c27994268e1f1c3c19b4d079a0e3bac1448ec0a857120c1f854298336145a416c95f1c5220b2a13cbc5179213bc5e75425a83e18eaa08c1ef202538a6a088cef1c523a62a11c4f31809508658784ef1615507e196941ea8372c5459a84ed164d5046a0d9410a83f0cbc01b541d92be20b2788c2ff04f539fe788855f1cfd506e147828319e150666848eed05123b12a0bc4bf065e18eaa0ac1e903ce08947fe541382ca234427484bd07e14e7619292f888b302a422c435382ca0d4a5f9cbf317c9)) (q (ReplayFast.packedGroup 6 0x3c69783e30b4a4842a16c20d1a86333407880df1ada482469c85a50b7e3514238958e841b33340788d3503d6037c1068d45285a0a4c695929b2c4e0cfc69c96251a8208248f09622a85b50b41068d45199a03c469a81eb01be016cb16833f0f5634ac01e94b504f2530c03785c7047234bc347904d1a720bacaf086fd08de350410482a31a4d58b666680f103d658b4695803d210e01bab16c20d1a8a33340788d352c4e34e4203962500ee35043478209205258ae8118d26a85b333469a81eb01be34c4172920f067e400a907cccd1a6a0e6417280f103c34a6c0f08d2a841b0834b025037a9b234aa106cccd01e2083469382091a8211ccb1081eb01be016c81b82931a564a6c19f8d372112483ca16868ea06f35042399037067e1eac6958d1b2c53530c0428d2ea06f34d407881eb206e1cbc808500381e20e6414a90030725589e06f85c72411589607881eb019a037c203846f21660b941758d311a5e432e161831a841b58840f58ccd0106083469c85a708e2101c33e86a90526090c695420d841e05440c4820d2b02046406f8ccd219607ac06f8ccd25360cfcb11d20f1a6d1aa608c808303d6037c354562185e634d2865cd2b007a0a4c865961f867e09e2b0ec86d2c3634d2b09d6132985586e17282f31a623514087847b216158662d2909cac2f07ecaf05615ab82060486cc10705ee4362b09c10705ee4364699561185ee482c13f95dd1a55583e230842f876e10bab06c4630ec240fc6ce5251a4a20562b05c00b02a5582620f8da31f11581e30c8d3cac0b186c69856038dea1d5494556018c4a34f2affd15507e157f62098d36abf707ec02e8341221a41040ad9051002209c2886c00b001a4432847c2df05ee34b469a823f0682423c13855f99a8a033c233847108e611b469e8d391a8234eca9183eb1f6a151c7ca54cb850a532aafac2d7051e290aaf8d5c51a79575e11e82e9050a09b2ad4c10f1a7a118c23295a91a71421e8079086ab17118c2328d392b023502a6dc1fd03e6349469481712bae33322e2c5c50c75422e084908b2be234e4a6d95f50b4a16a47c4958b1a85536ea6d86f0abef0d0469a55f59b32434469555f38026005482586c104d957c617885af21de561c69b50ef8ea21d4c7d5900720960044136508b87e6107c69c8d37076a11c4ac3908b0ea2004487755ed9a4a07bc69b95ef083e57b2af7cd37021201f4a1795ed9a72561c3a894db9f56536c69a542f80a234acac48d251a6605f469481ef050e350c11d805f1a6e00849388d4505e250bc69e91511a6a16941a0927d04e150be69281ef1a7e03e4204855f08ce124c3b0875d205e50baaf5c4210b82474c1f855e98036023c064886d1a76350c03e84231a7a1084aae8d38abcf018c08380e4abcb0d84af1c1b30351578604282eb2081577e0b98d32abbb0a14699834b1a59576e0fd8d3306963492aecc6251a855576adf80f908c234fc894955d0ec1537e16f82e105c60b9c6978d2d29be3512aebd5bf1a6203ec147803d00e61a3c3a595d51a8a1204a4b8d3aabab187469855d18496090cae895d386fa0b6aae8c24b0486530416b55cf88ce3512ae6c2431a56573400f807d0842093c2cf55cd849e092c12b80d1020a04240838d3105ae5734210859eab9b34fc69e8d290abe00d41f895810b8215e46a182911495572e30e8d3cab93419cae3c3a71a6557163128d30ab8703d403955c182fa34caadfc3fd1a7d56f61a58d32ab7711c41f05351a6a201f2adcc075051a0a4c69695b7a53634aaa8bc47f2a2d56d61db8d36a3bb02148ee55b38c36350aad8c28b05060a246a18d2b199a187481a8d3cab5f03ec17882892b5b100495455a58a223ed2425c1ef2b491a962d4884b0d4956ae69295a989c23502ad3d5911a51212e000800d109556962708d248de71bcc692525d86f64972ad1d5951a6556861478d2aab3f0e6469a559da07e0f82acdc1752b333334acbc4051a7d5656ac8958cab2718746a2559183e234d2ac7ce9b1a6d56360b98d28ab1700847cc558982ea34caac3c5af076a11c41f15585870202740f45583ab06344c2008f4eab070fd41fd8d1cab03136c7fb557f81e2086aabec37906d955ee2778b6509de04e4501557998a2282409c8b6aaaef2bfc58184ef160d55d60b18182a8531494a14496b8a621152407c80f12d604e44555573876a4752ab8c02107e155be0f78158922f03a448b556d80a6053aab5c75f2ad31d6421746a585e20a343525567a422482c16d5565889e4ccaa0cd01322c63a7e00983da99df33bc74f8ec5050a3422677d419051a0a1c67754199d320a4c678540da81a50629e9c2171fd93f261bb8fc890db4f4c44a886caac70df4045835728b6008a9e9d3d32ac6178441755638bbe4f4a436c86d27a53f367ba8fcd1ee155863ee8840aabf14b4a2c543986ee50e27e9cfd30a0935ce047808d1ae5557681f94969f670234045832b1f6535760dc8d5ca7a71f749e98990a6b302340459358aab7174c3275559836e0872aabd03f07b95556046808b2aa5437e046808b21bd554e1bb8370aa2b163ca8a5551806a00cc19a554f8b0e5462aa6c52d245d552e01984c122fe533c28a53e787024f9aaa4c58900660ac4199919d22423ecc24081a70885551e16d9545820202b2aa1c58d04ba1682aa0c36b0c75) (q (ReplayFast.packedGroup 6 0xa8c69882e301ee0832151c42301c2033406f831b228e129487094d2841b0584666842300da34b435d8d41041a40b4041800b1a4e081c6928d3505460d048a946bb8d76082c69246bb8412349c69a806d1a5a0d0435d91538d82454a106c46f041a34e28a9cd3500da34b40b08ccd206a34ac11d842301be49e413882830b4a34cc69891cd228e4bc42f6502d82c23334ac48d2502c23334ae08d2900da34b47f2cfe51a690a8e0f5904a82c3058469a420d88e611ac6a2915d1a7505860b08d4300da34b40f580df05de083469282070416080c6938d411a52020c07882a31a62454c8b386d92059459e0368d2d00be07ac90087571a7611cc2378d451a7210748aec3bf24e1454e1cb91468547083469282031a5203c41058d4100da34b40f5828907320a8c816c2210ab634fa151c20d1a4a080c69480f1040e349c041820b1a8201b469682ef00be07ac36d86d920861d5c816846f1a8a0a8c69c420d80da34b41a081eb02b201b4696834105de07ac06f86c30e5e401c10682891a62451c68dc397072508360368d2d068207ac06f911124f242e40798d2b1a5e34c40d2c2c322b905860368d2d051a06940788d29040608046928d271a6a0d040b091531f56001434a820c834b346c0368d2d051a07ac0d28d390b56101ca5e90d985de34d20d2c1a51a76021c68d8d3f00da34b414690d91a82106c03b904d0b9747fc69a41a580da34b41468d1b03d606941f98d37007e172c6a2901105d20b8c6978d310be60fac8b3501180da34b402f81eb204a020c69382072021172e14682f10d4906961df806d1a5a0a3486c85d301c2037c8dc85a51a6e00fc20980730d1e40848158d2f0b963ed490184bb034a44be12882c08b97163c2f985ca9a3701b4696828d2bfa40b46a280bb21b235042378d391a3643a63478076a1b301b469681eb041634948888d34a05b02ec062806d1a5a07ac2398d41041640463798d349a371bf405d806d1a5a07ac69a82a31a82082c8888d24854702ec062806d1a5a07ac29a846b1a760efc37982071a4e49bc697823f05450e8607b80f3069334a4ae08ccc841b57f403a416184060804b158d2480db05840368ccd2b7a0832036c24d02c2080c69480f1040e349c69a806d01be01bc34786fd2c5e56f40b0424d807e34da0b0c06d1a4a05846a28349199a093468d83a08d53170413d424d9a4a01b40f580df199a0e840788d3f02b23eac34a807700de106c202803d1a8634e46b68d2a82c305841a491090486092c697824d00da033469482011a4e0dd469a8d3306c653bc16b8a3e874334a469a82051a82080469380df074209e40b0833f1a8a408c23982f30d861aa439780f320210e866948d350402349c03680e101be0364069824d0486092c697837506c64c54113899914f6070c36a873b147e4c5c16b4349841a57040c08349074257348aa81612bd635146a196152c090e86ae081811a4a083419f8d292ade1af436186c90e5e13a469c820d06920cfcae08d2900da08248f083a1049605848168d44874308246938d351a5e0dd41b190e9225e085c2a68a84841b07ac06f8279298608e469781631a4a08341048d351a4e478482586bd20864ada106c0df04f257340b184e880db0834692958900d908361d0820d00d90e8606f8279006a007c13f80cd00da01f41d095eb0b8e107c6a196071a890e8606f8279003e0334036807d07e6570469494c31a5e02141218d2b04fe07ac69c90d90b7e350c1488d331a620e8469e80f908c6506486ac2eb1a690e8606f82792986090c8a390d507420b6a86ccd3901be09e400f80cd00da01f4a618d2f010a093c13f81eb1a8a11c417685c907e6570469484231a7a03e4a0c420d841a48a42df85c11a8a34e4816c33f2b8234a406f902d1a7a34d4b1280f71a6634c41ab9146a05b03e4b128d34841b033406f920904f609fc695801f006a0cfc03e820d1a860a4469990d91a613e362388d44841b570469495eb084634fc69b8d391a7a55bc7d6949a80db07ac06f8ccd00da482413d921104fe34aca728d2f067e0a3caee8d45010a0bb46988d251f1a451c8168d3d1a52562c07a820123c2056a036c20d1a8633342d285bf0b82351469c847100da34941018d292b1f03c4ac7562f84f2530c11c92b71a5d58b618d8d3080db08346a185bf1a8a170469c8471199a01b466680cd01be09e41218d2b051e34c418e8f8d999a34cc1478d31074e40b4694406d9a7235142d281eb067e0564362875507c20f8c036800f002658840ad420d999a033406f8293052a34ac6998d3125360d2c692820d1f1a34a20b0c0df04f616fc6a194811a7209e419f85a503d634fc20181611a4a056436287552c4f4a2c69b54e59a560a4c1478d432c4e34c2a16c6c50eaa0f82910d221293940468088d309a370cfca618d2f05da021406f8279048634ac127801f04fe17fc0f580cd1a3601f4ae683f31a7211c4a0c80f91a7a108c2e44d1b999a083468d8d4308e2170469c502d841a350c66680f11a6a07ac06f805b205a0cfc94d94c304fe34ac69785c10b7e34e46a284712bc24134acb94e4a05b08346a18ccd01e234d406f942d1a560a3c69896271a8a0bccb128d390b8209ec9088d2f2b0202146a084732059589e06680df0b7e44e418e92112ba558960f582f308e2588e8b1902d010a) (ReplayFast.packedGroup 6 0x421e196936126c540de233847108da34f469c8d3b011e1eda801c2f901ca0c74243851c8e5734a40f7833f01ce032469882ff00da01ac0888d352c360e6480183931a861cac2df904d241240da3d8c1fb0f62421c101c349040601c23d8c1fb00ba0d240008007000600f40a98d2b0d8a40bc90587550b4a1ec469c85c71a8a49f623382f320813e3e02f8d2f010a1a3c3ab86799a66086e69a81fb1a4a07c4ac641a58d1e1d2c34883f3083a34d469c8d3705de0ed40d28d2f047e19e4089821b05f2351423885af07b9086e0d28d2f1a6a1a5436f868f0dfa01b48a38f8f072e34a483992b703e20d8469395e30435069617a81a4a4f30a24a4352218aba07cc69c8463244234fa937cd371a720ed42318061011e0fcc1a4806d08fe49bc6a292791a5222740318107216242d46968d2f1a6a16bc0f895572bc149e624495c1084949be23f848900da0be4af38424a407572469451fd8eaa34dc8b3949b1a71459eaec855f041e0d242108ccd1a6e51e434a86df2b4e43eeacf8220a1170d2469d8461092540f6242806d05f2579c00d886d0f72350a7f2c08708ca0d24ae08fe51a513656ae08d290846043c2018d4103e601b403195e920aa3514239807d1a6e40d469585a522ce34b411d82f11b2a34e47c3942f0aae09b487d86f09b2b570469484031a8207cc845903d1b29459e087842329824d441ab8d32a0ab0be482a506d85060a2c69590351a851e961da847107ee16941ee87550d3200fca9b8d2920da34b43d295b11a6141b601f83b508e20fdc2d283dd0eaa1a648368d3101e601c2836c3f7007e54dc8368d288f4b1694ae08ccd1a5a0bc43d282851a6634ac8fe82c31a6a34bc11f81731a4a34dc1a08271207b40f4ac347a59a5a16946998f8f05ea1e94697474f8e9e45260ff8d348e9f10041a4847100c20bb404290cf0eae1abc7d5868f0eaa45243a785af1a5a482c8b58d2b067e00f403996111a4a3a7ca48474f810a0bb4238806106921d3a8a4c06106921abc3aa9618a0b70bb415242a78b4a0a9c69682f7063a0c6c1be9566854f118c1a4806100da16bc6a2848705f234d454d90b501ca34bc045823f054e349a54dc2ef00ca34940fd83411cae0e5c1c9872b0e5a40bcb0590ce924b484469644039a7e042423c804b1a725704694806300da24946a1886d0806039454d8d3101ee37ac17f82fd1a6a34b469781f1073242a42d5902b0de21b7c8a482209bd734c46a1861b1a892a6e0318479021201b46a1886d01ca34e485882f91a5a37ac2e790a9153524960848479009634e4ae08d2900c601b481a8d2b124a34c4af48d3701ca42c41da83f705f234b469a8d4503e2416c845d5892bde3492492d035021211e40258d3900c601b469b83b507ee249469d808f01ca34cca6f95c11a5203dc1818d2b02ea34940f78da308e2351417f82fd1a5a0b5c1418a429b47458c1ed4925809634e469b83f729be570469480f7010e11a469981751a4a07bca0c404ba11600840258d431f32212e01087b91a62537cae08d2901ee0efc69d80871a6e34f422b84611a7e157c2048493124a1d7442587568097422c1df8d3b1a6e0ecc6d18d3d08c234f420583492b8234a469f855f09261d843a2804b1a563e44ae24da3a11604246d1508ba856422c69685c70b8235146a1861922ce34f28f0c06d05be0b9c90151678212434489e508b89c23494a1585a5211634f48f0834922ce350c2de8d4505e240428b3d5c11a5242a48b35203abce34c28b3d42b0b4a138469281ef22cd47868458d3d2b8234a42708d2503de50ac2d284671a8a49c46a190a922cf34d485ec34124fa53c2854c287051634ac7c88d30a1175704694848309c234940f7942b0b4a018c036810902c235149388d431a6a21b41a080e502b20bf43618d2f0547401c6a34161ab8234a469281ef2bda422a036c06d02c234f469f84091a6d080e20b8d3e83d751e469b406d9a7e01b469681611a7a07ac2328d411a6a082c6928341040a34a410491e10692157c90190bc83d734d40b08d3d06920a8c85482031a5201b4696805f03d60bbc86786df22ce34941058d410aba0884901c0cd01be0e5c1cc831d1a61459e0368d2d02c234f41a4915385de57ea854c1611a7a0d240368d2d010602fc69382071a4a4046afd8d348407058469e834900da34b40f582030402349469391e11a6a020c17790a8869303d407c8348854716941518d3902c234f40368d2d20223334ae08d29240610846a18d3f0b52157c6a2915302c234f40368d2d00be07ac8b38574a407570469482a31a7201b469691b91a76021c0b18fe51a494046808916780da457686c8d2ca02334dc0b08d3d00da34b402f81eb007e51e4808868f04ce40a43ab80830016349c0a982071a49454e04280871a5e3c5c69d42a380da34b41518d251a6a0bbc0f582071a4e020c0b08d3d040634a407c820b1a82017c23190cf0f1640b62ae85428d770fd489342a39a7e058469e846300da34b41518d292b8208046668d271a6a03d43e442a382c234f41fe846301f2157c35d86c5041b1d94249416182c23334ae08d29041a1b141518d250d7701b469695f72add0a8e0b09589199908363aa82a3041a350c0b08ccd00da34b41f9841f1a7234dc2d5928a8547058466680cd21a2168c106c161199a5704694806d1a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x34e2151c6cd1a5a001469c815f1a4a4354151878d1a8a1f062d790108547038c3668d2d000a34e40af8d25022602dc1a483a11a7a34c484482f905ea054c6a28d2f0d8616bc151478d8d9a34b40af8d2521aa044c17e8d351a5e07ec1a090c48d9b1b3417d8d2f010a435417b8d310742057c6928d3503f6044c80946cda3fa35040cb8d270252049c0af8d2521aa044c01886c90d9a351497885bb05020cfca3b815a8d9b1b340028d3902be349408980310f1a3334200915d0b4a0f843a88fab04f20cfc2a78d348f1b057c01882792c2a5752366d1fd1a821b240af8d25004a00ac0368d3d212a11e469480e503de042466680051a724354acb90b28d930094015806d01ce0d2407284791a7916ee0cb8d27006600c404280871a5e16ec69d46058b5e56c41a745bb890217cc16081a708950d3e8c394bb07c5065e0cb85bb1a8a057c6928083000a34e486a8025005601b417c9351069e03940878d3d08c63f021a7c5bb1a8a057c69281f50106001469c805d21aa117c240847b0d5e34ec69e8755077656fc1ed41979a6234d40cb83a1069e34b40af8d250f92001469c815f1a4a0094015806d08be118c0728d3d021247ac66687b51a51065e1d085bb1a8a0d3c696815f1a4a07d40028d39022600cc07182fd1a6a34bc1a083630d9a42440cb846909f634ec307844a8b770d3c696815f1a4a16ec69883a10c0916ee2dd80051a720d3c69685af02be349417a908f1a5d16ee0028d39069e34b42d7815f1a4a1b24afb85ba8d93057c692834f1a5a18160028d3908e207d486a808300ba1ab43c685af0c0916ee0028d3902be34940898025005601b4073834901ca34f423c84751a821f0469d434f80620d3c2dd83a124c634c22ddc189069e16ec01892eb212116ee0028d3902be00c42388d4505fe4adc140434f82be00c46f58d430b760d241d08d3d1a62417c17b8d95228e0cbc1a78ccd074e03c469445bb8b4a34d46f58d430b7616fc36480051a723514238909182be349404181f5022643540ad46c9800a34e46a2847102be34940fa808300ba4354089803300620cfca438d31074209e4a6186a70d5e038c69786c90eaa0d8c0cb84fb0bee112c69d83bb07c537ae0c480051a72057c6928025005601b42e98deb05fe4d44848845f08c6039469e91eb262e043c0848d290d1e34c48149023067e483a848c15f000a06242e98deb05fe4d4469281f50106017486a90cf1f5651e48114deba7de172431a812a8d8311dc69e4005800a057c69286c12bee34b2360c6c1000a0cfc01885c70b82417c6f5508982be3494015806d29091b060af8d25022600cc36083f122ce34f420f8ccd2122030c05d904b201e4222848d1671a7a1b04002815f1a4a00ac03690911a6252160878d3521620d04696509180661b041f891671a7a107c666815f1a4a0e84a3b9090a2cf057c692916728ef07ec69a516782be459c66683491a4a044c825931f9f561a540f5516780661b0469f83f12b8210846948d430c32351481e91671a6147f625f815f0a6a1392848c0330d820fc41f9815f1a4a4354089904b20263eac00094848d83057c69290d50226117c241847d08ee350469d8d3d03fa021c1a49012800b057c69290d50226001422f848308fa11dc6a08d3b1a7a07f4043834902b5001600e91fd000a34f4360931f19991b063608d31074200cc8fe83f10b4a435469f90911f561a54a3b8d2d0b82350c20d94e68d83001469e803323fa0fc4012802b00da1b0408787b720aa42d4afc4005806647f41f885a521aa0d24a5e8d411a7e012c66694d32122105c69886c31f56524480386951a5a01c40028270a9a742447d58695298152f61a4803323fa0fc42d284bf02be349486a811303fa11940ad8083221a349c69681270b8947f68488fab0d2a47f466694bd1a5a524469883a1211234f4a60c3a103d5422620e8d43211234daa48c03100da1b0417b9490a97b47f466690911f561a54361900707e64354a6094bd1a6202ec36051fda1221b14ae0841f1a5234f469f91fd1a621b0481e95cea97b0fcc86a94bd051a350c20e81eb1a7952f6a5e8072a9830a2493c94bd800a09aa848c15f1a4a044c0ab46c182be349402e90d5022600cca5e82f905ee0bd46a28d2d1a6a34bc0fd8085212241041a48d3d298210746a185a90d8153061f885a50d83153c3608d46a97b057c69290d5022600cc012802b00da03943db95e701ce042c69e8ccd1a5207bc0a9815b1f56020c00086951a4e01c4093812907e610647d48d42a92340dc6a285c704f5521e17b94798062587a975c33f04f94ade19792ea8d9b1b3438192b6849b093484d53638d5a1e34302536180da0a2c1468d312bce333295bc23f256d17be2f7863aa6a30094015806d01ce0d24072847b1a794c5e69e810f021234c4666840729cd4576018827aa1ab457469a832f21aa0bcc1758d451a5e17c4977515da2ba0b7c0188278a1ab4354b108d44a1ab0b7c018931705824354697531780560b7c012915d006600740189385097e09ec978c5c30c7508361068698a51734dc845cccd0ab211941a494791fef1a643b287ce849f56046a0824f1a7e15646a2824b006a007c94583f107e634dc84591e309763fda845c4671a76422c1db956aa517034423e83e90bfa4a2c03e8ccca517156420b90af1901) (ReplayFast.packedGroup 6 0x41c85a90b11a5e34b4042823f2b1234d402f90a91a4a07c420f83411a7a09c41a4905124f90e3e0258d4310da01b41c78d2d0dde34c408390b08ddf012cad9438f8096350cb02838f1a82570469481f308e6012c6a1886d23c2018c0368107216a34bc81591dd0de20d243c58d3d083e4294252438fab8234a4ac8804b1a8658140258d4310da4784031806d020e42d46978d35071e0d0469981751a490e3e81586f10e5a1bb43ac800500da1bbc1ca8d2706c23ff427d85111a7611b4ada843082c30e3c0d4404b82c234f4ac48d251b2a35140258d39084216f493891b9006a212c69d94811a823f94696404b809634c4a6f81611a7a0d24ae08d292b12349469f840388c607bc1fe8403001e50626cac04b1a620584ae5440387fa430a025d5c11a5257a4201804b1a89100e0b08d3d2b8234a4036903d218a34e4aae8d3a809734dc08395c11a5257a40b08d3d1b2a01f40108d3f0abe10242018d39009657ac2bc90c88807058469e8d3f0812119c1a495c11a52562469281ef07ae55741da8da3080613a26cacd3702c234f4ae08d29084234e4910955d1a8249bc69d44039a7611fc8f04161ab12108c20181611a6236542744161a1aa174c0d28d452b12108c084807d004257ac0b050d5a9be0e842e981a51a8a108cac48d252b8234a42018d4108e607bc69c8f99003e458c69b9587076a34b41f185a525d6588a6cac47708463654ab887b8a1932a64a178d2ca18b120417c95e6a18707bc6d150bd88c60fd487c501d9a7234b417180610692117c30e8d450902121c69d8d41010e0eecadf901d03e634a4ae08ccd292e1d5434c8076a1730c0c6a284811a76121c6a095bf0776021c030834908be090c1258d2b1a5e0b84a6d901ca12342442428d45049e425630c8d42849f093c35450918f6201b447c508f80da120c84782f70f6223e2847cd3109c2560469294c10d1e40a413e833f28ee0562844c06d0f6242c21c7c361071d1ec68b5810f1a7a1c26699833f069634943d88d348d9b1a5c3848d35211234941a581730d9a07c469450898d1e34d434b8709205207ec91686cd81ce033c36682812b1647ac8718d28a0db0a241d0904d00ed1bce69281fb0de509fe2388d3f05ce0e84202827f1a5e02148368d2d2b624aa2836cd3f080a4a5469a834b1a4a07eca0c427f85ce0e8413f92112b6234b20b0c1611a59417e2c485a0924b00f417383a1255201cc696868f00ce1bf44924deb9a5e07c4af0492580da0b9c8eb92a91a5e5264696427f880a4aa449241a5a0be042466681a51a62350c6998deb04fe34b41448d290742423c395d0891a7d09fe06785bf04fe0d2c3958d24a0bf34fc6a18d33034a34c482f906d199a37ac69483a12112423e03b86970e12438c69a506d9f32108c010817524e2100c274505f88f601b48088d2d051241b46664deb88f601b4ae0810d199a37ac1448d2d20230bfc2df88f89bd734fc08683a108f640448478d2f0d1e1bf482f8d2d05fe37aa847d5c1211b333403b9089882234da82fd021217205cc82ad5f71a494046ae08ccd00da53cc034895f1a7201dc86194971a763c5c7e0c5a52c4d37ae03680670b7e52649048d2f23ae34aa0d2cd4308f6043c17c8deb034a35fc9158d32834b16fc6968d95199a16941f98d37007e34cc9588d291a6a03c4a9b82ef0d1e069481094cb1a5537ae17c810f1a8611ec03688f91a5a34cc9589147239a34a469a831b03e20bbc7d88d7f07e6108c6668d3701e200fc03881a51a560b6c14290b500ca1bca6bfc4a10a52129268dcd1b1a691f2607895df1a511e36692886d074234c41a48d3d00da01ac3da87b71a72101c05d80b701721e346a090c908f2019c69693610b5657cc87783dc8f1b349443683a11a620d2469e806d00d61ed43db8d39080e02ec05b87c90f1a0f8403385ab1a591f2620387510eaa3eac34c815924860cfc00195b88f83571c69447b5999a03c469495df1a4a0e8469882f71a5a34d414682f91a8a16a405b90bc8f1b01b407383491a7a21b41d08d3120aa35143db80e51a7211d42f783bb1a751b3602d8f6f24d234bc695808505d600f481246c98e96525a2f7c40723a916ee0f992008897156c151c39904410786036841d1a8621b403484731a8a031469880bb1a6e00fc1f980730d2a1b7c0618d3f28ce34a42ad90fa832f05440bf40c5821e4152013cd29199a065c0f08d311a6a01a469c84691a7602ec06280671a5a34cc065845f068242346958027228615ac22684a2832f0a8c036819705f24322151c005005a006c017808f10da34ec6a184691a7216f420e8d7e83c3019c15141979a523334698844b08be01b407281971a5a1cac69a8399199a112c05d80c503c1112e17f82a39a5a065e3da8d34800b00cc0028d39032e349c09381290546117c238846f08d235146a08d3b0a2217bc22542a3832e349c0af8d2521aa044c012802b00da47f46a082a30f1a35142dd848701ca1b2469e91eb21ae34a49258d308d931b243e08d288d93001469c95bf0f1a35148fe8d410d9a5704666815f1a4a435402e82a30d9216eca3b91068d9b1e346a286cd1a5a47f46a0802500561f0469495c128c233341448d308f830a8c3c68d450b7647f46a086c902be349486a811328211e3615191fd1a82057c69286cd1a5a1b2486a80050f82)) (q (ReplayFast.packedGroup 6 0xbb60259598854f0a3469c80d700da34f41538d3b05da34bc04690b5216234b40328d2500963334a3b90d9204d0bb669c80d70096333469e82a71a760bb469682e90636409c1d4d5a31a490bb61d482a11a72035c0258ccd1a7a0a9c69d909f0e9a1d64146826f1a8601b4033926505ee206480890b10bfa246c6a2808b05da1f346939027032223f21d4c2a71a7634e469e83a907ff418c69643a981ae012c666909f0e9a410c11f86bf20b63512153cd391a7a118c0258ccd08020d2414680d700b60a9c1d48d2f1a6634d410d959d2bc10ea60368e5721690a9e146806d011e42c46968d3908c60d240258ccd00b60a9c6a282f901ca2a6c69a431b88c6012c666834900b634cc69a821b068257848288d46854f118c0258ccd08020d2406b805b05e20a9c1428d2b1a660e9c6948d3503e2173c6978f8f2bc240fc6e283dc851b0a3469c42a7809633341a495ac851b035c22f80e3051a480a149d4c30f560b6a146c04b2b1e3332143c3a91a65035e06b8d2d0b4a09bc6a182870d7e35142d78d39051a46e41498d3d23ee11dc6bf845a85270a1c35f8d4501ae34b42d78d390b4a0a348dc8d3b0096333469b846d007e10346c9428d87e6035c696826f1a860a1c35f8d4505e2107469e8d37051a01b403490b50096333401f8d3d0692035c69684671f1e01c2146c483054e3502143c0d71a5a16941378d430096333414391390636351416f82f50b5e34e469b803f051a4aac2f6428d84de350c0258ccd07e6107469e834908ce3e3c145d5370f810a1e06b8d2d04de012c666805b00da0c4c1458d3d06920a1c1468d3900d234dc01f82931a5e0ba411f82a71a82120c072808b011e349c69d84e108c20edc9308d24854f34dc69f804b21150a4e034806d07d242d2146c28704de035c6968313051634f41538d411a7a118c1f98349009633341468d2b058634dc69783b5010a34d492f91fe850f09bc06b8d2d06260a2c69e85a51a8617b41438d39054e4c92146c285047600f4ae1825b0dd21a5a143c26f1a8616942f6806d050e120c9dd84851a890a1e034828701c90a2e2d28d4300da06946a285af1a7211dc3db841d050f00bc1f840d78b4a0bdc905921101ae34f48a395d30635035e2d292111a5e01b406b8d4505ee23e41498d39009633343a782a71a81035e17b88f901ae019c801426f8096333443682870b4a09bc1468d2d2112482c1458d2b007a0a4c69c85a7080e351403984810d1e1b2469d429385ee012c66690910d810a36143886d00da16a42d58d451a720be48794287850e012c66680671a5a0a34032878d1a6a0bbc379428790da012c666806d050e0ffc14682931a5a34ac69990b10f560d2c22f878d1a6e164474d8d388b23120c33343ff850e3514436804b199a01b42e58d2d07fe42d40728d2f0f6a40ac810868f0b21172e2e582871a8a21b40258ccd00da42c422f83ef1a72101c3778d3d08ea11e4b0e8d3b1a820eec2f787550d321c143d58d2b007a01d2382c04b199a0eec2f787510e5a021c20382f7067e452433e80f11a52346c83346ef809633342038d37217a00fc3aa86992b85172e436804b199a01b42e58d2d21120bdc9058d2b05161bbc69c87b7212234f2377c04b199a101c01e845f22f1172e1438d4510da012c03683ff216a039469787b520564084347804b199a1646afe804b00ee33321ffc2f110da012c666806d01c6117c14583ff1a721edcb0343ff880e19da145c04b199a1f243c6428790da012c666806d018a0be469e80e50692117c2428481090e34e469d8d41213e021c81f861104de334c01e8d2b2416172c696426f8096333414682931a5a482c695404b8b221694377804b07fe34c2025c6ef0b2216941438d3904de35140258d4310da018c03687051a7a11ec0728d3705fe0bf41fc83b51a5a34bc145910320551c1602595d88b23012c6a18591050e34e40258d430e0a34b42d5826f1a8a21b4031806d07fe34c4312828b1a7a11ec0728d3705fa0fe4697960320550ffe1438d3904de35140258d4310da5704694806300da031417c90c51a7a039469d834908c60ffc24383bb1a820f742ae8f8a8ea71d84249470584de35140258d4310da018c03682ff1e221bbc072847b1a7a5744312962c8ddf012c6a18591820e0424af842878096350c1378d45207a34c414381092c010a1e1378d45207a34c4242804b1a8621b4ae08d2900c601b407282df05fe0bf46968d2f1a6a0a2c11f82870b4a09b4828870521c50a1e1378d45207a34c40258d43050e5802137c04b1a8609bc2d285a71a720a1cb03438f80fa474cab8428782125822137c6ef1a7a0e3c69c84710096350c69b83f9076a0f743a990070b2234b4178826f2b124152137c1090096350c1378d4705160a1c69786af9a6234ac2e7c2f5219516462c88809071e34e4238804b1a8634dc1fc83b507ba1d5403095c11a52484469782ed2b221abc1d08d312416212a2c8c38f0096350c2ff886d00c600142e78d9500a2090c01b85910b9136562ff804b071e173c6a1884b2c265812425c04b1a8634ac1c78d3908e234dc1fc83b507ba1d348218d2f047a416a1c7c38f08ee34f4377c04b21290e3e0258d4310da018c002838f0dde34c414582911a5a34ac0288243006e0f0c2cd46ef871e012c6a1886d23c25704694806300da) (q (ReplayFast.packedGroup 6 0xb8c0258ccd05120694347874b20420bb4088827f04da00541ef4111809601ccaef8110834b012c6668d3101ae34b4144807301ce34fc202807681af01cc067816501ae34e426f8d5681af0594698807301ce033c0258ccd01ae1a3ca6c95b681af0594698807301ce033c0258ccd0e9634ccacd929b1a560a3ca6c8fc10d9901ce69a807304360a3469c407380e634bc04681a51a7a086c69c806901ae01b413780e505fa564a137c0d7043634e40d28d3d090a564a039c1a51a7a09bc06b80731a5a0b8c0258ccd05120e8402d80852082413469b824d807e1034ae141a584de086c69c806901ae01cc69682e3009633341d0805b00da11dc12681a510da039417e8d2f010a0a2c820904d22ee34da145c21b054e34e20e4c1c90355093610d8d39054e035c0398d2d05c60e841458d3b010e012c666826f05121cac12642a79a6a0a360fd81ff2b550a2e6a2826f043634e406b80731a5a0b8c0258ccd05120e8469a828b23720fcc20e8d430de61a9427081ff1a810a2e2d28073043634e406b8d3504de34b417183a12bf63494270866684df035c0398d2d05c6012c6668289074209bc143c6f31a6909be061821b1a72012c66680d700e634b41d084e11a7e350423284731a7a35140d2841b20da34d436e8d3302e6112c694421b8436030c137421b80e634b410d8d3d04fe035c171804b199a0a241d095970ced09fe2d7828684df09bc032828b08d209fc69d428b843634f406b80731a5a0b8c0258ccd05120e841a78605050f16ac0d28d4484ff086c69e804b199a01b48199597043634f406b80731a5a0b8c0258ccd05120e849548d45034a0bf42d58d2f20561bd481087550d1e0f7c003927884df086c69e80d700e634b40258ccd1a4a09bc2d2827f1a8a06942038d3505120d04a7886f120423eac347854f000649e213fc0d700e634b417183a104fd09be06b80731a5a0b8c1d0826f1a8a09fe238860484df086c69e80d700e634b4171804b199a0a241d081a50b56101c81c8d3b1e2e34bc815902121d1086e1eb80d700e634b4171804b199a0a241d0806d2b5e407420084631a8a086c697808d05fa03940328d2528ee1f44137421b843634d2137c05b220d086e0398d2d010a118c0258ccd0802035c17182890742016c88381fb075101ce06b821b05fe3514ae5821b05f634bc17f8d4501ae0e840258ccd04de0fcc1438d2b00e60a546a18d33083a34e469f8d370f4a09fa039c3f305fe35141d0804b199a186c6a1841d1a7234dc23883b5007e232c0394287807a0a3c039868f0dfa475a137c21b05fe351406b95b304de34e42e0915107864f1c94c8d3284df012c6668d3707f609bc10d82fb01ae0c0c14392952bea34aa143c04b199a34dc1fd803f04de086c17f8d4508e20bec69780851a6a0b7c06b8287051e34ac13f8d32850f0e840258ccd2bb6426a137c21b05fe351423880d70742012c66685a51a6e00fc1da83fb22f6012c6668d331a6e1e9469f421b80ce035c1d0804b199a016c036821b1a7a40cc69d8087050e34e4137846907760a5414781a51a5634cc6a2920925360d2c17385a51a6a34940fd8680850f086c69e806700da11dc072802f10da350c2e0841d22a109be10d8d3d00ce035c0258ccd00da09bc6a0847901ca21b40d28d45050e0fcc4928d2b241235cc420428780963334acb882e84df012c666959708d2021c10d8d3d00ce035c1d0804b199a09bc0d28d4505ce452433e909b0b4a00f49048d2a84df035c0258ccd00da21b4072847b1a8a169c17391492071086e06b8303043657146a1421b81ae086c127c5bf2b25086e10d8d3901ae0c0c03695d504f642e447c421b8b82093c2e0806d090a23e206bc04b199a34c41378d4305160a1c69e80d71a5a0bdc2e0909081af0a1c69e8d31051601a4036828d01ae119c2308d451a760be404780e481af19e4146821b1a5e0ba4042804b199a34cc1438d3d069234c4145806901ae016c036904120a2351c19f82a71a8a0be435f80e52aaa008a153cd3101ae086c69782e9050e34f41a4804b199a016c33c808526c50a3610d8d2f047e0ba40258ccd1a660a1c69e83491a620a2c02d845f090612146a08d45051a56540fe8d24851b0214356870320b5086e0258ccd04360a14357421b850e34f41a48d31051601a406b806d1a66086c85a828d08be120c23e84851a56350469d8d450476021c6cc82f1200e0b34802421b9a660a1c69e83491a620a2c03480d704de350c0258ccd00b601b4697808505d240ac828900704360a9c072845f09061ab46a082cdab2a354c69242a7811e0a9c41f421b9a5e02141a4804b199a016c17c8d451a6a086c93e42a78b7216f42fe8840851b173c69842879a6201b41378d43051611dc1468d2d050e01a485a8d2f047e10742528d7f034a351406b82a70dda410c82d42a78632012c66695d71a8e34ac19f82cd1a66455c1af428d85ee170447c428784de350c1458477083a0a1a145c0d704de34e414682a7034a351418d828b050f35fc143428b9a6e0ed40258ccd1a6e00fc1f9847107ba1d5434c828a86370ffc69c804b199a34dc1fd8d3904de0a9c69b83b5034a351423880d70096333402d83dd207e0c6c18e8d351a520bd40788dea863734e413782a7034a351423880d71a6634d40b98d371a4a0ed41a081fb24a1) (ReplayFast.packedGroup 6 0x3b3c1eb84251d9a544430784948d93154428e46c18c820d0a357c3290f651a9618384ef0bde19f41868a4e8d2f154495f468195f60c34521467d8bfa0c3433cc5eb148518162a884bb129917f68de85eb15f50c1e2f78b0b148e542c187830715fe17ac52385ef0ba617f45918acf0c0a2b8433bc357226a0d4c7fc8f108c0b2c9c31e86470f761c5c3e1878f0f7a1df41338323273e0d1c0fd86050bfe44d2302c151164e18f443185b50b660f5ca0c862d09d211bc234855109fe2c7a2fec5ef0bd22c2a2f7c55707e613b4279941b237a2bfca8584ed0aae13cc1f9941b091e42ec8de835b0632179c5238ae107e6174c591864104ce17bc2ff8b25291625d4a6191b91d5a0fdc75545ef8c4e1ea437c879b053a10142da45cf808a0f34a6480948b9701cc31a94b68b934f7c62845c783de08722d5c5bf29690ebe33683af075a5184331442f88da10ba2d3c4f50ee21dd43a586dd07b6030c05d821c8b2311bc2ad83db2a6a13d229fc74d0d220f6c05d8070894f11ac2ad853c88bf1044a49904f2a6d112e887900b2201101e08b86b2880311ac8f443ff80ae01540f343e18192034c11b43df8b3644ec2c5932e87bb04740d543a9823a08040d543a180a602b215fc03505720afc17e926c869333e4774840d1dc90d06158837905b50c6e2f08911061a41c217dc5e1122241bc14d427f8cae117203cc2ed04fe18fc5f3913518a618f465d8ab5061a178433385550cc6196432b862b05f6192c3de87c70e1a1cf403c8b9106720e7c096820f12a207ac0f19199144e04e4653407985da09fc31f8be7226a314c55a863d1976178417d864b0f8e1cf43de870d02ca0c3433385550aa625cc2e6862b0c6a12fc25e84db0ba2421c13b80371722039403c8339073e04b488442fb8c7e0bb45f3816504fe198c32b863d1976453c65384f118ee0fac89685e90b910bb613f90ae859b0e040f142a7897a0fb4273429580ae01440c1428d9e2a3b641b18e6084ff09fc8a08cbc851714a464b4287a4360db213fc63d0c0e450465d426f8aaa485a136d3cb0ac218a4253426b88ea113c223424f811e11fc8fc424b89323e7a101c2091ff907ae195943e83c33c442fb41a58ce60dfc4b34197ab06103468c41618b2a4f1a088c43309760be430a85511299035e15885fa80e710ec2fd406d86f64562025c11d294100f61bf83b0804f03e48a2401188ae3ed4291845c800b035c025817f000a01cc0858d3105ca34d2002c0d700e6039c0258ccd000a004403691eb004e0a1c6964011807a34c40258ccd05120044696406d8096035c0cb8d24802300f469880050096333400895a0807b035c039804b021605fa013c0271a72012c666846508ce35046a285c7211d009e06b8d2500e6012c231847108de34f48f58d45004e3502008c24300e6033c0258ccd04f6004469882951a8635b42df8f8d1a71004603980cf00da043c81b8d3d1a8a118c2e38d38800b035c692807301ce012c666805b1a6a07ec0088d31021e34f40028d2d06820442002c0111a62001469a804b199a1eac695803d00e6035c692810f1a7a07ec073805b298634bcaf0904d04050046002804b199a0044147828903c234ac1218d2c802301cc073804b199a016c06b8d251a6a07ec0b0904120a240bc0d28d2d068207ac008854e834b00140258ccd034a00f4695824300e6086e0678278834b035c6928d3503f6012c666805b00e6039c8128161800a34d406b8d2500e6033c0428001001a34bc0b08d2b048a07840d2868f204207ac94d8d2c83d70d0413541e180e6033c0258ccd051209e469641a580e6039c025806f1999058600280d71a4a34d40258ccd051e05846968341103d0586b1480059a6a06946968d3703c2002c000833f01ae34940fd807301ce012c66680051a62043c69e840d241a01c2002c1e10106349c0428d2f00160cfc06b8d2503f601cc0258ccd000a01b40f591eb1a520e640a9906b0d8606cc397816083d707ac3a595d9049601cc06792110d52086a0f5c04b199a1a3c8bb8d43049e48420f0c33f01ae34940fd807301ce033c0258ccd00b61d5c820868f0db240fc81781eb03c234c469b824d22ee0a3c6a18d2b1ada482410dcd390b4a42f20f5c0d71a4a07ec03980e70096333402d800500da34f48f5810f1a5234c4811839922e6349caf2957e83c3012c3848ccc834b0cfc06b8d251a6a07ec03980e70096333402d9111051234c40878d3d022304443ab868f03d50446039810f1a7a035c69280e700963334005931f02a5035e08880d71a590446ade80d7034a34b206bc07301ae043c69e81111a7234fc2708d4100964a2a088c1110e9601cc06b810b021e34f4073804b199a10042319205292e0f846a28d3b0b4a3c5c69782e9216656540c341a582221d2c03980d7021e34f4067804b199a1ec42d28d5709be34e4ad4909c82231a3c03980d7021e34f4073804b03d6333206bc04b199a34c406b8d2d051234fc088868f00e6039c025908c822334fc0258ccd0222105c0d28d3c8223044469c84e11a8234fc0258ccd1a62035c696807301ce41b43b081a51a7a11942ac8492834b1e140888d3909c2350469f8d3101ae34b4171804b199a0a2403980e7019e016c0868d2903e6156c2dd8d3b0a8614fc23981e109f635148dc86071f69044669880d71a5a)))) (q (q (ReplayFast.packedGroup 6 0x20661bf92e08fcf043c37446bb88c61aea176c55705d91f462c7950e8f9703a4a6a47c988ea46fa3e0c1b529290ea60e283a88f6f0204a6641b1840e06c23dac37d28b91ea61df93568e6714a43f346f7a4464912242c5f50bf6121495146f39ac648d491b468980ae1cca300c0eb2ab1056e13e827b067e0b7c0ad449780ca022c10384968a8b14447d1454185fa17cc8c844ad8a821e1436c43f987f255ca0cbc1972b0610141fe83f71a21065e0cb84ad0822102468b44ad9e96105c6874197832e3d321b3cfa51e410c3e294849908a908662b084ff091210b44b5421384321a2410984ad041e0d9c2a24213a2822e6c1878b69042612b630084ac8d131bdc3798ba322822e6c3d48b8d09de0c3c5b4848d0c0252e434487c314c61a1c9fb42198de62e8c8a08b9b0f522e34277830f16d2124410c86010ad10d9e1878b690dee1bcc5d1914117361ea45c684ef0c0212b410b89d515ae192c3de87210f6a18c42558b950a4a469c9428b5903120e141b347b58de62e8c8a08b9b0f522e3427786f7061e192c3de876916d21804256821713aa13340968e651705180637b86f3174645045cd87a9171a13bc96e45458dee1bcc5d1914117361ea45c684ef114a22a4867878b0c024b74256c4ad173e1bcc5d1914117361ea45c684ef0a8a15a2300d14117360c3c5b4821713aa18045c186f70de62e8c8a08b9b0f522e34277830f16d21a243de87c30f8a1f1c3b486870f321cf42b08ad71cca298c096830d1192189c3e5839a8d131bdc3798ba322822e6c3d4931b171918068a08b9b095a2e7c2a2c48f112a2dda256c30f16d245045cd87b5041e15141098601043212b2300d14117360c3c5b486f317461ea45c684ef0dee1ed45c1821713aa235c3e186870612180c31384891f962b5a2a2d14117360c3c5b486f317461ea45c684ef0dee1ed45c1821713aa235c3e287990f861e3c31e848d0c02158456b846f070202a42d8862d235912b645288a9219e1e2c82087450d6a1f043db86f317461bdc8a08b9b061e2da43d48b8d09de18f41f987b5042e15141e78013095a04f43444545861e2da48a08b9b0f6a085c4ea86f317461ea45c684ef0dee2e0c29888d70f7a1da4022804911922e542a28551250a360c0e58de68f831bcc5d186f722822e6c3d48b8d09de235c3de876924b22e542a285511ead1ede37b86f3174645045cd830f16d21ea45c684ef11ae2ddc2478ad70f8a1e642b4821713aa1ef431e8fbd0ed22e0c732812d119215123dad14117360c3c5b486f317461ea45c684ef0dee235c3e287990ad218f4311907a8f57085c92446f78dee1bce3348b830de63e1456b46f3861e2da48a08b9b13aa085c379864f14c60c34924848f0bd62dda379d141173619a48e28b7709da1bca3d2c5bd0c2919d62c28674861f0c3c379c7a917190c3e1879141173613bc3d2430f8f562e8c37987ab17462e0c18789d50d922e5456b9141173619b41bf80a92a364dbc5c647b18aa219923d5c30f13aa2e0c3c6c53106fe4722187cb83061e14d428e430f8f561ef43c991411736158424791bd16ee2e8c3c693030c7e2e7c5a4835702ca0c3a3d5c7a9171a19b40d988a711561df456b837d1f62148c5ca84ab0a3a14d42aa85530a0251cc0c78b5928c63fcc1d847a9a2562e0a3d2d1bd17451e36980930316ee22545cf474f8eaa42f2396c14d09a91cae908836c8e1315f4273470584ea0952381c52921cd1be625588c90a0204b49f146f797461bce2f08a62832f065c7ae46f1827206f2377c523086e116a374c47b09491b3630391748d4b163c2c982c0824b049419a467d9cfe3c4a33cd1811ac918ceaa891548c2f181c95545ef864a0cea1a3cea306c63ada14dc30d217d0a562f7829b052a0d1c30b45fd9fc60d0a1a3c679237a17f485d835b0c9a0c642f385d30aae17ac5658add1622099c97489b3068e0e6c49d83830abe4aac57685ab1aaa127c757434784ce1904191885b10ae1cd439b870d0df21c6c19c829d29d60d1c096806b15da05440bf93db25560acc30793148c2f0a542f785eb16150c1e1958988852b0c1c277861715fe18cc1ab82948c670c1c27785ef16160a6c2e98632875f0ebc28e4617860e17bc2778b0b0536174c30b863395c218fc32387c30df6174c59285e90b122c8c52385a104ae3db230bc30709de17bc58581650ba62b3c59285e9148e417c59182570c7a191c18d87bd04c61c349b98354852b21844328b25052a417a183cad90aae0c1cabb8b2728360a6c30b825720be2ce230bcb39163a417c2f48b37149e0c642e9861715d60d7c94a82671d51185e527831902ca18cc82b87110e1a1bec39a8617053e0e7c196806b041e1e8c0bf463382ca21e443a8af90656185c386833d025a132409c8e03138243ac298837b270639448e7819926320ad407246178dee0a5c1318354860f155ca0d85e9060d0c3ea2886aa860f2b6414d8b370ba62ce41878aeb0646417c52782571fc10a6e2f783070cfa13bc2ab86a52aee0a6c1878aea852b059414a430f82ca0d5c43c8875167216242d082959ffe0a54a0f943c853717bc183867d0aae1a94abb84ef283621e443a85d3067e293c1878ad9064619b430b8b39163a18142f48589165e168459b84ab04ae4a5432082670c660cdc2c187110df61e3c14d85b500d6) (ReplayFast.packedGroup 6 0x15842308d92837f19649d5412f870204bc09c81bf0f620904192826f141a177c97c82570dfe1ec41c08643145617b494746ff8702202c515426f870204bc09c87f5037e04b41208325026212ac16b92f904ae1bfc88b826e9017196485546ff8c96095c3de863d1a4a1eca137c7b107020de432d89e51016285c82f85a10c6a162c2c69457265e09bc05381ad0dfe00da16bc5df070217844ce412f8cb604b48cc8381025e282c2ef82d7037e192c3e287990702196c0969199025e282c32c8fea910b192c3e287990cb25222097c2d7037e1ec432d812d2332196410b812f18da177c32587c50f325222097c1bf04820b5c10b812f026a196c09691990cb2063c4818385070e22142ef892f1256199429a89d51a060e7c4f7918a910b085c192864b25f21ef43e382570da21c8439e918b06d20e7c048898885af196c09691990482334c3d8838105ae2214653818f143d2216669865b025a46641c0952d037e09041928139095e4be42ecc25720be28c2257c5e513490b5e669865b025a46641c0952d037e1ec4120865905ae04e451384ab0cca14d4280877f1f8a1efc82b864b0bb2095c2e9888485af09043d88cd30cb604b48cc8381037e54b41928659194e199429a8aad0bca192c3de87210efa0da428182a1085a0a468908cb0837f196c09691990482334c3d88381052254b42788ca7143e063c0df89810e421cd41cd830d155906fe148865b025a46641c08cd32a5a13c450f812f026a09043d88ca7031e258c098864317e60594a1d83790cb20e14a888663035a06fc10781bb073205fc4918d51020e400a0dfc7b119a60e04653895d12c2287c0c786590cca14d46818325037e024416b839f0e6a1c34390877d095d0b5e32c86650a6a0e046698a1f0f62329c0c782d723261c8c39287bf0f02346216bc30305420b5c12b90570e161c547e887c71a3314043148d189a070c9436986cf1f8a3f4482484afa0ae14041b484af047a357a148c65b025a46643d8838104820c9432c84ef09e6282c636892b026a085c0c78903070a0e1c332853513aa0e7c4f7918b11e61b4c36786291f8a1efc824864720ae0da414886e693df0c0c29a838114161ec4636818f064a024431185650f261c34390905728d60da24eac2170e6a1cec368877d0f32462c281856501de2752481cd03073923be3118568914f196c8cc4885a27a28ba120c12d0cb6466412048818bbe4b7a120c37904820e040988afb06f2221444083811152229c5a8424186f20e040988afb048204e43f487ed13ee27bc453c589282e168496a825d11ee22d2120c3790702196c1be813704820de41c089f119a6306c10b8a810bc2490449d424186f20e04098812d0cb6466457d8cd31a4e2d4c0b288ef11d61ec44538589282e1684164825f04ba22d42fb8037090210e45ac413199a60e041bc813112060904693c4ef13ea04e45aa42419206196c1be8379070204c409b8cd30cb2349c09c824116a9349e3d88379070227cc4e284ab1f6e489c4374d258b021682481c65b06f20e04098812d120646644f849038cb60df41bc8381026204dc31f812d19a6466460d82171206191c32c93ab0cb60df41bc8381026204dc30f85650f3a1cf4a3249038262334c1bc865906fa0e0432d81371836085c3e287c70f321cf4357c39f071719941a1c5350c461592120cf750f8a1e6410ad3ab26c904de09689eb169a04e48cc8bfa826318fc66987b107020df41948343120655ec10a83f30c921ef43dd87690e2e3494a588131027204dc5b188870956496444a86af077219d45b3421586fa0e046698343120655ec3d883290c7e19243de87bb0f8a1c843b487170f3252c46928131027204dc5b28b63110e2d740c784ab24b23ef424794d106d21abc1dc85370a7215a41c58241042a406a692c38106fa271c5038fb71a371624912490386860ca4096865b06fa46645b089030f7a53f454649038e1a0cdc12b905f189d1a2e2ed8a8c86870e0c194863f06fa34943908f7129a21a2c1ce89030e6e43d438d86bd0686410c17491e48d170ca431f83830c86349c1a2868b0e361f1c39b8d1a9a4f083c19f812d02a20d7c0c04d25870618fc39a87bd1a370e6c68cc6210c8d345e5378a71172a265a687c30d14e133e618689aa99a7152c6694b8d971a166a4c4c2a11311334e32c8664999b2e5c7f689d6974747144f64b9f806600840a746ff8c6e1bfa56bc019004a018c56b4b9ba85644b25cac18f115704e44554b8d93162e0e12f85a296ef063c9e0905895372a6c36e4b69974a26145a64b598ae6509c2734b498b922dac62c957913652c8e72a83631da92c2ea2884e695f72cec4ec813917552b5e0a781828e0f1074938431181ee0c443838220953740bc87a4a6381d2446a4eac4610dd506f60de86d30d9e3f147e892c4936738ac46449679f8a259a4c4c30305ad259eabc905916d525360758096924b0e0ca6848fd93f613b450148f98c4a186473e48d7a98e11722e2c5c506a91ec632c87b091573f1c37848a98426229e4fb8139183d0bae17782eb1d452296743885685033dbc14082ff291521e617086e690cb18e489748618aa647b242dc127035d215e0a2814d006d18060f68600909707b4a23445f807e117a201c0f90805210621b954a907f0de4a7d422f86fe08ba417c0852a11)) (q (ReplayFast.packedGroup 6 0x283c44a8a2f0fae269210ac13d025e06bc82c870b1fa2334c1c0865b0cb216c410a914f0cca287c29a91f28b6304f409781af064a334c3d88c7700f2484c44a93a4842b04f409781af20b21c4c36a81c1012204f409781af20b21c2c1928fd119a61ec432d8659229e085464584c789564eb210ac65b07be116c2e9842d26ee484a0d7c21509660de466981af06171c746094215827a0de466981af025e306c97e9423042a0de42f48c27150a1f5c3de8c290e1a0b5e2c492250679085689d8c28835f08541c08379048204bc09e81af09de27c416b8c1d0c7a2a042ed830d20c10b5e1bc8241025e04f46698215035e2254a1141af87020de497e89f1042e06ba10ac24106f204f4097837d266e2fea0d7c1af073e41ec39a862b1cb506be31082170c961f143cc88ee827b04bc669837906fa196c32c813d035e2d545a68215229e2d4a136c53526c908562778795042906be66987b10c8604bc0d78b9104822e2413687670f7623245b7889505ad09b632d87b119a604bc1be813d035e2d941208b91171212ac0c78fd1209246242808925085a14d45a3826d0f7a1b440e0809108b62dfa136c26d06164c1a136c64316de09b2185c3eb05af2e643eb8a5e84db4e3c32541af8f6206bc136912b16f909b609e87b106fa06bc5b1821719a604bc5c3885b0f2a15a430f8884835f04f41be812f0cb2063c0d78217275609045b084ef1141090632d914e835f3fb436986d70daa1dac3ce873b02821abc9f88b60828313bc464413d99a60e044e8813d09de273489589ca827b0e0466989d1132a04f43de8f770fae229c4e4413d8cb60e0409787b1139e1da4464914f139904c608290d0825f0de41c087b10b8a04f40d78cd30c860ee40978b6f06fa04b432d865902ca04c4107817f098e248c6ad89c913a226542f289cb08b611742168489275609b2098c5c502ca0de41c087b1035e334c32183b9025e2dbc1be8241026216c432c84c702824c3a0d7c1af025200cc16b4141831e38cc6fb817d022a055c67486bd1f5600ec804869502822004185880b16b90c2e0c7830b10162dca185c18f061601c4405c5e510150c2e07a830b0f55200601d8a5514be49ac03780f50f5516c60978cd30c860ee45b78381139227442ef8884898f2d8c5c889cf16e2297410b85e5110904f62e283b919a61ec41c0812f06fa090432c813d10b616c45c489d114be131c0c788010fae22545cc45b182ca13bc5b089cd14b6198c33285ff131212a4316862912c2139c35587c307ae2e2c3c785db0b61262629a8217031e140414d878292c312a431486ab0c8e176c5c5495d8c56244242dcb9109de2e1a09ec3b919a604bc3d88381027a2e244e8885b172104f61dc8381025e0df44ae813d16c2273452d8217110a176c44a8b8a92bb1ec41c0812f06fa2d8c4e78a5d042e22142ed892b912a2e4a09ec12d0b8a0594097865910b624ac325880b110a1ef408b820f0ed205fc92c8049027a1ac43a5902921ea388421184211c3e1aec70e492b825e0e044ca85db114f22544e9485b8b8a090432c818f1016174ca2288952866198c78893a0901712ac32588018f7a1bfe3be93ac8b8b04bc098838113860ee45a1837d19a62cf45a3821709de22142f08a5085af216c0d692ff01c2082490b85c507e104be096865b2332334c3d8837d070204bc12083250c86196416b8c4913fe063c37f8c5f112a2a3462685db0c7a191c3de87210efa1ff61b4880127f11bfe1be812f05ae09043fe86fe900310b41509121189d1ff62c48c4e8dff16842cd82570ba64e7216bc37d070204bc09c82d704ae417c50342d786fa0e04097813919a655ec12090570e2a1f1c325864905ae18f444a8a04877304b4453426f93aa24ea097c26f0272196c096812f2332090432c83b904ae415c38987150e1a1e643e387350ffa4eac37f47fd99a62ab444a8caf0faf18f42ed86468dff085c96d4675842e24ea1dcc12f077217662f4913c877309bc09c812d0cb646641dc85d3251e2ac42ed8cb48773196c8cc8cd30772159e82f8ab087730ee439b87bf0c8e18f482f8cb4877324ec10b82c5a0be32c2137c3810cb604b40979199048209bc4d08895144218f42ed86470f7a1c3482b825720be288a137ccd3070204bc120826f134a178416287bd0c8e18f444a8a2e858b334c1c0870d0bb2415a137c3790f620e0432c826f2a2206b427782410262190c1be83b9132e0d7c72f83631dae0b2416294c31d3a3bac1418ec0877304bc277826f0dfe12ac09d813307e60904192838102ca159c3eb87d90ffa269c31e86490f7a1da43d99259077219d23fec3eb225a211a2b3c12f09de09bc37f813b0266090409685e1095619643328535070e0e1427783250c964be444287bd0f861f142b38259041e0e6439087690efa1bec3cc817f254e496427f856100d60edc230829d00be406a37fc3790f620e0432c9511035a19942a98663048204c409688010ffa27840b289a30dfe2214107839902fe01ec80180e505fa2c8a137c13b09de04bc120838104de202c44a89a690170c9431e86490f7a1f1c38687210e7a415c1b28879073509be277812f04de1bfc32587c50f8e06fc3cc873d0ac2188c1cd46ff8f620e042ed8895145109be09d812f07e606fc2f084ab09de192c3de87c50ed21df43cc925909fe) (q (ReplayFast.packedGroup 6 0x47144ce42698cb24f7c0c8813702760e0432d8379042a453c0df82c913321f644d089a7132e0c941c184ed0a8619044d987190e6a1e4c317834502660e6c1ce8269249614dc24542c98cb24f7c09b813b0702196c1bc8215229e0b2427685430f263faa2a1c191095619649ef838106f208540df870d0a8627649a2825720be27da2a1c70d064a415c12b85a120be16043d989e70c8228d2164ca2113e208444ef4191826e1ec41c0865906f208540c889f31452268c9ef89e104230e0ca75871b0e6e3f9a0c8c13b0cb60de410a914f026e1ec40c88c1919522aac10b865927be1ff45ee4191827604dc10b87b10cb20de40df813927be06448e894690e1a1cd42e2839c83232eb4541830d25d104ee3d88cd30702196432d8379042a453c09b81bf027632ec6118ab5144e329ca34870b0e2e53ac9ef8be68277196432d914f027627d460d84ab02724f7c32794070ba60ce43888713150a1a1c3b688c9099e47143318c090bfe10249fb413b8cb2064450f8a2f095604ec9ef89e320b22694385871729d504ee4028803064a04ec09993df13c619041c189a529d61c6438d870d0e421ecc39b93451ee216142c1867b0e02475c1cd41918cb2063c0c88caf27be2f7c8cb8723155a1c6ca754191831e12ac09c8b9528d2084438587131fa21b543b691890a02468c267846b008a25342a187850d3504de0df8cd30f620e041bc837d0cb604dc5ff8c531406063c8a78c4b28d21c2c3898fd10daa46248d1842d0122116c6214137826e1ec41be86590cb60de41c0812f18b2453c6248bfd140206fc8e28c3509da51a438987991fd504de32d837d025e04dc0c8914f18a1064632c865b06fa04bc09b914f0b9204dc32c865b06f20e0410a914f06fa4aac3d89511035a2fec0c8818f19a62ee46268a8d296a175c1338e45238a390c619848f1c82531c67184111c7906468a789fe826f334c1be8381037e0de432c813709da064431082c9238a23f2310d1c517f10b260c78b9528d2156c9f6870a83230df40978f9b070228240c784c50cb24eac8f989670efd04de0df8215025e1ec41c0837906fa1bfc09b8f9b031e282209bc65906fa0e043d88215037e334c32d8379026e04bc37f818f27be28144ed84ab238a27ec247899b04ce26cc09d87ef0322281c4fe85890c42116c22e85a1085a10d431582c9252a4f2c2528ea71ad23ac429b80e705c21baa09bd3df026d1bfe262865b0cb21bfc38c876f27be2d247cd476f895604dc19289b3027204ec09993ab140a276c3f891f30c821dfc4cd879f04ce161400bc583002d04de4f5813716d21d9e3b788c88dff12ac37f41bf99a61ec41c0837906fa196c32c81bf229e1d9c5b08b6316ca1e548e28b5d091e13b4403891923e5201e29a93248ecf196c1bc8381037e453c66987b106fa201c32c876727be294452f8a5d14a6085c0c786ae8ecf19649ef955b061a202c3b38735073e0e6c10b8383168d1d9e390876717222d1c0c789248ecf0c3410b839f0e721cec3438799238a1d9c247885b8c4e4f442b2476796e2063c3b3480b96aa2d4c10b91c5169e16c627685b0900f0de41c089c5042a274c0df8659132a0c349ef89c310030e0c89f94ea8ffb0e0c6d394ea8f2b2d8c4e3818f16991d9e4e482170ecd1dae492880729d51d9e5a78b5d0d5e2cfa0dfccd30f620e04097837906fa196c0df8b5b13ae2e5c0c78b6b173a085c3b387930aca12245c2912b171e12ac479809108b91d9e5ad89d7172e063c5b58b9d042e1b443be8ccd23e604b48cc8b8e877344ac5b74215842a0ee2257c20903590ee632c86630c0e084a1c5c7230e4a1dac36a878111921bc42ad91f2842b0df409784af042a1964331860718c5085612083b919a604bc3d884af042a0de41c58c2b184a308410b87670e6a0e7c1868a868ecf1da446484ed112a30321c5c65920b21c2c3898fd10daa1c7c0c78cbf042e416438987990cb20e2a38fd2cf197e4b0c9d643b9825e12bc10a865902720ee4331860719711abe1c1871f124917161c18d0e842b22541c0812f0cb608543fa85c5102a161ca0b8a3914364b5431085a108b6097447b462ba86e451a310c2d30b4117960bf807d020e042478345c58cb24f7c10a45b1861a123c92442158cb20e04669812f042a4a7451942158cb20e040978215253a275a10ac65906fa0de41c0812f042a12bc4f485b113f227a41c18cf919e6095c89e45b1870204bc2e9865906fa0de410a89f9070633e4346839b05421ce42f48a392a461a1c50a85ff091e189a257c6592539085694e8a08835f18fc909413d90c20fc2097c215027a06bc192812f0f62196482c870b1fa212bc2d885c5242618a403c818f275917162ef82148b63416438a87c70b6112be09e812f035e416438a87c7042a334c1c08241095e3ddc99b89a0895f12bc50f84f10c9516c62799378842b196c8a7813d025e06bc2d890590e261b5410a87b1070217949e985c48bcb04bc09e821507024cdc0d790590e2a1f1c505889514421f5c4d045c58cb24cdc82c87130f32287410b838b871647422d8c7b106fa0e0410a813d035e04bc32d8659229e4cdc82c870b20923f441928c4913fe063c3fe421599a604f40d7812f0f62416438a87c7042a16c40c78c77112a32ec3eb8ab48b6304f409781af20b21c543e38cd30702) (ReplayFast.packedGroup 6 0x90c028827b01aa0bec0a88063085e056437f82430ffa498c90892951e22198c028827b05f60544130865905b2195c333948b01aa018c0be929902560cfc0a8806310720f9c20f803708aa044c8b4815703661af481790090dba153c0f7910f1e7644046e6454f9d1a44046d4415984861ff494a805104f6033c17d826105be035419f806303f6056438f817d0eb6429c20f8b8d0226153c361872f07260e6430d861d1d291d6e0a888388e3f090c3fe929500a209ec17d815101aa018c217c803071e20e20acc2fb03f6229c12187fd24c64a540a8815910060e3c7734159914e1ff41218f110cce4844028827b019e522c06a926305f60544031817d253204ac0ac8e75214e107c73d88f91ced056637f88a704861ff493192111e22198c028827b019e098432c82d90cae1364955948b02b240bc217412baa2e18ec2c5898b0a8a04aa0acc7fd252a0cfc0ac82fa885f1d6c38f841f1dea10bc77f471f8eb61b7422a91690366443c77b8f011b7e429c2648857196a175465c46ff914e090c3fe926324224a54788805104f6033c17d815104c2199ca4582df01c6035419f805d116a2304853841f100650cc2a8817d11424bd4817871f0dfe23bc0fd861b1e0e39e407c927c91df3bc430e8f4091833c0c79f81fb02a61b0c397839307323c8c0be8e92916b018c0898115171a0e3c6ec48a784861ff494a805104f60bec0a880d500c60f5c41c48a1aa7e05640fd8dce911f0fcc03183b5224e1d343a887431f560f440ab8159022607ec5c684231b99221644788851e7a3bf476d8f5503f603ec04284632831223ea9f815903f63742442c3b50d7a1b143a1875507a2526c6f246e19ece3a5c7a48f0f0abe0e6437048579e123c14b078efa9073139c89686390d151bfe7b184670dfd056e3fe824304f6033c78892631e1a056c853841f1ed218947b2415b84861ff493182fb02a2056c89690350b35056e78892111eca3c347a38de91dc63d7c23180fb03f60454042815a902b441435e4805810a02040438d6a8edf0c344c944d79ee6135a345d3c728a50bee3d882fb2452090c0288063252a09ec0ae80d51316166a17dc7b10ffa4a5417d817b10050bee3d887fd252a4ee41218f1124c6095c131806b2276200c0be83570b3618d426a868b05f620143b78d891b160e646c348059bf6384c1cc8e0a8edf1ec43fe824324c64a549dc880306ae166c31a84d51e2205f4345861b07e6382470184c900922014702876f10170ed4403ce830e99201620f86191c0d0bee402861b1c060bec6c448059c32363c17dc2fb189a318454884c90bc2388217dca9318c618f417d468b9c46386c7128dfd1c2a38346c88399099231343458c50900751242cd47fd8f6248a23f8d12d0b351fbe26485908fb3215c26a47b18f62090c2f4827b01aa4a541c7805100c61664585929909ce4f1c98447b18bd2059494a46e181ee07c411095250dc10f46264804907a11e7e024947c8f3718ec3cac4c3098200da3b7ce0d1c0a0fe4701471f810a021c76e46ff80ba3c2c7708f4501f6585a315d14701c60852310c5eb227517f66b285a08b93035c240919c8b8b165c15785f68b6316c46fe81ed1bf116c60fa81ef1c690dd61bc82b105b10a1e14383748b0b120474041a7834e130c095438f884257ac2e08035071e033c13d4583811a4a922a1c0832199131e06680e10949122e2ca859710ad0e1e5cd8fa08437086c03e42c98286077a137c4bb09c909a633194610cc9095612a81de84b33eb487a406f807603c403742559b3e06c2120c08505c2410210ac10f0949084614a8b20837f1f3485b9496837b19b401e41918562522a0c6c0a9265d04de38e86350b4104be0c4890281db0abc2cb8254802f005c1c0812f01da04ec00b80ed025e0e0450d8a390b124b5410a8a37102220541bc89f9026e097445a89ab087200dc108941713d104ee82f8a38826b20e431340ed99a604bc3d88017026e06fc1bc80ed1856196c09a914f196504d665f818f0cb2131409c94690e161c4c7e886d50e3d03b609787b1002e04dc0df8379042e03b409d81351be62ae209dc13b031e04dc10b812f002e0de45438df3037e0de409d818f025e005c0768139067a095c82f8c2e827706fc0768137042e04bc3d8801706f2196437886d30d9e3f147e884c7026b51a461240ed848204dc10b812f0f62005c0df83790cb232b44b68c211566063c4818387070a09ba00bc137037e085466987b107020de41be865b0cb2453c09d819104d2085c07686510c9e174c1648c1d150223b49ef8bab06461904133848b0cc606f42ff818d1276099c32083230e6a1cdc386871b0f3633849a285b3026a096400b448b8bfa0e720ded5110cc619940d694b50a6a389c0de817302fa4a5c89b81351bde338c7209529201e479a164c65906f20e043d881bf026e196c8a7813b032209a407693df042e063c4818385070e1abc68b88c104df199429a81bd026a09ba076c217172a04e4255821705921c4c38686d50eda1cd40e186f11192133c1cf809101da062427680450ca2025c48b869f205e43d4245817902e605f4668448b891605bc0bd8cdc8917223c0ba8cd4859304e410b8ce127be299c8e285b1174d09a609b83810cb20de410a93df04d20b248e289dc85930b2424582111745122e8e28a108593)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c44846118c261844072490b903a1a2a482c3eb2a2923fe25e889c91fb11042fa48f987020796054853103c9182e09c92128c13182430580e491ef4bfc1aa48f386ee147489a95211235238e471850491df0d5c1d748eba7b2198a472c0cf1f25236632c8662919f181c33348c3833221d2460c55301c922fe1bf852f271922ee12b88a6916b4d146708257025a229a456c43b0d99229e7329347085122861c080a9282919861c0866089af437416a43338afa06ac199937c8033006426b45838032160a233c01908cd20e600c88388f3700643cd479580321e523fec0190ff91a2e00c868a8fb300643ec448b8032122a344c0190d1109a600c8268890b006424243af80320eba127c019049d227600c9274912f006481940c580320312448c01927cd223e00c9424911700644c548858032538a43dc019273121d600c947290870064818483580324e1a418c0192629207600c941e892b006424a481180324e123fbc01927151fd600c90b48fd300648fd47e380324612072c01901c900de00c80368f4300647b946f987360a8418188728aff08b42bf4693a9da198a330c0a905b51736a8a85730d9913ae00b865c87470ac49af80d6834f0ccc0af81a6871350dc83c422380321e54a548036829718ec0a0c0190d25043e2a4928281bb154413740db8c0e520a06cc5230cb901a6307866280cf181c33040658aa24c92031c10b25a1009608790b0803342b43d08019004a210c2448063283a1264418406380ce17346f68e87103a20d431f84ef242a3eea012c02500d2018c2124025a83a006600c893f215a3a1c00c806712be00946f688ba804b24b4a1d91ef00ce222c99e87f504560dfc7ba87bd0efa1da44af853509d624c437c8531124d006627590ad0296019c1ab85cd1d0e0064456889110f6225c2778f750f7a1f143b48799028204b4034806500c60e2200cd0ad004a173406c80db0e261e64034806323de14d421284890aca083c00c853112a5036e0a5806706ae036446c832312de037406d898510ea20441119059067623fc12b91350052176430a422381b2052c033835711b225bc4c28811045648e206cc14b00ce0d5c01290ad0b9a088ca7e80d912b2251c277933d2479088e46188bf09de4cf429887e281b342b4012814b00ce0d5c2e687bd0e1a1da406c83a320ae088c12b863f0c7a176446740d98b9a019c032806301b214c4115894302fe04b40a043a391d62394277933d0a621fa2111c7bd0efa1c3403392150b9a01a4032806320b204b40bf84e7041e08ac254893728da1fda0a5ce8700ce0194442822b15ad009674382228033019403180250032052a111c22300ce01940318025003219b4447814f074605fa447c06504462b5a06cc0d9004a13ac0d5806700d2019475a92ae8447019c3368fbe843f088c05b821e90af149c87345098a121992416c37b2105209e23183da8f6313ec22140cb8c6e1682033c0cb00ce01941aa86391d0906be19181ae88530e0405482dc871305fc8d584248197215c065414b829e05fa065c35f111e032c2e68827071220b4034806700ca018c27488850f6214d4107812d1122139c94688c30c7e0c8c67092130e26174c3cc842909121592065c0d90196019403187b1030a052c11b488f9d0e223a413c389217625bc0318065030a1ec40a591bb1f390e2685d8827115a0e242e684c5111d0e2644e84ef00d2019427487b10a6a04b41c4489d841e2212413c06500c6209c0968182911f0194031888e904f209c85d84c500d2019c032806323de14d444e818515ae083c11685cd09ce4a3446c8ce10e261c343cc93fe913b47bc99b854b0b99223e4508184905b20b4442c06500c60612416d0bb127e0194031888f125a20b4a1d888b2682060a416c88512be22ec85690bb127e223c10788272876222c7ba87c70e7a3edc1cf8257060620b2447c20f12be227445d888f0f6122861168ad6913b01a4a83488f825a42ec49f863f104e019c031888b0646484c9738b57283920b60338063105922160328067251a01a42a591b4904f209c42b891f0bc24854482806900c647bc2a585cd1d0e242c277864b0f8a1e6444e856090af42b43d048158c0e1742401c63b06d653823fec37727120eba3d8c06300ca060a3adc5f50bf60bf4a70472f86520c945a3471fa4220d3237fc5eb0c9e195c8e146e18b1a090c2ce46c3870625f490f87d68c37013c03e454f802e0b52233c08b25a510be6bd81bb1d110bee233847308da3d8210dc01705b904ae028812b00fa033c904821b071e48a210dc24300a204ac10d807d0192018c17d8838872754ac1e742fb80a204ac12181650435056e04080871ab10566286847f284d055e1438ffc82571ec40954153a85a412a095c12b02f60bec0a8922910064a52095c7fd252a090c13d80cf05be035419f8f1124c60bec0a883f30256055c0ac90a7083e200c0ad817d02a61b846e186251bc9056617d824300a21ff493192951e2209ec06a80cf0cc619ac095815703f64844130865905b20b7c19f83f302b2054c6ea8ddb110a12243e4888f08d2377a0a9c1fb022a054c35e86c30e861cbc1c9842f1dfa0e6478f817d1d2110be264804907a905667888f5f1eb637a41da8115009220540a941579de6054402880631072429c20f8f490c4a3d0a095c7fd252a) (ReplayFast.packedGroup 6 0x4482690c43b0a4652dc28c86350cbe3fd2357c2170d5d09f613e89e70dc134662e98d17a276289a68ad3cf23e90636298818c9a27181c8574d0fa77e189a682cd4b08b505a607286e502d1340e14a8b349a0317ec2fa860f23e90bde17b85fa99cb3dfc33148fd8a1e199a2fcc1ad041219920a0c5f9011a050447e803699a7123c6c94aaf8c7a18fc5574ccd89e62c6262eceef099236f2622c94725f5206e998845a857f165415f881a983f551c16a4be38bf625942fa4b4d9ed631aa574d42b295927de30693ea903710e42fd441b8872448220ac81b13dd104e10484e88817104c205841b081e105468844858b1212124f7c58f11ff4bbc47f8036883346e46bc89748827102c209841108123482209cd15082e3d4a205c4190826102c2068d22882734742098f6293cf530c2d5948a8e3b1c74aaf87a092cb0bf415c45f98bee17e4047814088333d647a784191a2522ee07480f11ac122d6078822086cf0d9c45a8f191a0922d64b283f51a0121e617c8614828f557c0a34059a28221e402c8bf110de279c109933f22562f8a43cc05917b121be8a0805915d201645ec8bf11fba2f8c2778bc1144e084c3258cd325fa1f1c318812d0e7a22ec97c480f89323f2a305d0571759006600c922e868b26fc09c8b2480b3084c1918a270c7e0164909812d101e182c4df81390689203e95c860b8c160164109863f144e191c3de870d0f761c5c5a68b048c170164109863f144e191c1919213025a1ef4386934504ae0acc59989bf267e2c94aa68b1a868b256c59241a7811a04460448ce480b321bc088863f144e084c1918cdd0c16484c02c8345034e22a21a2c63f0c8e1f1c39e87bb0e2e1ef4390870d2a760c8c909804707063dc41cd8ccd10f1069e1bc870280b318fc513860b0c8e1f1c39e87bd0da2084ca9d82570646484c4378cdd00b204e46588fdf20c20e0c1818c1f06f20b74048918b0312032c6d040598c7e289c30586470f761c5c3de8721042654ec12b83230222484c4378cdd144628c4277805913ee0e0c49292d7034e0d1202cc11110de084c66e8a2314620c8c513863f2426203c096953b04ae069c02c8a2a8c1721bc109811119ba0c8c31f8a27140e182c627486f822218fc51386470f7a1c34109886f0c7e289c32387bd0e1a084c670812d236521be50c8985191d044631f8a270222191c3de87c70e1a1cf443788b50425235e277856890df4ae4088863f144e191c3de87c70e7a1c841c08fdd193a323c109953b04ae4ce40d38c97234e3052088d141144e3f746278c5d09de18fc3228c45070202a48d684ab0222315a21bd54d2a86006612f8018834f13bc43740598976148c0d389ef26da168c21b8037014e235c02c4a05924633c2219c2572a75044629894590152005c21984bb0dde469c08885511a064e5c067912f140a1a243304d03886612947e541118aa210cc94386670222185417e887290d317a44344cf98596115a675c3831fcd33a61c18925036a468266ed55f19ab550c4964cd3870202a498e486f895634944374b4d944e29345a68ccc99a3161c4694ccd8c7e4d143428283273d328612b911e80c710a403186608fef17a43fb4c5f85b64c8416e48c184ce2d9a1a2cceb06891b962aa88c084b71b9412d4c23813a039260ec0f926f52e6e0748b9a834700ac0d149538b0e254a361c63d0d852e2e05f8b8a96d311945b44b5781f22d5a5eec5e9275d15fe295857e87470de41d148418a4621020adc08302b52e8e06f9462973701148504b8d83f252aa253c1f3094d2e2e05e910c804f07cc0134b6983e640b25abc46322512b06560941a910b1f74442487ba71221ea5a6c38315ed2b06a1093a909e62c82145c51f051521a643493b3275d0c7e167831e934f17542f089a6944f289c2f085d51581289e44a8a26846b19cc11a87329693297c2778a5a9647195c47547f787d651142c393b510d1068e1bc8033003a21ec3fb82a903460392585cd971a9a357471341478c6a051c445425584aa05fa56bd333084d2aee9a68b8a955f2fbc2778be0953b015c01b4a9182be254a4afc95f05a9231629388c494c303fc16c4a35831e0da2199c2090665289e2ef85e1153907ae0f58354943b04041d04a17a916448417bc60d08850b4e90882f684971c0c169824a941f015402b81e8940b20c40f449d5806e272e44593c6931317844ea467991d619e4331467792b219da33cc2ff06a919de8a08a050ba644ec33b867892c317844e546798baa328233bca050cee262434b81652632174c89d859b078e19e4a0585e112c119e62cd858d0c6a168c89d867927460982505c4bf28a926264c48a058b0e27f62e9859a93df15448b242318a5608c24eac5d514c124fe2f085d5127e2aea4e5c5d515210bde13d82f705a925862ea89611575262e06780e3094526262ef9280828f051ca7a497d8b12505a0f0d21103c125b6445859a8cf319e4a74896c92df09ec788887e92db0594468842b226e05fa4b3d0ed0305258653089a7267e2aba4afd33b05b125662e9944d10da166c31a858d0fb104c60c181310301254e2c58386928f0344070823692870cac39593a0927f13bc557425384a617e249bc4b50c7524c600b82da925b14b4268852d096e229426c49278a3a121c89a491f86ae499a41cc16710710d4619783509233)) (q (ReplayFast.packedGroup 6 0x364616898d1cfa328a06ccb3708360364630836317ea0e0c5d0812f1945106e06c8c6106c62fd41c18ba1146e106c66382170d5e0e740c7873519821c3482c812d236e373a20dca3701b231841b18bf507062e8424e89250312063c660854924ee260465b436386c6332a097c12f025a4164385870d20921cd437c9118825f14c405483811cca079c107812e86c70d8c59b85c5131a328c2c492d524da242a1b1cb370c1e0d8c2e5841b19463c5ca0545cb974228dc24e9193031e330459b8361131a328c4208dda893b2e843918fc520b2415c651812d1b9e095caa643638c1e03646308ba105420d8c20d8a372282331c10b8903194606240c785cb19810d8e150860f06c639fc20dcb37070203644c68ca30b12106c330887325aa14c440e8e230c76419c24e4e7f81b231845d08a372282331c10b88ab196e44ac6514981a8d21c2c82489810312063c8cf8cc081b3328c06c8c2d166e263473ece1919950da63368d6281b339f451b8b3706fa19b45d08ccb1946036438191331982331c65b8d1b06d139f672d8ca29cf73b4c78382891a3939e66368b710272283273bc511295d39d639582b29ce313f45c64e5f836e35ea395d51306ee0cac39583570699396e1bf866d1f01395e71a8e43a0be4e8a71ac88b0b4138ce71388ea9c57179ca524e278052358a712c2170272474246cc8d9239d388e12f825d006d0496123812480ef03c403b423b847653e414195309a1b3bc476482891a1938862d592aa9c37136c7d448c38cda230c6b1497f92fe18dc06b4369864a063c70d838b085a0da415091209b4709742968da3114a10da70ed33511a5386e09c818f0bde4b948c44e198b120ac496a841b102255f2339c6731ef538563e793f524e51f3e23087ce9c27042407e845688df40a43a5846f1d3e490a706c03f00e2549c0788e709c17113432e4e0785560b6a702c30d136137f607190a2937b099c4de4dfb9a96110a26ac7a109a937e6a5a92aa9bef3aec2378ec2847f017c11f4df3842e15a26f7d5431bd6471a156c2ad0b250ba62fe8dee847f08fc1749052914300cc05486ef1141317eaa18c5e9bdf04c42d04c5fa0be317a6f6c0f31d9d2e0ea228b83006d1ed600f825f014e417c3da4deb8c6a4b543d04a6194c2257a6f4c24904a1379e29193289bbf541c1f388a49bb7162496a80729bb319a47c24dd5865e4bb225ac4b526b64dc26e8c5891fe9078612181e09b9f32dc09c8a369b8b2c9c09c89c0875f0df41d7481b9036127a6e1c18f172d10f60c7898087cb10f41f24dbd8872502a60fc32b1b520de49bf88ea84a3094460f4da98656244a479c16511e644d2129c43504a5182630485f69b4f0594a59861b0301117649190d1021211726d1c52d083610e46cfc2cb08b5366615786609aaf10e401b4d218a620dec690865c9a1334246ab8d7a9a43068469042238a4a4e5c1114d97887216549e641e389363fba0a1c19d0286078a4b5c43508f625aa6cad32b1ff92466336837f27e64dfc28e89190cc5230e46183749b1f05249f24d358bee17d4a518d34906b363c41a4d93aa3e530c3e8434186f20ac41a080a71b23106c43d4d8f856e21ea6c5c58f0c0e547c1f595189b0f26fc50c8b249b071cfc87843a388760e8a6bfc03303550b061608c5e9af313ec2b948cf8a6a233a548c7c509e6495a505c6e50a3912163ee84848e0b00cc50545938b261c12450c531114114662c38a9084471464111438b82720e2a4fbc66d13ed358643a8d609adb13c450c4d63907e19926b0c2330761230e15883a32aa6064424088c2807b08ac01e4d5faaa2352a28cc08b011e146226bd11709ad24a61c08e2c85a70d9c494428786f6473a139c27305a5057619586630cf223ac0ae82fd050d0b0602982c09ab312cc3ec471f86f21c7c8e744d79ab2135c00b85a10c6e163416993a082b317d40ac86669a5f162c2d041eb836207aa647d13506ae0594479cff906a65144a4084e690df43b42fe430786ae0c1a382c32d0e091ece1ab945e8827104c7fe464591e64d0a26bc4d720be2f6226bc4d70b03417c553432986520da226bcd5f1aba0c8c31f84d71ac2417c437864512221ef411885a10b02323c31f84ef1a5e32f2322d05f191e351431f86450f7a357419185a10b021ecc6b0905f0956325a6b0cd5909ae149482f8fb110dd357e7ee84d6999b05b46664a1982721fec963864489af417c5ec905f09ae323c6a2863f0c8e1ef43868d5d20be261450c4d5da0be084a69fc13927d2261226bcd5909ae0df42d086350b1616343968d3f0fb1356e7f487d69ab3417c58d4ccd9a8e139a584cccd16111e5611382331a7901ce21d8073055e00dc3ca8fd522fd355e83b8a6286230b941cc83109aa712fc9fe4d518cb60b72373c2e90dcd20562c48d47102935362c488d289af417c02c4273a42209cc26b4d478b7a15cc4ba42c1983e0e8406782c091ef23dc6d04d458ba64a3c51346f783fa1bda22cd1470a26116269ccd39149d350e24a845c9a8316e48964d3f811a307a69ec7dd1a6534ee4c591469a730c345834d378b1e181c3e88fa70ba10c0615a83009a6b10d40724d338c1e18340724d318bae331a18fc055063d34be25587b29a5b09443494d2b8cda51ba694c6072986548a693c217091e13cc2b44d2586d24624691c2a1085a) (q (ReplayFast.packedGroup 6 0x38ec75b80830732405a01cc1fb1d8603fc737810d1d7e1574232883b01ce124c3af869d0132042c6d980ff1cde00e406681b3036e1bba085c10d1d7e07ec76180ff1cde1574232883b01ce01040dd9065012903fe07f869f019a033c06887e31ace04142148cf081ff033406780d10fc6359c0828cf1107641343e5403983f6010c31c84fb049a00e471d85170cb6148c07f8d67036e06e47378db3020a042c15180571c520b7452242a3808613ec12680391c7603fc6b381b91b66047c0fd927721f903fe0fd804309f600e493b8e3b049a06cc07f8e6f036a36cc08f956c807309340d9810d1d7e07ec76184650086033409381a91d6e0dac0ff8ea30072359c07e810101fe33c47548e6f105e15741cc86df116900e6021824d03663adc09380cd03520dac75181fb1d8607fc0868ebf08ca039c01c8ea90216041c7378cf100b60b84af04039808609340d98127019a06a41b58eb705d607ec76181ff021a3afc073803919e20414737855d095a0a8a01cc10d1d7e07ec761846501ce016c01c86ea849b043475f81fb1d8609343128e6f0cc2359c0fd85751d8518960868ebf03f63b0c23280e70c4912b60fd8ec303e6043475f855d08ca12b2330c10d1d7e07ec761846501ce03fc73786258aba07cc29e87310dc6087222cc1bb08b107ee021810d1d7e3ae43128cf12a4e1a3c34a86990e9640a439f86df0eca1aec75d84e11d8237fc87a8eb71c7654a40fd81271b66198473786a3875213ec28892731d7919862af92bd0f9e06cc9598ebc8c4b3ae441d810d1d7e039c07e81050c4a359c7378ebb09c23b046ff855f03de19846d9804f0d461a7c350902f0eea1b7c87a84f50b8e38ec26281b325951a8e086915f1d7d189675c80fd1ace01140868ebf0d761d343ac869d0c49010e75c8ec1008633c43518d6701fe39bc0868ebf0abe0404754883b1c1a1a5434c86df0eca22ec06188b507323ada351c04310e5116622c8db280873b04021883b021a3afc07380cd01fa04146b38e6f0abe3ae435181b3037606dc6d98e3b08b20f743aecebd09f611846c192728d4703f46b3810d1d7e3ae476081051cde157c41d80e725761a8435186df0eca124c061910e8ea713846ff462581fa359c0828e6f247636cc07380cd012a18940d981b709f61bbe1ee8e3a8c4b039c066923b012a1f3437745858e961aea021c10d1d7e3b0c126804285cf1894762424d8ab23b02021cec300863aec1268d6705ce39bc2bac10519e2043475f84651076039c249875f0d3a1eb2173c08100c2043475f84651076039c173802721e10b9e1738cf1020e3aa42a0c2e51d6d0b9e0868ebf08ca20ec073875305c300e441d904d2a6d09360218ebb1d86093475e83bb01fa33c40868ebf10763ae401f87cf1b0a1d82126c10d1d7e119441d80e7041a043475f84651076039c24980ff1cde01840868ebf08ca20ec3b0875d207e09349498026849b040475480d105ce0b847638ea30be609346a58444849b040475482e11d460b9c76380fd19e204341268ebe8087043475f8ec308ca15d44508ebd077e010c6b380fd020233c475482e705c222ec7638ea30ec21614826824d8142150475c8e290499010e761810d1d7e119402186a30eca22ea021cec30aea228475e83bf01921eb46788107020a3aa473782e705c23b1c75185850be63ed4021923b0a463a646d994f7048a2a72450c10d1d7e119445d875f0eb2043475f960f1d7115d60868ebf1d8611942ba8d6701fa03fc45d8cf11cde043475f883b01ce228245dc83b021a3afc07384929143016c3b0875d209a009c00080708aeb15d4737810510e733c401c883b01ce23a22bacec303e602040868ebf08ca20ec0738575041e20ec086805b19e201ec2bc89349077043475f8ec1101f102475c46f99d52187476346ef9b66116475e46e18f0a2da2330c1bb2032491a2e5c4111d71127648b8d6688b306cc0db8e3b023a4952086cec10212040c6b3810d1cde3ae46788039082254dc348869d021233c40818d67085300e4073809688371b849d943c58cd23552116c383025d079e052845a83cb095c6a240639a7a1852012c0631cca0e040f2811d045a022c9fd80a90366079c330887304be388c4458fcb210a37f41d9944d0dde00940628ffd206a502c8f185d1239e01641e2862b07e617ac1af80d90b9620ec45d8ecf256a35d21e2d3fb03ce21cc3308dfd0702018c0f2808b210a097c732811d1f9600944458e23281602a437780c523c61744a26880f281e17b20f3c0631cca0e040f2811d045a022c05481e71c461bbca058d4b06d64c2c8ef41e780c639941c081e5023a08b404581e7274638d20f3c42905ea0e0403181e51cca047411693fb03421164897406380c6079c116858921d908b66de858925aa1f747118d99006d079e031802911420e0429880a903ce018c3ee8589083604a47ea40639f964fec2989459045a018c05485310702388ca20818c845b08a4112822d27f602a42988381036600bca26858b0dde502c2d08fb5112e11d481a881b093a0fcc44a83c5055221cc14390b10d7e0d7c02c80d90b9620ec95a8d770b5e359a2e5cd0b256a35f21e2c3c51f6a00cca0a816b09cd152602c8c6317ee0e0c617449d8bd64bec7e5441ba7f6388c0314363a8d21c2c7e890492312348c8c940d9966e) (ReplayFast.packedGroup 6 0x3afc23080f927c1046675c80950aae15c40bb8ebf1c2a33c2086c03f2a6d012e04a91bb012e04346b3804b095a37fa025c1510072025c0868d6726d20f5c75c809509d2151c2a68017009615ac71d82411d7d04361eb8097012a155c0868ebf023237fc27485470a9a15c41ee8e6f038a38ea08cc119012a024429481b708b5046608c8ebd08d200e404b83a11ace3ae402283b51d820fdc1c99126823300e404b83a11ace043475f83d7012a155c0db8dff023237dc2b88e6f038a547471d41c5953618020dbc10d1d7e3b0475c83f7012a05b467887cb0d1e1d2ca4e8ec30ae2082c73784591735046604b8ec11d720fdc04a8557224e1d447d5877721ea13e471d84d7023a3592086cec11d720fdc04a855708c603bcb06849282033b0420b891681ff3afc76284771f5102ee04a855709ed025e04a80971ace02ec0ea852b249902ee75c80971ace075473781cb1c7607b404a81b30aae02ec678803f01e2087436e904d00e203f62088ec08177025c6b381cb1c76076c0d98095007202ec23b841f02da37fc25081190aae113c75e856b1d8613f42358b8c8177025c6b381db012a15ac04cc16d09d1025e75c809701d203ac04c8cf0812f3b040d980971bfe2e6c1514097808a06cc8a581b3012a155c7d586df21ea171c71d81c51cdd02560db83f305c23ae407e8097036604042278d67008a024c6788423083e05b47628ebb1bfe0ed405d80950d3e1a6c81f902f08de475487a8ec31d8e38ec0e6865f1c1502ee0db82e107e6025c0d9810101fa113c6b38eb9008a024c678841f1d763b040b68dff017603ac6ce8e6f0ea207147d580fe82030b8408680fc812f03f41708039012e113c1d0409785c23ae40db83f31ace0404678841f1d7605dc73780eb076a359c02283cf0e8a1a7c04b44278db20c1411041bf88e23672080c1b707e6127207ecec10852359c08080fd095a06fc07e816d036e109c2148d6719e23ae40d981d51cde117c2708ec2895b046cab6442981fa05b40db8cf107e6245a0dfc0fd02da33c475e82e1036e0fcc20e8ebb08523af40db82e1083a3aec2348eb9007203f40b68cf1007e016c04383f3011206fc0d981d5039639bc71d80f12a6e117c0f6868f1d861d5c23c820b03f70b7c07241bf80a6040484c80fd9d7a3ae417081b707e637fc0fd841d08463aec678803f01fa525c6b387510eaa3eac34c90f52a6e06fc71d8e6f09f6080402541fb9d7a3ae40db83f31d8207ec029804f00ae359c6788cef1cd907ee6ff8ebd03f606dc1f982e1083e3aeca4b87511f5605dc73781ef2096000c0db83f3292e1d343a18eb9076e0f3a0fdcdff1d7206dc1f9810119e200fc25680750d1e40a487a81fa80eb33c403a87cb281a33bc8228d66895b3ae401f81b707e606cc5cd8d6703aa072c7378e3b222a54da214c0fd1acd0f6e3a5902907b6004c82542e19d723b0475f81b707e60b847618429095a39ba27bcff72a4d12b6232855916d203e43c58763092510a675f82e11d861194760855902d637fc21481fd1c760ea427d853d02ee1e24678904d2a4d10a675f816b1bfe43d47d586952a4e0c460bb8cf085c30b847378177036e0b8473783111bfe3afc67895270d1e40a439f86a301fd0b860db82e11bfe0c460b6953c85c33afc760855f01f206dc1f9831105c238ec08e820925661d740d542e19d7e06dc1708cf11d82157c1f9810121ea09043628ebb0ef210841f584f9127e3b12188c1ef1d7e3b040d9910f0db61a7495d8d6703962a6c71d42e182a2083c12cc06b0309090612c86ba836f04041208ec1158209041708eb91d8233c4208911f122e359c0db8089059e388c75483b31bd906de12081b70a32494a120c2410c863b0475c80390ca219c47ca8ebf08120b8467895270d1e1a543a590290eee1aec27c8ebb0abe13847378dff040a43d411b81c51c75090632180390ca2195c32c86710482093630d8cf084833b0c7608eb9007200fc208824d1cde09042ac8ebf1036131c0ea90f684833b047618eb9007e10441268e6f09f205ac3b88dff04de40a4120424d8ab647c4a9b41fba59638ea0dbc11f0b0e4bba080c10119e206dc75f8ec103f637fc40784c51d724704a93868f20520c442af824c8623535ca93410182020b8601c861a83f73b040db8ebf03f6105c151c16d19e107ee76081b71d7e07ec75d84c509c23b0c2ac84f502d61dc43708e6e83f73b040db8ebf054607ec2af816b1cdd0a8e2598ffa849b39bc120d0f5075238ea0fdcec1036e3afc1fe84c509ea05b43bb8dc719e104062598fdb036e07ec0808ebb22560fcc75f84c500720e846b38eb90d7601144054101a2560fcc75f84c5084233c475c91c1007e549c2b986911d7a1d0c08041fb92b23b120dbd12b093e06dc75e83f31d720edc262914f2216359c02283cd0e821d243a58699292e1f2c75d841f19e106de895810d807211d4251410baa6a13da080c3b7079903fe87a8e3a81fb0eec23488cb0f9502660bb8e6e80ef0bf475140438b0a1d0201cc0391ace03f467881011d5207ec76180ff1cde07cc0868ebf0aba20ec07380771d46010c1658e2906223ada03bc05b03e61574232882f04821b7c8268221061a01da021c0391ace03f4678805b02023aa40fd8ec301fe39bc0f9810d1d7e157423280430c6e18e407380cf1006)))) (q (q (ReplayFast.packedGroup 6 0x9a074c0b50082359c21680971d7e031c0268ec10ab214d401f8db322d2114475c900d0992287c2bc91af0aee19bc0b889ff144a26846ff830d0bc206dc7548ec50f723aea05ac0971d7e3b042ac8465007e36cc75c80490992102405a84930ec21d141ea40b5812e3afc76080411ace06cc21680c71d72102401f8db300921a0c2ac8465031202d405980f901f639bc7548171058e41146ff8ea31d3208f437b84b111c5031e67880f50125025e0208d67085a00e422780c71d8603a42858097036645a49448cf1012603cc0788ea91cde0e94168856f2591025e0748513007201046b380c71d86113c7608097285208048b48e6f19e2117c75c409781d2142c01f91b7007201046b380c71d86113c23a8ec1085a36cc44b809722d202b4944933b19e2024c00e8eb909ae03cc0d484c9144a3aa41bc9157240d025e07480390082359c0638ec3089e11d4760808f085a071c9cb8e6f03e603bc222809719e203c4049409785be0134a278037055608e42e28ea3054a500c04b40ef8ab600fc6d983b3077e3ae475d84c907ee169a074c0390082359c0638ec3089e11d4760803f1b6652342b98443038e3ae475d83b31cde13241fb8590818f113c0478511041239dc1358033004216547fe80af1a664672020cec1007e36cc01c8091008239bc0dd818500263b0c0638e3b0412225c75c84c901d23ebc6ff40e98a22048c08c81b106f645bc4c540c7808239bc0c28ec3007e36cc0dd8013012a082c05d86b5018d02ee36e80ba808301046788ec101d23aec20287cb0d221d0c01f8db30f3e3ae2074c42d008203a47618077807e014e270818280833b0401f8db3007201041df8eb9099203bc20f8f8902d605c46ff80531c7601dc91b40539f6a163c04782011086014c30482b5288503be020847d012200fc6d980391d7e004c0dc8e3b02e2119c6ff80ef1d863524ad2827f00d103be0778465024104a602992b304de06aa029d1b9011e00c400e8129024e13944f795a480833ae475d8ec1008205c46ff803f1b6606dc02981bf9f2e3b0a020cec107e63ae402080c382e237fa020cebb076a00fc6d980411b3a030c92286bd0e860f42020c4c90082201a0dbd49f1f5a5272029cebb1d8200fc6d98ebf002606cc0dc8e3b02e237fc3848ec30ab2118c0fe8052830b00fc6d980411d8203ac0f981bb0ab644920b5c03f1b663b0401c8eb9099211f4216816b1d8609bc252855701d205c49198e6e81d333c4074809282d713ec01f8db309c214446ff8e3b03ea1bca0a8d5652a66107489d409381263af20a7c7850e9611942ac8ebd08fa120475d8ec70c3256ec2d6882709f2180c323853b077a150c99640939d82024c75f855919e2105c232803f1b6600ec106807081273b04678803908ea053c2518475007e36cc01d8039089e359c75c841100e2024c34781b3037606e439490291cde38eca4f8467259237fc16f83971ef23adc1b081ff0721053e67885571d8200fc6d9803b1d721044264953880273afc75c801308123b02009cebf1d7200fc6d98ec125761a7c35a80ef0992440400985ce8243020401f8db3007204540fe9013248a0b7c35e84670d3a48ec7374119a5fe49740d841019bfe03fe01f8db3248e54bc35e40c7807e36cc0da81171d82440475c40bb807211d401f8db30d96439405d8ea90fea0d1a05dc1ed0072225c04b8ec701ee08747608eb9007e36cc08b80952202156c3588ec30e9613840df8eba812f0be475480751d6d0256107803f030101de88986b080eb03dc8634053822a4862027ceb9293a4f0c880404baa4e424c3e7403f812a025c0278dff023600fc75f91bb02da33c40808076807f025401f91bb009e37fc08d8eb91d8205b46788411017500fe0258ebb08ee013c6ff8eb91d8202542ab86950eee00fc029816d19e2104427c80751a2e3b1203ac097009e37fc04a804b1d7646ec1f8811b0b7217f2029c04b1d76025c04a83c1238e2e7a01fc6910e86012c75d8eb907e6107c678803f00a60ecc1e7405380963aec20e8ec510da013c6ff811b00a618e431b86890b3d014e0258ebb083e33c401c8097012a12641d08d6701d2016c34a86df0d1e013c6ff855702d639bc3008e3b25fe125c16f84e11d86014c2dd85131d79014e0278dff012a125c08d82072a02025c7bc92ff00963aec20e816b083e12642bd85150cb22b5c15a836c809f012c75d8eb9012e013c019811f0242047471d8053018e33c401f80ff1d7e046488a8074823311dc20e8fa881ff031c678804f023a38ec75c91152a4d031e063809502ee51c2063c04f023e00cc00e802b0062012c75d8f890b0e23fa029c121023e00cc0258ebb1d723b041f98409081e03fa027ceb91d8200e402783f308220932027c151012e0254029825919e2013c8dd814e80a7014c71d8ec1012a155c87a86c51f561de434a84f5098a0c4405dc0970f9601deab68d6680a7017475c81191d8607f40c2817719e2014c75f84650175014e04b9161075247040bb8cf106c213ec0258ebb007211dc233814f05be02542ab805300ae359c74c80810f9603a434780c70dfa11cc8ed80771d8d061608c815100963aec04a80390af2061402794be8233022c0a8805d00963aec75c80970072120c10492b307ba039475e84fb05be021c08c8e6f030a07bc027807d083e) (ReplayFast.packedGroup 6 0x3afc00a8ebd007e36cc75c8049076e102426483cd0e821cfcb074039801239bc0618ec11d72009c20f80151d7a0edc01f8db3099201241e9803f1b66002473787412052527c0df4027801239bc01380151d7a3aec1dd803f1b6605c4678803b1d82101429f87430099009e00a8ebd1d760eec23480272ad21af2013cdff007e36cca948eb68013002475c4013848e0cd2004c039004e004c6b380091d7e157400a8ebd0096281201cc009004e3afc2ae80f9002a3af4235803f1b660fcc75c8049076e124c3b0874528f63b02013c027002a3af475c83b7001211ac0f98087007e36cc76084c9008233c40218e3b009e13ec0298095040e4bfc0d8923f00720fdc75d8f871d823ae400a8ebd076e00fc6d984c90012010c71d8053010e11ac0f98027008233c404a8207009e13ec97f81b1247e00e42078ec506f6083c93d916e80730024760855b002a00e42c88c6f069a3aec95681a518ea121402c4053802a3af40438eb9001211ac0f98027008233c401f8db309920edc1f9841f0b223aea027cec1002a3af40048eb908d60edc25387870eb210c2021c117036a13f488092350f81009e013820f007e061a013c0151d7a3ae41db8009007e36cc01383f3083e3aec3f78ec0804f009c6ff803f1b66010c08b8e3b040e014a021c04305d63ada021c0271bfe1504754808d009e005475e800908d600fc6d980c50fce081c2ab8e3b036a39c2013ceb9007e36cc0049247008633c407f8d67124600fc6d98115002a3af423583f3083e009c75d40439f561a5481786dd01720b7c01f8db31d72012400481f3007201ac038806f0caa0fcc23b84a50aae010c1104053811600e416f80e508f6013e76382f31d6d010e1cb8305228e3aa2004cec3002a3af400484691d76138404a40099d723b0400485cb19e23b0c1fb8ebb009e359c2708100801300247638eb71d86083c01f80390126018402182eb00a6160a030cec300c23aec02e875281273b0c107803f01f203ac07b8ebf1ace3aa404480c500a7082c0c040439d6e010c760404da91e3ae2021c1f1002a3af404390410e8a013475c40099d723adc17981f11d82005475e8087007e36cc264804119e2010c02e80091bfe48c46b3804f002a3af41db803f1b6601241e687410e8e1cfc35b8431027e13ec0d981b525fe38ea021c0151d7a021c7608eb703e20bcc0208cf1007e36cc021804f1ace03aca9786a6809f0fcc4914043802a3af40438ec11d6e07c4179804119e2010c07c80eb01ee3afc6b38ea924f63b1402687410e960fe475d841f1f22168a026c0151d7a0edc01f83d11b65010e00a8ebd010e07c417983b7007e36cc264804920821d141e6404180b6104407890010219004e01f8db30376004a013d2430d8a1d5489340159d7201340d98027077e11f402980151c76010c76181f9007e36cc08b80411ace3b0488086b120521b1ca4f81951bfe13ec221844f1d7e112c053404d8082359c029804d00863b0c00a8e3b1d8200fc6d98039015a113c75f8eb90812156426484f5007e36cc08b87730ee240248149101293e06d405740278082359c029804d1d8200fc6d980391d76013c056844f1d7e009c75c404f80863b0c7608ebb007e36cc00a8e3b022e06cc027405380863b0c0208d671d8210b46788093018e03cc75f8ea9089e054418f8ebb080a00fc6d984d71d721324085949c808700fc6d980411ace3b04021844f1d7e3ae404b8cf12a4e1a443a1948f00a63aea04bc0430082359c75c844f1d7e3b0401f8db3012e009c75d40af9bfe029e0b88e6e812f010c0208d67012e029c22783bf015e3afc2d184210f7249c437c40af808601046b380970152113c75f8039208a429c1738ea8812f00fc6d98ec10082359c0218eb9099201242278ebf0812005471d81170072025c05581b322021ae43a483d4812f00fc6d98ec109920124204804d19e2549c348874307a9010e23f803f1b66005471d81170082359c76080391d72010c05880af289e06cc0108cf12202101c22186b1016e13ec88e4043807e36cc75c804908fe005471d8117010601046b38ec10072010c010804d00aa110c9db8cf11d3213ec02d8411109639bc12782df05563a8c11e82a50e02413433d9527076a3afc0a88eba80873ae423f803f1b66005471d81170082359c7608039015a06cc88086b10d8e025c73781d90086111c27d8195016e07d43598dff02e233c204bc03f1b663b0400a8e3b022e440435a81ed08963afc05d820b0129010e0d98e3b007e00e4166824f05563a8c8988eb6804f010ca4740158082359c01c80271d861444104801503664acc0d6801d0066049c05589130a89005604b8ebf1d8201046b380271d8611fc2888eb9081200fc6d984c90092082401c808f01ca02d46ff811522021ac435c86fd0e961d24a4d8ebb2b4a0f3400a80e9095e071c737855f183903a616f8361056a41cc75140b5804e3b0c0208d67007e048c0e381870082359c0138ec30246071c73781d10a2206c475c808f012e3afc760804d016a20d42a240b5881200fc6d984c900920ecc1df83cd1d761d143b08b56804f025c75f80411ace3b0401f8db30ab202d407481c71cde07cc07c821d0dba40bca4f8dff040e3ae407c855903e6087436e87750d6a1b64047842d007e36cc01c840922020024005814f03f6)) (q (ReplayFast.packedGroup 6 0x4bc8de8a88825f29ac0978091024e0e0c3348a7d1aaa2a52097c16114fa049c8de8a890122295c54a812f148505860938091078a2a520a8c657229d024609391bd02c2024454b8137152902460a8812714ae0d6c535816715322674544821702c2261497481390e260c0c52186d50386024410d4167824e152c9924161933a095c52b815102c2450454c416182c229ac9a2870d0e6a1c4c3cc812702ce0d745444167842e0e7c1a1932482c30d6c0934151a176049a09fd1990cae193a093ca95024e2a6438180171485049e2ab812715322a7c4ce8a57267e2a5c66e8a42824f0094521411d990231cc99f8a12822f2c540128c6a80d735b4021406180c204fc5cc406195a6046444f8117173a01ac08b8b9d0232084c2d2827d14be2d1c1338060822f045c3e1863d253d045e5bf811d022e049c05b872f027e2e641098b9d0b122b4c01289d114be1f5c0a887bd29163fd439082a1146a2e420a8c11d173a04fc5cc85d50232045c5a386fb04262b4c1be826720be095c336879525420a5a0a7c02906d104fe10995130231045e08c811715a5047608c821315a62dfc3c689d11bce2e4433893290f1e227c0358b470b124bcc71386210f6a297c5cc827d016e17e45b985d70c82099c0c78e4520be095c71e811d1c823e642268ce30bea0fec2ff85b4823b175c3c786fb07ea10342da861d053104665bf811384262d940898b9915a6297c186802513a2161c96a889f0c0e547c366811d115a036c97985c5054210b401b8b91016e2e74876818f0d1a03f45a380431f9e0462091c3210c75044e091811316e61694109858901d1044e0938b650cd2297c186811327be2d1a093cb7f15a6227c093412395a6227c0918b7f024f38641094123816e4f545ce8b650b4a2b4caa18a5f0d862d1c109905f12de097c44f93a1103a365c5bf411382262d92090c669183d0476303926c8233227c2c386770c86192ca0b811909ae388c44a83ed2a0e2dba08cc8950771045e1be889f11dd04561bf866d045e0ec410286108227200405b41118b12008496a8a1720be47d468080e3088501ce4208072821b55440b041018afa5502079c09320bd03a61f99252818f51345c140b7816e031c9ea8c2a818f031c0748b54818f02dc47a8af51852304caa1858912fa365c96a8036816f031c0218c09016e30aca1185df16aa286408689f481d303cc54240b795ea4bcc05b91bd17fd02de542830d184e044407480c70086044c05b8c13004a27d45aa8139020236b205bc0e902222a14613830d022604541cb80c7008623d42cc8b55185207840048267175e0d447118117093e18ac01289f51aca02da08bcc09022e0d248688c130872384a08bcf9105860d9c8dc9120822b2a141868c27022203a4329811386b62d545d7905d2689044660485e31509043657a80251825042e3348e2c81d3095c0744101985203fe2c4886e81fb14b421b40fb84fa3b4a07cc4b3006614640af863b15d2529a079c64301e6309c5d785870bc203d621985a081e730ac2ed8baf185203be219905e81d3417c61440c789660c2a062c66d1c5d030e29491a4817750dc86d402d805a006c3f08260817323843f640b7827236ea05ace611cbe3a22058c32b11ed02be7ff907d2521029e0c78362812f063c9b28217231614dc29c839d073e0e148b840958efe1c8c69240938b12035c12e825f2a92110401b407b802e234c87688ef06d20cd203bc12509c901be1338008809b023404785fa8087010c67a804c80d70d641d7404d809a32c2029cf6f22d60b52026c043009a2f7c029943104fa01861ae800880a7010c0268671253901365ef8aad18960c340268b89008633cc19182570736531439b8caf28621c6c360404d9642010c1c18c1b0cd20132027c25f13a901367138cb0808732cc0208bdf0c7e2c845c480431836322c0128a1f1a3254ec8b6864704ae1ef43908ce918960df47d88523194e063c8c982a105b611441484043971201045ef8cb316420b1412b953b155a289c2ed80db195d01066588b89196619dc0208c1b0086181c657863d0c8e1ef4386804b9a36415a021c04118362e246458975085a522c15085891642258c0128dd124da4b5450f8ca7103a063c31d919309523f4a020cda9164100fe43c803c802b00542d1403980b22642015c66d11d50056095885f002a0144095808d0fa6005c3f081110b36558c31b8ff128720c5a00ac01500a225b2013c02b006220e200ac12b002a0d4489d803f00b201ec0af8033006200ac6ac84bf10be396498c80dd2282460427294a700123ed400b85550dca107c16f80271e6a3cc478e8f2908c200e40bb8237281637242648c908073383c01c8180804f0b7c02c80d9004e16a4020865f0b060be40d1865d05b215b402185490cf9010e6988abe8083044c7958f1f1c223cdc799808708c213246e58177023a3a2c2d8924e807f00ac00a83af230100e608e8e891cc203e4a3a4015806600ac0958051002a059c40e8354802b057c00a83e902fa12fc0158e5909ca15541af91810cda0df443a83b0804f175c559401582be1fc2004c03919e23ae407e803f1b663ae476084c90072060c0af9575002a3af40138ec308d60edc678803b001239bc1e687410e921cfc34c843108021f2c27d8e3b24b6359a013c03900ee009a01ccec10072) (q (ReplayFast.packedGroup 6 0x183c0b49550847b19a40418087010a4e543498e4c847308ac0548381129e0ac41b8423791be4a9c443422b8cd208aa117c7a9089108ae0e98f82844346243bd91a28437468c45741bd80fe020c04380810d9246f44bc821b12e246243c186d7115e468c409822b037a21dc18a83131415087695388ae84371b248de89790cda020c04393f9237a19b445787830e4e4a9c4808377226625520fad195254d072e2df8f10831721741e2884e82ef148c7d841519436311c10b8c9e80db3f7401580d300da04340a886071ae617146ac4151805601ec03680d3021a05dc4698151002e12cc89591b31bd2072c19a41778b1e165c6ac818b070d0546036802b01a6007c00e83351a9904462c4863a81f301b400b87dd03b219b44fb95111ac1034e7ee806d096646c46b1409b80da19a4a8d8d63002e01b433491332a06023401591bd0c2e01ec0d3811101f20542036c017096600e48de8669226613ac036852f002e19a4696929d11d6033c4af86bf255501b601c86690136154c72c91c12176005c259806d1746198c8d9816f0f4a139a04dd0bb096613940b791b2807300ac01c805901a6031404d40d3805600e406980588073078401c40d38a5e3ec201cc5b70072034c4968ca4818b005c336851d0aa215542a99389174621d43728233018905361f685ec81a712cc9b64039802e12cc01c801f225637a201cc09b02ee05340448017096624b48d9803901a505de25991b11a59053649891b3007312cc01581450492053401c8150813700ac259866d1a5a026c4988249236605340a2833502a2254418b409b802e19b4899809b143a46ca04dc0170cda44cc8b48089005612cc530895f05aa026c124815102be05140bf4151806e0cd44e5414b90f635fc1b840d59b862d6a04cd08105b901ee89580172366470403d809901aa1f840a595431ab1052e1f381f481ab03541f583e900f6052c43c9134829712cc396912b1fba55140158017052603541f5807b00b24f541af80d9155201bc5ed40d581aa44ac8dd92071a7611ec23c931281ab12cc8d990d3084902669e2857327920264212407ba38244ac03d808d806a054203dd1b3011a1f742458fdd00f502368dd802b002e086c0a5808b011e03543f0808d12fe49fca25414ba38244ac259814b02a21f620a5d1b309660f9c86991bb22560f9c8d9848b02ee453c0a284b30e5a00ac212910b240e0dd4aa8814a843700ac9ea835e82a3165c0a8420d846607620a8c2af03fd034e06982c0805700ac469815102ca254a0a8c4b3238e0722069c01f04a100ae01580c9a29e195c9ef402b805618dc2cd92d501a6541c00b85ed07da207406481a706ae369a015c32d2366377c06a80c9009a005c25981650d561f84015831c8037008400d8d5881a746ec10680d3002e0544899832b009a546c4728947269221943f48a60841b0d5c1d780d382a2005c069820d011a546c3f0929711e5083600b8856811b333c1f0404d9a9a0cb4197804d011a023c01b83bf2a0d02360268d4d065a0cbc31b85fb011a00dc1e493cd07da05449ef9252840f023c6ab404d829a3534026863725a907fe17b85f683fb0cbc1958203242e3ff2026cd4d0c6e01346a6832d09a907ee19b806083eb162c1e441e7850a3a820e4c0dd0fba03540e48895164651620e4c8cd01bb037482f85d9039219b489a88eb05fe0d5c1a941c981ba05940e4912d0b41072606e85d903921a5c82f85a31f6a10742d081650c6e19e432b84551635072600b85a10c6e09cc9d0418d942e2c6a06ec1c90b3216242c585870b1a18dc31a825727aa05949d88d5911a24e8406e855524124844788812b0cc62364215865713160f7c02a888b04c206340d68dd5025a084c19e87130e2a1b543e381e71986332451c8c2f27a6318a0f3c6770c8e18f46629337196907260f3805100ae1ecc1f993d5282e097c02b91b3112a07d433b805100aa007c12b869702ca05fc98c820f039207ec1aa8321065652b429a855503fa239489b82b9085607fc30a8d01085a081c32587bd0f8a1c343cc83370ac60182103c67704020cdc38587151fa21f1c32386290c7a13fc65d84ef1951080614a80608393510c10081c9128507fe331948b04fe2c6a0fec25f045207dc3318d3d27462c6a0fdc01f24123c440fd88e483eb0c6402b805100aa007c69c869702ca05fc0fa93a12412484478880df11ca055c0fdc66303ef195c32c83fe83eb059419f8639065623441018b2703ea33fc6b88e0903ee39520fac1fb18ba13240fa41fb800a36246cd8cd703ef43043e541f59ca233ec6b78e0303ee36e43e541e783ea079a0fcc337042507d61f384bd2a0907b61be88ee83cf505c40e803704864e820f2c0510849078665280251671076628e91350c1e1b920ead4b51ede17da055c54f0155072e08d838721d9071e7ae8f650b5e3b4a0e2c4b9096e388c0c341c3a02a24420dfc2f9255506e643095fe836f415c05b41b58cee191a0d4c63f1f8a1efc9a281e50c8d06967e287bf12ba0cda0d1c257025a0656aa684d6830f04dc26b41858ece3382079c7dd01e501d60f88074804f007401341838a62079a0c0c5ab083505de25b83e482870dec0a140fdaabe03f20b8c333095d05aea2c8d4282cf20543e84019aa8600620b0c13909564eac5bb412f825e33d4093412f824e) (ReplayFast.packedGroup 6 0x207c032800b0f7a1f5c404800f0002036ca7e8848801f002c3de8065001e22cc31f89111045003e00587bd0e32000403280a9001e18fc317864704c6174c3e885d51011003e0008083010a21f468d8fd88017003c422800b0e1a009c12b833d025a0cdc318800f236e219c3be8083010e141202ac43512d617d2013d05f0001003e036800a801b417c12b83370642244a005c721000201fc005800d128a05a470c88ec801b021c041877d2312002c390800100fe1624007802525aa0032007c001111a252495380f2801b386403981108017218c42e8845010e020c3be918910ce1c84368800101024a9c8d1884f1a421f6a000c0010f7a1c8408580010f7a1b44054887106f206a48738983231a2034012894e80030194054839700b2289c0da864b0c7a20248a0869700020cac0e48cd12609000603280a9072e01640da863d101202cc00780c1017a02fc0418085001600042c98055001a037c0138e471c960d2c1f191631be1009e03280a9072e009c02c40df80ca289c04380851f6a1aa476f400d80ca02a41cb8059036a18f419f8087010a00340d880271f6a38045c58ea4801b0194054839700b20cfc00680bf0106021c04080851a9e393471c8fb504d609c47248e4b1c9e1d3c37a405580ca02a41cb8059036a18f44048083010e021406f80e30c2609dc0f580551c99000603280a9072e0164966800101c2037c0f540e183624b34432835480034b34005806501520e5c02c81b50c7a202419f80e1057a1a940008fb526221742000c00d000202fc041808702b638dc71f82c704e2394c376828304b5038603280a9072e01640da863d10120cfc05980c1017a02fc041808701c60bd4309866700aa38dc7298e3f17160a0c6fa834f09c239a2005c06501520e5c02c81b50c7a20240058245259a50d480f94ed0596037c07181eb02b601567da83c70ba1002e8a0806501520e5c02c81b50c7a2024513864b00fe021c042800b0362009c1f68fb51dbe20146a085bd00aa23f444740278362009c209400b80ca02a41cb80590016030405e8083010e02040428d4f1c9a1f247da8e491c9e392c0b2840902a637c2054c06501c202a448886470bbe17544048895025d02a603280a90c7a20240c595130425062e032863d101218fc054818b226a181c46a418b831602a418380a911f6019431e95131011062e0c58c8f0151062e95387250f02019431f86290316020c0438505118d06f668c864683171b240544169a54e224a088c77d0e42020c043811103164a9c0b4418b8efa1c8447692a7022105a68c488f08223020c043811081c31ef405480e102d23ec40d4814f0b121c840418085031621f4194888283531df40d489770a46253a0d4c083010e4624036896883171c84953870d116648949a2416990e221242c485a10f7a1c3412b93451089044644991891131038607080a88217084c95388fa81c30384422807f03d903863de8721254e01fc07081ed109d038603f83770656246c9a1872b0cda44d428e937f27b2161c4388919020102a642a80e10f7a1c8405482371b522472070c065015219dc325914100562454277890c8153221c42a88b700ca016403f81a90e4608dc70c890880cb02a40de806510a902a6032884500ca205c054806501c205a443540e181c202a4032947f021e04448dd88628153019405487da80cb038404d914100ca02a40de8083010e02040858899110e1f7c03088930956085c471410b81c219a49ef810b228201940de818b0223020c04091a302221b4c4638fc51309062e021890d106e05a68c682170daa1cec49d41118106021c040822082174504070866900ca02a404180870ffe1fe48c4877f0f063f1439392a70fd646942998cf50fca4d1412b83411019019603280e081e703cc47340e190ee263c070810b0d9e412410e890107462552085c0e1037a24840548813231a043c4c340e18152204c0de8921010602044bc80e1231a261c0e0812d0216256c4b8410b8152204c04180810436038604180870d9e3f448c4811110ed02a60548877115e042c4bc81690f061c9c07092a71201038605480e111b621dc6d481e082d3020c0439189022301b44b8410b8152038446d810b105a2402085c1bd0152248445788770106021495381f51fb21c8409682570e6a229c4aa40e1815222bc05488770152263c05480e100522402070c0a9037a24841168954815306f407080a906c2062a070d3252556042c05480e102221edc9c9866900fe0194a888cf502d24bdcaa88fa282d334cc086809f088504463348ce50be64aaa085c0e127264c9428882090a1e477c0888d9481c302a407086690106021c04292ab021639347318f7d19ca25947e18e3f048a075c1c48e371c62394c14183991051042e05480e10cd207440e9865c81c319a40438081010a35ac0ad8ce5264a4aac2878fc30eb502a6992810b015205a40708209040a082c0ad88f916b105a608581690152020c04080851bb208aca5780330406353c98892aa8457021c04080851ad6056c7fe91df0a1e00c431d86690d2617c49554169878a02a4040808702d202146b582b1055219a494e88ea82d3042c01493c9045d042e1c0810a81530e043348e2d047219a4115809d0152550c0eb823d02d20b2c82f4169aa8608f42c4807f224207fc2fb8d4b2726))))) (q (q (q (ReplayFast.packedGroup 6 0x45462880bf0f7a1c3468d8336822b33d4089cc3f15fe00940858c5101424504021411186f620d2085c05920be095c5dc8a8d0bc254ec5b040a18aae396485d89ff0cd2243c1ad8a8d17724f54619848f0bce31346fc8267189e2bfc2c492ab10de183461f92d51c3201cc5fd8c490bf2063c7208c45094a0284585407591822cf2000c1f105ca01d436f800081e72f2c5088b7518e231fc9748c3881e35134452858d0b350076566801d1c8602949d385311cb6346402b8489282a196451d8ac901e20c343e18687026903c605f80f301e23464323863f158903ce05f8adf0c7e06f2078c0bf0c86007c72185311a32095c02b864b0c8e54ec26c914117e621a455740ed84ba0ab2073c3790562172406b8e1906e637ea070d05715dd03063038587065605644a840bf817e46ec33b864b017e0724895802b161102fe07080c1017e005c64786770c9605941538587112a4b540d39417006e2074711827501da4c12070c0c10a9642bc98388d10b7a46a206fc4f3008503063219141039205944a99252817f19dc32586432282072456040b5911203745ae40278cda0ddc28e8fc90d920acc5d1855503564d4c01340018002433a054c0010d590216000867a80a74a5402940799bd6134201fc669037100ee3de870d00c9006603c803b0152450400c803f18c901c61aa816f02e607a201fc4d704ae3464a9d81c917a5006600c8379007e00940388895034e386402c91cf242202c2038c079004a45044998c77141a4cfc66a8c6c8033450401f807900e2009400c8c77141a4cfc0368c6c80e301e401f914118ca135c12b8071016a02fc38a87c7122219240428ab4817f4d1430540b5836a02063de870d20ae3042038c63f00e217a42e680be8033020432b80bf20be095c68c80192a760302040c0810c7e0302040c0b50c8e1ef438684eb0cb6069c05f858920be095c12e8081066e37ac09140bf8392016200cc6470f7a1c3482f87dd04ae020419e812d003102d62e98a270bc217544828ab68103191c3de870d20ae27cc0408c18810b13bc0368aaa807f02d401f8079010a02dc05f933f00da306205fc9f3004a3042042c079016a00fc1be8085017e095c33690570e2a1f1c06f8aa3156a44cc72d8aab267e268a06fc91129fa030644a8070817f19b41be905f0bb202f62d086351a5a0b5418988ea810b01e433680b506fa021463b8127017a095c26b91331cb631b473c9336817b01e482b8715226a1f1c63d86070fae31e205ac03f00f202d446282ed06fa08c4339905f04ae02f454189f31832178404040bda0ae1c544ab8aa2816b0a2c7d8403f818a437c1be866d0a3a198c2438f85007e34ac08a88910412516c26b403f8a3a19b4331848721be003c01f40a98076021463e80a9016a330a007c00f06d102d60a7897b193244d40ec91d90936028498884568153021463e803b00f202a482f825d04be02d438e8c98816b316455c905f061a32b464c897b1c3200941258c25145a389465f40a9810a330a01dc08500762cba038c63d05da07245f4403b815202d41b08079161a2c0468c808314922254595863d0fae1a143de87c30f8e2cb438686fb0e7a417c49d825703e254ec18d833d053e0bbc01d80f1072a40ec03840b5810a01e458680b520be2cb205acb2f04ae2bcc44a90571492356c59540a980f202140548b0c8167415ca9d8bac81532cbc05a80a90166396c58b40b5944e17842ea9513156d02ce57189b92a7606bc09c8257025a065458f40a9810e2cbc579892703920bb40da87bd0e1a415c12b84d720be16841e3830e810f39d43224079810a2dc45be8087172e297403c89cf004a2b4203ccb63061a02a408980790cd624443e3873d073e083c39940a9842e24ec39b87bf0fae24aa043ca5d16fa08d4030866d172e178444d8ad106fa44cc4778b87168a53f43e187c5112a1bec3cc8b9304ce084c82f8257052e0c0c311918f11ad02169ea866927be04bc0428669178e021c94e8c78810f0c344998801180e31ec5868e1918c902168de8c3481074ef4580408182724cfc19e8079208d01fe6af844280bb135c72181470b41001e17e85f30575000e491807f019a039c0848107020a3cc47768081010605b40008e891c1e07bc02e8f350abe35ec00181b3016a0f7409484fb1e52118400386db0d4e0c248be40078eb21a7421880071299000e0f792c10b8e000c834408380fe02040828e890212248c6bd8dc9085e48ec34f902f0106491c70740839af6372491d86a10dbe3cc479a910f03e6138479c40819e4a01fc0848f3108c6041474481071dda039c4918f350abe0ff4097808102da383c20181ef07b6109a040ce890abe3bb46bd8dc9085e48ec35086df061a087a03fd0d10b450196030940703f5016e56f953b1599010653c85d514e9009e0d681ab003a052a007c37f0cda230c1588665032202741b882091a65002e02f805b05390006013800100ca002c3de800f036a18f4404858f108e019400587bd001e06d431e8809008219dc32580010056344c49784ef12710106000806500161ef400781b50c7a202430390af00ca003c00587bd0cee192c27984f10c8600ac020402780ca002c3de800f036a18f440480010c0e344c5ee886b10b23ddc40b400f80161ef40008065001e18fc32385d30baa20242c7859a801f) (ReplayFast.packedGroup 6 0x123c2c3834525aa26a418685e4809301ac99f93270229011e0528531033206740d0808b06f64e9c507845b25b2210c69994a31a6a18dc0ab40238a620674045837b1b220adc1b58d05006d007600e91410046011c1bd8063000e0c643ee913b13ce0c040248d211aaa01a40ce819900e2364483e8e3480e314c40c18e43014a4e9c507843502d64bea034c0631a420dec03481f71c8501a6031805b8b1243fa024c01d0046011c26b825700c644ec2e9805a808f00a40314023804600740318589008e012421d8d0120bd0126011801d00c6162402384d71a0210fc024950d049101268c08261066a18ec286851303ee1992023c0630b12009496a84d704ba154411140238c864504003801d00c6008c023802509ae02341af827904ae00240b3804900d2346432540698f761c5c0348b5100ea2d045c094eb14b101a63de870d028d012649f8aaf0c8e1ef4386809709de303c82b8b7a808f450400e80630b12011c02485d300e2191c912806880e3018c8a086430c7e2abc6c58bf280d31ef4386809709de00f2024c01d2276018a023cd19003a018c3258049008e44ea024c7bd0e1a007403185892282489404b40478c961f1c39e87bb0e2e001c00e8049021600f45788ae1159e18fc0d78fcd0c5e33ac02386e68093192c3de870d003a018c2c480490b42095c0598ad080931f143cc87bd0efa1c3400e80630956417c12b80e1043214d400e80630046417c8fa951f2916032c2c48d011abe1f74003864306be0c642f681e3009213a43838eeb0c463cb2024c16301c9008e00e806301c6183c011887f291625d403f93a720fa417a011c01d00c6183c8a0898b004619640128531003a018c8a08589291625d42d082450f921e8c8c09414804700740348062803b0074038828729460cac01184d7018248249d040238b120dec19593f326b214c402a80e5013e4b646828d8f0221007603885890b4202ac0388025057e1f742c480bf0f7a1c3412b8d010876008c190881d066e0072011c0ab017e1ef48a0864304ae01c42c480251a0210ec066870d012e13bc21687dd0f8a1e643be87690c7612a489d802320ae00740e4868b0bda0914a8f402389961334024802503662b1c4268af3066e04cc011850503920c9c29c819315da1b2c1e58084819b162405f87bd0e1a2bc4567922520ad032e30682528157450403884d704ae02fc3de870d01c21f742c48007017e095c32187c30df619dc12f825d015629645af830d052e098c06589290f36088c32f832f0281032e0b3913b017307242f640ab817e1ef4386833706421a2a011c56100464532038c0b9004a135c12b80bf0f7a1c34038882d015501c605c802509ae095c05f87bd0e1a02ac05c802509ae09741c0828706564fcc076871f29460b2c0ae827b0cae01c205ec4f101bd02e68a082b30c8602fc3de82130e1a2bdc82b80af84ae072488f40ad817e1ef438684d704ae0382027c257066e415c19e8321025a02e46ea804e8157084c82b8c1481331f7482b833d066e2bec19080e6811f042c4b0953b13b62efc53481390c7a070a031c00700b100f6567803baa762b82011c48d19a5005611987dd03b1001e8a080150fba008c003837d0cda076418a81050761005601180cb015e001c1be801500761fdc056403b8196001c00a837d0cda02f200ac023019602bc33680071f62097412f812b0d2600bc42f801508420c5c2cc8d53066a4f1c01b402f92463e44a7f4023819602bc0038fb10cda0df432186650cc614d401187e1007a0ec41078233044e1e5403680990b06184451387b505b202ac1d58257005e2abc01d8bf32a762dba01dca2704ae10ac212859909b618ec19086470f7a1c340fc402f82b200ec3254023800e0c54189866d0cc619940a980cb015e544437280630b06022c0178089011e21b442880230fee0a3410a927108ae0b4a065d5550cda001ca88815310ea00f406240c78bda031a057c0bf0f861bec89a86770cda001c1be83571ff24ec44778353075a032c0448263039604ac1818257052e3422003c0af2282001c72d912b019a2ccc2778b24819b289c0a54057a67e2eaa003c0072a26190c3ee8589228203749294007aa261f740578e5b0d92190c336805706ee14743318171255e0dc431c800703b250cc82f907f0bda126c22b4057a0be544c02b863f0c7a2b9a02bc66d0cca015c36485892a2627f412484a91a0210b43218535019a03a400c40cda5c613fa02bc0af0fba052406687a100ae4032066c589015e396c43781492a260afc3ee864303b212fc06780cd006e166c02885ed092a079426f823302fd05262c491830c7502be36484d7015e34547ff818c815f19b426b815b056601a4a8985890c86054c28e87fd0d923ffc01e80af03fe0e9c18f9097110a05242cd81df0bda200c26d81e482b7135c8a0866d0cc61474aaa83770d9205c49578fb90c7223742998fff0fb1056696e856282a71994243866281c30384566414b9b0e084a0a3d34520ae2ea204bc1b700c101d603a8a5480cb1c3403287690da2025c4ec8bab14322cea04bd0571686270c04b8b44826b2d2c1338a64815b248c62f4097812e496204cc95f29da007c0568098825313cc2768cac81db03b42c3832b1f664b54345412384ae5312073c58901cd04560898b61189e2bfc6d48bfb064a)) (q (ReplayFast.packedGroup 6 0x17840774071945619a471389b880d301a41958071197e4aac992807f165101c6034807100f2085c0418cc31b522cba041c019091e0cac03392ab264a14d42b2879d0e7a0e7c041807f9b4a55f405881210b86040203cca2b1b5226e2038c06718ae36a45804069801200ac00c80bf0f8a1e640338b011652349c4dc4067a37a001c597806900cd01ae2e2820680d30df44bd88ee80cf46f40038b2f237a001c64c91bd000e2e5c516806521c232fc1be8bed06460064336848f226632b40948ab90672178c38887130f1e1db43cc84cd0ac218b429a93130bfe330c9ee806701b10196096813901fa32b2027cc1110023252024c1090dd10106204800f80d60104024804f021e003c638806500d1003e00780490082043c63c893d0cde2c44a078c67190a284470c8161181501ae0078041009238ac5ba4041801e33d40204069801e19a4024929d16210106020804fa5e6003a020c049008230e4097830d009e03cc5888cdd18cd013e024800f162237646334049801e19a49ef800f0092026c02740658a4e337463488cd011a01e2027c0491626162425991b322b61682024c04915ba0104024800f0b4a04bc6fc86810632175c1338eb31d620a548a08b0e80930124012804f005231a2027c049004a04bc5e1804f061a2004601404f808230c2024c00f025e0104334804f00922d74483811513f630ec61885891c324b545fc807302c20062024c00f0cd21694186880100924504955932500ca01a44f692e9016d01a68d283791c660bf45d1850906e101261868801169e0124109406598e620fc602404f801e19a459f8bc513ba013c5e4810f003205845d391a50a522f0a027cbc5167e277409c8bb5061a22f433a821717861cd48e8870d174e38641098a13179a26146394041a37a003e007804f0081015ea9d81a3035d01060208b130082003c6408069179a31a40128a1300ae0192034c213144e54ec0d78c6904ae04b4012954d1426015c6394065805631ca020c0410b12019400780bf0f7a1c340048e1d0b410196007804d1595013e8dd80088083010456e800f009b01b40044041808204bc00794fd0f8e1cf467585e10b12168412b953b159601245a74041824e003c02085890bc2013407a8b5c809b001c00740498fba38645b64041800e2ed2007cb79001e045c50a400f8082321c0078c83021e31f405391bb18e9003e643858900820d840d98941162a003c63592d500e5003e0078c3d162a321c0208c7d031e029c3578c75009a2f3a020cc0d00822c52007cb1518d6321c4a0800f181a19b41be8b79009228540bb913318fa058463a40499cb631aa020c941190e3864635403d8c823f9c7f18fd6801301048a08009007a012402b8abc809301048a08009007a01240278057a67e084a027c00900c6289c8a0800700c201ac0e48c368093190c03180bf0f8e1cf43de870d1276085c0308139015e0cf2020c00900c602fc3e3873d2282001c08a803d008619d4558403d803a00241098a230012018c024803d06564e8490891cf11b2196417f93d8807b00748a0800900c607249a58643017e1ef438692fd1152328482b403b86f24dfc7194009801245043218589009202e42cd40098c86450400385890092007401d835f20be09f40048257007a013c02b804100e20c944fe92f880af190c1af8009011e01d2027c0b70f4e3edc02b89d88083001c8a0801d009200ec01e905f04ae190c02790571f6e0c9438692f90e6a269c02086752801013e2c492d5000e450400e8049007600f413e864306be002402f905f04ae1f7403089890c961ef43e287c70f321cf40278b4100e60192027cceb25ae085c4ca403da0be095c557893f0c8e1ef4386809709de042c01e804f15762d245a186c316a5013ea9d8098807701a400e80070fba0cc407391410092190c2c481d506be417c4fe800904ae01c4a9d804f007628644d740698b12166c2e9806900920a043219141000e162400e85a104ae0d7c004807f063201c4047804f007628643b78eea80ff16242d0948b0fba00748a08e1901ce024c1bc85330cba197c1b892ff295901a600e8007056201241408643228216242d082570b36174c034831906be41f4325800900a21ef438680712a760cf401d81391a0e265a038cad5158a099c51d40698b12168412b85d30402013e55786470f7a1c34a9d833d007604e44d74049803a450400386430b0e0124303951f10de01c4034804f2a9e16842cd82570ba6279c1af807f064234dc26f8130809f013c0248071003a01a4a8f8587010a3df405f87bd0e1a417c12b93732741021630390ab0cce19640809074809f0124038801d0c0e01a42c389751ae6064496a85c5010a02fc485868b20be1ef422083ed097a07f4386804e810b012430385c50b0e4b5403880692282364c20a85d30642489403fc643066e54ec38a8bf3243901c63038bdc80d3190c024914100c2001c00e8b6f00d201c49c8807f167a2d7431f88cf1f7901fe10b88cf02b101c68a0864316de0124a8f82a1003a001c4e389c31f9a271406d89ac80d3018400380bf0f8a1f1c3cc873d00d2123c467856080d301844e480b50cea0242024c2132282007403181c9023a450405e800700c602fc3e287990392289c00e8049017a02fc3e287991462123c2b4820f140e05945119337025a) (q (ReplayFast.packedGroup 6 0xc59a409780062c1a049c003182d02460018af8811f000c5d9408d80063082045c00315d502160018a088107000c4fc408180062a1a03fc003155101e60018ad880ef000c52740718006275a035c00314c9016600189e880af000c559404d8006289201cc00319490076001803918c601346178027000600e4631804d185e0074062404d800600e4631804d01f22ce2026c0030072318c3368213003a28e465c80590006013c01c8c6302ee329201cc00304260134035832b009e36840c4801d147245046648217007232e437886d50e76015a035c003009a01ac664866b194a030c59c406b8006084c00e8a3900722fdc65c89850e1a1cd402bc6751585013e0018b38809b000c027804d1991013e0018c2f0426007451c8217007232e45ca88ab001a0624942855126cd00e60018038809b000c61791bb0006043c006866b0426007451c8161197100e601c8b38803b000c0f04009a72e0032001c01d0005000607b8000800f1f746cb80c68007013402b80030bc2001c004905f2256095c035807f034a1cdc57e8adf136a02b433a84b5009e2c643d1895a80d700248958acc80d30c3456d406780d625d202bc00900da00248958b1a8007000c0268a4c8007015c2c4806900124d74001405780ce015c00e807100d2003c0048003017e1ef43e2870d0f3201dc4cc8007264e29ea03bd05704ae061a038c05709e6003c034c009225601ec5224067801201b451d4057801244ac0048a5909ae095c02b80bf0f7a1c3419e812d154a20cc26981c51489015e00380672ac2015c6f7800880af046402b8a7280cf28f451d805780ae0022032c2d501760b6a031c5150019017612b881903b101660b0800c806b011c6c8402d937a26ba00fc197084a003a00dc10f0019000e02e801b00a2018c00f8261001e177c3ee87a1005a190c00185ed1b46470466684d4805b190c003835e803f018c02e82450b1a00d400d801f03fe14b422e401f80ba091c2c68936803744ac8dd8643001e127c00d80592276065c8e08d470bd9006e00d8643093e003c205814d032d006e24f801b00ba190c00784b32366051420584d10cb6007c3ea82610bda091c44e401f9c4600b4ab18f1b09e6252a00dc01f0035017682f8062807b148c006401d9fba002200cc63b0492204419a812512cd0036034803d001a0194629400d80d200f400685570032007424f80251601007600c800f003a01a401e8067022a13b4247805d17762a3c2f18f630bce315413380fb18ad01a68de801c80330fcc00c40679fba003201ec00d1fba019c19f8065003a19a41cb8069061a193c94e8df9007a0c64594829527ae2caa01ec33f003a19a494e8069061a00346ec800d007a00a464b4069949200740068dd91545019e02e807680cb00748e5800c80bb33d400ec069165a0194038801d14e229740418018803b01940388067003a2eeca7e87bd0e1a019c032800d1602009401484d704ae01e200ec0650bc201c4006801d00ba095c03b863f2a760c6c568826304ce00940b38b9280ef0034571802517a501c60068071005201da03cc06716c6415c5fe4077801a00945be806509ae095c04080be80e3019405f87c70e7a1ef438680671602292449d8b171a360034298820f15a21f7419b905706422bcc1bd836d056e363c0a182611cad01a6026806480cf001c032cc99001a0094597404f806a0adc50b400da282003201ec04f17a5003601e800d00ce01945b18a0117fa0064247806918b219a403880a128d204e427687130eda1e6462b84cd0ac2162482f84a90a6a18ec9ef807680e3019c5808cdd188101a60338b63001213cc2ef84dd160204b407e8c4080cb00f403289cf042e0064045848f172e4c9429a856514ba0a6c3ce4065801a00f403289f3064a00640348a2d001213cc2ef84dd03464be2034c00d007a01944d1830d001a27cc97989a30cd228a440093df13c1019610b8019091e022c03280690f5615a418687930e1a2a0c524905928d204b455580fd154501a624784ed1cb2174c03482170cea0c3439c873b0d0e1e6442d40699556026c5244065984a2cbc64c8065042e47441868ab8807b0184033800d016e314c01e8be7165233d40268cbe807b0e0c00c8083197e2ad4186803d19e6048c65d400d801a25cc5948c931c3232f2006c00d00f201c403380190cd2123c0348b63151e178c04280a1130a04e427687fb0e221c4c3c7876d0f32158426685350c9e12a4316936b0bce138c2ff934f18a90216033806901a62c02034c071001a01e4042821700d21c349a28257130a02346558137192d0236038800d00f2021410b80690e1a346c9a240859136084c5be8e1915a101a63c98019264a123c412400d80e201a40338b4517762f9c53886750e6a1c340068bea80f301c40348067011a021403c8b4517762f9c33a87350e1a00360068ae280f302340428071011e024403c8060812353f43e3873d00ce01e433a8b62811f0234042806700e231645cb8cbf0cea1cd4597870d00190236033806900b2330a042c07100d2019c0428b6318b22eec629933f0226015e68c8056810b00640428be717da085c045c48f09e62202042c019010a2e5c030863f0bbe191c10b848f1521021600c8ab9010700242ef805680ff015c004407180d2019c4e789e100e228b402c89a300f3) (ReplayFast.packedGroup 6 0x1ac0018015024600942c485a104ae00c444a80d900461c4437d86230c3e0a5c133826500161c3439a870b20923f44248848d064a01c429c855d047e02a41cf952506c900c601280810176009c02b4023a0ae019419e401b80060074062801b0136396c018401b81ce000c00d80230121006e00a809b012e03142ab801d0036036444a86cd158201ec21681110956233c9e5401b818a0d8400e80a5002a026c2ab85890b4a006c12b8d0120ae322421681110e16022c2558fd109fe14d40e494128037417c00e40158036005495c80988037007400d80c50136000c018c0b10b12008c04880a7015a00c200dc01b000500e605b8027804e029c01e40359b3e34ba013c58925aa51a4053870b022241242fd82a1055e464c0c4800d806a003406a803680370074004806b001200740829141008602cc05380b6802b0094004c0df007203142c480150012024c06b95490095002600a80c50072000c06f804f098a009c02d8009025a02bc00b801b0452089469e897510fe043c418401b859a56140f480f5021634f405189750b8a042401b4009804e04bc05f805b0006005400d80390b12031406f91d101de02b407c800900c6012e0848132804f013c00a80c500063ec401380cb0169005601c8003002a02d4025809300560372025c0c5007236a406d814f018e0d7c03980d900de01fa00ac04f018a00e400a8229044a34f44ba887f049e199a00ac015017e016c0628381280a02f4001813501260c9401c804b1f8a015404a83830312031c166812d013e26ca025c0c5000604d4049804b0071005606281350072037c48f801500ba03da00ac0df000600e406281350126005445f80cd00f204b41928fc5012a062403b40798072417c45f80cd007200540628003026a024c19280df04ae17bc7e280950312247c08681d91c460274164407783be02740ec404f80560332013c66d02c20302011c023009e021c013404f809e00ac03c80ed004e0cac16b87110df6417c89d82570ba601dc073829704c64e82013c08b00f2009c8a0802b0162026c04c809701ce4ba2013c0b900f200ac01391412a26030406c81370136022c6708323030a1904385867f01e64d52060c0f90a3902e603c802b01d902be09880cc813f072408c407b82460262036c12300c100ae057802b201a027a015d14f005614bc0b7811b0a5a0304293807b015e05b424f8163003e53746bc84e101d100ae03d80af12a616842cd806d017217b401584b319a243b407d40b980f6254c32d85a10f460cc4122836c80f701ec89580c5015f46f4057929d0bce161c32c813f01e216740d387d4815f453c32b86ff0ca212cc8d9816f09ca139c4a9942b0b4201b47ff402b819200ac89580c480cb020c09c808c80b7016c0628039000601941588093013e02e405780b501bb029c06640b98cae044c07c8664813f01b406240658072031432d806500da027a032c58900c9027e01c80c50cae027c7138092813f095c01c9121085a000c02d8657013e038c332409fa0ae1c2c7e893ab00e34534281818f0099016e06585310a56008c01c80bf00b6522c890951f0c1a1ec46af80b92619016e29880390cae14bc29581b300e2031415080230126198c30380d90bfe054c15580df0196033405e883120be095c16590571fb204bc03f87110e1a06242eb86870e6a077c313893b025a157c4d94055817e1cdc097839a808f136c00f403581ba04240064023826a037c062837b0566162401a93f306de0db4a5180550b420394023809f004500d61bd82b30b12168402d836b0069016e1bd82b30b12168429883ff00b504de255809a81130224611412f817e0c3403f40e9893e03a40978f26826b00a400e41339c461682098c139016904be79784fd1cb900c6088803d17c600340318031299d003e1ec800e82570fec0074129880a003a093c411001d04962ee800e8247123c007412187ee003a08ec40f001d0466276800e822f178c007411389f614ca006c51b0019044621d800c821f10fc006410b83360032084c4410019038e283800c81bb130400640d589860032065c52500190306290800c815f147c00640ad89760032055d1551c35029607180ca8093108c02440739a5209f2035c7dd1c31000e10980a50c0e0364060807901ba386403881b30b124b5403980d5000602bc056806b20be1dac12e80ab12fa001c48540a5800602bc06080790426037470c80ad0b124b540388dd100ce035405287830e4e249408440a5818201e410980dd1c3201c46e88975085a0354006918900da0292001c66d0cc6037410980710366162406080791c324b540398fb10a5a0df4477866d0bf221bc30387950302036482f800316160b3c1d8407180e201e401280c0821325f405541058c0a0032080c63307e103f6319942a81f7092419a408f864a0c8c04740f98aa2003207bc147018103d60cf800c8007000c09a40f38006340a077c00302a1035600180d481b3000c06c40ed80063712074c0031699039e0018d3881c3000c09d40df800616da06ec0031161034e0018c00819b000c64840c780062f6a062c003163903060018b84817f000c62340bd8006327a05dc003135502d60018a1a8167000c51940b180062702057c00316d502b60018b5a8157000c5a540a580062e3a050c00317c9026e0018b268133)))) (q (q (ReplayFast.packedGroup 6 0x26405e9141149628ec14a8015132602fc9a287130f32188c2b080c18a6a027205fca3b191228fc6aa8a44817b02f40238a3c80f301e47c2807c817b02f40238a50817b00ac0238a6f104229dc536802500d6265c0138a668177048c2b040b381f20272058c12300fd02ae00589f0814f002c511401ba562006a04cc0990035029600589b68147336c6e082891b6d027e00180a480d3000c0514045816221e201fc02b0101001e29884772372001a010c021007e33fc0958f02807f04840938cfc804333ec77a81291df1004e0058a20800b45040098061003600e4002817b012e01140b78021003e00ac0218065007e0c84a568ae901f202f4697853501fa12ac0d9825706c20cec38587131fa21db4280939b21d602fa009c039003600140bd8097008a007c0538013024e05e4676855b1a3e03140158081042e05bc05f806500360084a1580fd173e0d841bd80c08027001401c801b02f6025c022801f014e05e4747855b1ea2120c062802b0156047c040821702de385c04f80210aaa03e40098361017643aca6e8e66802702cc0098068814f001400d8039012e011404f8021014d031601c801b000a025c022809f00420464053c01b02f6007c0538e7b0b8202b2053c01b02f6007c001805d016201947198100813f00ac0538005173e006c01c817b012e011400f9271013e00dca1540a7800a006c010803902f6029c04b80c5003e2a9443080371aaa0402062c0050036025c0b7817b018a347470f80c90cba076c0e680c68193006c0b78e1f03ba073c063cd811cd6055453140c58072025c0158119148e3e1455040c18cba43ac0e78ce6817f337c0938e1e817b254c43740bb86c206cc1bd90eb0cba073c73340699a22079c7654003837e000a004c00900d102e60048e0480eb002403a403f807e000a05ac009188902ce7108002816300246fe40af80124212056cdf9000502a6004862a814f15fc00140a5801249fa051c009228d02869ed8002813f4dac001409da64a000a04dd2ab000502663268002812f19a400140958012276a049c009140502460048c5a811f00245e0408d80122eda045c0091055021e00487f2810b00244294083801222e2040c009022901fe0048c4280fb0024545407b8012271a03cc009133501de00489b080e700245b3407180122952037c0091525019e0048a0680cb179c001406380122efa02fc00915b50176004831880b7002456440598012290202bc009160501560048b0480a300245de404f801227aa026c0091749012e0048a7a808f33d400140458c9e000a01ec5eb000500861ad8002800b000c9ea80048023396400140058006006c01e8de31bc2374c0908dd7024e33641c78db5002236fc1718923000a017c010817d00fa0d6c0ba8dab019e03446c681ef008a18cc1e183c1077e37740238de50b7a185406b937120bd011e2369170808b000c01e8de31bc2374c0938cd900fa03440908dd70bce0fc2010c003002236fc00d803d1bc637846e9812719b2248c00281211bae0e3c6da864d004201446d7823b0b4a04f2008c0091ba6006c01e8de31bc2049c66c8923000a01140908dd7071e36d402f81071f2205f43dc81750d7e36ac0108d8d1bca07bc07582f1008e0c6418e8dcd0b4a0fbc00b8e07002211148a9846d1bb9011e00291b928560bec375403d9ba604746f04039a7aa000a01bd29d000500c60188032806b002c4d040338016277a018cbd1004a2b82009c59921da004c023863a8047002c4e6401d8056084200dd0bb000500660358038802b000c9a287130f3209b4992400d82461eaa005c00b00064f540048003022e045418686692282010c10b867502461ce439d86870f32189c8cd85648017002c537800327aa0d6c0b293750e0a5124174400b801204548a08043042e002408a8a5b0646002c38782570acd002e00480030cd204541c18a81148e358c5584009a37a000a003d381093d000e01580df003a006c00495430b124b540018067006e181c0034003897e002c06f801d00360024001815f09ca14d40358589282e023c6a98033004a21bc00a9543001a4b5400c81190832013404686cd2a3e063c21682a12646140a00cc15f0b12354ca0b84bf006616842cd8421003205fc106835e800f00cc003400d8b124b54006400b8012006c00e858901be4b54aa1800b001b00f408885fb001a00d401b80d51fa9002e00e801b0006009403580150016008c04180310ed21e4c2b08df30a6a147406940238016006c0018025002a012c02787230e4a1e043cc80710ad214d4011818f0716085c02b40239f8a007400d8003004a01ac011404f802a002c025801d0036550c00180250b124b54027820700aa013421e818f282e1e4405085350706015e28e811480ab00742c4801b25aa0054aa1804f040e002c02584ab23fa4f2a027c0150016012c06f801d0036000caa180250b124b542fd82a12326063c02684ab279614d433286570cda00d4042890b1ee20162025c01d0036000c012806b0b1210b42fd82a100961c943899193031e008e07082570045012e00e8589085a17ec150800b000600543cc856109fa464c3918fc5003a006c001802500d6346c011400b803a006c001802500d6162424485a104ae008c389876d0062002c2168cf90bf500c604680651191002e06f801d0036) (ReplayFast.packedGroup 5 0x2f6408c8bb101862fc2004c0090bfe026a004c5a50056025c8a080390366002c09c866500120ce4190803b280e048c08c830d0f55002601581b3001604e400484ab01f10026389876d0e221a1c00885d3099a133c02093f6800f00ac0d9800b0272190413389850e221c4c3c7876d013617fc2d985b50c5a34fc09084cc8003005c00c8047005600040528017000e01dc09c801100be099c02a858913ce21bc6db82952282015a003c02b0022017400085a5000e02e4023802d137e279c8a08eb1052a26ea003c047005600e40089141061a001c57282950019001e01580170b4a00040529141061a04e402e826725d202b46d880ff16650006023802b22821694008805d002a00045728009052a00e40918f0715be001c2988020800300ac00a82670b4a02b48a0805d0022007c0408057010a00e404b85a5015a45040d9811902463ac4769849f000e3b44332800f1f2e3b240008e72803f00ac04b826722820c344008eb1052a2c646aa80b6802f005401c9141007a00bc011801100ca0c344518099002e01b4783800504d204b404f817f003e138404e403d80460044032802f061a005c244914100c2127c3d589d3004a2b52011c02322820182011c5a5002e00bc2ab80390022008c2ff830d0246084ca458975242246e40e3849f01521134010d4c70041008e01c8125005e005c18681230c4e1ebc3cc80c10175005e01c802b002245040308097052a046400b80231f022dea017c02f00b500de08c8eb0805f00ac8a08061008e025c0388081007200dc08c812300e602b403a8ed300d23ac400b802b0022026418185a5010200f48a08047015a197403080750232048c769849f004a114c03d80b51aa235a47398599206a06ec43780a2802b006400a82571ab900660238011007a005412b8581002a095c8a08043005e0094025801900b2417c53b405982320614059404b84ae04e482f89a88087005412b905f149900d608c8560805f00ac01a8025154100560088099002a00bc03c8058805f00ac00a808b00e2020402c807d00de009c035804a802b450405f801500c200bc00cc9a5005620f40218aa500322af2017d141004a2a9200ac02b017e02f40088099002a009401a80c5132a085c063802f0141031e3ce873d04260e741c18d6314a502860508df2818b00ac05f8015004a00d405e8011268a1c4c3cc802f013a14d42b080a1807a0462017c03d02450056015802f006a02f452c899f002a00e408c402f818a028405f8381228202f419f8011013229640a38a7f0e161c3482487350cba4ce401e80651ee2127c08082a1005e007a062c0bf00522a9a05fc02b0022)) (q (ReplayFast.packedGroup 4 0x945eb400380220194000800302322fba006c01100ca000401f8119012100261868062800f00ac64640058056004a001c02b17c100060238015000600040028025011a00ac0128039070202042d2833f04ce014ca0480b1093e3b4c08c807e800b00ac2d28005067e02b48a080150022174c000803904ce000c0408017000e021c049812302323b4c03480b5093e131c73980670b12026c0358d3310de012402781031b6e34341c691231ad1001601580030102000400b8039001204e48a0804700a2020c0918005093e023c013806b0099002600180470129000e0158097002a002402380110072174c001800d0066450418689e30246046404d85ff0c4e1ebc3cc93ab017500368a085a5008e000400a8009000602b400885d30072025c01582670b4a0c34400809b0cca17fc29a800d107e28c40538045006d003601580b70156048c68780348007000400a80470b4a0e040128053001a502404b8039093e099c2d2830d1002000c05b8e271939000e015809702463b4c7578119000638cc607400d80020054015830d004a0e0401c80472282127c0188bd517b20464091809b00520014783860f0c1a006c09680af013e022412a4009802e000400a80470011002e01580970366002c09c870d0ed2261419e833920b2095c31884cd20be) (q (ReplayFast.packedGroup 2 0x2400780910017002c1c180b71662326c0358cc4801700040088065002e00640488fe716621cd40058a2f004a326a007c0470022027429a809b0bfe002403280ad0ba6005c00c812301761e4c3cb870d0d0e4d143138283051e3b4c0248cf6801300440328017003200040318bef0012048c3d589e515ce) (ReplayFast.packedGroup 1 0x1c9141002200240018119003a00440328001000a00940034003808e0024001800d00020044032800a8013011c00880650002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35236 : (runProg 6 (evenMask 217) (s35236,get4 s35236 0) p35236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h95 h98 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35236 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4092,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4983,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,Z5519,Z1825,Z1825⟩,⟨(R u56 Z2831 56),Z7232,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4258 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z5105 u84 84),Z969,Z969⟩,⟨(R u71 Z2019 71),(R Z5689 u53 53),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,(R Z7446 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),Z4415,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1177 u95 95),(R Z5239 u22 22),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6840 u28 28) u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3521,Z7713,Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4658 u53 53),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u126 Z1546 126),(R (R Z5368 u38 38) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2507,(R Z7027 u108 108),Z2507,Z2507⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4132 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u12 12),Z5016,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1854,Z5549,Z1854,Z1854⟩,⟨(R u56 (R u54 Z2891 54) 56),(R Z7288 u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z289,(R Z4295 u90 90),Z289,Z289⟩,⟨Z1023,(R (R Z5138 u38 38) u84 84),Z1023,Z1023⟩,⟨(R Z2079 u120 120),(R (R Z5743 u38 38) u53 53),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3376,(R Z7541 u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R Z5270 u22 22),Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z6876,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3591,(R Z7749 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z635,(R Z4911 u84 84),Z635,Z635⟩,⟨Z1643,(R Z5410 u90 90),Z1643,Z1643⟩,⟨(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),(R Z7064 u108 108),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u98 98) 114) u118 118) u122 122)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4176 u53 53) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z830 1),(R (R Z5060 u22 22) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1914,(R Z5600 u38 38),Z1914,Z1914⟩,⟨(R u57 Z3033 57),Z7327,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4329,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1075,(R (R Z5183 u53 53) u84 84),Z1075,Z1075⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R (R Z7593 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z464 u12 12),Z4508,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1358,(R (R Z5316 u38 38) u90 90),Z1358,Z1358⟩,⟨(R Z2425 u63 63),Z6898,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3632,(R (R Z7787 u95 95) u108 108),Z3632,Z3632⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4935 u22 22),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5439 u53 53),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7124 u108 108),Z2649,Z2649⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4214 u22 22),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z5645,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7360 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4372,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R Z5212 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2233 107),Z6764,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3473,(R Z7683 u108 108),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z525 76),Z4563,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1447,(R Z5342 u90 90),Z1447,Z1447⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6936 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3691,Z7834,Z3691,Z3691⟩⟩,⟨⟨Z700,Z4958,Z700,Z700⟩,⟨(R Z1790 u43 43),Z5468,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2684 56),(R Z7163 u108 108),(R u56 Z2684 56),(R u56 Z2684 56)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4103,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z746 71),Z4989,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,Z5525,Z1829,Z1829⟩,⟨Z2863,(R Z7244 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4264 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5115 u84 84),Z976,Z976⟩,⟨Z2030,(R Z5709 u38 38),Z2030,Z2030⟩,⟨Z3337,(R Z7451 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z367 71),(R Z4427 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u56 Z1191 56),(R (R Z5247 u22 22) u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2325,(R Z6846 u28 28),Z2325,Z2325⟩,⟨Z3550,Z7725,Z3550,Z3550⟩⟩,⟨⟨Z599,(R Z4695 u53 53),Z599,Z599⟩,⟨Z1558,(R Z5375 u90 90),Z1558,Z1558⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7042,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4139 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),Z5031,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1869 u108 108),(R Z5568 u53 53),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u57 Z2940 57),Z7295,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,(R (R Z4299 u53 53) u90 90),Z293,Z293⟩,⟨Z1051,(R (R Z5146 u38 38) u84 84),Z1051,Z1051⟩,⟨Z2083,Z5763,Z2083,Z2083⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4472 u38 38),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z5285 u22 22),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2388 126),Z6886,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3606,(R Z7757 u28 28),Z3606,Z3606⟩⟩,⟨⟨Z646,(R (R Z4917 u53 53) u84 84),Z646,Z646⟩,⟨Z1650,(R Z5420 u38 38),Z1650,Z1650⟩,⟨Z2620,(R Z7073 u95 95),Z2620,Z2620⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4195 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R (R Z5065 u22 22) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,Z5609,Z1922,Z1922⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7335 u98 98),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4340,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1107,(R (R Z5195 u22 22) u90 90),Z1107,Z1107⟩,⟨Z2151,(R Z5848 u53 53),Z2151,Z2151⟩,⟨Z3443,(R (R Z7601 u95 95) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z477 76),(R Z4523 u38 38),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1369,(R (R Z5323 u53 53) u90 90),Z1369,Z1369⟩,⟨(R u127 Z2430 127),Z6902,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3641,(R Z7796 u95 95),Z3641,Z3641⟩⟩,⟨⟨Z681,(R Z4940 u90 90),Z681,Z681⟩,⟨(R Z1706 u98 98),Z5447,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2660 u123 123),(R Z7135 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4224 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5089 u84 84),Z935,Z935⟩,⟨(R u7 Z1990 7),(R (R Z5659 u38 38) u53 53),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7377,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4380 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5218 u22 22) u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6775 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3495,(R Z7692 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u107 Z538 107),(R Z4575 u53 53),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5348 u53 53) u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6967 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3708,(R Z7851 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z704,Z4964,Z704,Z704⟩,⟨(R u107 Z1796 107),Z5483,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u114 Z2695 114),(R Z7169 u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4114,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,Z4997,Z761,Z761⟩,⟨Z1833,(R Z5534 u38 38),Z1833,Z1833⟩,⟨(R u127 Z2868 127),(R Z7256 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z247,(R Z4274 u90 90),Z247,Z247⟩,⟨Z983,(R Z5122 u84 84),Z983,Z983⟩,⟨(R u56 Z2050 56),(R Z5715 u38 38),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3352,(R Z7467 u98 98),Z3352,Z3352⟩⟩,⟨⟨Z386,Z4440,Z386,Z386⟩,⟨(R Z1203 u22 22),(R Z5253 u22 22),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2336,(R Z6858 u98 98),Z2336,Z2336⟩,⟨Z3568,(R (R Z7736 u28 28) u95 95),Z3568,Z3568⟩⟩,⟨⟨Z615,(R Z4716 u53 53),Z615,Z615⟩,⟨(R Z1577 u63 63),(R Z5390 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2547 121),Z7052,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4146 u38 38) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z800,(R Z5038 u53 53),Z800,Z800⟩,⟨(R Z1897 u53 53),(R Z5587 u38 38),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),Z7301,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R Z4308 u90 90),Z297,Z297⟩,⟨Z1058,(R (R Z5153 u53 53) u84 84),Z1058,Z1058⟩,⟨(R u57 Z2102 57),(R Z5770 u53 53),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3412,(R Z7584 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z447,Z4482,Z447,Z447⟩,⟨(R u121 Z1279 121),(R Z5293 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2394 126),Z6890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3613,(R Z7761 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z651,(R Z4924 u22 22),Z651,Z651⟩,⟨(R Z1656 u95 95),(R Z5427 u53 53),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2634,Z7096,Z2634,Z2634⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),(R (R Z5073 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1959,Z5615,Z1959,Z1959⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z7345 u98 98),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z322 71),Z4351,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R (R Z5200 u22 22) u90 90),Z1116,Z1116⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),Z6731,(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨Z3452,(R Z7614 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z493,(R (R Z4540 u38 38) u53 53),Z493,Z493⟩,⟨(R Z1391 u123 123),(R (R Z5329 u38 38) u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6921,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3647,(R Z7809 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z686,(R Z4945 u90 90),Z686,Z686⟩,⟨(R Z1736 u50 50),(R Z5454 u38 38),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2665 u123 123),(R Z7144 u95 95),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4239 u22 22) u53 53),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,(R Z5094 u84 84),Z943,Z943⟩,⟨(R u7 Z1996 7),Z5667,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),Z7418,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4391,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5225 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2256,(R Z6808 u28 28),Z2256,Z2256⟩,⟨Z3503,(R (R Z7701 u95 95) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z577 76),Z4583,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5355 u90 90),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2489,(R Z6988 u108 108),Z2489,Z2489⟩,Z3725⟩,⟨⟨(R u7 Z713 7),Z4969,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1814,(R Z5490 u53 53),Z1814,Z1814⟩,⟨Z2758,Z7176,Z2758,Z2758⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4124 u22 22) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,(R (R Z5008 u38 38) u53 53),Z778,Z778⟩,⟨Z1837,Z5543,Z1837,Z1837⟩,⟨(R u56 Z2884 56),(R Z7270 u98 98),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4283 u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z993,(R Z5131 u84 84),Z993,Z993⟩,⟨Z2067,(R Z5730 u38 38),Z2067,Z2067⟩,⟨Z3359,(R Z7491 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z398 1),Z4451,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5261 u22 22) u38 38),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),(R Z6865 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3574,(R (R Z7743 u28 28) u98 98),Z3574,Z3574⟩⟩,⟨⟨Z628,(R Z4907 u84 84),Z628,Z628⟩,⟨Z1614,(R Z5398 u90 90),Z1614,Z1614⟩,⟨(R u114 Z2590 114),Z7056,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4152 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R Z5052 u53 53),Z811,Z811⟩,⟨Z1903,Z5593,Z1903,Z1903⟩,⟨(R u121 Z2963 121),Z7320,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4320,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1070,(R Z5170 u84 84),Z1070,Z1070⟩,⟨(R u121 Z2119 121),(R Z5784 u53 53),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3420,(R (R Z7589 u28 28) u98 98),Z3420,Z3420⟩⟩,⟨⟨Z459,Z4487,Z459,Z459⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5308 u22 22) u53 53),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2405,Z6894,Z2405,Z2405⟩,⟨Z3617,(R Z7766 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z657,(R Z4929 u22 22),Z657,Z657⟩,⟨(R u1 Z1669 1),Z5433,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2642,(R Z7114 u108 108),Z2642,Z2642⟩,Z3854⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4207 u22 22),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z866,(R (R (R Z5077 u38 38) u84 84) u90 90),Z866,Z866⟩,⟨(R Z1974 u118 118),Z5630,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3203 126),(R Z7355 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4362,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u118 118),(R (R Z5206 u22 22) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),Z6743,(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨Z3469,(R Z7650 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4558,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1427,(R (R Z5336 u53 53) u90 90),Z1427,Z1427⟩,⟨Z2459,Z6926,Z2459,Z2459⟩,⟨Z3663,(R (R Z7813 u98 98) u108 108),Z3663,Z3663⟩⟩,⟨⟨Z693,Z4952,Z693,Z693⟩,⟨Z1771,(R (R Z5460 u38 38) u53 53),Z1771,Z1771⟩,⟨Z2674,(R Z7154 u108 108),Z2674,Z2674⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4248 u22 22),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z964 u84 84),(R Z5100 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),Z5682,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R Z7440 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),Z4404,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z5233 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6829 u28 28),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3510,(R (R Z7708 u98 98) u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z584 76),Z4643,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1535 126),(R Z5361 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2502 u108 108),(R (R Z6997 u28 28) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3732⟩,⟨⟨(R u7 Z720 7),Z4977,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,Z5509,Z1821,Z1821⟩,⟨(R (R Z2769 u118 118) u125 125),Z7187,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4093,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4984,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,(R Z5521 u38 38),Z1826,Z1826⟩,⟨(R u56 Z2832 56),(R Z7240 u98 98),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R Z5107 u84 84),Z971,Z971⟩,⟨(R u71 Z2021 71),Z5691,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,(R Z7447 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z364 71),Z4416,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5240 u22 22),Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6841 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,(R Z7714 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4659 u53 53),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1554,(R (R (R Z5369 u38 38) u53 53) u90 90),Z1554,Z1554⟩,⟨(R u57 Z2521 57),(R Z7031 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4135 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z784 u12 12),(R Z5017 u53 53),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1863,Z5559,Z1863,Z1863⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7289 u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z290,(R Z4296 u90 90),Z290,Z290⟩,⟨(R Z1044 u22 22),(R (R Z5140 u38 38) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2080 u120 120),(R Z5745 u38 38),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3380,(R Z7568 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z424 65),Z4464,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z5272 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2382 126),(R Z6879 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3593,(R (R Z7750 u28 28) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z637,(R Z4913 u84 84),Z637,Z637⟩,⟨Z1644,(R (R Z5413 u53 53) u90 90),Z1644,Z1644⟩,⟨(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),Z7069,(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2612 u98 98) 114) u118 118) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z840 65),(R (R Z5061 u22 22) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z5601 u38 38),Z1919,Z1919⟩,⟨Z3071,(R Z7328 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),Z4330,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R (R Z5188 u53 53) u84 84),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z5833 u53 53),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,(R Z7594 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z467 76),(R Z4514 u38 38),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1363 u28 28),(R Z5317 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6899,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3633,(R Z7790 u95 95),Z3633,Z3633⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4937 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z5443 u38 38),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z7127,Z2652,Z2652⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4215 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R (R (R Z5084 u53 53) u84 84) u90 90),Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z5648 u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z7364 u95 95),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4376,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5214 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6766,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3475,(R Z7684 u108 108),Z3475,Z3475⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4564,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1461,(R Z5344 u90 90),Z1461,Z1461⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6937 u95 95),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3692,(R Z7844 u108 108),Z3692,Z3692⟩⟩,⟨⟨Z701,Z4959,Z701,Z701⟩,⟨(R Z1791 u43 43),(R Z5469 u53 53),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2685 56),Z7165,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4104,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),Z4992,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,Z5527,Z1830,Z1830⟩,⟨Z2864,Z7246,Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4266 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R (R Z5116 u38 38) u84 84),Z977,Z977⟩,⟨Z2035,(R Z5710 u38 38),Z2035,Z2035⟩,⟨Z3339,(R Z7452 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),Z4430,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1199,(R Z5248 u22 22),Z1199,Z1199⟩,⟨Z2330,(R Z6847 u28 28),Z2330,Z2330⟩,⟨Z3563,(R Z7728 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z603,Z4703,Z603,Z603⟩,⟨Z1564,(R Z5377 u90 90),Z1564,Z1564⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7044 u95 95),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4140 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),(R Z5032 u53 53),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5570,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u57 Z2941 57),(R Z7297 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,(R (R Z4300 u53 53) u90 90),Z294,Z294⟩,⟨Z1053,(R Z5149 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2089 57),(R Z5764 u53 53),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7580 u98 98),Z3386,Z3386⟩⟩,⟨⟨Z436,Z4473,Z436,Z436⟩,⟨(R u121 Z1274 121),(R Z5287 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2390 126),Z6887,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3609,(R Z7758 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z647,(R Z4919 u84 84),Z647,Z647⟩,⟨Z1652,Z5421,Z1652,Z1652⟩,⟨Z2623,Z7077,Z2623,Z2623⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4196 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R (R Z5066 u22 22) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,Z5610,Z1923,Z1923⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7336,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R (R Z5196 u22 22) u90 90),Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5864 u53 53),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3445,(R Z7607 u98 98),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z479 76),(R Z4528 u38 38),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1375,(R Z5325 u90 90),Z1375,Z1375⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6917,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3642,(R Z7798 u98 98),Z3642,Z3642⟩⟩,⟨⟨Z683,(R (R Z4941 u38 38) u90 90),Z683,Z683⟩,⟨Z1714,Z5449,Z1714,Z1714⟩,⟨(R Z2661 u123 123),(R Z7136 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3868⟩⟩,⟨⟨⟨Z141,(R Z4227 u22 22),Z141,Z141⟩,⟨Z938,(R Z5090 u84 84),Z938,Z938⟩,⟨(R u7 Z1992 7),(R Z5661 u38 38),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7388 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4382,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),(R Z5220 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6783 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3498,(R (R Z7693 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z573 76),(R Z4576 u53 53),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1490,(R Z5350 u90 90),Z1490,Z1490⟩,⟨Z2482,Z6976,Z2482,Z2482⟩,Z3710⟩,⟨⟨Z705,Z4966,Z705,Z705⟩,⟨(R u107 Z1799 107),(R Z5484 u53 53),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u114 Z2706 114),Z7172,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4115,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z768,(R Z4998 u53 53),Z768,Z768⟩,⟨Z1834,(R Z5535 u38 38),Z1834,Z1834⟩,⟨(R u127 Z2869 127),(R Z7263 u95 95),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4275 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z986,(R (R Z5123 u53 53) u84 84),Z986,Z986⟩,⟨(R Z2052 u38 38),(R Z5725 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3353,(R Z7470 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z387,Z4442,Z387,Z387⟩,⟨Z1210,(R (R Z5254 u22 22) u53 53),Z1210,Z1210⟩,⟨Z2339,(R (R Z6859 u98 98) u108 108),Z2339,Z2339⟩,⟨Z3569,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z620,(R (R Z4904 u22 22) u84 84),Z620,Z620⟩,⟨(R Z1578 u63 63),(R Z5392 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2548 121),Z7053,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4148 u38 38) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z801 76),Z5040,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1899,Z5588,Z1899,Z1899⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7303 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4315,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1060,(R Z5155 u84 84),Z1060,Z1060⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3413,Z7586,Z3413,Z3413⟩⟩,⟨⟨Z450,Z4484,Z450,Z450⟩,⟨(R u121 Z1280 121),(R (R Z5294 u22 22) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2396,(R Z6891 u28 28),Z2396,Z2396⟩,⟨Z3614,(R Z7762 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z652,(R Z4925 u22 22),Z652,Z652⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨Z2635,(R Z7097 u28 28),Z2635,Z2635⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4201 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R Z5074 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1965,Z5625,Z1965,Z1965⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),Z7347,(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z324 71),Z4352,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,(R (R Z5201 u22 22) u90 90),Z1119,Z1119⟩,⟨(R (R Z2185 u108 108) u122 122),Z6732,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3454,(R Z7623 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R Z514 u12 12),(R Z4546 u38 38),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5330 u90 90),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6922 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3649,(R Z7810 u98 98),Z3649,Z3649⟩⟩,⟨⟨Z687,(R Z4947 u90 90),Z687,Z687⟩,⟨(R (R Z1737 u38 38) u50 50),(R Z5456 u38 38),(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2666,(R Z7147 u98 98),Z2666,Z2666⟩,Z3918⟩⟩,⟨⟨⟨Z164,(R (R Z4240 u22 22) u53 53),Z164,Z164⟩,⟨Z954,(R Z5095 u84 84),Z954,Z954⟩,⟨(R u7 Z1997 7),(R Z5668 u53 53),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),(R Z7419 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4392,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5227 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,Z6811,Z2259,Z2259⟩,⟨Z3505,(R Z7704 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z578 76),Z4624,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1498 u125 125),(R Z5356 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2495,(R (R Z6992 u28 28) u95 95),Z2495,Z2495⟩,Z3726⟩,⟨⟨(R u7 Z714 7),Z4971,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨Z2761,(R Z7178 u28 28),Z2761,Z2761⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4128 u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z779 u12 12),(R Z5010 u38 38),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1838,Z5544,Z1838,Z1838⟩,⟨(R u56 Z2885 56),(R Z7271 u98 98),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z285,(R Z4284 u90 90),Z285,Z285⟩,⟨(R Z994 u28 28),(R Z5133 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2069,(R Z5733 u38 38),Z2069,Z2069⟩,⟨Z3372,(R Z7512 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),Z4452,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5264 u22 22) u38 38) u53 53),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),Z6867,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3575,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z629,(R Z4908 u84 84),Z629,Z629⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5399 u53 53) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),Z7057,(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u98 98) 114) u118 118) u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5057 u22 22) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,(R Z5594 u53 53),Z1905,Z1905⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7322 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4322,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,(R Z5173 u84 84),Z1072,Z1072⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5818,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z460,Z4494,Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5313 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6895,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3618,(R (R Z7771 u95 95) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z663,(R Z4930 u22 22),Z663,Z663⟩,⟨(R u1 Z1672 1),Z5435,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,(R Z7118 u28 28),Z2643,Z2643⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4208 u22 22),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z887 u22 22) u50 50),(R (R Z5078 u84 84) u90 90),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5633,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u126 Z3209 126),(R Z7356 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4363,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u118 118),(R Z5209 u22 22),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 Z2226 107),(R Z6744 u108 108),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3470,(R Z7666 u98 98),Z3470,Z3470⟩⟩,⟨⟨(R Z519 u43 43),Z4560,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u76 Z1430 76),(R Z5338 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,(R Z6928 u108 108),Z2461,Z2461⟩,⟨Z3665,(R (R Z7814 u98 98) u108 108),Z3665,Z3665⟩⟩,⟨⟨Z695,Z4953,Z695,Z695⟩,⟨(R Z1787 u43 43),(R Z5462 u38 38),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2675,Z7157,Z2675,Z2675⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4254 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z966 u84 84),(R Z5102 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5683 u53 53),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,Z7442,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R Z4407 u53 53),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5235 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z6831 u98 98),Z2295,Z2295⟩,⟨Z3512,(R Z7710 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z586 76),Z4644,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1536 126),(R (R Z5363 u38 38) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2503 u108 108),(R Z6999 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3733⟩,⟨⟨(R u7 Z722 7),Z4979,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z5511,Z1822,Z1822⟩,⟨(R (R Z2770 u118 118) u125 125),Z7200,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4095,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z4986,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z5522,Z1827,Z1827⟩,⟨(R (R Z2851 u53 53) u63 63),Z7241,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5108 u84 84),Z973,Z973⟩,⟨(R u71 Z2022 71),(R Z5698 u53 53),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R (R Z7449 u28 28) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z365 71),Z4422,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,(R (R Z5243 u22 22) u53 53),Z1187,Z1187⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6843 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,Z7721,Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4666,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1555,(R (R Z5371 u38 38) u90 90),Z1555,Z1555⟩,⟨(R u57 Z2522 57),Z7037,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4136 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z785 76),Z5019,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5564,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u56 Z2897 56),Z7292,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z291,(R (R Z4297 u53 53) u90 90),Z291,Z291⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5141 u38 38) u84 84),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2081 u120 120),(R (R Z5748 u38 38) u53 53),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3382,Z7572,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R Z4469 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5273 u22 22) u53 53),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),Z6884,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3595,(R Z7752 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z641,(R Z4914 u84 84),Z641,Z641⟩,⟨Z1646,Z5418,Z1646,Z1646⟩,⟨Z2613,Z7070,Z2613,Z2613⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4191 u22 22) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,(R (R Z5604 u38 38) u53 53),Z1920,Z1920⟩,⟨(R (R Z3092 u58 58) u64 64),Z7330,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4332,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1104,(R (R Z5193 u22 22) u90 90),Z1104,Z1104⟩,⟨Z2136,(R Z5843 u53 53),Z2136,Z2136⟩,⟨Z3430,(R Z7595 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z470 76),(R Z4515 u38 38),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),(R Z5319 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6900,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3635,(R (R Z7792 u95 95) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z679,(R Z4938 u90 90),Z679,Z679⟩,⟨(R u65 Z1703 65),Z5444,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,(R (R Z7128 u28 28) u95 95),Z2655,Z2655⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4216 u22 22),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,(R (R Z5086 u84 84) u90 90),Z924,Z924⟩,⟨(R u7 Z1986 7),(R Z5655 u38 38),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R (R Z7366 u95 95) u108 108),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4378 u38 38),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5215 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6769 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3489,(R (R Z7689 u28 28) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4570,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5345 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6942 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3696,(R Z7845 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z702,Z4961,Z702,Z702⟩,⟨Z1792,Z5471,Z1792,Z1792⟩,⟨Z2686,Z7166,Z2686,Z2686⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4107 u53 53),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z754 u95 95),Z4994,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1831,Z5530,Z1831,Z1831⟩,⟨(R u127 Z2865 127),Z7247,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4271 u38 38) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R Z5117 u84 84),Z980,Z980⟩,⟨(R u56 Z2038 56),(R Z5712 u38 38),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3341,(R (R Z7453 u95 95) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z369 71),Z4431,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1200 56),(R Z5250 u22 22),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2332,(R (R Z6852 u95 95) u108 108),Z2332,Z2332⟩,⟨Z3564,(R Z7729 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z606,Z4704,Z606,Z606⟩,⟨Z1565,(R (R Z5378 u53 53) u90 90),Z1565,Z1565⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7048,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4142 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z5034,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z7298 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R Z4306 u90 90),Z295,Z295⟩,⟨Z1054,(R Z5150 u84 84),Z1054,Z1054⟩,⟨(R u57 Z2091 57),Z5766,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,Z7581,Z3388,Z3388⟩⟩,⟨⟨Z440,Z4474,Z440,Z440⟩,⟨(R u121 Z1276 121),(R (R Z5288 u22 22) u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),Z6888,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,(R (R Z7759 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z649,(R (R Z4921 u22 22) u90 90),Z649,Z649⟩,⟨(R Z1654 u95 95),Z5423,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2630,(R Z7085 u28 28),Z2630,Z2630⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4197 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5069 u22 22) u53 53) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1952,Z5612,Z1952,Z1952⟩,⟨Z3115,Z7337,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z320 71),Z4344,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1113,(R (R (R Z5197 u22 22) u38 38) u90 90),Z1113,Z1113⟩,⟨(R (R Z2159 u46 46) u58 58),Z6713,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3447,(R Z7611 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z481 76),(R Z4535 u38 38),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5327 u90 90),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u107 Z2434 107),Z6919,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3644,(R (R Z7799 u98 98) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z684,(R Z4942 u90 90),Z684,Z684⟩,⟨(R Z1734 u38 38),(R Z5450 u53 53),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2663 u123 123),(R Z7140 u95 95),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3875⟩⟩,⟨⟨⟨Z160,(R Z4228 u22 22),Z160,Z160⟩,⟨Z940,(R (R Z5091 u38 38) u84 84),Z940,Z940⟩,⟨(R u7 Z1993 7),Z5664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7412,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4383,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5223 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z6788,Z2253,Z2253⟩,⟨Z3500,(R Z7695 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z574 76),Z4581,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5352 u38 38) u90 90),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2484,(R Z6978 u108 108),Z2484,Z2484⟩,Z3713⟩,⟨⟨(R u7 Z707 7),Z4967,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1805 107),Z5486,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7173,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,Z5000,Z773,Z773⟩,⟨Z1835,(R (R Z5538 u38 38) u53 53),Z1835,Z1835⟩,⟨(R Z2874 u120 120),(R Z7264 u95 95),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4276 u90 90),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z989,(R (R Z5127 u38 38) u84 84),Z989,Z989⟩,⟨Z2057,(R Z5727 u38 38),Z2057,Z2057⟩,⟨Z3355,Z7481,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),Z4443,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5256 u22 22),Z1222,Z1222⟩,⟨(R Z2342 u125 125),(R Z6861 u98 98),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3570,(R (R Z7739 u28 28) u95 95),Z3570,Z3570⟩⟩,⟨⟨Z621,(R (R Z4905 u84 84) u90 90),Z621,Z621⟩,⟨(R Z1579 u63 63),(R (R Z5393 u53 53) u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2550 121),Z7054,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z803 76),(R Z5047 u53 53),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1900,Z5590,Z1900,Z1900⟩,⟨(R u121 Z2961 121),Z7306,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4316,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1064,(R Z5165 u84 84),Z1064,Z1064⟩,⟨(R u121 Z2115 121),(R Z5779 u53 53),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,Z7587,Z3415,Z3415⟩⟩,⟨⟨Z457,Z4485,Z457,Z457⟩,⟨(R Z1282 u90 90),(R Z5296 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2401,(R Z6892 u95 95),Z2401,Z2401⟩,⟨Z3615,(R (R Z7764 u28 28) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z653,(R (R Z4926 u22 22) u38 38),Z653,Z653⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2638,Z7102,Z2638,Z2638⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4203 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R (R Z5075 u84 84) u90 90),Z859,Z859⟩,⟨(R (R Z1971 u98 98) u118 118),Z5627,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7349 u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4355 u53 53),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u118 118),(R (R Z5203 u22 22) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),Z6733,(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨Z3456,(R Z7639 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4547 u38 38),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5333 u90 90),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6923 u95 95),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3651,(R Z7811 u98 98),Z3651,Z3651⟩⟩,⟨⟨Z689,(R (R Z4948 u53 53) u90 90),Z689,Z689⟩,⟨(R (R Z1738 u38 38) u50 50),(R Z5457 u38 38),(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u56 Z2671 56),(R Z7151 u98 98),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3934⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4246 u22 22),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z958,(R Z5097 u84 84),Z958,Z958⟩,⟨(R u71 Z2007 71),Z5670,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,Z7437,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),Z4396,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5228 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6813,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3506,(R Z7705 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z580 76),Z4631,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5358 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2500,(R (R Z6993 u28 28) u98 98),Z2500,Z2500⟩,Z3727⟩,⟨⟨(R u7 Z716 7),Z4972,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5501,Z1819,Z1819⟩,⟨(R (R Z2766 u118 118) u125 125),Z7182,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4130 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z780 u12 12),Z5013,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1850,Z5546,Z1850,Z1850⟩,⟨(R u56 Z2888 56),(R Z7274 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z287,(R Z4286 u90 90),Z287,Z287⟩,⟨(R Z995 u28 28),(R (R Z5134 u53 53) u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2074,(R (R Z5734 u38 38) u53 53),Z2074,Z2074⟩,⟨Z3373,(R (R Z7527 u28 28) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),(R Z4455 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5266 u22 22) u38 38),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),(R Z6874 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,(R (R Z7746 u28 28) u98 98),Z3579,Z3579⟩⟩,⟨⟨Z631,(R Z4909 u84 84),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5401 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z7058 u28 28),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R (R Z5058 u22 22) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1909,Z5596,Z1909,Z1909⟩,⟨(R u57 Z3020 57),(R Z7324 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4324,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1073,(R (R Z5174 u53 53) u84 84),Z1073,Z1073⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5819 u53 53),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3424,(R Z7591 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z461 u12 12),Z4496,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5314 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2423 u43 43),Z6896,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3619,(R (R Z7775 u95 95) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4932 u22 22),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z5436,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2645,(R Z7119 u95 95),Z2645,Z2645⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4211 u22 22) u38 38),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z897 114),(R (R Z5080 u84 84) u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z5634 u53 53),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7357 u28 28),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4364,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u118 118),(R Z5210 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2228 107),Z6749,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3471,(R Z7674 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z522 76),Z4561,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),(R Z5340 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2463,Z6933,Z2463,Z2463⟩,⟨Z3689,(R Z7823 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z696,Z4954,Z696,Z696⟩,⟨Z1788,Z5465,Z1788,Z1788⟩,⟨Z2676,Z7158,Z2676,Z2676⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4255 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z967 u84 84),(R Z5103 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z5685,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,Z7443,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R Z4408 u53 53),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R (R Z5236 u22 22) u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6832,Z2310,Z2310⟩,⟨Z3517,(R Z7711 u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z589 76),Z4654,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1541 126),(R (R Z5365 u38 38) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2505 u108 108),(R Z7000 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R Z4980 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5513,Z1823,Z1823⟩,⟨(R Z2771 u125 125),Z7201,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4096,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),(R Z4987 u53 53),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,Z5524,Z1828,Z1828⟩,⟨(R u127 Z2862 127),Z7243,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4263 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,(R Z5113 u84 84),Z974,Z974⟩,⟨(R u71 Z2023 71),(R Z5703 u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,(R Z7450 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z366 71),Z4424,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1189 56),(R Z5245 u22 22),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2323,(R (R Z6844 u28 28) u108 108),Z2323,Z2323⟩,⟨Z3548,(R Z7723 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4667,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1556,(R Z5374 u90 90),Z1556,Z1556⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7038,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4138 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z790 76),Z5029,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5567,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7294,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4298 u53 53) u90 90),Z292,Z292⟩,⟨(R Z1049 u53 53),(R (R (R Z5144 u38 38) u53 53) u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2082 u120 120),Z5761,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3384,(R Z7574 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z430 65),(R Z4470 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),(R Z5275 u22 22),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2386 126),Z6885,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3596,(R Z7754 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z644,(R Z4916 u84 84),Z644,Z644⟩,⟨Z1649,Z5419,Z1649,Z1649⟩,⟨Z2619,(R Z7072 u28 28),Z2619,Z2619⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4192 u22 22) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z5063 u22 22) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,(R Z5606 u38 38),Z1921,Z1921⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7333 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4339,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5194 u22 22) u90 90),Z1105,Z1105⟩,⟨Z2140,Z5845,Z2140,Z2140⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z473,(R Z4522 u38 38),Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5320 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2428 107),Z6901,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3637,(R (R Z7793 u95 95) u108 108),Z3637,Z3637⟩⟩,⟨⟨Z680,(R Z4939 u90 90),Z680,Z680⟩,⟨(R u65 Z1704 65),Z5446,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R (R Z7133 u28 28) u108 108),Z2658,Z2658⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4223 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z5088 u84 84),Z926,Z926⟩,⟨(R u7 Z1987 7),(R Z5658 u38 38),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R Z7372 u98 98),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨Z334,(R Z4379 u38 38),Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5217 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6774,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3491,(R Z7690 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u107 Z535 107),Z4571,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5347 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2479 u64 64),(R Z6961 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3707,Z7848,Z3707,Z3707⟩⟩,⟨⟨Z703,(R Z4962 u53 53),Z703,Z703⟩,⟨(R u107 Z1793 107),Z5481,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u114 Z2694 114),(R Z7167 u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4108 u53 53),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z4995,Z758,Z758⟩,⟨Z1832,(R Z5532 u38 38),Z1832,Z1832⟩,⟨(R u127 Z2866 127),(R Z7255 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4272 u38 38) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R Z5119 u84 84),Z982,Z982⟩,⟨(R u56 Z2047 56),(R (R Z5713 u38 38) u53 53),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3351,(R Z7463 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z370 71),Z4432,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1201 56),(R Z5251 u22 22),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2334,(R Z6856 u98 98),Z2334,Z2334⟩,⟨Z3566,Z7732,Z3566,Z3566⟩⟩,⟨⟨Z609,(R Z4715 u53 53),Z609,Z609⟩,⟨Z1574,(R Z5380 u90 90),Z1574,Z1574⟩,⟨(R u121 Z2544 121),Z7051,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,Z5037,Z798,Z798⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5582 u53 53),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2946 57),Z7300,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R Z4307 u90 90),Z296,Z296⟩,⟨Z1056,(R Z5152 u84 84),Z1056,Z1056⟩,⟨(R u57 Z2100 57),Z5769,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3390,Z7583,Z3390,Z3390⟩⟩,⟨⟨Z446,Z4475,Z446,Z446⟩,⟨(R u121 Z1277 121),(R Z5290 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),Z6889,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3611,(R Z7760 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z650,(R Z4922 u22 22),Z650,Z650⟩,⟨(R Z1655 u95 95),Z5424,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2632,Z7090,Z2632,Z2632⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4199 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R (R Z5071 u22 22) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,(R Z5613 u53 53),Z1954,Z1954⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),Z7338,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R Z5198 u22 22) u90 90),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),Z6715,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3451,Z7613,Z3451,Z3451⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4539 u38 38) u53 53),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5328 u90 90),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u107 Z2438 107),Z6920,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3645,(R (R Z7808 u98 98) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z685,(R Z4944 u90 90),Z685,Z685⟩,⟨(R (R Z1735 u38 38) u50 50),Z5452,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2664 u123 123),(R (R Z7141 u95 95) u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩,Z3881⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4235 u22 22),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z942,(R Z5092 u84 84),Z942,Z942⟩,⟨(R u7 Z1995 7),Z5665,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),(R Z7413 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4384,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R (R Z5224 u22 22) u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z6796 u28 28),Z2254,Z2254⟩,⟨Z3501,(R (R Z7697 u95 95) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z575 76),Z4582,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5353 u90 90),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2488,(R Z6984 u98 98),Z2488,Z2488⟩,Z3715⟩,⟨⟨(R u7 Z710 7),(R Z4968 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1808 107),Z5489,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2757,Z7175,Z2757,Z2757⟩,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4123 u22 22) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,(R Z5007 u38 38),Z774,Z774⟩,⟨Z1836,(R Z5540 u38 38),Z1836,Z1836⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7267 u98 98),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4282 u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z992 u28 28),(R Z5128 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2061,(R (R Z5728 u38 38) u53 53),Z2061,Z2061⟩,⟨Z3357,Z7488,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z392 1),Z4444,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R (R Z5260 u22 22) u38 38),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2344 u125 125),Z6864,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3572,(R (R Z7741 u28 28) u98 98),Z3572,Z3572⟩⟩,⟨⟨Z625,(R Z4906 u84 84),Z625,Z625⟩,⟨Z1606,(R Z5395 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2551 121),Z7055,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4151 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,Z5049,Z808,Z808⟩,⟨Z1902,Z5591,Z1902,Z1902⟩,⟨(R u121 Z2962 121),Z7314,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4319,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1067,(R Z5167 u84 84),Z1067,Z1067⟩,⟨(R u121 Z2117 121),Z5781,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,(R (R Z7588 u28 28) u95 95),Z3417,Z3417⟩⟩,⟨⟨Z458,Z4486,Z458,Z458⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5305 u22 22),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2403,(R Z6893 u98 98),Z2403,Z2403⟩,⟨Z3616,(R (R Z7765 u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z654,(R Z4927 u22 22),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z5432 u38 38),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,(R Z7103 u108 108),Z2640,Z2640⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4206 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R (R Z5076 u84 84) u90 90),Z864,Z864⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z5628 u53 53),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u126 Z3202 126),(R (R Z7353 u28 28) u95 95),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4356 u53 53),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5204 u22 22) u53 53) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2187 u98 98) u122 122),Z6737,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3458,(R (R Z7648 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4548 u38 38),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u76 Z1426 76),(R Z5335 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,⟨Z3661,(R (R Z7812 u98 98) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z692,(R Z4950 u90 90),Z692,Z692⟩,⟨Z1765,(R Z5459 u38 38),Z1765,Z1765⟩,⟨(R u56 Z2673 56),Z7153,(R u56 Z2673 56),(R u56 Z2673 56)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4247 u22 22),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z961,(R (R Z5098 u53 53) u84 84),Z961,Z961⟩,⟨(R u71 Z2010 71),Z5680,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,Z7439,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),Z4403,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z5231 u22 22) u53 53),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6814 u108 108),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3509,(R Z7707 u98 98),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z583 76),(R Z4635 u53 53),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1530 126),(R (R Z5359 u53 53) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u108 108),(R Z6994 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3729⟩,⟨⟨(R u7 Z719 7),(R Z4975 u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R Z5504 u53 53),Z1820,Z1820⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7184 u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4131 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z781 u12 12),Z5014,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1851,(R Z5547 u53 53),Z1851,Z1851⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7283 u108 108),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z288,(R Z4288 u90 90),Z288,Z288⟩,⟨(R Z996 u28 28),(R Z5136 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z2077 u120 120),(R Z5736 u38 38),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3375,(R Z7529 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5269 u22 22),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),Z6875,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3589,(R (R Z7747 u28 28) u98 98),Z3589,Z3589⟩⟩,⟨⟨Z632,(R (R Z4910 u38 38) u84 84),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5408 u53 53) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u114 (R Z2610 u98 98) 114) u122 122),(R Z7059 u95 95),(R (R u114 (R Z2610 u98 98) 114) u122 122),(R (R u114 (R Z2610 u98 98) 114) u122 122)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4172 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R (R Z5059 u22 22) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1911,(R Z5598 u38 38),Z1911,Z1911⟩,⟨(R u57 Z3022 57),Z7326,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4326 u38 38),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1074,(R Z5176 u84 84),Z1074,Z1074⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5821,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z462 u12 12),Z4506,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,(R Z5315 u90 90),Z1341,Z1341⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6897 u108 108),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3620,(R (R Z7778 u95 95) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4933 u22 22) u53 53),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z7123,Z2646,Z2646⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4212 u22 22) u38 38),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z909 114),(R (R Z5081 u84 84) u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R u127 Z3245 127),(R (R Z7358 u28 28) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4371,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R (R Z5211 u22 22) u38 38),Z1129,Z1129⟩,⟨(R u107 Z2230 107),Z6759,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3472,Z7676,Z3472,Z3472⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4562,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5341 u38 38) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2472,Z6934,Z2472,Z2472⟩,⟨Z3690,(R Z7829 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z699,Z4956,Z699,Z699⟩,⟨(R Z1789 u43 43),Z5466,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u56 Z2683 56),Z7162,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4256 u90 90),Z194,Z194⟩,⟨(R Z968 u84 84),(R (R Z5104 u38 38) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),Z5688,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R (R Z7444 u28 28) u95 95),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z362 71),Z4414,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5237 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6835 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3519,Z7712,Z3519,Z3519⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4655,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u126 Z1542 126),(R (R Z5366 u38 38) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2506 u108 108),(R (R Z7005 u95 95) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3737⟩,⟨⟨(R u7 Z725 7),Z4981,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,Z5514,Z1824,Z1824⟩,⟨Z2825,(R Z7217 u28 28),Z2825,Z2825⟩,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35236 ok35236)
