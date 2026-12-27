import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s33738 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1008923970718318616) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 9150593966940080570422) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789635) (lf 6272586621870053474326) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 90673421238059478307602444) (lf 8265060165114212745244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 8265123239698251857992) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642341) (lf 7674755346455666966554) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674638256168252833928) (lf 14228217940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 112163608428616) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839151171) (lf 9150593984532266614870) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 114360350015526) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 123152819290123) (lf 1286173) (lf 1286173)) (node (lf 140750240481440) (lf 7822320301741961707564) (lf 140750240481440) (lf 140750240481440)) (node (lf 6241820749) (lf 7305793433487435923464) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 122058542137406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 117658213859356) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 8043699252721969889338) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307766132933) (lf 93468555034646) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 112710479093893) (lf 3506557) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 9150548916650155622428) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 8265096220299510841420) (lf 5302214727) (lf 5302214727)) (node (lf 15906463915) (lf 999900283084193824) (lf 15906463915) (lf 15906463915))) (node (node (lf 14295474323) (lf 1106032) (lf 14295474323) (lf 14295474323)) (node (lf 16711622839) (lf 136353133035596) (lf 16711622839) (lf 16711622839)) (node (lf 1531287651155091524) (lf 9150621011627589025888) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8121147447) (lf 122057199960106) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084556) (lf 14362001432) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 42336097181763) (lf 963864885774172204) (lf 42336097181763) (lf 42336097181763)) (node (lf 6510338139) (lf 130851011411976) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 122059347443786) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 9150359765465805717532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476249731208) (lf 9150548933142830039098) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108203214782563847118798886) (lf 7674728322658879438870) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695889) (lf 94567060045848) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 102266124582956) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 8486511192379956658252) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941709) (lf 130852622024736) (lf 1941709) (lf 1941709))) (node (node (lf 84023517546408279848181766) (lf 1116987274916986924) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466155389082) (lf 126458467762266) (lf 104466155389082) (lf 104466155389082)) (node (lf 1108007568553951430) (lf 82472499068936) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 206716307161204) (lf 130853695766576) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10671579287) (lf 1116987273641295896) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 8264979114614571089974) (lf 117111747322053) (lf 117111747322053)) (node (lf 1008928926708973774) (lf 7010501415318493364236) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3391845) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 8264979100320919928860) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 8265060189303468556360) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 7453223280784909303834) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 85769423388683) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 8412724220483030745172) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 114360215797796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85232590831888008332066826) (lf 1026932874287022156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 6494019600652427411464) (lf 122610245066907) (lf 122610245066907)) (node (lf 210014640652382) (lf 1044949475108126800) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10625756950164750401552) (lf 963880277192015896) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 999900281742016524) (lf 123709890896033) (lf 123709890896033)) (lf 3195179)))) (node (node (node (node (lf 548899) (lf 3211583) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 1026943867054456856) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 1035927977370370102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007331) (lf 8191048005539336503318) (lf 15504007331) (lf 15504007331))) (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 9150566955237920948296) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835916005) (lf 122056126218266) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570224147) (lf 14630838362) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 123158724870216) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 8412724223781565628506) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 7453277332776530870314) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521677) (lf 774704900767711256) (lf 51129505521677) (lf 51129505521677)) (node (lf 5033746499) (lf 7896125292435443646508) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 7453376393276635529224) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 108864805060676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3391821) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 9150503897146556252218) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062977070778040516) (lf 882806692101259286) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 981870488190664732) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 9150539935839179931724) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248810) (lf 107762877497376) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1745053) (lf 16643981323) (lf 1745053) (lf 1745053)) (node (lf 34638710399003) (lf 125358553464916) (lf 34638710399003) (lf 34638710399003)) (node (lf 1761367) (lf 1117019159479058534) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 999900284157935664) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 15435874328) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 981879284283686956) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376087639) (lf 7674521151578461880332) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 127557308317776) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 32438613270563) (lf 7822239228152575868956) (lf 32438613270563) (lf 32438613270563)) (node (lf 13893214411) (lf 981886980865081402) (lf 13893214411) (lf 13893214411)) (node (lf 128108608643271) (lf 7674755344256643710998) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302663) (lf 125353386082328) (lf 1302663) (lf 1302663)) (node (lf 1369121227842879504) (lf 117659287601196) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 62127843434569) (lf 1026932872743518284) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906480301) (lf 7010555471708161441828) (lf 15906480301) (lf 15906480301))) (node (node (lf 819742003734659206) (lf 100063074762763) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 126458870415456) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568553853078) (lf 7453178234893030866952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754200477880) (lf 1044939579503476798) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14966579351) (lf 900822184887795736) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 7822320307239519846454) (lf 117111478853765) (lf 117111478853765)) (node (lf 1008928926440472734) (lf 828753600296828940) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 9150422815860589019164) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 9150503904843137646664) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266394278) (lf 828755800259641370) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 11543863340) (lf 5436088337) (lf 5436088337)) (node (lf 12416606373) (lf 12214730806) (lf 12416606373) (lf 12416606373)) (node (lf 123709085524113) (lf 8486529211176512684116) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695729) (lf 7453250308979743342630) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 120407194837147) (lf 1117004867103031372) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308705) (lf 819749697698054188) (lf 12819308705) (lf 12819308705)) (node (lf 999920078253867162) (lf 96766150443016) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249018081) (lf 1044957171689521246) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805813393) (lf 1035937872303685656) (lf 10805813393) (lf 10805813393)) (node (lf 56630151012419) (lf 8486457137089800208438) (lf 56630151012419) (lf 56630151012419)) (node (lf 1153045214564941984) (lf 107761535320076) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391789)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1117018059967332376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 7896107285733515526202) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162520133) (lf 87970996813846) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 81000833945388945089052676) (lf 3539321) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 8412670146501176623132) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 9150593976835685220424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117020816129425608) (lf 7453250305681208459296) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1466515) (lf 15033491552) (lf 1466515) (lf 1466515)) (node (lf 105015642742935) (lf 136352864600136) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 8486529214475047567450) (lf 14430134419) (lf 14430134419)) (node (lf 135255098540210) (lf 909828291207708714) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10478164998020239958028) (lf 1008892084880637976) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14161584323) (lf 9150503889449974857772) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 7674755336560062316552) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 122058944790596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 7379472334386467536924) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 8412670162993851039802) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062977070777794724) (lf 999900282413105174) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 1008892085954936860) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 963882477960216652) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 7674755349754201849888) (lf 1941613) (lf 1941613))) (node (node (lf 30238247673875) (lf 954857684640038923) (lf 30238247673875) (lf 30238247673875)) (node (lf 11584834534455804051482) (lf 119861129461846) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12618104419007622332438) (lf 909817292534661156) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130743) (lf 107763951239216) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 918828887084204056) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 8486529189186280128556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105784551419033653416149022) (lf 6051225687487578062860) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 130857453863016) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3375457) (lf 73735) (lf 73735)) (node (lf 10994520700901422022666) (lf 8486322014807327686684) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893198019) (lf 1008908578629353530) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777063) (lf 122055857782806) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695903) (lf 10469212167) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 126455380754476) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418129) (lf 8043744303011894837332) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584210991) (lf 909828290805055524) (lf 7584210991) (lf 7584210991))) (node (node (lf 7896026205551422750854) (lf 1008908577555300363) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228341815) (lf 15301738596) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905947) (lf 7674566185375712411656) (lf 52232909905947) (lf 52232909905947)) (node (lf 892989) (lf 936857586492899398) (lf 892989) (lf 892989))) (node (node (lf 53328528793629) (lf 981886979388424216) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311429) (lf 900819988549009462) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585320401457348688) (lf 93467883945996) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227941))) (node (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8412670170690432434248) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 909828290133966874) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 12482723851) (lf 11879456909) (lf 11879456909)) (node (lf 12349489316) (lf 116560715481146) (lf 12349489316) (lf 12349489316)) (node (lf 1008921229322190992) (lf 1117009263874408532) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312604388730732592) (lf 12349390886) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 120407194820755) (lf 116555749425163) (lf 120407194820755) (lf 120407194820755)) (node (lf 17248542881) (lf 7896044227642150830124) (lf 17248542881) (lf 17248542881)) (node (lf 1810525) (lf 909828288926007304) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 7453367415764194721854) (lf 3187075) (lf 3187075))) (node (node (lf 1008894837821505680) (lf 1008918473160097816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768159698950) (lf 8412679167994082541622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 111060070252556) (lf 1859683) (lf 1859683)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 102265050841116) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535120453641) (lf 900822187572265018) (lf 44535120453641) (lf 44535120453641)) (node (lf 107598678076773038304034852) (lf 7453232285785140805654) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 8043744272225569259548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 1035937872975020104) (lf 5436465227) (lf 5436465227)) (node (lf 136355080093896) (lf 855785095008075808) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 123158993305676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1117012562409291866) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7453340383171314171946) (lf 2023543) (lf 2023543))) (node (node (lf 14832345243) (lf 12482723864) (lf 14832345243) (lf 14832345243)) (node (lf 15235342531) (lf 9150539918246993887276) (lf 15235342531) (lf 15235342531)) (node (lf 14832738461) (lf 114358336749576) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 114362497499206) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 8043555121041219354652) (lf 127005875298467) (lf 127005875298467)) (node (lf 936859236700815496) (lf 8043744288718243676218) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 56631493189671) (lf 104463671476246) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 196615) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 9150611967044938924060) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 8486484170782192386124) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 114359947362336) (lf 7315693645) (lf 7315693645))) (node (node (lf 47832446984211) (lf 1008900880973791243) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015911211163) (lf 14362214486) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 76974940848136) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 111062486171696) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805829787) (lf 1008900880973791256) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 1116987273641852972) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025162959) (lf 828750301761896460) (lf 123710025162959) (lf 123710025162959)) (lf 3293467))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 7527109337371195686940) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1116994970223247418) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 7453205266386399789082) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1140957193) (lf 774704906874748956) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 109963377180726) (lf 1532083) (lf 1532083)) (node (lf 101553310987325458780586000) (lf 8412697198885266473044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 107763145932836) (lf 16040911023) (lf 16040911023))) (node (node (lf 153933775577096) (lf 109960491827272) (lf 153933775577096) (lf 153933775577096)) (node (lf 11732412989545260630046) (lf 16643981424) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765570287955624935450) (lf 90169080578056) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105565) (lf 1071965575314260038) (lf 2105565) (lf 2105565))) (node (node (lf 10625473221738958618640) (lf 102262098051096) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412634141899923931268) (lf 8265060179407863906358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401323032608) (lf 96766418878476) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227943))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9150485866255372320796) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 8043744296414825070664) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731273498697) (lf 7453340374375221149722) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14026940553) (lf 13690830859) (lf 14026940553) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 125356808634426) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839167571) (lf 9150566962934502342742) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 7305793449980110340134) (lf 974931) (lf 974931))) (node (node (lf 8043492070650799079562) (lf 1117010364392734806) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248428193) (lf 8486340038001930223660) (lf 17248428193) (lf 17248428193)) (node (lf 6241869853) (lf 1044936277747367944) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 7674755366246876266558) (lf 3449251) (lf 3449251))) (node (node (lf 2886000675) (lf 1008922871206674456) (lf 2886000675) (lf 2886000675)) (node (lf 118211393167559) (lf 981884781841825846) (lf 118211393167559) (lf 118211393167559)) (node (lf 6913024067) (lf 114358605185036) (lf 6913024067) (lf 6913024067)) (lf 3424567))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 1117010363385823256) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 8486529194683838267446) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789603) (lf 7010456384819777716246) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 8412634117704157593628) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 8412697192288196706376) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454227529) (lf 111061009776666) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586579) (lf 1026938370301657174) (lf 6107586579) (lf 6107586579)) (node (lf 13651122103079349665842) (lf 122056931524646) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143888236557) (lf 125351842578443) (lf 18143888236557) (lf 18143888236557)) (node (lf 140749837828256) (lf 8412616112101741101100) (lf 140749837828256) (lf 140749837828256)) (node (lf 6241820701) (lf 7674728314962298044424) (lf 6241820701) (lf 6241820701)) (node (lf 3178761) (lf 127556100358206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 119857237147676) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 8265060181606887161914) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307766132901) (lf 7453277321781414592534) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 8265123215508996046876) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8412670172889455689804) (lf 7449731147) (lf 7449731147)) (node (lf 16040878251) (lf 1044936279357980704) (lf 16040878251) (lf 16040878251))) (node (node (lf 1745043) (lf 1138800) (lf 1745043) (lf 1745043)) (node (lf 16711622839) (lf 117661971955796) (lf 16711622839) (lf 16711622839)) (node (lf 14295916741) (lf 1035953266137808996) (lf 14295916741) (lf 14295916741)) (node (lf 974951) (lf 127554758180906) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 14630469656) (lf 1302559) (lf 1302559)) (node (lf 46734412128323) (lf 9150548925446248644652) (lf 46734412128323) (lf 46734412128323)) (node (lf 6510338135) (lf 828744804203675660) (lf 6510338135) (lf 6510338135)) (node (lf 3326223) (lf 127556905664586) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155205) (lf 3359067) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 6863008536317934354460) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 107762206408726) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302667) (lf 102263909990424) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412365) (lf 1008918474234003532) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941677) (lf 7453250307880231714852) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546408279781031942) (lf 900819985864507403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 14630649946) (lf 102816283967642) (lf 102816283967642)) (node (lf 999917328870719638) (lf 8781325793804024987656) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956185273) (lf 909831590682116158) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12819095707) (lf 1035927976698888216) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 8412553067204515938358) (lf 125907840344261) (lf 125907840344261)) (node (lf 8265145767599913156766) (lf 7453223273088327909388) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178785))) (node (node (node (lf 40133852209157) (lf 3424613) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550791339) (lf 8412553052910864777244) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 8412634141893413404744) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 6272640667264605274138) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 8486511196778003169364) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 122056797306916) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85232590957989897477251082) (lf 1026932874555457612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819292319) (lf 8043600165833586163756) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 7453250292487068925960) (lf 122610245001371) (lf 122610245001371)) (node (lf 210014640652350) (lf 14899675230) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10805829789) (lf 981894675969933336) (lf 10805829789) (lf 10805829789)) (node (lf 43435608825923) (lf 8043735279319965663286) (lf 43435608825923) (lf 43435608825923)) (node (lf 141302345375905) (lf 1044936278015803404) (lf 141302345375905) (lf 141302345375905)) (lf 3244331)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 123152819290136) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093574) (lf 1116992771199991862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859779) (lf 7010483406417541988374) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 7896161312436369653788) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 8412724213885960978504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608659657) (lf 127553684439066) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5570256915) (lf 14630469643) (lf 5570256915) (lf 5570256915)) (node (lf 135802505339063) (lf 125357748158536) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 8486511200076538052698) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 96768432144426) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020239958042) (lf 900805692213133336) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 6644359235) (lf 8043699245025388494892) (lf 6644359235) (lf 6644359235)) (node (lf 14832853197) (lf 7674737322161552801800) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 8560181070686570725444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 10469900316) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614601) (lf 7896161328929044070458) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062977070778040484) (lf 891813891356016662) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 9150566931048665137180) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 8043744298613848326220) (lf 14027448523) (lf 14027448523)) (node (lf 130857723052202) (lf 8560172043696106668064) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1745029) (lf 16644137080) (lf 1745029) (lf 1745029)) (node (lf 33539064422427) (lf 126458065109076) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641372183) (lf 909801899371872264) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7453340386469849055280) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612447) (lf 917528) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 8412724198492798189612) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087631) (lf 82472767504396) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 130855843250256) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3211615) (lf 1613957) (lf 1613957)) (node (lf 90067113590792198824411146) (lf 8043600157037493141532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 9150566947541339553850) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643239) (lf 111060741341206) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433735) (lf 126452897726488) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 119858310889516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 9150611993433217990732) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 7453277329477995986980) (lf 1957999) (lf 1957999))) (node (node (lf 963857191810515078) (lf 1116992772206690358) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1423171021246398492) (lf 15033303136) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 9076798001593970114710) (lf 84671522357256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708339384) (lf 936856486981271620) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14966841503) (lf 918836583665713176) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 8043681236124437119030) (lf 125907571875973) (lf 125907571875973)) (node (lf 1004422578034032798) (lf 7453232280287582666764) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3293473))) (node (node (node (lf 9740205143287027277830) (lf 3408231) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 7527172387765978988572) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 7896161336625625464904) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8781695141208057757862) (lf 7010528444612839030810) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (node (lf 1515699) (lf 136351656640566) (lf 1515699) (lf 1515699)) (node (lf 1008921229322191048) (lf 1026937270790029396) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129454063665) (lf 7453277330577507614758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 102814874558611) (lf 981901276328181844) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248542905) (lf 9150404810258172526636) (lf 17248542905) (lf 17248542905)) (node (lf 999920078253801626) (lf 855785093397463048) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105593) (lf 1071978769453793374) (lf 2105593) (lf 2105593))) (node (node (lf 123705863938193) (lf 109958679560216) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687883331) (lf 954863184077553718) (lf 56630687883331) (lf 56630687883331)) (node (lf 9445746397716005126304) (lf 7453376395475658784780) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457325)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 126451354222616) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8043681238323460374586) (lf 57729259987013) (lf 57729259987013)) (node (lf 107598678076773038304280644) (lf 8191075027137100775446) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 8486457122796149047324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854107422429315212) (lf 8486529204579442917448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355080093924) (lf 7453277327278972731424) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1728659) (lf 15033171979) (lf 1728659) (lf 1728659)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569923) (lf 1026940569324912730) (lf 14698569923) (lf 14698569923)) (node (lf 991349) (lf 12349423658) (lf 991349) (lf 991349))) (node (node (lf 10805813403) (lf 1116978477548142616) (lf 10805813403) (lf 10805813403)) (node (lf 15235326147) (lf 8043735273822407524396) (lf 15235326147) (lf 15235326147)) (node (lf 15101304989) (lf 111059801817096) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 127556503011396) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 7527046286976412385308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595131529) (lf 8486457139288823463994) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1044936278686892054) (lf 1892455) (lf 1892455))) (node (node (lf 385055) (lf 117656804573195) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 9150548943038434689100) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 111061412429856) (lf 7584194661) (lf 7584194661))) (node (node (lf 30238650343447) (lf 963864887317676076) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584825526706189451290) (lf 123159664394326) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12618104422856248573974) (lf 909835984232333382) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 7453376415266868084784) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112407) (lf 954857684640038936) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 1026915280557473836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195735) (lf 6272586616372495335436) (lf 123710025195735) (lf 123710025195735)) (lf 3195163))) (node (node (node (lf 188423) (lf 3408225) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 819740901605031964) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698537163) (lf 9150593969139103825978) (lf 14698537163) (lf 14698537163)) (node (lf 135805324288199) (lf 127553416003606) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (node (lf 97318457409680) (lf 11543642156) (lf 97318457409680) (lf 97318457409680)) (node (lf 62128917192777) (lf 8265105231896812109908) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449927759) (lf 12349374500) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143619768329) (lf 102262098051083) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341791) (lf 136354743648356) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 87970057289736) (lf 52232909840411) (lf 52232909840411)) (node (lf 761917) (lf 13289062470) (lf 761917) (lf 761917))) (node (node (lf 53328528793625) (lf 1008908577555300376) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182341) (lf 9150485880549023481910) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348640) (lf 8560054939110678544396) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3309861))) (node (node (node (lf 900799099506311300) (lf 3375473) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538124898317) (lf 8412616103305648078876) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323595) (lf 8486457146985404858440) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 12349292570) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 12483387450) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 117660227125306) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 8412697199984778100822) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974965) (lf 999900283486847014) (lf 974965) (lf 974965))) (node (node (lf 120409073901723) (lf 981902375571374166) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416589985) (lf 8043618180232095678508) (lf 12416589985) (lf 12416589985)) (node (lf 6510321755) (lf 936849886690279432) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 107764890763326) (lf 3195139) (lf 3195139))) (node (node (lf 1335331) (lf 1026932871938015256) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 963870383332311094) (lf 113812943986883) (lf 113812943986883)) (node (lf 6913040483) (lf 8191264172823892541452) (lf 6913040483) (lf 6913040483)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 109961632350236) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 9150485882748046737466) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108474425541) (lf 91269531746326) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 8265105201110486532124) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 136355080077512) (lf 891813892027105312) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 12013756563) (lf 15301959780) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 125358016593996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262509879364) (lf 1026943867859796064) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991351) (lf 7453376411968333201450) (lf 991351) (lf 991351))) (node (node (lf 10805813389) (lf 13422362648) (lf 10805813389) (lf 10805813389)) (node (lf 14161633475) (lf 8043744281021662281772) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 8560226073697495678984) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 8560226107782356140102) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 8412490002516081475612) (lf 127005875364007) (lf 127005875364007)) (node (lf 8560226109437932765320) (lf 8265105217603160948794) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 61029808136231) (lf 8191210135125922136086) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 1105944) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1035913683719208988) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 981896876469731404) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 8560226086891635212320) (lf 7315693613) (lf 7315693613))) (node (node (lf 47832447049751) (lf 1026915279751708683) (lf 47832447049751) (lf 47832447049751)) (node (lf 102816351084699) (lf 136353804124246) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804653068487) (lf 6272568599774962565128) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 114361021104176) (lf 2039929) (lf 2039929))) (node (node (lf 10805829783) (lf 1026915279751708696) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 7379535399074901999670) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025162911) (lf 7453205258689818394636) (lf 123710025162911) (lf 123710025162911)) (lf 3375389))) (node (node (node (lf 1237127) (lf 3539297) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 7822257242551085383708) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 7822338331533634011208) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 8191075029336124031002) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731789) (lf 774704907143184412) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 112162400469046) (lf 1466531) (lf 1466531)) (node (lf 101553901283135817486237712) (lf 8486484175180238897236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407076245678) (lf 7453376408669798318116) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269787) (lf 954875280517398604) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 6863008545114027376684) (lf 12819325111) (lf 12819325111)) (node (lf 12765561280206010400794) (lf 828753600028393480) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1941725) (lf 13557497930) (lf 1941725) (lf 1941725))) (node (node (lf 87046200935750735069642768) (lf 1116994970222805016) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670170696942895236) (lf 8412634131997808754742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212113) (lf 8560081960708442816524) (lf 123710025212113) (lf 123710025212113)) (lf 3309863))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 33538124849165) (lf 7822338307344378200092) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 8265105225299742343240) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642343) (lf 8191210137324945391642) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 13691347020) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 126456320278586) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107603027) (lf 8412724221582542372950) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 107763280150566) (lf 974899) (lf 974899))) (node (node (lf 8043618172539944263818) (lf 1008926172627337306) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 104465954111648) (lf 837764096207568940) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510321749) (lf 1071957875511640072) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 111063425695806) (lf 3482023) (lf 3482023))) (node (node (lf 3422871587) (lf 1035944469373550616) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 9150566945342316298294) (lf 127007486189767) (lf 127007486189767)) (node (lf 13060754226330580041762) (lf 122055186694156) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3522871))))) (node (node (node (node (node (lf 548869) (lf 3522875) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 1008926169741606936) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 1026920778115612726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892579) (lf 7453178242589612261398) (lf 1892579) (lf 1892579))) (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 8486421093999130017820) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 8486484168583169130568) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500738633) (lf 8191264180520473935898) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 14362435670) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 117661166649416) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 9150611998930776129622) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 127554489745446) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477275) (lf 136348502524016) (lf 33537319477275) (lf 33537319477275)) (node (lf 1597507) (lf 900814490990870572) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 107761266884616) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 7453376426261984362564) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 123155772080156) (lf 15369281669) (lf 15369281669)) (node (lf 114912455614661) (lf 8486421110491804434490) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474179749) (lf 96767089967126) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 8412697168098940895260) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 8486457149184428113996) (lf 6375989319) (lf 6375989319)) (node (lf 16040681643) (lf 1071957877122252832) (lf 16040681643) (lf 16040681643))) (node (node (lf 1286277) (lf 16643981319) (lf 1286277) (lf 1286277)) (node (lf 2039993) (lf 119860995244116) (lf 2039993) (lf 2039993)) (node (lf 14832804037) (lf 9150621013826612281444) (lf 14832804037) (lf 14832804037)) (node (lf 974935) (lf 909828291610361904) (lf 974935) (lf 974935))) (node (node (lf 2214846491) (lf 15033171992) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 8265123224305089069100) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338127) (lf 7231799293808627335180) (lf 6510338127) (lf 6510338127)) (node (lf 3162391) (lf 130855440597066) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 7379517370382741323804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256454401242972170) (lf 8412697184591615311930) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 108203214782563847118569510) (lf 8560172038198548529174) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433739) (lf 117656804573208) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 9150593979034708475980) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676941) (lf 93469494558756) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145171) (lf 918834388870463542) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124077) (lf 136354072559706) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568553951382) (lf 6272586614173472079880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477928) (lf 12752191550) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14966579355) (lf 100063074762776) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 9150422830154240180278) (lf 112713432342661) (lf 112713432342661)) (node (lf 1008928926708973726) (lf 90169349013516) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3211553))) (node (node (node (lf 9739988966106397196292) (lf 3457381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550758563) (lf 8486340029205837201436) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 8486421118188385828936) (lf 51132727140365) (lf 51132727140365)) (node (lf 135805189808295) (lf 7453232287984164061210) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957257) (lf 11543085063) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 125356540198966) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 1008922872280514644) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 127554355527716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85232590957989897410068490) (lf 112159246647372) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 8264961094718503436332) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 120410684874907) (lf 93467615510536) (lf 120410684874907) (lf 120410684874907)) (node (lf 210014640521278) (lf 15570763880) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 123705863954589) (lf 1008916274136809496) (lf 123705863954589) (lf 123705863954589)) (node (lf 56629748359235) (lf 8265096208204882935862) (lf 56629748359235) (lf 56629748359235)) (node (lf 1153045214564942032) (lf 7453340366678639755276) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260715)))) (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 1035953265466703896) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 7527172404258653405242) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859747) (lf 7453205264187376533526) (lf 1859747) (lf 1859747))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 8043735265026314502172) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 8486511190180933402696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915977) (lf 90170691190816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1237139) (lf 14630871130) (lf 1237139) (lf 1237139)) (node (lf 105015642841255) (lf 126457259802696) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698602707) (lf 1008926170815397978) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 8560081977201117233194) (lf 1859763) (lf 1859763))) (node (node (lf 85837127663781805736280076) (lf 918820090991050776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277955) (lf 8412634126500250615852) (lf 13356277955) (lf 13356277955)) (node (lf 14832853149) (lf 108860778528776) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 114362363281476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 136349911810076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595147913) (lf 8043735281518988918842) (lf 128106595147913) (lf 128106595147913)) (node (lf 1044961022799544484) (lf 909828289865531414) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8412724189696705167388) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 8265105227498765598796) (lf 14027448519) (lf 14027448519)) (node (lf 129757540335786) (lf 7453376406470775062560) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 116558702723204) (lf 819749693805658123) (lf 116558702723204) (lf 116558702723204)) (node (lf 34638576050203) (lf 14227996756) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856248672326) (lf 999883787524096026) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 104465416306736) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 16643981336) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1008900882047959084) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376054863) (lf 8191029985643268849676) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 127558247841886) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 8264961085922410414108) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13758980291) (lf 8412724206189379584058) (lf 13758980291) (lf 13758980291)) (node (lf 135805726957799) (lf 114359276273686) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695879) (lf 9060614168) (lf 1695879) (lf 1695879)) (node (lf 1369155862660497424) (lf 123156845821996) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 62127843418185) (lf 1035940071998275660) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 96768029491236) (lf 7584211047) (lf 7584211047))) (node (node (lf 963870385950048390) (lf 918836587893719098) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 8781343808202534502408) (lf 1794139) (lf 1794139)) (node (lf 140754200363192) (lf 13154844740) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8191210140627843104918) (lf 954865381221548056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 8265042165009354391606) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 3178789))) (node (node (node (lf 110510650499205) (lf 3424615) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 7822320292945868685340) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939107644646129676) (lf 8043735289215570313288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076843046387410583718) (lf 7453250302382673575962) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731940489) (lf 12214951990) (lf 9731940489) (lf 9731940489)) (node (lf 1466533) (lf 109963645616186) (lf 1466533) (lf 1466533)) (node (lf 8265082710607389065360) (lf 9150611997831264501844) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510992464) (lf 96768163708966) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 120407060603027) (lf 1008922874092453972) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819243169) (lf 7379535393577343860780) (lf 12819243169) (lf 12819243169)) (node (lf 990912328639266970) (lf 882806691161735176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105569) (lf 1071984267011932264) (lf 2105569) (lf 2105569))) (node (node (lf 15100813469) (lf 1117002666804314136) (lf 15100813469) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 9150539923744552026166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564843680) (lf 108861046964236) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 1315075282931302404) (lf 94568469331996) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 40136939708425) (lf 8265042167208377647162) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076773038304280612) (lf 7453223278585886048278) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017453136398098442) (lf 3219847) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907620) (lf 954848890426392604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898083468) (lf 1026930673720262728) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108541542600) (lf 7674638256163890004000) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403111059) (lf 15033524320) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 9150612001129799385178) (lf 14698569875) (lf 14698569875)) (node (lf 958565) (lf 1044936280029069354) (lf 958565) (lf 958565))) (node (node (lf 88521223397517) (lf 11543085080) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 8265096202707324796972) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 8191264170624869285896) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 111063962566726) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360931) (lf 7822194192156302082076) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035209) (lf 954865383100809274) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029942616103) (lf 1071957876451164182) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647199) (lf 123154362793995) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 8486529180390187106332) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 8265123241897275113548) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 8191264183819008819232) (lf 7584194637) (lf 7584194637))) (node (node (lf 47830836387863) (lf 963864884028997643) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834533905444192282) (lf 125358687682646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122609976631495) (lf 13959602256) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 108863462883376) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596055) (lf 963864884028997656) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 9150611975841031946284) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025195727) (lf 6493947545257412608012) (lf 123710025195727) (lf 123710025195727)) (lf 3244315))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 9150404801462079504412) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698504387) (lf 1026922977138868282) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288167) (lf 130851950936086) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7600842271574581133446) (lf 10469212171) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 9150548947436481200212) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449927727) (lf 7453340379872779288612) (lf 7449927727) (lf 7449927727))) (node (node (lf 153933775577110) (lf 954873081494143048) (lf 153933775577110) (lf 153933775577110)) (node (lf 4228309039) (lf 15435956326) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 6272631650169745866760) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1711431637323710524) (lf 999907981276201030) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 53328528777241) (lf 1026922976333217816) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 7822338321638029361206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600452128) (lf 7010555458514021908492) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162407))) (node (node (node (lf 109960357789828) (lf 3408241) (lf 109960357789828) (lf 109960357789828)) (node (lf 59926403964941) (lf 8486403079600620503068) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 954873079682203720) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243941) (lf 999900282681540634) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715081) (lf 13422878792) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680295) (lf 119859250413626) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229187940496) (lf 8486484176279750525014) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958547) (lf 1071957877524906022) (lf 958547) (lf 958547))) (node (node (lf 120409073868947) (lf 1008923973335646294) (lf 120409073868947) (lf 120409073868947)) (node (lf 17248493745) (lf 8264979109117012951084) (lf 17248493745) (lf 17248493745)) (node (lf 6241869909) (lf 12349145096) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 7453376422963449479230) (lf 3227907) (lf 3227907))) (node (node (lf 2617548835) (lf 1035940071326973976) (lf 2617548835) (lf 2617548835)) (node (lf 118210990497987) (lf 9150548930943806783542) (lf 118210990497987) (lf 118210990497987)) (node (lf 6778806339) (lf 8560199054298754662412) (lf 6778806339) (lf 6778806339)) (lf 3359031)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 112160655638556) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 7822338323837052616762) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474425509) (lf 8560036930209727168534) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 8412679153700431380508) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1117002666804641864) (lf 6376005711) (lf 6376005711)) (node (lf 16040960227) (lf 909828290536620064) (lf 16040960227) (lf 16040960227))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 126457528238156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1531287651155091538) (lf 9150612004428334268512) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 8121147495) (lf 111062083518506) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832378013) (lf 13690830872) (lf 14832378013) (lf 14832378013)) (node (lf 8338874188302428700867) (lf 8265105209906579554348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690034775) (lf 122054918258696) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 122059079008326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 8486276978811053899804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044945627757707400) (lf 8412679170193105797178) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 65427854647335) (lf 7305793441184017317910) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302673) (lf 196619) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1116978477548830748) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 9150566957436944203852) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 122056528871456) (lf 7315497005) (lf 7315497005))) (node (node (lf 84022336846697872777953286) (lf 94565516541963) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454634) (lf 123159932829786) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976533143) (lf 7305586267904576503816) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583272) (lf 122057602613296) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819112095) (lf 1035922479140667416) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 7527109351664846848054) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099727) (lf 87970325725196) (lf 122610245099727) (lf 122610245099727)) (lf 3391773))) (node (node (node (lf 1368199) (lf 3195235) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 7896044218846057807900) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 7896125307828606435400) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 6272631660065350516762) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473613) (lf 918820095219302428) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 116560447045686) (lf 1466515) (lf 1466515)) (node (lf 114912858317001) (lf 981901274516242516) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 108862657576996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50031738724379) (lf 981896878281670732) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 7379517379178834346028) (lf 12819325103) (lf 12819325103)) (node (lf 12765570287405265141786) (lf 7453232278088559411208) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17181802716) (lf 1044946176573243466) (lf 17181802716) (lf 17181802716))) (node (node (lf 10625756950164884652048) (lf 918844280247222296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 8486421108292781178934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 909828289194442764) (lf 141302345490641) (lf 141302345490641)) (lf 3326247))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 90673421238059478307651620) (lf 7896125283639350624284) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301381) (lf 8412679177889687191624) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243913) (lf 7305793443383040573466) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14027071633) (lf 14227767303) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 12483166266) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5704933443) (lf 8486511197877514797142) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 108862791794726) (lf 811091) (lf 811091))) (node (node (lf 8043618171440365453450) (lf 1026940571136852058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140750240546992) (lf 9150422824656682041388) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510321741) (lf 7453340364479616499720) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 8560199081786545356862) (lf 3514795) (lf 3514795))) (node (node (lf 6644097059) (lf 1117009263874179096) (lf 6644097059) (lf 6644097059)) (node (lf 127008023060679) (lf 8412724203990356328502) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504023779) (lf 127552744914956) (lf 15504023779) (lf 15504023779)) (lf 3359035))))) (node (node (node (node (node (lf 286739) (lf 3309885) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1117012562409111576) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 9150611981338590085174) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007363) (lf 84672461881366) (lf 15504007363) (lf 15504007363))) (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 918820093407363100) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 981894677446475848) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642313) (lf 8560199061995336056858) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3422740499) (lf 14630469639) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 119860189937736) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 1117010363386036310) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 130853024677926) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477261) (lf 10469212184) (lf 33537319477261) (lf 33537319477261)) (node (lf 4765294659) (lf 9150485875051465343020) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 8560172030501967134728) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7674737355146901635140) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 125354795368476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 918836586081779770) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497435301) (lf 855785094336987158) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 8486484144393913319452) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 954875278705459276) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248842) (lf 7453340377673756033056) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14295474309) (lf 16644104312) (lf 14295474309) (lf 14295474309)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 120960574963908) (lf 1117018059967430756) (lf 120960574963908) (lf 120960574963908)) (node (lf 974903) (lf 12349472816) (lf 974903) (lf 974903))) (node (node (lf 2214846487) (lf 15301640216) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 8486484153190006341676) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 7453160222693544607756) (lf 6510338079) (lf 6510338079)) (node (lf 3227927) (lf 8781650089261079969866) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7527091322972686172188) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 8486484160886587736122) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407277777123) (lf 108861718052886) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695883) (lf 123154362794008) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 116559775957036) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412361) (lf 8486529206778466173004) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 8560054952304818077732) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782210711) (lf 954863185889493046) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 125359358771296) (lf 4094124061) (lf 4094124061)) (node (lf 1108003719927611542) (lf 6493947543058389352456) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315186360) (lf 999903583229689918) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12819095703) (lf 1116992771199516696) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 7527172402059630149686) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708908190) (lf 8560027917512914272268) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244321))) (node (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6862972516324592599178) (lf 837755300114546716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 918844282663174216) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394310) (lf 6494019610548032061466) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 126456051843126) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 9150593983432754987092) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 130852890460196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 102815008792731) (lf 112157702848523) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308721) (lf 8412535047308448284716) (lf 12819308721) (lf 12819308721)) (node (lf 999920078253867210) (lf 7453277314084833198088) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 210014103650366) (lf 15973417070) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15100813471) (lf 1026930672914726936) (lf 15100813471) (lf 15100813471)) (node (lf 56630151028807) (lf 8412670160794827784246) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714698912) (lf 7453367388276404027404) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309867)))) (node (node (node (node (lf 1138821) (lf 3309887) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 125351842578456) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7674566193072293806102) (lf 1876069) (lf 1876069))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 8265096193911231774748) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1008916275210747976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899593) (lf 7453232291282698944544) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1269907) (lf 15033171975) (lf 1269907) (lf 1269907)) (node (lf 100617327796375) (lf 13422690376) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134467) (lf 9150593986731289870426) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 891813892698193962) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020038606860) (lf 954848888546885656) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13624713411) (lf 918828889500385324) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 8560181037701221892104) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 8560226106682844512324) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3178833) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 6715389547731715719196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035269) (lf 8265096210403906191418) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062975421309026468) (lf 12349259798) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8486511165991677591580) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 8412679180088710447180) (lf 14966989007) (lf 14966989007)) (node (lf 130857051963562) (lf 108862389141536) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1237015) (lf 918828887084204043) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051498) (lf 136353669906516) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12618104422856248672278) (lf 10738376736) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 7453367408067613327408) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228112411) (lf 900814488306286616) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128261) (lf 9150593961442522431532) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 8559964867118130970636) (lf 6376054815) (lf 6376054815)) (node (lf 3522841) (lf 130856782774366) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833034) (lf 8412535038512355262492) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698520779) (lf 8486511182484352008250) (lf 14698520779) (lf 14698520779)) (node (lf 131407277777095) (lf 8191291199919214952470) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433759) (lf 136348502523928) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 125355869110316) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 1117004865827897420) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 8560081973902582349860) (lf 7584211023) (lf 7584211023))) (node (node (lf 963870386419851398) (lf 1008908577555300359) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (node (lf 52233044189211) (lf 7453205256490795139080) (lf 52233044189211) (lf 52233044189211)) (node (lf 893021) (lf 1044942878038360132) (lf 893021) (lf 893021))) (node (node (lf 1318945) (lf 963872580610506776) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 8412616117599299239990) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332689952801) (lf 7453250294686092181516) (lf 53332689952801) (lf 53332689952801)) (lf 3195173))) (node (node (node (lf 79174032212100) (lf 3457383) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416811) (lf 8043681221830785957916) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114897932) (lf 8265096218100487585864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 7453277323980437848090) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (node (lf 1515685) (lf 112162668904506) (lf 1515685) (lf 1515685)) (node (lf 941365585509941392) (lf 1035944470044786772) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488510992432) (lf 909828290939273254) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 120409073885339) (lf 116557293158484) (lf 120409073885339) (lf 120409073885339)) (node (lf 17248542897) (lf 7822257251347178405932) (lf 17248542897) (lf 17248542897)) (node (lf 999919527894007962) (lf 891813890416492552) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162371) (lf 7305793463174249873470) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 963882476215304216) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214430625952) (lf 7674755338759085572108) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 100066027552796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 8412616119798322495546) (lf 57729796874311) (lf 57729796874311)) (node (lf 107598678058756990325784612) (lf 90170020102166) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 9150539909450900865052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 9150611991234194735176) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425608) (lf 96767761055776) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013723795) (lf 15301927012) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 119860458373196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8043744303020015894674) (lf 9150621008329054142554) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958549) (lf 1071957877793341482) (lf 958549) (lf 958549))) (node (node (lf 10537361549) (lf 12214255640) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 8412670155297269645356) (lf 14161600707) (lf 14161600707)) (node (lf 14832803997) (lf 8781559980984648679432) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 8781560015069509140550) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427555) (lf 7895981168451274506268) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044949476249747652) (lf 9150539925943575281722) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 57731273252903) (lf 7453340372176197894166) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 85771235328024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1026906484464451612) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 8412697194487219961932) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 8781559994178788212768) (lf 7584194605) (lf 7584194605))) (node (node (lf 47832447000599) (lf 981879282806915083) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 126458199326806) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631447) (lf 7453115184498247565320) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 7674755358550294872112) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375858207) (lf 981879282806915096) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 1035922479812231212) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025195679) (lf 7453178237092054122508) (lf 123710025195679) (lf 123710025195679)) (lf 3277083))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 7379535384781250838556) (lf 11745468587) (lf 11745468587)) (node (lf 8043708269824413548682) (lf 9150611983537613340730) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608413863) (lf 7010483408616565243930) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 10470121500) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 102266795671606) (lf 1499315) (lf 1499315)) (node (lf 62128917192721) (lf 8265123246295321624660) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 7453367401470543560740) (lf 16040911055) (lf 16040911055))) (node (node (lf 153933305790472) (lf 1026930675532202056) (lf 153933305790472) (lf 153933305790472)) (node (lf 4228309023) (lf 136354877866086) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625000986) (lf 7453223270889304653832) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105581) (lf 1044943977549987910) (lf 2105581) (lf 2105581))) (node (node (lf 53328528744465) (lf 1035930175722176536) (lf 53328528744465) (lf 53328528744465)) (node (lf 7822338331541218279556) (lf 8043699250522946633782) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457250336) (lf 7453277316283856453644) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211559))) (node (node (node (lf 109960827576454) (lf 3441009) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538393350181) (lf 900805694897848348) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 9150539933640156676168) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500755045) (lf 1044936278955327514) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456905) (lf 13691314252) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 981902374027870294) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 7453340380972290916390) (lf 974947) (lf 974947))) (node (node (lf 6862900449933387776138) (lf 117655261069323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17248493729) (lf 8412553061706957799468) (lf 17248493729) (lf 17248493729)) (node (lf 6241869901) (lf 999900281473581064) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 108864402407486) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 112157702848536) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8412697182392592056374) (lf 127007083520195) (lf 127007083520195)) (node (lf 6778806307) (lf 8781559983183671934988) (lf 6778806307) (lf 6778806307)) (lf 3408183)))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 116558702215196) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 7896125300132025040954) (lf 44535120437257) (lf 44535120437257)) (node (lf 125909316706469) (lf 7453250300183650320406) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 8486466129995403804700) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8043735291414593568844) (lf 7449747535) (lf 7449747535)) (node (lf 16040960171) (lf 12349341728) (lf 16040960171) (lf 16040960171))) (node (node (lf 1286291) (lf 15435874315) (lf 1286291) (lf 1286291)) (node (lf 1515703) (lf 13691125836) (lf 1515703) (lf 1515703)) (node (lf 1531287650685304900) (lf 1035951067114553440) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121147479) (lf 114360618450986) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832345229) (lf 14227767320) (lf 14832345229) (lf 14832345229)) (node (lf 1613893) (lf 8412679162496524402732) (lf 1613893) (lf 1613893)) (node (lf 53332690034767) (lf 127552476479496) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 127556637229126) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 774704905331245084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249747592) (lf 963872582355566650) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 108203214782563847118798918) (lf 7453367393773962166294) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433745) (lf 1138712) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 100067101294636) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 8412724216084984234060) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 127554087092256) (lf 1941733) (lf 1941733))) (node (node (lf 84023517438318590189256710) (lf 94567329038380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466155454618) (lf 125358956118106) (lf 104466155454618) (lf 104466155454618)) (node (lf 135804653068439) (lf 7453160220494521352200) (lf 135804653068439) (lf 135804653068439)) (node (lf 1693419988264583272) (lf 127555160834096) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14966595743) (lf 94565516541976) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 7822257256844736544822) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099679) (lf 8191075021639542636556) (lf 122610245099679) (lf 122610245099679)) (lf 3490077))) (node (node (node (lf 1630343) (lf 3375461) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 8043618171436002656284) (lf 102816082649251) (lf 102816082649251)) (node (lf 51132458688581) (lf 8043699260418551283784) (lf 51132458688581) (lf 51132458688581)) (node (lf 135805726941383) (lf 6493992588950267789338) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957261) (lf 954848892238331932) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 117659958689846) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 9150566961834990714964) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946257) (lf 111061680865316) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 85231410240267290920763402) (lf 1008918476045942860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325087) (lf 7822239236948668891180) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350219) (lf 91268592222216) (lf 122610379350219) (lf 122610379350219)) (node (lf 7449862207) (lf 13960151120) (lf 7449862207) (lf 7449862207))) (node (node (lf 10625756950164884619280) (lf 954873077803057176) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172896167501956) (lf 918834387058524214) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 123710025113761) (lf 12349177868) (lf 123710025113761) (lf 123710025113761)) (lf 3162411))) (node (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 90673421238057828838834188) (lf 8043699236229295472668) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 9150548940839411433544) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755017) (lf 7453376403172240179226) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027202705) (lf 14228185172) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 136351925076026) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107619411) (lf 1008923971792142422) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 111061815083046) (lf 811059) (lf 811059))) (node (node (lf 8043618172539877081226) (lf 119854284357643) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140750240546976) (lf 7527172396562072010796) (lf 140750240546976) (lf 140750240546976)) (node (lf 6510321693) (lf 104462731952136) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 114361960628286) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 981902372551442456) (lf 11208532131) (lf 11208532131)) (node (lf 118211393151171) (lf 1008906379606097974) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 5903651740395191353366) (lf 1876195) (lf 1876195)) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p33738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2da899c82f09b51e763ce90e100d11e8e3d180b6a26301440a9813ea25f02f406782d2a18302f406190c0a25b1e6405b5097a12e08ba43fc89b10fe1c0a851c051214544ae1968358a25343843f850c1890202a2035c05100d5428e01880648fb7054c07082a10f5701443d5884f0fb608b4003800321451eae028878b0f564302406c8711019449e14682d28f6b04140d6807f065a0bdc0af813d0f4e1ed2853c00b016e429c3b95125909e1f9a890c1af00fa4482891c10d2135208e4088822a2430d640af880f109e1ee23eac7d5016d447e3cd80b69ff702dc26c8ffb0f31447687181d8a237014406c808f00ce43843c8413d820a04f288cc57309fe16742ab508780ba421a125c07f0495440e38991028fff226c3ff511790e21f9288ac05920ff00f483f50fd80b243f2889c31f062d4446047910f8fce213c3ca50d5810603c414690d4a21b0acc11e473f8e7e442e3aa888711362262884c0bd019242ea883c3fd0a951d0638984fb0aea1d023bec77d1075421e1599086a20b13d42e951038e361cfa880c8a9108b226c4224889911622223d0c7a1016d43fe4208859115d20d644d8834a1fb03dc85d50378fbe40dc16450fb83f243468689094a1f307b41c050f78e4a168c3b250f583860d92879c6771fb943c68598382a1df0b541a88330a16703bc85950ed89620352875c4bd0b8d1dde0768776a11f02f4061908ea137016c0e3909aa1d302dc85387e0a1cf224c3ef50e591061f62871c7c721c3220c3c3406f81da01ba86fc053016e42dc0a147fd914e1ff286ec0d106c9436e3f090bd059501c601e80708f1f22543c750d9914a1d927f0c71320ea22963aa8fe11149435e7e2885ea1ab011405350d380fe01540fc90c321a30934867c7d7219b22543f050cb83da0e0a85ac05521851f563cc88930f191dde041803b014d1dc63ea87db0ee21ddc3c18821216943263ce80b6a16b42d403450c7816e0fbc3ce881d91062072862c4b50b95430e0fc822ea1830194000813ca00b00fc80250bf811e0b243c790bd912a1fba85dc03d00dd42e685b80b68f4f220c3d350b78f4e220c3ce47f38eee1fca85ac00507dd42ce041819b211d42c644987a4a123014c01880e102a6019405b90910f0542be43887b6a15b20643e150a1a1421f52855c8930fa942a644a87b29033224c40c50a7912a1e6a0bdc08502f542960868148a14704f403287a52143224c3c1509f8eee1f6a84ec03b00dd426e1848148a13303c416950978fb602dc3bb87a082ff02140bf509583f208b20bfc11502fd424e16480b70fda42464498798a11f010c053508d95a619ec568508b817e0d92844c05d057e421e0ff823ca10b016403a487980ba0afc0ff823e8ef71dec43c50838e361d8c7e3873ca10301047f7507f81ea01ba83ec08502fd3f2e38d8fcaa0f70f043fdc5950a4d1dfe3bf87fa841708241058710a0b3166482c47418a3a20ec3a0877d8efa223a83cc57f03aa174a83bc15d03151e064428781114a41d638d8764a0e31cc483850738e621dac838c3230e9141be810802aa0db174c38b84f910aa20dc28e506b8e4e1d923fac8a70fe941a606985c8a0cf1744832c8351136214a831c7130e8141862c5875c910304dc17e484391021c0a41bc88b106d1eee42188a70f751eb63be87aca0bf0124113480390922164401505d914e210a3bcc7790ff20bf282dc833107b229c41e505983d2026c0d050578e56415609b852ea0a70aec13350518b2a1b141e6848aa09f1b042c5844f091541363b086ed114a229c439504b8e7a41262e884f59112222c42a44eb89d6030427a50478c521d6c29350458e2e13e428d50438022009c1eb50419bd209e47984203840608041a1503f80b203dc037503d8eb2163c0f881bd06f93fde1ca8ff6a077366420b8d8ca0731da43a6503791261fb281ac0bd0182171a819c4b9039214f42e15031818203440f8502f80be101c399840480e3016407a80708f5321c43d4502d8c9240ae3298710a0530b641785027818e033401550258e2a1864811c75510c6222c44e50218406081438845438e66150c02f84b3080d407e02f84b30809407639785c0a03712f406a50198226145a80bc59109214056382870b0a89404e0df85c2a0231dac3a6500f8e5a1d2a2eac5a10ba9403607a900b80b201ba804c10d0259401e2c88494a00b016421a8072a0071b243ae50018bbe3ffe25784f29ffb1a6c34a872d0e213fee449882e9ff30adc36d4ff7811212cc22b45498a921c1c2a145e38bc617843ae45dd8bba176c3ae4ff5895e13cc05e85c69fe715142a187330b893fb6044838f1fd91716256805f084a0e3420345c18b8a03442e04ff1837e177c25785c69fdf016407c843100e13fb623884ab08ad3fae28785110e1e0bc47f4c225043e00aa7f3c6c91fcb16643ae4fe38eaa210c7f0c8a7112d3f7e10382669fbb1c4c39f86151fb7221c430c89b10c13f663aa87eb10f6227a7ebc6c91fab16443ae4fd38e1e1c1c0e081c3062d3f462b985569f9f138427480d49f9b1c4c38d866d0ce219cc3658fcb8e7e3f263b18fc7910a3f1645388a49f871c4c38f87409f831c2c383866d0cce0b0411e4fbf8e263ef639087409f771424285802a9f73081c15c82449f6f15cc2ce8fb589fe15527d9c6b50afa11a239ec7130e79) (ReplayFast.packedGroup 6 0x216441d482d90b220b23dfc8590f7d219643d886e905721ec415484f90f62192381c8a70e05205e45388689023204440b434b909e0d2a3e9c84f0fa52136438884c8f9321c43e445fb912a17ea005c89500151f3e44a87ce8eab228c3aa489791421d5243ec8990ea9217644b8754900f227c3aa4773913a1d52381c87d0e0517ee42e85fa8697201c1a5400b8ee6002a3b7c76f0015130607080510981375e19681af05520d626e5c0552291357602e910c90131cbc3a447e7810e414a3f0c0fd2001115e0448456815f020c05740ab810602aa11ec05d0479091602e824484830174120423f80ba08fa121c05d0485099e04382668f37021c7ef440780be101a0a4c05b0291053e02d814e82a3016c0a8407780b201da054c0830151029e04180a6815b020c056414d80b605320a5c05b029501ce02c807282f302140bc4177810a05da0bec08502f9102602f84088817017c205440580be10123c3c395203d040e07c9004816f01747dc40719ef601c47f78103016e39bc6b38eeb1e12375c15581f901b204347928f7d1d26060c70c827105970bbc76540b78546429405b8e651b6e39b472c807b04da07e440440b7854601f416580b71ac6373c74880e3005e060c85f82791d860bbc78844c1a23a019205bc055035e01f4151805b065a07e4086825302921f8c3f087e7017a03444418895109e1e1c3cd87951b96038c05b84c11aba37c2260c0e300aa01f46f8802f04da060c0349137081e116426084ef1d613a3e02a90a300ca00bc1778dc29b970a8c6a78ef71a6d35761368e18859701f41518ee91aba3a3c6e5832d01c6060c017826d059542f613687b2a14b06ec81bc05b2149040e79c81031e393e9e305802a8fd70bbc76147b990f61faa081cfef00e2040c77f87b91d051f661778e608f7307e402a807f0546016c0d7832d04a61f8c3f087e71106225442787d90f361fbc3dc810d029205340e4903701c602dc861863301a2033c0d782a305921b4c134908f0db606047d385ab02c540de0e480bd021a010c0d782a30106353c6ca80e722aa02dc6c884a50b5636240b18539030204b405490c10ff5040e0388eff03f206ec151805b029200440818e8301de020c3ba8181206d41fe0778083206f02a4053807503e13f563b68fd49fdf01c47bcc05b021a3de27bec05b037605227bcd10902913dd63978744901309343f088950fde202277bc0dd04da060c70cc07f065a094c3f3884f0f2a1dd4000808e90130a8c07382c88f6740dc12647b184da09ac6e1477580fe06bc196916b02bd0fa603f87c90f8a21c444a87e50f6644e21d0d0bd0fc10b2e888824e80eb1db47eb407187421ec477b8f2b1cf23c6471b8055054201f40d681f900e23a9c073806f1bca09b40c1824d0fc21f9c44a884f0f361e5405b808f005a00dc7b8805900ea3fbc2148f7909363dd2038c1f9020a06b403e82a100aa40346f280dd04da09343f088950f3602dc03891531da901c6150807d03f209b412687e1112a1fbc3f188830fa21dd406e8055006a434c165800b042e0fa433a8f751efa10b403847b18f6239bc7758f091c461f7e03e81af065a0aac0fc82f704a61f8444a880922551ec603787b11e3a0a8c03f81f90fbe38146d381af065a037413682530fc61f9c441884f0fa21e543dc8e191c1a060c047800102bd386613681f922a6385401a82148fbf0bdc0fc807f00aa0a8c3ef8db704da43423efc2f703f201fc02a82a3065a45b23d8c2a300b23ba47328e191b9601fc0d7832d020a09b412787e7109e1ee40af818320fe3a3a3d2c6c9091504f60d7805505ee04f21d0c3a11ef509be08281ad01c601f43c187871126220c3d287b10fbe1f1c898815f049a076c195826f1f6e15cc7f1416580fa05921d0c3a11dfd42562d485ab21bd0e861d0909505ee392a84ac2ab00aa45bc6a48e6f1cda381403f81f903661f6c84a8e590fb2220c3f190b304d209321d0c3a121f63bfc17b91651c0943ee1d090fb074245bc77f5173870a0fa42948633092e45c6799840d80be10328b7c2ab00aa01f478e832d03f245b612987e311061f6484a43e3837e172a1d0cef71e5639e478c8d7d1c6e379402a82a100fa07e407181ad020a00bc136824d21a61f8c3f087e70c66220c44a884f0eea1e1c3cd87ef0f2a002c03480b70596024c1d083e309923dc47ba85c51ef143ee7328e6f1b6e39b402a82ab00f609b487d416582ca45ae3db8252a2d3171c2e491678a1a15b288bc6c3052d1ede88b87b6a2cb01f415582f71c4634fc70f8da701c60cb40fc826d206e094a407c84f101d202e1558055035e44ac84a87d91106202a777ceef22c70bdc71651618b462e6a8afc8930f61457603d80dd04f200d4047515b810a07148a6515981f60acc169515783760352874c1ff044d427607b909c8fdb43a41294799816e1b943cc88930fda0b328aac0eb093a02da3cfc79f016d403601d900c80df00ec02c806ea2a700fc8065151807e40fa8a7c03b207d1ed602a87b4a29b03fc25780d48fab1f54049514b90321e0a8a4c2a72129209644a8824a28f021c15880d4a16f02dc85b813ea28b0c441b2514380ba0acc06a513b835e01f489d51418182034c169513f91521d8289ec2f70f5544ee08282f721bd44e6129800702bd44de0178092a26b43843f1479d8f3a)) (q (ReplayFast.packedGroup 6 0x7e48a78f371bc9230e3bb8eff054e07e403f8055118635f469b832d035e020c12987e3219a1e9c88f813d092e34fc02d915691873bfc15381f900fe015402c900d1bca0cb40d782530fc643343d3911f027a125c6d381bb01aa0d044614df7835e06b471b477783023bfc01682b71e361ddc69b8fa51e651dde7c282b7054e07e403f80551e121ddc6f28df7065a00f412990cd223e129c6f5842b00e53c2615b82a703f201543bb8f091bdd1dde15b81810eee3e9614886aa9f0b06bc0d28ea69e6f0cb443682531b4e1f8c3d3813c9e670604797c043014d3c6e01682cf06e637743bb8d709e1301fc6f28df7065a06bc24f87ec9dd70dcc6eb82f3214a3bba774c5950eb93a4e003878300ca00040018774800f0cb4154915f21ce3a4c00382529d270cb40d7815e9cdf453c0164e2386be03526f8c2b5039645326b3c12d02220bc2699c6db1a63181435648a38a0a41ea3d9cf2507b51e5601781830981131625e90da86570b0c80d42cb8bfe1ab2016c02d1eb503d625c840480e33e942548fa0805b00b479c403984e23ee2016c02d1dfe00e40388e6d1b6e07e4136807f01ce1eca038cf1d034a01f407382a100aa07e403880011be209b40c18037049a43443f290cd224a0cac857911f0f2a058404a857701ce09b40fc82a1049a44943ca80951f7241fc26286b508d220ac40382ef1a6101c615081f91be2039c0c1826d1f6500e601c8f1c805b01c403780f51dd639bc7848d6706d23a4c69982cb005a3cda3b7c4ad080900b669980e1034a01f401688a300fa04143b7402d81e60a9c0fc8055005a00cc7978481015609a412688710fc6433431990e1223e171403583e71e651dbe15381f900aa01943c190b12156204c3b7813f22e642d2699c15311450b2e07081a50596228e8918e228f63193c20643eb85d21c42165c10500fa0fac01882ca87d70a9c0fc805500ca1e0c85890ab10261dbc09f90b5092e126c1c285290c6645c207ac06f00e203d47748e6d1ac60a8403e80e32246387c0d681050f623a443f5815300aa07d4851803111261e0c3c2800b092e42c48558385027e08bc29483eb0c66103478d487b81e6067c24180a881eb01bc038803901ea43ea264c7fd10b903d626480391dfe01c4860912301ea09260a98e4a81eb448c02181a501e603d44518269014e02ac0c08481221a03d40d280e703f2015414f807f020a3e1401980650f06092485890ab10261dbc43d90b5092e0e141c385290c6610346994f8585de3b5a451c0e701e607e402a829f00fe093443887e3219a18cc87087a7223e01940358497000200cc20783e709de120471f8f85114621ea88dc38d07ad444601483d8a21f408411344c980de01c401c84c921f735248918e0502a603d43ec44c980723bfc03890c1034a039c0fc8055224643ec0a98e49099244361778e1489930a7c03f826b0062093483f87e3219a438488f84c900d143ee17780f51dbd437e4099132a1b70b0c36d50bd871a103277bc2d9068500e677b80391dfe07e485e8df0a1a714f420650bd81c60a7c03f90bc9def3bdc75950d182be1edc1294ef78f6201c26e1c4bb11430e3420347b1837a228207ac0e3053e09ac7ef40399dfe07e403f90c1007236ec13680dd0f6500e607a80eb01ba34dc6f790811bce07e414f91530f62370c12680391ded03d60fc807f01ea34dc13687b29efb0bbc6ab40f581ea3df4861c03f20153df60fc8f7ca18301bc6c950bf870e0fba85dc4ad0819425e24280aaa12b1b0c14a5091838e40da7bec07f1efa1ecc1368dc2a0ff0a7c86d824ca0a71acc42c503d8d821d7280fc6c51fc9401682e859f0aa940061c683d89fdf03cc24080aa84df0e341ed4249820a054c0d2829f0f06457c0b0815f049209ba7efc1f70062093489a80649f7300d40fb8fb3811e443c1264f7d80fe09ac0fb87b29e5703f40f84f2587260e443884ef78fc61f4410a4ecb807a402a732c2a11c33037401a82791131229e07e84ec913f227c0a548a38a52102a18dc24d0fc643946e540719dfe01c4179831b1e5639bc4058f0886370c6c78e48a18086066c83f431b9dfe0c6c038489f8e6e0c5218dcf7b05e607e41508dcb0fae4334129832d1d050c4e1898709063522760db90948f670a7c3d9489b8552386244cc07b217d1f5603d87d4912b015484b477180ae1dc2449c1a72121150e2a185448eeb0aa43ba488b855644ea441c07b223521f62cb903c90f7069c89847db834e1f6a438c2a721a501a6028806880cb0144032406780a2019a30bc7150c2d057e03e815e845b0154116409380f6024a128c07f04a1093603f824c82c301f40b043ef80ae0fba047c07b011d0fb602b83ec87e3015c1f8416380fa058a118c055046108ce02a8232845f0154117414380a6050a09fc053027d05060298140888b0204222409180f6024204ac07b012921be2678fb28a3f1c5c28f45218e2e148228ec7170a39094e03f82528a371c5c28d424f80fe093a30cc7150c31184e38a86128c2b1c5430a486d80b642ea421c88b108521a6445886c907f222c41f47f991161fe2431c88b10c5216644d887c9053226c41447e991361fa23dec89b0f791f4644187d09027224c896476f91261dba402c81310091f0640987c08f5f204c3d7485790b2215a424c8591091210642c88409077) (ReplayFast.packedGroup 6 0x1ed6759815306ce38b232cc6590cbe1c423c2c10d02920bcc4058f7a8eef0924759442b8a9a172a1cbcea702a638da13ac32d04a61f944068dd705e640da09ece83005a3bfc15381f906da0dcc7758f4280733bfc016813d072e353c6b88d490eea10ac1538275034a07e402a832d00ee1f7c1298d3f0fc6439401c81f9054e04343bb805b092e03fc04182911e6d1dde06782b70292365c17986d3046510ae6b88d9108561dd61b38d7c807334dc0c180391ef909d602180491a6e09d46ab442b834a07e402a8077093a126c6ca8d890fbe34fc08681c90a7a052a1cbd0fd005909d60c1803882cb041417b889d02c904f60168eff054e07e488a8d4906da3cca058c399072e1c4203bc07f05520cb43f6406b805a01ac03b813d1ac603840588e90827b01dc035802d027a3a4406d914f1b9d04f603b802d01630dcc78840779d0601ac03b80d901c202c477f802d04ea36ec21581f9065a094c3f187a721ca04f43ba8da688570db46f2427580d601dc070802d085601ac03b80e11dfe02c4016877704ea3a9a3bbc1f9216609a412687e321ca372c17990a506e63bbc7a1442b86da0d9c74e43539e4a0f5a139c3790eb90766256840680ef01ac77f802d03b2352406b914f1b6e037c06d8e811cb2454c03b8e61085610d41388e7f1d0e18dc43841d980d600b413981d88657141429342918522425a139c27306ce0db4195434f869e036c0748dee869f36ec06f8eb08657377406d8e9c84e701bc13941d980d600b40ec832b21fa34dc06d8d4e865700b48a78d7d04eb0cb41a0899883b300b41b991151ae1042e1ba875c815b0dcc016406b805a01ac05683671e2103de27d8554815b01ac788806b1dfe02b40168e6d1e3206bc155913d1c3e03dc6e7810b05e60762085d0a50f2a3a4207bcf191cda06bc07b810a83b31fac0fa90a3214208b2085c3731d22130401887ea81ef03c40c090d51d8607d401890a30f0a1f3c02180a704d2085205ac2d705e102b6035802d21fa358a035ceff005a03dc0358275015a06940d182b5054e07e405a836d1b7600bc03287832156439c6e5825305e60c9c1b240b5815a0db407880830362069405a81a3056a0a9c0858eb500b6067c1958df109723adc7588ead0c7610643b890b4815b02b41b683671bba1e5474e40ad86da0a9c056878303f2439c12682690f121f241b38e9d01e2010c053818103b1067e02d81c701a902b607882b521460d9c8938ed080d703dc77f82a703f200b40cf8e79015a01ac1a7878321ce0d4c129434f9b6e058e017806480d703dc0cf802d1dfe02b46db82a703f201ac12682711cc20bbc73840ad9cf202b40d48e5902c61e0c8518e61033643520b1c2a703f242ac8738dcb069e094a056ce7902c6396473882a7227a3814056911d21461f62056c0f1054e01fc02a818121aa39847ef90a304d21e0c05680a72156204c00a90b50c660dd43bb8e81090a120c3ae4777892e126c24e8e7f21a63a120cfc0f71dfe00b40cf80f101f61ddc6f28ea71e860a9c0c1803905de3b523bbcf85054e07e4196806b04a5076e0e48148833f03dc77f802d033e1ddc0d78f8503b6379401780650f0642ac3bac7751b95076e0d78f85054e076c859406b854e01fc02a87e3219a4384872911f00ca01ac85a8497006600bc20783e70c66379c4508dea8eef00b477f80f70eee067a3d5c6c10d591dde3bb87ab0f6a37943ca8ea68f6b0a9c0fc832d04a61f8c8708065005e3a3c6ee47ab9ef60a9c0fc807f00aa0cb4749825303021f8c86690d521c2439488f90a300ca01ac85a84970066103c1f386331dae228476d477786e63d0c405877585e642922cfc6c11fc9067e6fb82a703f2067c71b832d1d26202c129818122c61f8c1b990e11c1a428c3ca8e1521aa369a0cfc2a70f560bdc7a1837306ea3a9c3ca8de5033e076e134828d1fbe3b520cfc043014e02ac0c0819f09821d7401984891ee103de77f802d01ee076c13ac3671ce1076e0ed827386ce35c20edc1db06da0a9c1b38273007209d21f4c00f20150c6e2ff862884eb4544768427383063a720edc06f06ce3772085c1a5035a383207bceff054e07e403f8055005a042c07b80f101f603fc6a48d7d1a9e34dc7c28d91065a060c1f490d104a6001c0ed8001219a1e3488f84c30121042e77f802d021639e46a4827310da3812139c2f7229e36dc13982a703f209c418d4273a2a239820b1c3731ce1042e77f82a703f201fc02a802d0b3e1ddc7c28e6f0f6a34ac6be8d4f065a1dd444d800707d2094c000810b04e609d43c681db0fca4334048857d215e447c42e900502c51ed615380390f6a454476a47b5854e00e43da886d22a23852737c2a703f2060c6a78ea7065a094c3f187a7027a21b470648c3856e0b4a3bbc2a703f24454799459f9dfe0a9c0fc807f00aa00b43bb8f091f0a230c6be8d371a9e0cb43da808307d2094c69f81db0fca433402d85cd215e447c0b184970a9a167c6ca81c9206603546c482b7094e365a461ceff1cde230a784ceff054e07e40168f091e6735f4775c32d04a61f944068eea9e131ddc77f900d118737943da886d1b4d1dde0168eff054e07e403f80550eee230c7c28f091afa34dc19680831e66094c14887e3219a1e9c88f813d092e34fc02d8f3781aa07246ca84a91e3734cc6cb4f09854e))) (q (q (ReplayFast.packedGroup 6 0x397606282690172020c04380851b660bbc72e827905a6399a6dac083010a09c41358db49b8337041368ec8a31f0b4c1c0518d8eda09a406280c301720b4c8c5c3650701462648688d70106021c042815d011a36c46da826b1b65256e13491548eeb020c0428775128f164c0f681a08eeb03141a280c70186005c042894712b616643ba837702521d743588901122a34de2bd8d36a2171dcc4b1c8891a7d251e4b186bd068a04a44a38d378e26225c3b9883b1a6d251e38989471f7b442c7de49638b0215f4094896c92b70d14389894512be3ef444489630ee615ec094895a92c7022404386bb12c5461e27d851ca30b02240428589230922063958880a0b7160c39581370a5e416c28e4e5f803e003c0964db18106021c0428db11cba09b472f51858a0e15b28c1c083010e0214149829906e646063ad81a08c8f191c388517f900e1dec376517d900e213c30945bd894216f28bdc2230531224617e88910e7945e606380c50112021c8bbcd330d552296452876292c701c44b151758d02248a8b8c72122e11de63bc88aaa2e70a3c169517185fa418c448c77f112113260ae84c9066145be2798490a2db16842ab516b811202148b35165810e02147398f13065a3d128b1c6cb0d55457e3be851ca2af007c0618148a2ab031405c82d29a9f353c3b94e7f9cfe146a39fc7130e7d453e15c8207047d45361599136a297011c055514996522c4c1d48b02841b08341078710a277211442985d2a27301fc14f87a0a26f07fc11f51358b9202f42785133855606dc864513183ea0852896c1c3067205da895c7230ec5449e2c884790eb944767a6841f1ebd443625d840aa2030ac416950fb895a13ba87ac2b10506434e1008266a1a3009c7d28fbb025943063428681193142e63598f08a16f19ec33f8677192942d634086191fb61cf2858c50f0a760e64388430180b60c026cac50d1b29428680d80d5010a0d0a84ec6ef212f1dec446507fa202155a37dc6c109dd0c0602f854885f30be437d8300a0db06b4082815ea067215c44b501b810e0aec06a500d9fee401636086a89fbf0afc11e4fb980a642da7d9c04d00553e9e0fb827104953e963038fa18e6a1c427c2c2d10d92027414b43a1853e0b241d0824a9efb034c060823f002601ca7bdc6e505993a3e2598e8e8283069c85c81409ee30ce43f34f4386b60b7c19e4f3786a23efc7e387649e670ad41b24f199e320e0a78dcfc50ec13c463a985a31dae3c443f6c34d0fd93c666f885ee9e231d4c8364f098be6185277fc4f90a393bbe320881710bd3b5e27c8ed69dd7174c76dc857115d3b5e87b851d106e22aa76ac76b0eb93b462c787e49d87163c2934eb78e361d0275ac50d0ad13ace08781769d631ef44294ead8a4e3a9e38586289d3b141c83d4e938a0e149a748c0f309e13a3e1ca840687bf39fc29043d587aa00541ef4e8781e602aa742c04708f63a0e1c783d69d031c343174e7f9076225a73cc7690eb939be2d08e6d8ae6174a730c44f02f5396641a88610c261bf428d455d8b52157270fc58b0e3617fc22785671c3e1a9a71dc7370a9538de39b83169c5b1db42f24e1f8d96166c3b04e158e1618ac314804d07220f5a706c59b20e938261e6862e9c0b0b646fbc25d068537be2cd85689bd71a0439e4801906e20026f3c5ff0d4d37963b681ed06fd375e1a6833e9b97162c22785669b7716346ca4db78f7e225a6cbc8530ba136560b785689b230f1c8234d898c0600aa6bec5a10ab135c641d8d63911e418a6abc8471a9f20dc28e4d3f8e36418a69bc8890a3a1be48314d2b899e1ad423548a18c06180401547b58a0e159a0f5c5750f6907960f581e501a9227612e86a89137097419e487184ba21b616c833c901f020403d84cf08d5203688c880b8fd6211a3f6c1cf06fd1fae44490628fcb1db43ae47d985aa0d4419a47b589f6156a3c2c2bb067243d23bbc0810946204a3bac59920b2035404181a08bdb162c2b645e7808e02a20d8c5e7035a06c22f3c5e71c0606d473d45e7836606bc0db8e08836306c40d78e3a8b7b0e2420d856f87de14f68a58068872f1814353435985461e844078358869f00ec05442cb8b7a14342b34291838204540bb42758d92124a129c5ed0eb2179a124c2b505a5046e08d82d902ed07360e0814882f714342c385b30acd04f608781b9032605da07ac38d0a7a03d2056c0df006e118c04940718d7e0b2a035c17702f604742b3402d805a3c7201cc2d301a613ba016c02d007201ac0708eb306e63d6a035c039005a01c40358d491cb2016406d909d1b6d01ae03880391dfe00b403580ad1ae200e406b8eca815b035c15381f921fa353c06d8d3700860a440568d3f224604346be832d04a61f944068dd705e6052406780d1039236543af8f1a815b43f43ef877480d701c401c802d069e01ac8a780e91b2101c60568f5a80d7353c8a7834e80733a0c09e803900d600b403887d90f6905960e585c880e300b40358eff007204f413a80711ef501de07f82d280e3059406780d1039a04347c281f900aa0cb403b880b05e605347d08f5b00e212947ca85390ade0dd41a085a50b5634cc621875b0bd105963c28f85072e092419682a703f201fc70681651d6909d609e806b1dfe00e413a81c90eed1f8e3068fa684eb0a9c0fc877704ea3dea3ecd1231eb5) (ReplayFast.packedGroup 6 0xf648c38f3508b2449c364848905423e546f684991181447e06680bb223d24ce08489330bb61db48f3c40f23cd47f680182d2a3cf02ec066903d09dd24ce02f8f9c8127042402f805923ce024c6c648c184f204d43ea4093a3da017c02c903b081e017402d804f003a00346a08d5f1b32367c2088d8523de0bbc6ac81f50eda17bc263875d0c420dcc1ec91871ad2116424486c901d60a8469c803504f2024c09ac8c1026a24ca8f9c781220547c636083d8898f007400684c6a3df007400685250b220f5a8f6c0591ae9479e20780cd0176479c27747ef8f9e1fba8f3c10923da479a1f3c2a103ea09e4049c7d501260f9c3c890e5045d47b636085dca30f25bc8f686909ac309c46b0511f88fe13ba853c575230d3c6e00e800d07b61b141eb44c787b60f5c36284c69df31cf478d88849cfb032405d805f03e206040cd8e651bd9360e02f805d1df907f67cc84231f3d0426084891083f707f40fd87028f43103c8ec41098b9a042226ac4131b05042626a840f019a02ec27981088cdf17f4315463d8b2a131a2ebc70b0e0a151a263c019001a3f940964109898e01646cc41078d361a642fe862e80170a84027911f0f42475c005909f0c7a18e40838109045a1c0c85388850e7a233a26ac66f0ce61354263840f1cfa440c44788570bae17442bf82ef1df147ae04088929edf0aac89e4ef9819a02ec02d84f31c9a3b840a981a70062130273ed1e3124d38f602e8f010542016c72680c90176054c75c81f10302066c70c8df892df1ccc8f5466f898e103c06680bb00be19bc2798f988cdf106c263840f019a02ec2798fa88cd719bc382866a89ab131c20780cd01761352445ce2f02a63a7a26ac4f31ebd131e02f896f1ea6131c06680c90b9247ca263d1fd083e25bc26384cb09aa134c207852923de47c406480bb00be017402d801d001a07c40c9819d06ee0da4902875d0d820f6471e8ef91ede222c73e52058eba1b144b243eb8c3e0faa901c71b0ec1480622786a682830bdc1558140a3ff158c2e351fd80be25bc8fcc0591b19261636480a5092925be26991e3082e10444c29103110e20d48fc896f23f715ec29051f9a3f2478c26984cb12ca104420c840f00b236141e6869aa3f3105c20c80591b3d46462c4875c8adf1cac27c91910a3d002600480030add429e0998131214d47de3c1881907d91cc6398832386461d1a8fac6c70eb9231e8f888c6a3e7017c02c8d9d08323e728f8c05f00b6106472381531d5d231e46391ef89a623328f6c72f23d53a3670b8d5902a63a328f5c05f00b647a62828546a3c70c948f151e780b236728f2c05b00be47928f1d1e31ec547962a48902a3c70334064805f00b617242e3872f0a1a151a750c1531d4121464289056a3c316343ae4e9b82a63a6a8efc8bb120604dc4754e818d8e088c74082f0a3bb017402d82d70631476e2fe866c90a320f442851d9819a02ec27951d7854222523b8c771045d4756385870f0421474e0fa82ad045d474601d91baa39f409c20351cd8976101a8e5c28705a5451615f9144a3930e3c22b45618ac241f28e3c20b0479050e0d681050285471602981b50f41470e1b4833ca3830a9c11951bf832e3aca8dec58b088e0b2a8ddc0ed00e546e62f283011f9d46de0d0810f20f907960f291aaa36b221c4308612a3671c7439e51b18a0a46be39b8710a3531ae48d450bb887a42ec22051ad807a42128d5c5930bd546a61d486850c25469e0de901a9daf15ec76b51a58342010c05551a3889e124a720c5fd1c813a0e3158629009a3a0a8d0c7370a81467e2b985a10aa9467636480a5052d466e1dc83cb0055466602380ae9a6302240438d30a32f0df48cac2c50ddd21de43188768e8f1dac3a34fcb9f9623ca8c9c7130afe256a8c8c833231b20f429751898b063bfa8c1c5910eda40f2720c68b0c5136a6315870d05e1369604480850b1a15aa230c4611b52116c6d2446188ba11847204795834a1e528bdc0c7017213ca8b2d0330ba53f2e3ba9165018a030c1b24fbd85a60e0a764c4e30bdd39ae3898fbc9cc73f143b14e5f8b02256a700c599092137ae36d86ae9bab1b2c3b14dc190b236ce443910291db022404380708eeb0c94495877511e623b447449018eaa201487748ed91da248c4a389010e421c4c6d986b10d92235c1a38e5f230a370442c891b110e37aa6e0c5850af225726d9c083010e0bbc14c49478106021c363917a920b020c043911692030bbc8c147758eea23ca47dc083010a251a3bac3251256020c04380850eea240448288d71cbe46142ca890d11f605740468db287d302e41f44db58e260d447e54905818a09a405c82d3120936c63aa87c1031d24164808759018a030c482918a92b71fac3b9490581060da4482832d1baa0bbc6e049059b6a0bbc6d84901a2ae0c94495826912b60dcc1b48901120a36d472e8db0920b0314010823d010e02147008e631cd60bdc47649018eea3b24044808511ae23b445f815d121a05ec2b6856b230a241427b859b20b624026eac27104d63752764c0c3017207c24adc32512561dd48c6895b04d2031405c8e5d05a6399c0448087018e03148c48ec90d8245da764c8dd02ba2572733c0c701860224042916b0b9215aa72ec089001e021c0108e6692b709a4044800f010e008472e895b1b6a36c4733c071044d)) (q (ReplayFast.packedGroup 6 0x1c7c4ad4d97908a365a916c6b32459492e8af9102a493139406a52478a1e00aa922c6f70e79490e1cf8984a483146c91fc83b10cd48f67f181ea90171c6c4059224a41319ec9139209115546ce33d91b2a4771c2c3828540a4730f0c72052378d9a19ec8415235862e48ce0e0811502f148c607e84f2a45f1a04377522d8d023702915c39f0a3536de6db8190a453134c3a152278e461b343b0505b8b52416a668c5a10b463342912c4fb233d488e01582e7244314443884fb99f7207f267ec5a919f938ee28881451c75487e2d091f2a43b0abc3ea511da23a35d290dc1b9070148666b88520a42f314485c8c4ea42b0b4414d44f589ea440a3c0c78120c5484e2d185d2a423138c2f2520f9f8a481a906c4e524170f1424a52099112440a903c6cd225547be0dc80d4a36f1acc3aa5135910e1cf279bc593236d387e3938f3691331b0470f40dd81ba226269ac6751a6922d633b88b4809f1c8c0274f7b81d63dea899c055226542de2579134a0ef1c7c85b4ef9897e41da6b1c3471df123063618d62826b106c09a44c7898e23028d1c58b2345430633b90c0a0b713e482d455d89fe15726bec5731af9203e35a880e910700bc44145d58ae617528e0c58d23dd0c0e2c491c0841308241814df9838a37e237dc1c50df526162cc8984a40b06ec0a55145838e451285cc675217147fe2bd8efe9b2b16346ca41cd822a07326f3c6bf1bcd15860e28560a3fb1da4404487b808621ea3cdc2b90f3547e61ec8526801318ec00451ef82de15aa8f6c16f0ad21c3c1a151eb8eb61d5c2f251e7897a479615e80d4a3b3133c2e851d78efa3f0a8e6c6c30d7e24ea8e2c1ed235547060b78f4ca37707fc11e51b585be0c528c3cfc5104d0c0e1818240a27b07fc12051398d66184a898c5ff0d7e18aa893c70f06311dc616c833e801300243b8512583f247027cac5751f2942de27c85309f2b160c2c08a7e9a4b1a0c7ca467d8d0619f43438d24a0ef10642ed503b8e6a17f43335033962219ec5864fc793da19ec4f44fb9821240ea0fecd9f021304240fe4f9f96163e563438b529f170eb41d58b009f0f19d4341868119353dfe64b90b71925158608e8560807700ec21a91ba869f03b41a74f6f8402089a7a6c5070ad13c6e0e28eb29df315e483b4eef8e223c9475cc60900553abe38d8ef89cfb0e343b74e3d86860d92708c64f239937e625a91fe9b071b04305844d0d4d0c1608683050291358e12e82949a6b17cc85c86cd1ddd08b60fa822d12eb08643e787d69267011c05348c78d72184a45ac71d0be646d439e48b38d723f72449c7910fa2085a0cac195015121062ba84fb0a351e8635986ec8f071d847e390628eef07d48eb4743a066176237dc56302f1092e12591252271145e28b87108c7f0d348f9463d84f218f43c887d1226118f613c808e8bb7176c20f84211f35176e7c384231f1514b60d98f6e89db162c24844d58e3e14b44208d6287cf0a943bb43e58512029a0a0c05f00ba1ccc3364135882e1352049c1f50459013e366863e80171df4881400180020064006800b00021d6c207804f019a02ec27687590c79013e000809300be013c09a81411f323abc2e789108283013c09a859b0602016c2ed84191266393209ac0c9017606740f8404f80320034005c5930b1e04b2000c0930b360c0402e805b00b2050402788c7000204d42528d691b3235046af80eb054214ac45982ef238a356484f81f5045a0bdc6bf8e2d06d2176a000c8c70002017c6c1859b00b63e6479a8e47093a0a841778edd1c5a39f475785cf116a224a000c8c70b360c0402e805b094a042420d84191e02393469a8f3b05de06d429580e300023b84459806303ea38f48eb85e507ca1d0c005404f8282024c20780cd0176016c0278eb91e361e8437d84150f0625d47128e4301c6447c17785e31c2e13bc708803108b212040d583e71b5525d60498df90df51e0e02e89751df51bee02f805d1dfa017c02d8e470282017c79a8eb90f42103c06680bb00be1e0c0a98eaf0df6178a3c1c2a11d72038c04981b51e361e842cd913d00be3ddc3b683690bd10006252804f036a14ac45980e30542204c7dc87830002019278dc05f0126166c180805b1ea624cc7174eb98126017c02c8d8d00b635046fcc52b1bdb166c8f24975a23e1f92499c52b1205222e15691ea8283024c02c81411aea231c20780cd0176017c2798f53118e166c180840f00b610547178f4d0a56447c2f1888b1189231e02f91ed1ea610647af414181260dd40a048c19f1210847cf44c7882a106c7c941418b360dcc2f4840f23b20d9c26381410bb7166c180805b00b2354c6cc8d410b9e14ac4ba4141894a166c180805d00b6013c20c8eb91e0239347bf80e102a614ac4598140898f103c8ec805f026a231c7cc413580be47e2084c41908363ea2049c40f0212024c3b684c7083210542ed813511823d7c1b985ee9183103c20c84150bb61db406680cb017647f427745dba3de3e442ed8f8c826b024c26381090eda479c20d84150832103c02e805b009e00740068fa91e023e347af8e4d1e761d7417780e30c423c6c77083d9230e00c422c86c9091237e413c813507cd131e08480930eda24cc6c1805f03fa103c02d804f003a00347a98e471f32107c0728f8923de0bbc2f78edd0062131c3ae862106e6) (q (ReplayFast.packedGroup 6 0x4ef61b48770a7770e3c01553b98736115a9dbc319062a071c0a55309a7564e5c984534b817a4d2a2a8c7ff10fe154419853b5857e08fa9d9d2d50ad94ec625c84068fb73afc6cf8f3f1ca61f6c78253af8e2637029d6c2d7113d4eae16b91aea7530d14877489f913e0c4a209c4131b194e9e7b1875f1ecd4e960b48568a7472c0c76b8b08a743047c7f4539f8e6a3fbc388539d871a4e2a9cdc31902321c429ccc417084635ba9cbc73724414e5631586010c064e4e08f802aa7170b6c16e802a9fdf0b849c54047808e3fba9c8c0d1080d4e3e2869374a71b3ec47c1875f1f594e2e171802a8003000447a5389858208fa7e4c71b1f911e0e38d8782a70f1be428d537d8b4633e2668ccd126f94e160b6856ca7071cdc28882e30e214e0657085a115c534862cd8eae9a2f088c14d47678ece44ac68b85a11a414dfe0528e00a6fb334c2d48cd693ff27fc50285a914014dee39c8710a6f330ac2d48c2c9cf3164c73c41118222044c388534f8e364d3a9bbc59904e940ce8198b0ea6eb16342b35373822e151a9b8c57724ad4dbe28a8568a6db1ad439f4e5f8e26397a711c35d1c454dae0b38340a6d31b0c9b3c5930fc94d9604c82d1052d4d8e12e822305b221b4178836711814d863998668a6bf151c0ed8540a4cb10fc932900aa6bb05bc2b6535b88fe17ba694c38d081119e633c8d28a6b31a143408b0ea0ab16a482a5357826e38ba9aac7350cd1415627f9054a6930eb49a453538eda07b42c985eea083410476c5303a60621729a8c72521fe1d829a7c7250e4e2fd29a6c32506fd41fe39285a909fe41fc3b0534b8182172a9a4c3ab18d14d1e2cd856ea68b110c2ad53438e661c4475cc6071d714d0695a802aa67f05bc19f50eba1d6199a99ec5a917394cee2ba84fb267316a46eb5337809a0f640148226a1ff43fc297533589f6375e4438885108a3f146eb8556a1bf03a486f47818e361e027edcfdb0c294cce2bd8b2492c743dc4b188aaa31b463444253318a1e181c950532f8a1e3e92996d23f1081092e14f824aa65719dc5a44e63875a0eac63348739cc621ca994c79f109a16c2993c86321714c9638b90d8a6471dac990c32510113bae7758764a27715cc89d8fb6a63f1be47e84743899e1d0a98ec21305e133de2d085a319ed45862d0916093ff16842d189fea63715ec2b98cdc90b715ec2b98cd88f5f1ebc42d531990ee1bc298bc3f30739492626e9248a62b3c941ec483f89fe167441f9118a62702c42065311a47e1862987c2c1238d4c3606085c89f933f24831530b9076223c69f480d8e3e2032915c57509f648ac31753098a1e3fa2983c1190299214642885d0a60b034427852b9a5723eda83ac50f07ea0e72191c72f0645211e28787108fd716842bd871b0fd6211c455916d20ea056c1a68770a60741742ab53018ed64bfe192874ca5fb419c42052fb8b46489a97cc4ff0b3a415a183c30706794bde1e5862ca5eb07fc33652f38eae0e0a89fc859227d4bc61d39044a5df4b0c84b91b2a5db12fc2cd85d0a5d717f493452e9858208f2973c5fd0c5949a61fe9268a5cb166c90152e1a51a4b82824d04920c54b8e009802907ad4b86970857d0ae6327a970cca10aee335a7d0c5fd1f414b7e62d857d18dd45b627d916ca5bb1c9c3b1400b8016147a96dd0a51fe54b662bd85751a1d4b5e257844709154b5625a85c8a2df020c04480b9018e45ba969c4f9250d4b46965833c99bf15cc66f495b8e26256a84cc2b121314b3e19f8341010e4b2a966c085010e0d02965c2e505ce00aa964c49301e613ca5f7c71f0e422fba963c2e50c061c426cbc59d1b2e3eda92ac5a324aa480a962d09d22054b0e366867b0dd94b0625d8404a4731b1491c4e4f899e393a95fc5a31d5d496627f925888d7133c046846aa57b00ac1728eeea577168c83c516583aa459241fc847107e415a95cc83f108d4ade0a4854aa4a3168492852b58e6a182438852b3808603c405352b18b52168468052afa55e343c2bc8ab2a55f15cc2bf8aaa879f165405083cf09294ab626585d0a55715cc5114cfb8b5233ea954c70d06794a9e8829062a54b16242838527071e012c1ec510b8e26442a951c25905314a863998710a53f4a7c544857d15654a7e2c2857f19894a6e94d857d0afe2a0a94ec58514494a6e65f858515594a662d08847115635f46ebd07502b6375a547d2990ae615e4547529999ae15fc5465297a092440a94ac6bb10b14a462c19290a4bf497c39e52938d720eb494352918aea15ec551528f875a3962946c5750b0215ec65a528b8b461d8240bc817110943ce2f9871d21e53626318862b07a23622944c7350631468628691a0a50f1c5c73f52858e660ff42a05283808a02ba8f6c58d23d94a0616f835b067d49fe27b851ca4fb3f6413f446d811a225c416846ca4f749ec93e8a7b0afa2a3a93ec57f0b0a328293dc5810af6160c5405279808a02a2654ca970b0a32a293bc4ab0bc949d61628296a4e703cc0545271918e3f6e7ed9102a4df39646d9526d82b63ad2935c51502ea15a2934c7330ccd499e2d19164a4cb10dc020843ea4c70cf40e18178a047408c30a526181460a5a92fc887108a3eda92ec7330ce1496e0ae8a72a4b316a42aa52578e4a16a486c52559db61742929c6810d0a29da928c5a319e5493e09e85e8a49b) (ReplayFast.packedGroup 6 0x36346c980570942001c6a5417f80b602140bf81791e860d6c16f820d1e4a4f5a003c5cd02b6069494081dd0f86204c14e80071aca083413383a18d861f92003c007054e35fc8a28d5e80d7070c19c806a849f12d48e4424b8eda163c2f441df8a9a05e20c3c5bd102206040c18187081e515c0e7876d0b1e17342f484af039606244bc83270eba0d741ad83832246058c087912d02f21bec0bd8e7d00ca036c6a08d8d1b2635a46b28053034e1284136824b03e607e411e8d5e80cb448c127802f01b60e8403281df0f1602cc0d387f31c4a388413682c88743054c7128e2105de0e8470b424f805e448c06d87c70f9643843f9806502a63884712826d053e0b220b1d12301b6173470388cf00a6069c0ef87c70f8a1f0c87090cd02c6351c1278d450d421a7c6a483e71a99093e136829f049d392e10687e69c0744a416449798b1e1db40e785e903023c6ca2b8187081e036c40881830b7a12bc0c485cd0706448c4678e07034e077c3e390e102c6352a4a5c365017e13ba467cd4b02a6381a2dec1cf0eda163c2f4876d039e163ca2b8187081e12bc0c48380833f06a470141898eba11fc4a04187a8ae060c0c08811039e1db42c785cd0bd212bc7688123030e0dfc1c0831f01fe06240ed90e283130714759945110da032c8e541878246515c768847f0d62163c3b681cf0bd212bc0c38189030620442e6819f223e25041c183250b7a233a4a0c0ff09dd233e89190e28b7b0d342cd8181011602148968df1070651541778292833f163c3b681cf0bd2072c1a6812328ae3b4423f86b1095e166c0c381890302204421784e9084a25040428eb302f21bec1ae835b1c4605ec0cf89691fc201742de88cf129604dc4bc4969864a40e22dec0db1a82391c70d8e531c9600bc2de4941839e1db42f481830b9a519487181cb0eda016c84d814920720e0ca0a8df1051e25a40468940a8cb1db40e785e9069a1ac42cd818703123f82a2acfe128a9518e1558812a8c3109473e545f871212841f74067805e019a871c0db1a96381c01781a702a6438c0ef545d8d6e1acc5c1545b817a0344277545982320542a2bc1cf0eda163c2f75455970e0234634545385aa0cc2a28d14710d9513e0e28176a89b07240a74799854a1e621d0c1f704d60e82408c1cf0eda163c84085ee8f2f20443cb51bb94e2168453742b9840e0ae411e41c1a37600fc05f900a822b04540e0440d89660e54206544b809243a2a24c4a9093e1742a04c6bf28110bfe029805505fd511e22785eca88b1b3c2d28760a88704340a642c18582090aa20c1c7029d49de2da92770acd50fe711886d228e0df2a1ec73307fa19c2736c59d1cd9136e24c84daa8771da47ba474b8e5e1d2aa1cc5830a4150de27c924aa86b1c5439f86f7204550ce25a8456a86316c40b090a9109550be366867b1b6950b63608ed4a8571b34784941b10c2465e1a68875232d50a6626835117f94dde84192c5069a4ddaa13c595092950961b1837aa8470d341148314a84311542b3541f836e0d54a09541d8a22151aa0dd20721ae42e2a0cc6630879505e1a388589b831c4c1a385851b81505618f80b4a82703ac24e90929d2301346ec447588ea3a42a08c8531152174437087609007200c2ab53f9a7f234fa31ac63b0c6a3d5a3bcc7270ef241aaa07c1b902ed1e76028879ca81b12841c483ec81eb109407a420f84ce083c353540b86e21d72a04c5ff0d513d362c48f4ca80f054c70b54058c0a22722dec6370b79427e392877921ed231646291e28467427c1194ea18afa21626bbce311d4235daa01c4430d4d42b685683eea3b315f48ec50e3a1c6019aa00c4151f1d25ce48885a30b4225ca462c5a311894a9e2bd92a6a66b168499a5097a12e1cf29ffc05d00b61c3438283189ab7356c31d8d6ea7fb457c39e53fb8b0241129fcc887106a41129bbc2c506f94aa644e825d25512276361889ca6df0f1c74952118b22484269ac7231a693dee1528f7aa6bb02949bb52918b1a4d728e2c76d23892a3e9488a8e9c131b1470451a38d82468a407c57d101d48862c39220a40b16349b7421d8d8e0872749c5891d25434608692048c7b00a4868448f81b218f21acc1a906b11236247875b09194fde0328003045d4a5638a9294a7eb174476d8764a7e70b4416780d4a7e315dc3b953ef8096410c09653ed8e3e1cf2978c58125e14fae02583d6a1db03f487653e98cf64db290ac5a120d5026604c9214a7cf1aa43cd8670a7cb4f2416944c7810602242494413898e36142098d9ea7c73a3c0ec848a9b3b3eb47ce841b1b394e5e7f79396a7c318041df8628a7b716349ed53df8e1a1c1418b53dd8cc21c429edd3750ada0b2c0e280d4a5bf4b7c2bd858118c14f6639a866c843b180c10e862aa6fb0b8c83e4d0fa5624df468753d7805605ac96753d58a1e0e72423c737108d4eee16b8fa4a44316cc75a4d978ae6365a79ec73324413c2e042808706853b1683e81a09bb302249dd4dd183960cfa6e2cdc51e1637641388ecc9b8b371413582791ba137166e2826d1d893b8e7718dfb04f23cf29e9cfef235d459e8b3856b27a312bc2e453cf8af617629e6c59b1d694f2e33593610f0d4dbe0b6936ea35f14348d753c985620adc35453c79d06379a9e2c2b104cd4f0e1778f64a7830d3484141c18382052a9dfc04d0c51))))) (q (q (q (ReplayFast.packedGroup 6 0x9b47634f7f9efe43047c38c9ca72f1b6c25b86aca2971124843c6c1072d3df623d914a8fa707fc7d9478b89de51dc27986c90fc9085e15c9087053101a60fa803100d2085c3e9878a8417082c11f40418082402a039c0731efa4e5a3cec2b10f3942fe24d8411217d51e62ff862e9c230e34708547789de164427954758d860a6a9eec6050e21199632e86650e21196e32d93dca8e712cc3575471894e18ec1f7546f8c0a1a94334479d85060b4a072c0e50f3951b620c8068a19310b432b8f7d080d0aa603f82a921913ece7928fb2a8d707240a55469817e030436d406981ca01a271ec2c31c79191e32686469c23109c7084415882a361420c8f8c882b104420a8d98a8cf07fc05a546585e2515e024812c8ecf1d8c38d8766a8ab11dc085544f828e1cdc2a253a58b1a4e92a03c59909154e5e00a8406a6e701341ee44db88b6136a9b0c34303860cf271ec70d0d4638f298fc2131181355e27d8d570aa94c662bd857f143d4b3e2e38e6701a93a0e20c84111b0d157e74183d4849f11dc2af824e994b160c2c28ca4a4bb14149504e5f8e3e397a3a1c57d0e8548be26785d8a25b23b489651cb8d8a472a753c3c71d4e3b0a8e5c595079a131a8bec3c7065545d68ba895f0ae625728bac5770afa25ea73fc6b91cfd44b648d917522594516361875c9d331b0c69846678e121c343334e279d32054c71340dd805e03722edc6730836176a896c92b0ce61cc4888512989fe155a88fc6c522de0f0c26351119dee3f2a6f5c0c7018a02240438dea830f208c0c34ef7810e021477b4d898d8a3622880c70905e143fe74781d9092143b63628628a1cf161442c50e3804e144c2f6944f0acd42d654b857b156542a62bf857b1521428e0158175259d425e1b8877094c315f42c28a60a0db097446080f1853203c4054504ba05201246a8502f869215fc42c4fe18d6648ba7d3d15107053d6e16186a89d2b12dc86d4e7d8d661cfa717c6b321693886349843e9c3307b42f4481984ba3d0a40ac8191029385e24085e69c0f17cc8be4e03839617a23ccc0eb0f3137469b0925d07fa1a6a6b2c72706a20d1c4524d618d86355630286a89aa3097413282269a9b1654a164d49a6e64d7a6a3c1110055351618a8319038e4e6c8d8814a9a8317b478d85669a7b396489a430d8e2219c4105830c9a77004c888430d857e0c3411e4979808602ba4a0c2bf005208f246dc2db05e1236636382230cdd22de363862a902716541e6852690234e5c01547f3a63218623f7c44f23811f2e25e84b5072d1f260e28dd08f8f14349dc47c58b32164c2c68cb4842b014410a429f81c6039c0758d50842b014c02b8d3c83ef038c14f81f7006209ac16487ef04291f0e07280e11d291e9e17583428f27380c851478d8b42480a3c4c71f0b3a412a3b0c72521fe1d9234fc5870b2605e22dec58f07cf012c293425186a20b5419741e18d8a18c20edc6750d9a1c8c82641a3810e0af48764009894e00220c3c1a901d21e8a0b1c4ad081504fe2d08fc520ba4c7c3b040db8bca03f42f440b38e2e160c42c408f800e2d4c5ac867516ad019e84b86f0800f001c5a8867b169d001e33b868116a9000e0948811000e000c07a81870b9a019c134813f01b600d4047878d0f26439c3e481dd034602cc0d481a5034e233c75983271f4e388419c8e3880cf2044003800301ea019c09f40f59aea054c71740678b9a036c4088187039e1db42c785ef0bd2001c00180f5006a076c13880ff02c6019c0a991011ac9019e03391011a75019e717836700d238e43c481a900cd076e06d88d911b6023c6f887930f9207740d481a71c7103d60018007030e204407a417f85de0e0a0b1c1cf1022001c001876d0b1e17bc2f4818702c603d209fc2ef027d058e20784af031103d6032876d039e17341c182ef01ea04fea038d5881eb036c8ae8e190f2602cc033c7c903b9019671281531ad1000e7688129027e019c0bf85cd030e036c0f087c50f1e42a400381cf0eda163c2f785e9095e20440c483830702076c193835b05de000c8ae8e2520da058c19c806501e9000e19390a901b6000c3c2816320da385a001c32707ce1e3c866808f000600bc1288d54884b008c1ec41db8b1e1db42f485ef095e06241c083830a463c6c2b681da87cf022c6e241db88fe12bc27780bf03964d2c1b2830b0a8d04fe03381cf0eda163c2f785e9095e148c045805f071a40bc2e28e7d0b7616cc09f88fb03b6068209fc13f00ce0e340e7876d0b1e17bc2f484af205e148c2e2804b01b6061c2e681e10f8a1e3c017809108b20f642fe871100be22dc9c5413f830e04fc47d88b6827f163c3b681cf0bd217bc0338e7d0b6616ec29485c5071a12bc817805f0b9a061c06d81e10f8e1e9c00385231022076c6a08d4b034e041409f41db8096043c95e907c80cf05fc2e6818701b607843e390e1039e1db42c785ef1022103c1e3842f084a019c2e681e10f8e20744d5840f1b3e269c33a8d8d28be364a0bfc58f0eda073c2f485ef1fda061c04585630342261a003c58f0a46061c408800681eb00d48ae8d61011d001e0e7876d0bde17a408681c9029616cc7f6852903b61cdc07a84af0096036c03d85cd02fe001c017831f1ea60e0c7ad83e71ce606940ee43e78f8e1f1440e878f012211644a0840f281908361068266800f) (ReplayFast.packedGroup 6 0xaf436d487390e61bb2a42c6cd054d4b6e2f292db0bd1520e2fe92a0a903151c086935ea8ff090c15f833ca0af168c82b547d84ca0842105c31706320afc1055479856a0b4c05e8f32a41f0c8405a450b864a142a758cd631d6239b2285c2f10e121d221c9d20f10bd0c1635f85090a163fa4291947883931414293804b07b2009c1c9838d0a82151c0e48149060a46c2984c2d7261151b635f94788f2f0d445be43b18b36489a048c03707621e5c04854318be21bdc6ea86a89cc74a8c38594468753398c63a83a9194d4ab62be92aca81b054c69c44c182a6069c26050b58bfe4a8c36294792346011414490b4a69b1dac9a642c18ca20b029d4c3c303c14e761a4834716f94e2602f939c87bf1c5c1ef4f8b82ee05f40e285669c7f118471f43a79f160e9c58d537f816210129bec013004a04b28a4c02500524b8c6c483da874f45247c583a716154d06092811f1d714cee02587b29f173e2c8a453399fee10e497bc4ab08ad47dea36849b23ed4bc602181a08a7b14f4a0652478226491a96ac4ad0a914a363618ed4a4fb0b5c9dd9340a4e722841118150a403043c0bc51db808649ca8acc10f037205e289dc0ef1eff010c054467d8a2a144c7f446799efe19f433c86850cfe348a33cc67d0cf2349a866c6c1240119e6307867d0cf142b60148267057a360a842c60d2545158619c8560a0ef009400882269fff00fc8424f77868e256a74fc8a10c5937be361825d0531376e26786ec9ba71ad46e04dc7875a231a6c8c5fd0d164bda67ac7590929335e024941499a70b5c1788e37044205140154a098df221fa502d10302aa1eb44474a018b0a1ad43b9432d9e923c541968e7693f30ff48ed497b85ae0c7c1be837f22b20c5243fc5831a9d21de1fe85489097160c53747c597722ebc2678b9084db167489d426b84da376c6e3826b1ba51ede3ab837c8cc332ec35c8d128bf733d42d18d0a8b5f33dc68645ad85be4df2295d0310b911296383870f062d11b69c486a88717105420f8d8c85f318142ff8690854f1acc33a85f30dda21dc309424d81fe3ffa0fdc0f51d3d07761a486bd08d9055e1a486bd011a161493e41518d8e18ba09dc7050e0e364209cc4ff267104c6094947d0e661c24383948102764b542d787070e121ccca3e948102764b5438c84f91a7e22147e2883d026241ac2978351054d04c6a408d3f110a20f444384f90e0e1c2439a873328fa04c409d92d502721c4c38c86330b3616b490293a502a2055c1a881dd0cc2093417b82f503f641dc43f838b05f2103c1f785fb10350be660a8e530d0e3142126c9d3026e386a0eec59b02ae1d7ca3e83510e6604ec90287350e0e4e940a894810e124b544e981371ca9055e09d858d0e0e15a40ad8567290234fc44287f50e121ccca3e813125aa077409c87051f921b2c126815704520be4153c13713a5055e9e59239184616040ab424d9f921b2c69f88870ffe0b5419a824728110776626851f141104eea4081310e6a1c240ee8d090b5234fc3c0813b28510776399947d094a04e4a4089110e0a07742ba928d12f61b1487683bd274218aa0eec70502af4fe41cf86bf0c5104e6a40947d02ae2cf438387090e664b542c686732206221c3ff947d15ee0e9409c8acc82af1ccc2a685c10ce6440c442883d0caa1c6427f85a90f0214bc17b8f028277338499d8d08827319cc8818887106a5204098947d02720b541a8851f22e247cc29585a91412194c34586c71eee3d4c1b5875d0b1a1f1466b92f1190104e63399103110a3f144438845106a52040988707185e31343458c1525e2281444c8c2282673c1417b8e52826304c4443871920c504c6a3e81810e261ccc38c87ff106a055c0ee89f905aa0d4409884f91a7e45c43c08fc910fe221409d81390b5217dc3fa82fb055a520c12890ef049a1edc0b04131a8fa27e4399815703ba1ffc650873328fa0d4416a81810e32280469f91710f023f244428133026212a42d887f52862212c17d8335219a07e60fc82a70499328641a90a6940b13e46218c230b5215d44208555073e110c9ae49f98e6651f40ee88350e121c1c4fc8a0528f61ccc384870725aa4dfc6114a05a5aa30ea4fcc733166634fca3e89f90b522cf24fcc4f9110a20f438c87090a5e04dc50289d30aea375a0eec71919a627e40ee8cd693f3334c384870725aa16be61789f90a3f0d4416a813722e1055ea3e873328fe055c650937f094b334c66b871903bb34fc442883d20aa27e20abd47f106a1ffca3e87072902520c94a857102ae077461183a52519077641a948129064a540ab85710ffe51f4382870703ba2bdc1d2d3a906a2056c6f7878083bb15d4621825106a2091c7e486cb2009055e2ba87330e121c1c96a84f928fa060438c86330a3e0eac1d28a051a7e223c3d68885107a13e409b815702aa41dc29780e1094a16bc85681dca9071d4c77f54818e662ccaa3fc8350e662ccca3d8b26a32b1b0c6b082950d964652a3ec73515c54dfe36087330e0e511c6e5816926fd51ee27c851b875a160428d52d59b764b54948537f8f96172296ac7c925a94b66361825d0d594a8e22787aaa183086c95150b5814e03cc8274f87a16a160c2bf8ce699bf4b6466f8ce69e1b1d643ab848b092603cc0534ecf8d924dfa763c70d0e0a0c52136c26d1e1a09c4767426d84f2)) (q (ReplayFast.packedGroup 6 0x640068e7902592d6e6a8886c9487163c2f24a318af2505a418c63b1c8d206e866870b1b9520562f986750c252046387830f0fa709941a14799868a0d1c5204417882e366ca008f9a8ccf1c34384870f0cda4c3c333478f868a0d1c518420d8d4e1ab415e820c882f3be420b8d8e8dd72d6c1a48a428c971a3c1e387450eae1d6475645ada58e488a26dc60303fe18aa208caa30b522a6a1d9c6e10dd63d021c3c08523dd0c3624f879885171db42f441c183824d647cf8b5083832d646928b1080c301847ff40ad8636354201bc463006e10441c390bf102a0eca04ac5ad067a41f2039c0851fa61264900406185de070401f900b017e44dc39a80f901ae030405c910900de454488a8095025e1f4c20781ff00c2016426d80730d16192c3288ced21d20bb418b8499061a351c1cd8385015a040e9a58252815b09a4328864b0c66170c353828b1022040c793878f1f3a3ebc7c886e501591e3e0da8f671ea60a9425344db807e402c07c87d31f2e10da056d0bf103620743c78831015a136c6f94ced8e6e151c2eb870f0f21211e38a871719d9204603f807b0102373a06fc0df01d236f23c8c8471021129e02b84a7218d1266388830f8a2a144c0154095812a0704187803f201602fc89b80b903fe016408694a7265e00aa230c39b277502561778094885b118471f84991b4d025601f900b017e44dc07c87d3012a19443318436812b3e5c0e0803f201602fc89b863301f2035c03787d3081e016421690e904d20b5c9e18385277618f41cd81811b4602542308e3f0933118c7244095812a393424c8791103a0fbc72353c3838200fc80580bf226e1cd405c81ff0c0a351a7cbc1c1007e402c05f91370e6a02e40ff865d07ee351a3e9c4332786070416b81c1007e402c05f91370e6a44b402c87d30c0a044253dca7b151229f47ca846a9e3b01fc0408f1c8933126c24f84991f2d529e086910902954fa634794a6837f17bc0df85e4a63f17fc94ecff12911395e2919018890f121c2f34e0ba5b212dc44e4dff858a4c7a0d6c1d514d1069e2be929c834b1b0c306825b0d51067e0cf81ad034e06cc72b419f833e06940d78e0a833f067c6ff511784ba445a864d3e9150e15fc661442d8d1640ea039c42d2192195c0148073017e08fa8f3c08723cd002606c8008a92f02f406884f2a5db413c9768dca9c3b525c80a405380a6015470e4d4780b200f46a354c9874e3d3aa63c5850b0229b2a62c50d0a89530e33c86911ec932a665485830b022a22a60c34916dd36be0468daea97f141c28a812c9f573eac3718f3aa97b1db41be54bb8e22044c7d954b981fe13ca499c4911266122aa5bd4b719961af45da54b78d761ae45c854b58d7652ce35c8ac4a963096c10854af889e421a704c8130e163822a56d13107861a62a55c69906353f4638a86b3282d0cc63ff884506621c047e854a99942221a378c4cf0de1529e1e1831a884b3fbc015860d2361003e0078424a94b1a2c33754a3896e115aa27c5bb289d528661386b918a9525e9d885d69fe31b641cb48039006514a3eacff1292d117622e87d4a93f141476147d589321f52a4bc5051fe63b0aa49cc230afe29629f4c57d0b0a2ac29cdc6cd1bb544ae7e2912aa5af1c3410542918a1a0a42840cb1b0d662c7a148c2910acd13b68e8908109d90a462868eb50522150a95ac5d920ca47ea927d2210b66493a956c6810d0e305c1a38a729e373c6ca078252a5173e2c2b650f786a243da93bc35120d5365e2678d96a49b1ae4a4b4e838e4a4a2a6abc5751aad105e20b8e82a1c7112c87141db8d66076a922c58724ed484607f94929c331db470c50998d924182142c28521311f0e07187c288eb12ac23a520d8ed248423dac5890f6944ee0cd913aa2b3064c8ac431b8d7e0c6a2dec5050b79385e0798e168c7b008c31e51e58e3a4fa2235c71724990b8e171939a86b315fc23540e781ce0d6282ac72520a93b262c88ec89a5715f469551a98b164b5a8b6c57522d90b8617092b4812f025c9064c7998f2168c64051278d4e1ab425d91e481df03bc2f3419581de0652837c04920dd39966af8d591a7239946b44f8986de1d7220ac707224d0e2e20a838b1f11142e2c787690bc9049e09381211d7110d63b5850a857f10d42198984820735d40818f5e84870afc1214d3d8afa0eb469e44f589ea41e242ad2ad10a621544308889248a46a29fac5d10aaa12fc2219406a45f15f4917523f8be651ec33a923f1b8d07260e48808a4c3168c9fa4a05826e281219dc6c906764984965447d88fa042a84fc137213d44168828fc2a93b165c19551198d9640ea736c12f0a95061688c81851cd9526e38f857b20c6221ca4cc8351dfd42f622090bd087d14ae0df852aa13f0d4416a909e9bb71ad46ed4f1985aa22026a7c7171a9d37963b685931e3237928c6d18d0e794c0e2bc815d2605427684e873ca92f1604947487f8e2e21fa70cc5931c3152561a486b70ee5132616a84c8a5b74b6c7614f998b024fe2752c1371b450e2e1c58f989c4f036c27785e49ad7389c6b54e359d4a38d40a98d7aa92712c427954918e66151a9edc89f02914e960d581a923e53f669ed845301aa16fe2df93a485030d2404685851fb20a02a47c7150e2e31c2a46c6bd205d522e2278d410a2a04b402580432345522635686a7290f) (q (ReplayFast.packedGroup 6 0x48b2464d24d1b652316046818e917712fc2cd91c490631ad435c8c948fc70b943bec2650679177e0579199008a51b22b7c4690672511a285c4bd22d111a6360844f25461aac30284c480d7372c3f7870b00d50c76000816f1b760494408406b8b16113c951806b0ad50c0e34c862a860331dc9a48c96819b000418794210055032e8e091e10d4247b2064c711017700043f14059824a016202ec6c120c1016e04d8e0080b300048f68dbb04b20c3a00ec3bb0ff5006e00081252725005e11c9354801b04340a54001800210d40008325001a005a00cc6752855005e000876b1012240a006c21300021dac06480bb00b60164006801b002e00643a4901103f61c1c38c8673025207c42c78ec30eba0e7c312801d0a1641ec2cd8227051e0df41a68765115221844b08916803b00043b580170176032402d801900b207ec09481f10b1e1d7480887490e0e3b0c312801d001a47c200cc5290002006446289108033000480886730ed61d243968707002e084c2c78ec30eba1894358805c802f005c48880010b46478a00bc019001a005c0f6812c80bb00043b588cb119250ac466401780021dac7cd875b0b1e3492004c2ad0011000649388bb0002244402e88eb1f7e221c44788350f5a005c48191df23fe055447f81d50252234a00bc0cb000222ec493805d11d63efc44788570e42005c02d805900320034066812d11fe1d04484858d06020c0c1b78d6b1b1e475a181c0c906fe3e6c8148f328603249c45d805d11d61c8400089111f7e223c42b80cd11fe1d044848019001a04b42c68887106a15ec28e84f70ffe005c726810b11de0e942b740cd92220c042cd812920f2234a065c001122222ec493805d11d63efc44787ad0e42032405d81cf03e206740c9815523be032c09488fe81971d0495393cd1211017600b805d00b6032c1b9836d0625032e000891111760334064805b00b20c7c77c85c91206168c6bb4001800222ec493801700ba016c18188ff0196073c1b9836d1c8e0c4c48b88eb124238843408a051205032e18188ff0b1e22ec00b80cb0176016c02c81fb05a61b0c08543038eda249c00b8019001a1464096859303da0c0c1b3831f11d61c843a089091b1e23bc2f4859b1c3d0c0e00c800d0a3204b40f68d511175050627c8d4e8153088c3638da880bf1acc05940178002005c49380a902820c0c18f88eb0e423efc4438829106a244425f805f00b210f41cf91fb11fe0f1c1e0891711ee1ae445a857d08d22474824844312de166c3da8972860702a449380170282244425f80c90176017c02d8059117610f40fd80f5073e07c409488ff0af64ad20a0c4bf0ce610bc0a0877d1176244406480bb00b601640fd80f50e7a07c4447812910ae4f3c47f41418ce6244418f92ff0e7a223c42b81411d2624242b987891bda17420a0c673063e4bfc39e8887106a244447f831d23fe240a00bc927015212fc0a086730002103c271842f124223dc45d86b5002e0c7c97f873d110e22343bd86ed060623fc9268917258623d2181c6cb00be01742c78ec31f3a1c1c38591df0ce220c448e40178eda032c064805d00b6016400b838301ea17842ef8fff23723b0c4818415140a23aa0a0c00100be016c490830312060c042eb859b0282482448e43039242138c47b86b50eda12fc02f80591f86221c4148835087a0e7c18188d30b0a366c23788ff011a163c3ae856f8d86239a181c5291fa6386418f859b11d6477c094856f11fd02a602f8059000210fc1818001019a007405489170d162594865875b0b0e115c2ff9488a1971db402f80590eba188421c49658d8a3f52054c001124e0c0c8c189210d6619cc3b6871311ee259418f92ff2196221c44480a903da46ac1c0863f8b3618fa054c8f70176003446980a90b0a505ca4a88ef222e239a4b2c9651fa61df44698e2f2196161410988871fa240a4477496580be01641cf843892c318644b086b912c91df638c91dd25fd0c0e4888001124e017c02c8439087e19cc18188ff0af60e7c18e8903208a1df49f6431d9176244447f867306020c74963859b25fe13ec39e888f10ae47ba181c39f078e0f0448b88f711761ae4181896f123a17cc938430392064fb44438885111e21847e2883d10ae1864109941511d6240c48880cd0192172487b90550b4623bc48490790606234a8f7d24b1176242483c88d323de18fc6c752ff8e4223aa963c9110ce6488a925c31f1df1488e2bd924aa3df23ac70f88eea3af0d4447751738d724fc2865c05f00b21cf4339843ea18f1d641c14ef9a7fe3be27ffc019001a04b47e9c76d219537d622d84631be90c7639b805f00ba016c7e985470e1e0c7420a4fd380b6016418f81fa9f5f166c70c4f9f88b615527ced17d12de1a4a7cdc0cb01761d748b983829f2f3f1493b4f91868e4c0a77cc05d00b60c7c20a93aa9d5b0d346c7431d86d20c7273cc6c30d51393616c816f25220d0c6c786a11c930dac3ae4e478eda017c02c858f078e1d74761843d0e1e188c1784e218b1e1db406580c900be016400b91b922fa25bc2ef8e209c7f219c04687bf0321142e285842f25fd37ce2a6845691eb247434588f49063017c02e805b1062386a4b0c6b30d6a25826e7c0a50d920a6a69ec6b91a79369e8eb8d9b8b0641126c7c2d9267d354602d805903f5351e39687489a4b) (ReplayFast.packedGroup 6 0x4ebc38d88f70af615441a890ef04a2056c1238faf1cc64b7a2a8cbcd0aa22f1a465cc71192a2f3c4ab8351285e1adc8418c93275e1b2c2c08605219a318a276cc7517a21c6c88188f7110e319c264c7ff21de09440ad82471cc5111e02e8301182e303c60c88eb17761c9c359873f11ee15ec606855118290176223805d18360d1c53c405d888e2f2c2238703060213241a3834514da29dc53983510e4e440ca1788f7210647cc443888514d61b2c2cd87ff1f8a162c02e44c98ea61d4460b8c0f1832295c48e8349220630345b68887111e426472c88570eda0e7c46544478602111c60d81c1068a2e1c5e983510b1a0e8426489ed1a9e047c05286c90b1a113c8d18ecf09da525c0a49167032607ea264c69b1f06353c1b588e6888f07041808961068a16344ab844712aa2f244b98b80888f440c443871b068a1d4c3a888f71cb20e7c264835123e6166c5ae8b8518ce3f9c364876d088d2d761a891f30b36420c3659103110e1c6c47b88851f8a1ffc1a2858d285e017602e881b06a20b545bf8c6518c2358487b824718ba49b419a405d8eda1f9402e86c316fd132692384c916b9255e2c68957179e2e0c4b9c351210647cc365859b034a481409280cc92c3305c6078bbb0e421d4c3a8910311ee221c4478c0d1cb2215c1cf855111973054425c753209e4bb44b0870b096243322a8c76d00b9132605291a286030c042a88bd3183629e41a88347099115460e088cb0602212ca4789730e4231b416a873f22060d4444387ff28a649043598c750aa2321a636cc171cfa3062465c30111962f2e47592ad068e29da465c3010e061c8446583510f1e0d1c8f98a6d14e646ec47b876d1fae29aa465c3010e061c8439e8887106a303c8538c128e072eec1a38a4486030704a478bcb119631dc64b8c9d17a6306c64487270d660b541a884fb0aea21743818fc50ffa17c43b1832f0d96091c35486c10601232e5e588ca8aa315448f9497397a22f3c924924a9197523c6f287210e7a320c46583510e421cf444387ff291e514c4b98c7518da387c2a7922c92e70b54390873d110e1ffc1978247291e36d470f86cb12e61544643942f190a184630290048aa31cf44438835108215d42a88611275d232e6078c191196304a641c887106a31c48538c829bcb523c5e88bcf249248b2645c1ed11f6379470c4bcb97962f4c60d8c8906a20d145c3925b191622a292dd21526d23242645cca118ed2f2e8818887110a223c7e288571916496c5e58351108a1d4c3a88c0f1826396492684fb073e30342cc86c10fca30542d093f49f5f3ebc8f9525ba20622147e28c8b110e2f2c92d8b07068a440c4428fc524e22e0490a936918dd49c6a549102a4b7303c609924d242a303460a86c10eda3f925e5c8351792429c5e54c8b982e2f3c6418351068a48545c193691915490692d8c829097212c9208a6c8993523c63b8c97193a2f4c60d8c8914f2212c35984c89aa32f446a8924b8d664eba924cbc90aea2f2a4b9c889110e523c418885912e631b49f88c5aa48f2f245e8891d178d3496692945d192949062c1857918d947c636b86d901a93a960468ea4a3df15fc39f480d82ba20328f6c39f1c5d479e28291a6a3c71d6c14d4c5f8af2161462f4e97948a15fc5e64d51948a15e45e54a7194e216142bf8c6094e329c42be8a6a837706ec0a74831906235446314e879d0e17ba032c0651d2d1e262b98788a3bf07047b24921a72240da475c8eb1835079606180cf01a2070c0de892103ca12148c0481183de17ba000c0011021477600091e6870f00041c34ced800233b2039c00100e512660008498861f0004187479180021e422d6c0010b5910960008424a0df000483751d7800252ea893c001224d0c160008304824f00040934fd980023f626f2c0011bc90cee000833a9d3f000474f467d800219f28e0c00124e54526000914899a7000466951ab8002491a0f2c00103c93ae60008eb8a34f00049a1519b80024d028ccc00124f93ece0008fb29d230004748516980024e7a851c0012145228600088a0a2bf0004967515b800251420d1c0010345451e00092d0a26b00049f950cb800250fa850c00127ad406e00093949bb300046ec4fff80024f4a7f7c00127413fae00093089c4700047114fe980024e2a7e9c0011fdd3f3e00092489f8300049654fbb80024af26c4c0011b113bbe0008eee9f3b00048cd4f9b8002469a799c001228d18f6000863c9df3000480d4e7f800242826f8c0011be13936000915a9c8f00047f44e2180023faa06ac00101a937b60008fce805700040154dbb80023eea6d9c0011f810c06a478c69060239fa6cdc115062d35ae05d889c9aa31ae43598c669a9f13ac1ea88ff993a31a418088ff1921349635d86b3170925ce2ba858118bd25be2c1858114d52586360844f0b164b2482749278b0615ec538430986125102490c00101a2516c0f24447814a162c443915f10c2396427b86fd073e159c30a8985088e084ca5c829a923b1a043a983ad11ee1bdc37c92412271245e94386f912b524463648ed4921316041d68d3d0dee1be4481d241118d23fe2678f8c91ef493489a48f58c0a4f9a425c575109523be2cc942c90030574853880128a523ae60b86811831239e1a28347170e3f9c53c48d38d92029414c48cd97a21a045e948cb8aea)))) (q (q (ReplayFast.packedGroup 6 0x1b9a4b0c57d0af6328a287c31f0a1e001c89690291287012439a82df06b64a047a18317021e08049198eb90931249e18791988dcf5044373885891030b8c9db46e78dce1b7492a484b869a3baa406c36301a9143e4068b47000e143c51348318b461e0a287c2d70e6a181492e87110a0e143a406c80d168e20c45678b2915f20d1435b8d36906342a462a8ab719d62ecc38d8f771a7e1af4443888f199220d442b851d214e47ec27b8d13073e4bb2406cb47225a0b5ca0a8cd7000e289c10d87350c0a0e8424c850f95f22cd44068b3e80a7070402943a1a3564a8219dc50f234d0656087812c80a7440c4478857110e06546928b0b00ba1c4c0298b85106231d40948a7706920cec36083a090631c6c47b8c670d823f54647857b0e7e1fac72c8c87073e212a029c05d1dee440c4428fc5032a349458588310d82014c774812b02462204814836b10da09940158dbb0039220638d82131ede2202473c44d1e1922067ee886d01cf0d34a18405396160654881888710621b047ea805312c2249c4738a6c80a7017441886c11faa440c4428fc50b323f9434d81290e360c9c7b2810b06d60ddc79f8f8310da1dc46c78ebf057207340298f051ca6220417b94451286039a418c1951a4a25bc9d7883112e629c2418c1951a4a25bc9d7883114361614580496fa206221c0ca8b0b0ea62584094869b07aa25624b0cac3119a286a4acc3a71f2520c66928a448d23420c224916287432164059857f18ea1a44647433b9062439c6334195961e0e8488188871616017438986b3032a0cec42c46918eda3ba219dc571111a1dec36189590d220cec53a87e50afe3232348c6c30ae21f9453843a983aa48ba0cacb0b0d660e8488188851f8a22343bd888710c20174361825d12b20ea40ca8f8506761a4453a8c8d12c20b644368ee926c227a40f8836b03aa3a8a19dc25d1f0a1b0ca028e990d961b5c36c8d331fc2388c22682c5067a0cec1a0496184ba3e143618753191a31cc16c886d0fd639649b0835d1cfe32141cf91a900d5065602e825d16161acc1d09103111a1dec4b094051d3246540ca86cb0eb23f848418eaf058a0d342cd9117067a0d0493c804505ca0b9c05e80cd02f1258602e8b0b2206256458643a98eda3f5c36187e50b1e0ea20cac25d0d6650148ca86cb1fc2420c162834d222e0d041c0804503292566446877b110e218436690b91bfe3f821d4c25d0d862584436834d240e50c46398dc718c90e8602e895900ba2c2c881888707521c4c3598859074215c44b7897382524b7a4b7c6c322de25ba1d0c571074125664ac896e875304a48818887161601744f38c750ea61d4472c83a9014a295c4b98c9894af43cc1098dee93cf01745859103110e22343bd89e712e73a644b949e794ae0b144f34a578ea21c6c7f080670d9a12fc52b49e78ea20974460919d042643cc4f34a458e36164c0f6876d148a111c1628067097e17ba52bc7530ea231cc4f392431cb129161a68fae93cf31cc48e8c649393388c8a349738d860974a0293650dae1b64711936b01a9258612e8961280925be4aa825d12c31b2c9e0886c92af0d34438495585b204946fb816b1ad50cc61a38351242a16840ae833111512406282858f25b523ae2c387e491cf249c2bf8c6e919b0d2494a48cb8e6616cca62488198de1d04640478f868a4a523bcc4550d4d1c0e63c85a10b5231ea2a1c50d1d6a4e3c0e685490a861004747454f814a16640d044ed826e0b541a884ed1101017e1a88fc50ffa017c83544ed8fee1de43ff805f8b36017ca294301826e16a43bc405d80ba2c4202fc15b1e9901760e0870306022bb402f805d06a21e3c2a78a77220647cc443859b0ffe514c0ad815d09d9153e359854e916305742bc89008a9f1c8439e91f30e7e221c2cd85710ffe514c0ad854f1e9a29bc62f857f0d821f94640478f992a29cc4f383510a3e440c8f98dd318fa221c2cd8c630a0a1ffc6e5924128a51c0e180805f00ba2f3c4668bd10d661c6c5228d510e7e16242c28e970fca1b045e344ed9e9a321a02fc30100be1c0c3c7834714ee29cc929942f1b6a29d436584ec8e070c04475805d1392440c447885714ae0d245b68c190aa2305483c85a303aa16842cd8c11245e304c2828dcb181915462c783a089db358430286c3072e1a6c15c93ca888f1db487c43018252017202fc05d02521c0a02ed48f0602017402f8c77192e32745e98c1b0d661c9c1a884ed100a43bc128815b048e111c53c85831aca1b2c3668c9b0c0a398c3578d61269231a422181dd170d111e63b86b30e4e0d4427688050b1a111a276c8b10eaa1d8c90385810d96326ca578c68888f0d4439390ef04a2056c12384470b02398c63444478d66436444b859b10763ad42b48c7f0e1651ec9518c6880bf0704223805d0602523c2769103110e1ffc2a8805f179231d453682510d6650bca0b824718e6531c30292a318b5017e88188870ffe1c6c47b805f21de09440ad82471196398c63348cb86a2420c3659103110e1acca1793af016629d4a57896e8aa31ffc6388bcf14e643bc12880b302b6091c731883080bf2f4402f8a4489db305c6078c1914ae1acc2c193ae888f0704223830100ba232c276858d2206221c44287ff1f8a15445e4835121de41ac0ad859b1d6a31ac28f89de8aa3440c44387ff0d66) (ReplayFast.packedGroup 6 0xc3c0b885ec990b0d1c1a28a149907199c2008fe899030434a354c7d9f8e27aa638c10d27bd319e1de90ec98c304440964c11813a1242373c6c518210f862bf86e6862f18042849046847f1b1c3f24127824e19cc11f83170b1e0f84633867f1d4e0f1c76187570a1242ec88a85ef09d23b2a1f0c58f024e44b48be85050b7a19fc76185fd077e45a218bc3e1062e19fc093867318fa0c6c1cf83c318c219ec59b8f991639318659c8f99163d317e515867b14510c5e0938c71044a0c5a1f0c3e10d7e049a1f0c1270bfa1cd416b912d0ce619bc10f82250932320462f8c6119062c8c59285a909fe13543c183e12231320e0938c810ce619bc112821f18be318491c873505ae44b42fe84990c520e7c985884116624fec58b4c818e6a049c339866f043e0b5c89685fd044a1264314839f1fd6320c3438b03160e32045824c8396862cb459c8c818aea4fe263ecb2b0cf62cb263dc37f0bd237c42f74c799626161450f4c758b02287211fcc670cfe049c11f8c6d878e31aa11fcc7105de08fa18bc127043e0b5c89685ff0f2108fe0938c71043e088c16b823f00c200fc633867f225a31d480580bf01821b6c63583b90786187c3138f9d2912502422b826702ea0c5c19f4c5d8d8e345a11fcc670cfe049c3398c6d047d25ce8978380838f1c14386870b041604340a580cf038e317211fc31f024e31c4633867f225a17fc7f5823f12e60c5e1a6831692e7089410f86bf18be043418943178e360c5c33d8b49165625cc59b4317862e2cb263ac2d7225a1cdc18c8145182d0c5e5a58ed7167108fe633867f024e44b4339831718e207fc11f80d318ea187c7ce9383217931d663386730cfe110418bc31f062d31c60938c6f8ce644c218bcc670cfe049c18b83c318de519c11f431798ce19fc093867318e207fc11f80bf01a613c436290ed0c020c5c63a8145217531d60938601225a391a639cb4b0af62cb2638d3a90c5a180c11f8c6f817e034c278467f8cfe1cec819467f8d0e19fc5aa4c6d878e0c6a633c2d718ce049c2fe8735225a505410f822509323e846368f251cad31b60938c6b8ce60c6a633c1270bfa44b47f5941498cb15e42c28cb898c71414a274c618bfe4e0a0c1cdfb1d12060c75e446da29e11b262fd12d0ce63e744508628951b2a342bd857d16252a365468b2698bb180c11f8ec698b727fc7b14c1ba4f20a5a60cd4150246391a18bc70d0e0a0c5a60bce470c023faa608d12d0ce618c41de8d88862f0c646088316982b46a42e44c138c023872608c4db2769303e2c08a84981b018421e4bd18d723a825e7c029002a089a5e6c58519452f2e67d8d0897933d3425a8b80978f0fe49324bbb8b0233825c3d0d1062516fe28685be970b083c3554b8385ae0c7ca0a944b06292e06283858916db4a2c087856c96bb003418c4a8d8af6160458c4a778aee2a32539c0bd2619295e2838710928736ec8b4487f99a2480a31ec0150c79212e08a87708ec304ac53b459785be366c19f45418e1619742a5450f8e3615cc2d09048851b16f41ec949e824f1cec047828d0e6e143c340873b225a19cc09381c107fa15045ae8b2c8a83143c3408127051a1cec0e083fd0b2e3adc5a14127851a1cdc28786810e761c4c89681c116960ff44d58761165a1414451812721922c7c2a08a2b0d72166c83c8853063e5054a0b894315f91d86287868116960a3439d81c113560ff489685190af61d8451581d505ae0c7ca0a946526fa1c6c01390771c76334c2cd884a8ec30a3439d8a5703810a3639d808f0a1e1a0439a8b810a1e1a048968b6d10fe2cb42c78b390eda1cd438982d7051a0c7ca0a8a2b14e60d1c5a184ff0b521d84981944b0d72400c84048119bda204406a487f8a1e1a0439a887f17032bf416f835b25020454889487f8a1e1a0459c84f916da44b41468a2b068e160c43f92930d623f548404b6d8e76023c39a850f0d0244b45b6818116962ce44d5857f0e3e075416b831f282a335c4a185a315fa3bac758834d16860c5ca5f810d0c7a41ba5bfc2df06b648d49404b6d8a1e1a045a58a2b1672526c585c1291659155e57e878f15a5143e39d808f0e76070428785570e6e44b433983fd0e362c2c5aec58f065616f48f483b7028a00ac75c896e9617143c2ab8597167e1d045944aeda8ca4df436ec14519d9165e2d991a08aaf1cec2ab808e85031af414045578dba340c2cb8ab714e6344c2bc84ff0b523f0c44388450aae056c0ae928118a929de091802a8dbb1b740034a7589f221fa36ecb350b2e1c4c8968a2714e62cfc2bc84ff0b520c7ca0a89430dba2be2539c73505ae335ca5f93dc94e3161c2f785e90b6e37b236ec15d068e4c0c36e907e8ec316a427f831506320d34097876094df52545674a6d8b0615d455245978e76165c0474a6b8d6a4fc22cbc50f225a0a360f6876d0e6a0b5c18f941519ae0dfc1c1811f23360d6c1b1814b063208e4a258499051a3cda287cb470e76023c287873b0382165c52bc3fd05ae44b4339812523360e844b7c23927b1165e4b7850f1a0604a4a4d8cea824f0ff439a912d0ce6165c282832b29224a141e483b7024e051c7ff90ea93d318148b449e7869a258a4b7c50f225a0b5c003812923361c6c594857b12e62cd48d78b3f0b4225bc85349738af6168c77f896f906a5042373c5a30e26)) (q (ReplayFast.packedGroup 6 0x40c47a584050715495e16b8b5d8e6a0c541b182d70e6a2d727dec6530162409c9bf4f7b8d36088c03b803901a62594a5c4f4f86da4a824f1c98b13be27844d789e306921c5c92b4db3a7462c1220bccff08160e2a09ac135082d35ce6cc8d691ef636820c4c76d06e606246b6c4af0bd11dd618f8ef70ee900e607f8038897312e47164cf79ae633dc211841d1ad933de6bc841f1e9d1a0e67b86831a3334142d48d1499ef341c2d48d188837106c67b43d38ca60e341e984050246031c1758db287670ecc7d88f3f0dca3ea27b0c0d3018240c47de4cf79af23d8420c8f568b5f33dc2d752298c0e18243b04f87a35e1cd40884d2f95d604dc59d4ce79f0e2a5c4fe8ce7186e07541a38d2f2451280e5018d0103aa2a8267fd4b924620e0a2d7ccff0b5216ba86ec0d321b9170e25c840521c6170a7b6c0fd09e13d6617880492011197632e83189deb0f1c34582ef25cd18de7ac8ef50c6e3db2924c62524913d2e81892309ae73d846b984211e953a06740822322d54a861c1947906fd4a4e2c7943b0a0a1cbc19584272901337666e85791529205e40b873ca51715f42bb858515454a1e60f859d1845336666c85850aee297a66ccc210af22962548ca230aea287a536ca6d19b215e45485285956e0574689527f8af215dc540527d944a15e459e52739f4a3ae48b446f38de61cfa651c71f0e7d2f0e6518a470aee292a5decbbf17822f0c4848bbc9d8f021c04182989a131a2c7634ce18b1245f253bc74f14ed216e670885b0aea3422936cc2f11ee308a8bad18522e9499668485791559496e11189471d020bc41dc83cb1fd14956206843884b30b9412c90c586864d849004c6798ce391c6c445638ac6071486241e18d8a041c0f04ebd8b1e45f2409d1cb1c123af44095253878e304a928cfe905e1492e2fe925ca49333ac1785247826e2b22921c733248310049af5235983a133c617522d8d263d92844d089057221b24c2c9851bb23b3a90cc57f275d480e38e91baa3ef1c246a451e98e1235241fa8fe8a037251c363812520353a5e74b8a7e9827048c09591a0843b251c36393e1043a1d824aac5fd1825014e39d805290ab3bdc4aa45418e0a150218ecda5063901666d280588d0b1a1442a5149804245226c4cc671b11318e34592ea8bb7318c2ed49f98d1627e200bc609002d2056359881482771a3c09d4e578722395a871c58b21c5319e3008c66908f1c4c42351c18ae64fd28adce2322b5123e017848e83931cbc0e44a098b16522a0eec58503b91bce3798a08a37715ec39f51af85ae5192865cef721953f662868fd8a35310648fb514980264522851d2cd214541b6361906c9a83162c6a0479381c61e4a1acc6bd06b10c164768304a343251c8e05147a59a451a8cacfef1be145ae0258d66946b28d41a394c0946b296c1a28a34a2cf0d1c51751638b4613d28a9c15313fd446679283dd80960f7288bc12b2629444e282935ea1f341fc76150ed8a0a16f409191a6a1d73bdc16c812323cd439e8b5850d234d42f62b9857f154942a685485830aea292a854cbe30af229225fbca4f0af22fda84ccbe70af62ff2670c85b19c13c661a88f188e8707543a1507f876e1d8283cc52720c314243b04fff95ae0d1455f4fab93322b5c57a92f915e5321650f8349158d28666428a1906922b027d3d1531f4d0ece1d98faa9fcb07b42c9810f03413f1e3a992189f332a1c1a48b8e9f2b1d4c99a4f51955a0d245d54a639ea2298c1a48b769ea30d141a38a3a972f2e5c1a48a909e6f49fc3884cf3a14e33ca775ceeb14ce0d1451f4eeb868e0d245bd4ec793f24ba49754ebd824614247234eb389fe16a49814c9ba25a19cc64d4c9f844a364264dc66707ee3fa264ccc9b0b0a3262607c50d0b664a1253bcf9514ee16142bc8c9e96f32de46078a1c9d2f15cc5404c0f8aee288a5bcc5850af22c5a53dcb79194a303a53bc7531f2a29dc53d4c8d991a3a5a758ca270b0a2c6a753c34711613a8e0938ae8953b2a4477f8a9c9d2f329c2c28a94979749445e54e7f8ee221b40b3826301a9316e0fd8c5a9ba705cc6e9856b0e1e1f226e9c1730ad92f366e98bcc99fb0d4457a45fb8bf6168467e4bbb95f219dc57d496192c22eec65f4da99b5204b430f8110979b2f345484b79994a2a4a51ece7f147a0d1c5bc4e7f86920d145324e7d942e0d2455f4e63804e00540964e3b83863aca70ec73307fa37fe28294809bf716fc2869205256d35263878d489be30bc40928fe89b171ccc1fe90771b1531e663c857f0b0a2f626f2c1a7163215fc50e4dd38b06160454144a78a02129a6d9c5231ddd366e178907728ad362e9af870b25ea36ca6c0c35f10d931e6523857d14992f5663c8bd50b0a292263cc5830b02291a63acc790b0631d24fcc73313f132266449319164d35961e8901a9aa328a42c28b1c9a9f16cc4804c1b98360a5269bc6cb0f1934ce1e983bf005534961a4910a9a2f1b247744cfb99f62a1c2bb8aa899f716142bc8cba99db2f7c2c28a528b5b17f439985050b7a527c1df85ac99d70efc669c2db0ec1176e2dd8900826b176c09a8d81083a362a20dd3991ae6106c7a84ca38b0a15e45eb4c9b954a15dc5414c998af232da64ac6c520c1324e515834915a5323e5b4834914a532362c18581150d32262c1857b1449321e2c3928a82e3) (q (ReplayFast.packedGroup 6 0x3b4434d8699061218cc182860f09d60e2c01b82ed0c8e002220bc2b905825022205c1631096444403b876b1a9a0e6c34a83050bfe1afc10f8ed523221d842c78f6108160e74221841716122c145878b011b2e2c1a425c2230edf1a6c1cd869482c701dc66b90731096058c084876f11da0efc60c476f99ae0704a259337044e3dbc92b91830d8242143068d290abe1ab47f68fb8821301dc09186c30446086c76881c108ee3a44275800f07b2367c05d838d02124b645c0855e82c701dc839884b063621e4a2592570ede058a43cc2d719ae01dc361821b1da2058c3028e990c7a250a425c2d70d361a641828fa08fbf014c588476f8eda3b0c38385090e163a4c2c782ed024604ac440897b03fe0d8c81385cb1c4e2594113470390f245341be465fa1aa43c218bc1070382108c6cf841f1f51058e0b1812b05da087c38183170cbd1c0e0e390470e0e36ec6a280c5226d197e88887608ca7087c30ec3bf0ec1058e98086791d26058c2afc7030b823eb2260c4cb09a627da23bc525077645bc3b043ab99ee01721cdc76b1a8d00267788ddf1ea600247b3422d8f0e4b0435741bb80a627b203bd1ad00ed02b60de80871ede02ec63393c680ef01dca0a80ad073644c40e08d9f1dca00c423b8ebf09820da41b98f831e7e0a8c0fb8f2305723c1411682f70376394a116c22d15b22bac50b8add15be0eac6d344c1873601dc056913123bd12de4cf83ab134d11de056839b00ee44c40e08ee51b3e00c4a0a83dfa886394c0a984c11342267c96589ac873702b403b869b0d320be435f946d22d60f7c1cd83770eba4bfc9f7864d08ee1a9a1efd16b00964bfc9f7812d0c9a043c353877108ee39221cdc0ad0d361afc03b946d07363a1425b829b073e0be433992ff27de1c648c18a09151e170450c92e725a23b8c2d786b70e7e0f7c67344b780ee02b434d946d22d61afc085847727dd0e6e03b80ad0d3651b417c86991bce193497f436f935a04664cc8db5132d02b621a8077823201dc1b782ef26021dbc16c8049025a043c089877106860d341af904b015a1afc6d493ef28163cac39c918308ee421c32c8fb91b650dbe177811900ee4c043b782d91dee4adc024937d025a07ec0878771068637dc1a6904b015a0e6c2ff86bf23ae4fbc1b7879d0eba1ce464a8477210e03fc2b8855f1f7212da2afc65f221910269cb86a8806f36146cc8d8d006e34e203bc2ef00ed0c263c3864f1bcd0596184884a80ef0594311861d0c4a0894339811900ee1a6495b812d18c2043c329877106be1024795940b071615c49684409869a19cc0fd839b1ef63e241c5857113da2784a1b89de87370e0c3b689a1133e3b5c4d2407782320594311861d0c4a089411186891daa0e6c13192b70ede04b4013810f08121dc41a6835f00ee3cac1c5899b1b66161c56c8a1b160a2c0c82d8b06896f27ac4d786b713c501de98481fb00ee4c2a1cdc86d28120d749cb41658d361a54302872d0092318208cc2ef023205943ef80a9043e17fc35f88c307360c6c35f85ff00e250243c3855f096e113c238918320263ee43818f62918703ec9f24183857a099a0b2c2ef02324adc0fd87df0152087c2ff86bf0636230c1c1837b0eda38ec3f3807128121e1c742855f096e4a8c23881650305230e08c831b073e1afc2ff90f5279201c416987870abe03fc95191831f722a3c4f589af131627844ef86b706924b4a3efc1192602477a1f1d39703790aee0de8ff9272e182c81341bd8d521aac04480ba823319cc7c381bd0d361a6417c821f0446189431188c305d20ddc1b4875d0ae2046413380bf01a63fc4a3b878707164b4208ec6b71eed04663128225043e23b4038940905761b5c328864d0c8e391c24c8119023a0f8c9dc9183255a1c0c7c08f031d1239443ef8f2091873e1c0de869b0c460894111821f05f21a6446193030d520e6e13387e7297a4af215dc07128120e6c32341bd9f0e230c192876b06fa06f483987490e0e1c24382872d21ba0d947fe90db0576188c35448c386e603ec87a837911861a6c6a386949187088c46194089f0f491c984869b0d320be43128f8705de088c9be92b707060dec0fd876d0fce422c038878726170e2c4cd5309864a1dac1c15247a1ea491c34d869905f20894a0493038c9a3182923c3250ed641cc3a487070e121c1495082231ff9440655f92471329108e7c98f8d084636123a3c32522021d1a7efcd5d1fbe0e0297fc04b18c13b766ac8ee108323b7297ac04b25d7398c1ed52e795aa2b24a1b8ac6a5bf012c1ed44b9880a12e48184f2b8bc63caa0c1c9ff1f72060c4c5465fa582197c05852db80924084388906f0c02089a968cb05160650dc5884efd9abe3bf420c8f009de73d1c71882f71de54b3e06980c121ba0b4c3db52ad9e964ab41c580271f794b36845837a9f0f0c7c7c352cb8b0650da964c3471d65058e7c98d9f0826107c0b18fa8a2a70f5c275838d1f711dbe66b81952501170e6cf8f930826107c7d484eb292e3d2c3b7814f0b863afc8718e5322a63eb2963c41f0ede3ea24a5c76d0bde17a401c945b095e252c1c04f3785d63cda95ec0bf2579422e86e9497211613ca95ec0cf03e145ee15a945b06c94386275917b18cd0b2677b82d90931038e07182a105921fc487090e527ed4adea2182d71eb14ad625694b8a55b) (ReplayFast.packedGroup 6 0x6841398dcf084504260018271000a02b43ba81090d8a3592084c00302520014a0a80ad0382367c772803128860f7c75f83730336373c25c40ad800a09c400180470252410c9718109009a187c111862707ae38549b3802309d6454c08c80ad2332067c0fa81fb18fa177a0fac14b225e50920cfc00303c60674a05846d275902b608c800304e2011c094800502120134313936722a6410c9718e9104460534056807113360af40fd90d3033a064ca05877082330bbc084c00304e2011c0029130808f04a41ea400584e2000c0028c8b008e166434d8625077a447c6f84047800a000c64584eb008e266c0848f5e808f001400182710d3618941788709009604a41eb839120864b8c6ec9415029a40a430d862103f6067489d827318ba0832002c27100061a6c094862126ce08f400182710d361884094936703ea1664724862502161dd41de83d100361f8c18f9443023e407c1bb8fe90c36183c34c8673000a011c13c8e5708423a140cb819f06120ae432b8f1d1dba085420c841f135a0c3408c44199ad23cec20c8f3486131c1c339830906dd10862cc8e010aca0682023cdcf0b32011ca308471292e06849e8907d26ea13dc383836f057237144dc89b3244627021b7c6710d960dba002c0030c421664312810b0eea0ef400d81f3063e510c80f837707a23fa422c861b0252183c0c08e8d00ca00d41a98e85090209e472b854d0009107e6cc81f71e3d0016319860f082e0c2477e82a1045e1f5c41287cf0432001401884451b2509e6815865a806b00d413c889322b90d4e6d5940d1b7907d6138869b0c42000c0949367047a000c34d812904e218849b384eb0c4a183c34c841f06ea4b8c8218633024a0bac1a98fbd0caa193476e8efd03ea194a20fc0030d3604a413886210eba163482192e30d32186c09282eb1cae376432386a6838f17f40e34271883e108418d40699aea3d7c7698f131bbe3bc413880688843000c094842126a608f420f869908420c241c54421883e000c21081ed0b261db46458e19063e12bc4b291f528b613bc07981a11c32164c0f685cb02de252a210c00309d6166420f86c50eba108400184eb0b32447ca4b91950fb61a62210c4eb083e1b141778106883f1a6c001812908421db43c3841d1116014c0dd8879083e327463f8c9117a631dc27c85a3026e4d4482786e10abd1e1e001812908421db434d87570eb21e1c20984bf10f2222e18f91de90f3014c0dd8c7f19222f4c63b84f90af6168c428478789d61e1c2568493013613ca425c053083d1f6e3ac8757089a360c249809b23e11dbe18f944b24ad1086210859f0005108e0e084b88843000c094869b0382256220fc4eb11fd10762118421083a107c6cf44219b3210847d44665993a31a42678c90847b2c445828b0929362c0a001d1ad000508b67ef92bd047901de1c091590ee100de69789ac800700dc192831f000608b403b821f0fbd01de03b822d006e0c7c19291310fbd148e8ac920128b617ba03bc523045a00dc19280770ce614943418b1114362c144cd91631611148e1168003006e148c1778037063e00940098775064a3a7c3ef4523800600dc192869b043e51b2202cb0115862c4450d858507a70d249d7422d806e0bbc11641339f0604cc3ed422d80ee00dc18f8003004a0534192822d0a4a0f4c2028e170ede34ec0e0847f02160a6c25ccdfd1e7e3b947298279220110161e98077006e000c014822d0a4a148c18f8025029a0b6c1928fb90f0e34a496084b9080a125c332876f03823b946cf8e531f463ec475f888b1e091dbe89883d380ee00dc001822d0a4a148c192869b0d32183c31083cd0d060f4c275865a8d070c9434d86210fc9196e31982db03e6009400987751dba3bbc323810b0caa3bf4329c3050fae43943e787f1043200c46b94305a3a608bc1508f40845b000c0148025002600dc3ba8325045a3a7c0e08f9308264b1c6cf422d806e0c94a36869a800708b400183048bbf3ea44f589dd099e2792182c077006e1dd4192831f024634cc3ef42f998aa283c602851f1a05000e03b80370eea1d8401b822d00060c7c19282eb0e723c92001c077025601dc01b877520c2048c11682f9064a0c140e0831f1bb200ac75c838d0776199c7dc8e170a4a000c15c865b0d5d000e7dc84eb0eda19ac2588e271bfa1f840018ebe860b01dc01b822d0eea187217cc775064a187434d422d806e1dd4192831f00ee08b409182f90b861f7c01b80770eea41843fd82f9006e01dc3ba822d0246170c18244c1898228aa2e1c12b1d3d13063898b4314622bf2182d0610609102e2c288cc860b01dc293875b06090c061a882d506010c1601b832500ee3b0c275831685f301dc11680370eea0c94083875b20f108b61778037a35a00da0fec6831b39058e940835b022b045418941098982282c26689f0806f01dc01b812b05e2505408487472262058c88893890cce530a0b1c037205250540848747226201740e082f10e1e01dc76185c2821301dc21a869b11da4924a36403780ee058c01b82f9021244443299011009a4cdc0e09077179e089c7b791830d82421405d86ad045a157c7f681fc821300dc17c9011009a042217cc0370636477c8088037806e18943b7403780ee058c425911108161a6c17c8699060a1afc10f83090ec20e7422685df082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ea475f8f831b3e37f47828fa301be06a4028802f055611720c4c077007200cc070819f0eea0c9418f8189000907d623c945483130bac02592f502460eec8f3914103e9038623f847c8067067c18d8039033e01dc1ba8373064a0c7c0c48fd703823e4c75f8d9f01c20144019822d06e63afc1b38f8303520b4413484590f160a1490884971bfa48747d84285890a120c085418980ee0c7c0c4912f206d062603b92b3033e00e40c48367064a0c7c0028285083a123402e886d05723a3c399946e850b01dc07f8f2f00ee067c01c8189095a03fc1ba8373064a0014142875d08e60704a5c82d302f6033c9008118850b12b403b80ff28ed06261b3837506e60c9418f800508260ac402e886d0ee20734087854908e237e4142848c81c70acc8e34039833e01dc3ba8325000a038c143803906060ba4112821f04460f5c0c4838d06134504203430381c6067c89841899f720c0a01cc28701c6067c03b831f000a06243ad820d044600e2106c62b0cde0832143c0e3033e0c6a071c19f00ee0d9c1ba8775064a0c7c002830907aa34ec29284450ec21d7433c838d03123ee402e886d050e038a0c4c18909d50c260cf807706ce0dd41b98325063e0014184841d00ba1dc40878471038206ec0298665192229e40ea8eba88e317bc12985bb0d3d0c260cf807706ce0c9418f800501fe43ec158c41300ba21b43b882b1039a39342a4419f8eea0c94002819f05d20c22138c7330e2219249af419f862e1dd4192800505d611c49be8271062e001419282eb033e11c69258698888b0bac211c1230256479a210cfb92236107220fcb11161a2c045878a1923c910164d589ad246e26a21efc60507410f6610f83d78bfa0e821c3c4eb04290c261848317864a1a6a10ac3d504290c26112821f0bfe0e8434c4303962219fc07141fda3925222071cac3080a1af4580407785de01da057c69709d602ba053c60524b901de053918300ee038c89841e595962b1c50a8abf1432200456040e3814e01dc071819fa7de51b2071c0050b1e1a0ca4f4077814e460c03b40af826a1f7a03bc3250d36029c3b6831f000a038c9be83d5015e07bc852807700ba10743f092d509dd01de0f7836905d61db403b8771238614349228263070d02be1ea83811fbe448c1d380ae81c70bac192869b0382029c3b68775063e00146a781230bb624042c785bd293e479c291903703fa385c3f08118815f07940cf804304d202ba053c775064a001407180a71c124df4138c6c503c20ef41e88fe9005604344aa8f3d0605083638587050c02255449094808267034481b40a7864a0c7c106875706d60ddc34d81c1014e367c79f8ee503ee1f7c79182b9026640dc0869497025a012c18b40a7864a08341b5875705d6038c3ba831f000a1414091812b23ce09c41dd84770d361d643ab87df0fc60c247dc8dc321fe101c06081a5014d0c2623894970b8a35040a48ff50a9109c60028505041a1d64293420d841a012c975820d00960c9417580e30eea0c7c0028123077609c48188ee923ce11fc34d81f5880e07d2138c0e3041a0eec091800500960c941758775063e0e04891869b03823ba48f3848908fe1f7c7dc840701a246f40bc8118841b0c9418f820d1e961a6c116c41d0fbd0836192820d063e0e04891869b03821f7c7c98ebf1b3e394c0a984b6841b038c00281b38a0a1fea083c1070996134c58f41079696133458c40e3841a038c81888a722760c7c8528369064a041c9be93ef045a51b41d38d851bd241047c68f731c863cc477d805100f60aac0d982f728262b6456d8ae315d61a145724107841a038c81888a706d209c435f820d01c640c41b480050a0a0c7c453827102461dd409588a104f214941758325020d09e6293875b0c5d09c60958123000a0bac3ba8325063e479c34b81fd064a0c7c7498077047b107402e420d85d61dd4192831f000a1d5c3ac810789d608349f781070c62085620e884a841b1414091812b0a4e469c34c81fd114218aa0fec69907b20e340facfb90fbd066e7558d8702a63912071c38122460c7c002819b26fa4fbc11680e3008602bc134819f074e25540a8419f9c86361477d8f31033e3aa2071d3ef2246001407181e5074e255431641e59c86361477d8f311d5241040cfced90542054c3c940e3864a4fbc891946d0d2e0e9c3198e431b0a3bec7988ea92082054c071419b8256048c002850505d61dd4192831f234e1a64898850509d61f7c0cd8fb92002149a0cdc525083904666cf8e531d7e37f474581530f290426a0a902906c900168d68004815b072c0f2400580060014192876b202210d483887491916510c05686231daa16340ce901d18b502b6002832507361a548084005800609c405685990232322c00283bd223e4652002c00304e204640948109009a0f6c0118027072200148cc94c2800b067c1388109009a000c08c812907b60e3c1c68391191600140dd8fb9292e066a0cfc10904e2000c05681190252322ca21804d07b60e3c1c68391000a07ec0c985ed1eca067c02e90970b3d067e2e08d9d03fa1a1c2d7419ba7a236749ba89fe82330bbc084c003015a166400281091916047c08c911f1b11046613881090096000c09480052292047c6ec82f10e1e5054a219029191602b42cc83db00ba0e347dc848108fe525c9e8937520fa) (ReplayFast.packedGroup 6 0x1a64007800b0162319c111810d00ca3ee47a580af03f602a2032c69900c902c6888809d0d32002c8ef40afa28252e204ec0050072002c05782f100924df404e40af800a1ccc6a4409d8e6646aca404039801e002c0028039222202bc34c8e8f01c200140578e8f0b2a04ac0918c67013a101c8e781d90182086c49987571ec102762ca83bb179e0ffc0588275013a1e2a070c5952222001481482f1005e334c1ff80b11e9652e496640b18d82122a057c401015b48a4669925c8073002c007803922221a640918c670016003c01c87df02461a6400285051f723d2ca4b814903663fcc0fd824d01530dec1a68404808f001400591f705e100e62ca80050a0a1ccc01c9021008e1a6c333925d025648a411386c922dd011e176924a80730bc4704869b0ccd003e002800f0e6e0b5c66b9415001600e4058804701524ec46308f59202902a6002800b001e505466b8039008e1cdc034c2d718c23d6432e404785ae1cdc05885050246408405391ce8073003c66b800b000a00e40079415000a01a439b82d7001614148d88123041640840a3804700ef23b460b40478246335c02381f1017202ea023d41519ae089c09180050e6e0b5c005807706b60d840548047017502a611390f5051e0aea03bc315229a0dea034c005001e335c005803905ae029a01cc12d003e00c2007c00b000a003c01ac76b101100ce6b380152762101c0998544801f00d4019800f001600e40248069025a01dc7408027061101a634c84eb27de0e2c032d0331ec900e634c84eb001640a41788fcb0e1a0194054862d0072012c9c4841a806700d400280330bfa01a402482ed043e088c8aa83a080d30014399803500160bc438780e30066003c16d90290c1e13ac9f78d671d02010c9e2911d00d100ce03b800f801e1a6401a800b000a04ac09180330152455445080ad05da33ac2e140ad8d3202a48aa850505e2391c1df90468067003c34c800b09d60014019870905b20b6c7e5805d0ec237fc1c68cf6806700d40958123001e002c00282f100663a3c031828f0436473c1ff83992911018e8a08bcf080d00ce0078699006a13ac05780330a4a0a0c1478f891f7221b402e400f80160014275812b024643ac03182ed23ce492c007869b0755018e00582f105b6001403184011f961d82031c123000a1ccc8894039a4f6107a01ac0350072018a032c4eb03820f541d387df020e3e3a031c69927de0c6c03b4039800a1ccc01a93ef00ee17f4630804928d900d600580050072034c06080d120620e0c1bd87570eb24374084804924f240dc8758699006a088c0e08c1b0f0a046201ac1230092031c282803507fe391c8fc403980720b647e5803905da0b6c16c8709024613ac00580050ec2018c34c8dff071a170c1d540638e121414920403989d6002c17880390446070434d87df020e3ea2023c0870172030c60d81f125e500e600582f1024604ac00285052222479c96d86990e0a00d4203838d208e2f3a01ac6990066391c35f93e080674cdc057403185ae2bb2017c04b2711002e0178775000a00cc005876d1faa3f5c01891410eda07b42cc85ef0bd203fc14285bb0b66456c7f28034806300cc017800b1faa1db43ba8005088e02b40184035a0fa4602018c76d03da16642f785e9090a139c26f85b31fca4604711907c80171dd401c8033000a0c7c192802f0b32407c1bb8047077a0f447f483cd073e0dd41b586c50c1e14a408f82ef0036319c37388a11b9e07cc3f186990c661ccc13890e709ee038401a819708f6002c32b8e110a6a14e410881b1041e0a7403180510f8601940188edf1dc23b9c040830c806300c410c87cd0fa242ac3f88305059a3c1c3728f0080c735a46a58d591b26357c6d0829f00fa128c3bb400b8d3218cc30781870f86105c319836f0312018c581800b1621018e76e8efd00c60a844ba822e83133b3479c8f35083200c429e41879ad235fc6a98d4b1b1a364c6cc82a300fa015c24d8389030e0fc201ac599030238040d08df9039a152432b8e650f86019401a89a5133e488c4d640359d1a00d41a940659e5a389477680650a5903862cc8481292e3b12023c2ef03c100e6019802f00720dd42cf403980720c94019802f03821a6c18f80051e7e1a6c0e08d9f0252060409282ef05d64cec1ed8ee522921ccc1c687df04823ee47828481091e37f201cc325006600bc0e0869b063e3cfc177869b0382367c0c08ee503ee1f7c791841d08260ae42568f0509e6123c04d8dfc806700141928775005e00cc01c811f0252049417782eb27d60cec0704039807200ce0178047005e00cc0c4837306ea164c0cdc5ef0bd203fc25784ee83130014017949d064a0c7c03bc69b070d00ce1778005064a00bc019877500ee04a49719043024a0bac45083a101c31a6489840df8d7e4d9a03bc0330eea0c94002807705d2089410f83d7295501dea36803280730bbca364033805e011c0178325063e04a40199353062e0852019c005005e04a43ba8325063e13ac0f685930eda111c2f481cb095e1a6c01984130a6a13bc05f80f306ca3f9416c8125234e42c40ec4033805e07b4192831f038206ec0298c9718ee40dc9a4819a805f0c7c002819f007200bc36282ef041900be03b8039006607d4070819f06ce0dd41b98325063e062413486c905a2400c0e08487042e)) (q (ReplayFast.packedGroup 6 0x45419f4215861e085210bc0bb042e00aa0dec1bd010e02ec3bc802a871b3bfc679438b824604ac0158f2520f1066e0cd87608713506ca118d34870f033c44f4383a30a0a721bcc5f30c810dbe25e948886db33742c1857515510d4e92a848a86771aec5b4431986321acc35d8b7a86332ddc35b8c54862f346c35b8baa862b141c2c4812916d90c3633b8908861330c43a08c44860b2f9c2c08bda86071a049fe42e98af631320ddd31b1a1a15d467240659dee04ac3b086c10375002e0058064859b13b455042cba89216943c142b38c0a49a2158d2a517010a7e38a8e06853b02ec52b4291824604ac147d06101910a361e09426850f29ec3668c8c850b166c365881a85070eb448142758b360c720fbc58703ed00be0178bb90d662ed2138c6bb0d662eb2137c4e90bdd09ae09581e4820f1834083424d8df63e2a005c00b0d6626ea11ec6b30d7628fa083c0bb020e021c0de422f9b4a0c3c2b4422d997243cc65b420d82de163428984550ad907c60f8820d1a4d08663058217a15a03fa083c0bb0d461a740628106842b11541ce420f872a0fcca44420d8d661ae466740f181e20a520fbc5b3052104ce013813283eb1a0448441f18d6a1acc66541e59b7643e20f0c57f1969076638a902283770eec0d9c8e71dd106c60e69091067d067e32886a8833711545c041898b3648220c3c7e706c210220a3d0f5057504ce22a8c8682332e8c5d78b6b0e564982084cb8706f5041e30581bd204e1b6a07fc44d0f5503ce9d9856881c30fdc7928c0d0cd902c622982ca815f0eb40ee406982ce01a204ec75906f2068203bc0770d6e1ad43598b8c80ef01dc5d986bd199101de35c86bb171d01a61af877080cb002c4df40358d621022017c6b70d76349a007c7090e1e441a005c6b70d76283a002d1ad001e002c08f8005282a01dc017400b801e002c645803480c737c402ec21b003500d601a876b000a002c4044035a222003c005802f232a009c0028e2100ba319c01390e1002a003c0058129000a00d4210806480bb4444007800b005e46540028e210d3200d60139242805f002c0028035015d003e007876d00160014017941519ae017439b82d71fae088c03191af1eb214442a380690415018e88b949e80bb003c3b6800b00ba0df4002802f0e6e0b5c66b941500c60c640ff809d276a17f492e8c60813b00bca0a80050e6e002c16b800f00c6512c18c4063800a505439b82d719ae3d64282949f2362408430f822680bb0014017873705ae5054007876d001601741b681e700c625eca4f8fd70446445a02ec02f001e1db4005800506fe0d8c02e80638e6e0b5c66b9415235e31847ac801f063245342fe8541013a16e489a405d8b1e527c058935b0eb900be007876d001600148fe802f00c63f5c111869b038201741c187df214a03fc6a787d501c23ee202ec00b000a003c8fe802f00c6088c34d876d04423f5c141828f1da2017417680f280bb002c00291fd06da178c436842100b903ce007876d00160dfc1ea800523fa1a6c096810f068603ca031c00b001e018c3b68383214a4444017800523fa0bb4024810712ca087c1ec869902121874a4f4107a3fa1a6c1138d9b040a14144808d4f0faa1f7c388853b1f71018e0179111001e002c00282ed0092018c1b681071b3625941ec91fd0d3204269f7831a820f1db42c78c7a80c7450401782ed2222003c3b6800b000a0dfc85280fb03ce1e7416990cb056e04f4910940923fa1a6c6cd805d21da1f540318fb881e701748bd8cf6805f003c3b6800b005e3f5c0798383227651d2079c00f0eda00bc7eb800b000a47f4079836d01623a04005869b038203fe1ea94c881e700bc005800f0eda03cc8fa8e810a4a304a079c00f00160bc4384876d06fe1c3c00290a50a8e00bc7eb870d23fa1a6c0e080e125fe5322070d49f071a0a32017c00b05e20b6c384870f2052003c3b6800523fa4444070837d07060d3471d87e7214a42cc9108547005e527ca36869b038209ac0f240e1801640a4007876d1e9e002c81482f105b64f14384870f0e1a003c3b6800506fe429409e80fb0a8e488416982b7201a1aba058c58f0335003e0058005006a003a054c9cd03aa296a019cb270b422c92018c5a11aad003e01994150162088c10d800f0d92001439b82d719ae002c07087b3015246ac0188f59041502a604180a922dd00c639b80690061038e69883de81c300cca0a80b10436003c36480050a0a11dc3fd40b1800a00cc66b9415001e002c39b82d7016202747ac895518c102c6282812320424b6c8e582268153022405c80c728ee123204ec2d71b35011e3cc939d14d100e655c8d1518ae3a9c6034033808e00e4007800b013a00cc74784ad0b8a02a2019c699001600cc0248e8f01620e3413784070d8a088c06089330eb23d82058c0490016123411682231e1a197a054ccff09e61d5c3ac80f3092502768888005008e0274007800b0152012417683d9015f1a6c8ef40a9800a100c0059029015248c4966409d801e00e402392b522220274747803321aa0124246838d04de101c11191408067002c00282f10e1e1c24019409d808e00e4007800b000a100ca5c80a900920bb404e821b07bd02761768733013902a6005902905e200bc0f0869b047902766cd82ed1c424b6c388810d12a9011e888809d008e) (q (ReplayFast.packedGroup 6 0x11ec57840f9a82a03e2108d14f060d03e639d88ed04220a74a3682d903624df4002902907960f0c7ce85ff22621afc0ca80f91e7a109c19f85491c92093c2628de6853b084481482d911da1cec63781230256001445083c71dea18bc3ab875b22fa1ce452b838b218a097c14e834d06be0da4266908323e617ec36685ae853b191c3b8421191da1cec001805f800a0f0ca3640038006017c50c8211000a1d3c2b88c751d620cac1cf8e1d116a354208cc71b22061cfc443829d252a52ca02fc68718ea28648988673007310749d74003849a046402f8003008e211ca5b8ca9112e20ec166870d0e1e011c42394b71952225c41d8755100a1dfc9a78039065e134c1a8825121de4364452824702b6166c36585690eb61aa2166ca69186e4624620405f8232093400182db0e1e001487c94b7008e017c38a8a11180e341462b84ed07e5017e94f885d112e215c20c803900be0b345fa89c72576300220cca6913b6310495d8c5286b30d44452429d959e1af458d424d82320a74126431595f22cd487b8b46853b000c08c80050e1e0b6c87c871b0831046600182dd05b600147ce946c8007000c08c80f906290466001824d01f351b432e913127de1a2c39c4003824603e408c829d025a000c18ad4b7108e32a40238773106e0c52197c9fd19aa3c645f64315945a2cec8c48b2e80073644001429d823203e40968005193e093663a80771432442a108c0772215046607c8211065e0a7457f94b7008e0c54221824d253e0b3422e835906a21f1408c42cd93260b3452a435988ba017c413885d0e2a347466583591a4d11766058be1180e271c60087150e850a7607c8211053a0cbc38c824d083301dc50c8de512b50ffe5309492849b1624283876d07fe503c12685e887ff2f247a680050b1204ac3b681e50b6e0ffc11b8810865f44c43458002842311741088047296e2bfc01cc52d00722ae45558a5515422a2438a835126e100e69a780390e2a21743fa832f17ea3acc5fd432f85aa0d44458841905f900e601c8c071a2a346437a835102ba200a108c0f908ba04ac75c80050d2a286403b871b22162f0c64c8cd919f60b54340873d110e22143ff87f5065e0bec1238229042209ac6f24695943201dc8858bc306a2336222ec0f9000a3bd41784399a812379c13380d3239103e639c80f9053a0e6488c812d1cc600f4002869321750e6639c80f90cba0a76095829c81f325e41cc80f9029a117223ecaa118820cc45fa40f9800a04ac1cc87390d2603242848e5701f11176349808f08ba023c38d847c87331ce41cc8687800a1a161e3946c8d07047c16b821b00363ecc230935c8cf302f49824677959a15ec56343998d7e17fc1cc466f8e3e4632336cfcf0929199636180e28ca31944a0c465d8bfe4bfca36465b8d8602ec04380f081f303e485d465784de46b221bc8ed1c8e51b20fcd0cf03f103e680580c101f24c4c21b46558c0a3742329ca2d1642023456a464d9356133c4ce46499bca2b345128b1906922312323d20122b202f48c7443b8892035209ac2d92189014e7fb92f7026a10ec02941f595fa2bc457c8af703ea2bba316cbef0c3d189e593891d1631189630f8bfc895b121c31284ad12124be460f462598564be44e6462399c623dc66046218e4249b230fcbe511ee2f62186c30d15c918767d58af68c372b4c1a2853c88f72b1c589847b165917b65dd8ad715f21c842f1caf115ee34f4577447f88fe14e45a845df95ce2b8c572871d0d6646ea2edc55f24f61cfc7bb8511150e2a544848ab68b8b440c9d78887068e132c523924d149d170e6288a6709ea27622dcc72105aa22422b2cccd0d72348a2afcc51184e31544848c348a87289c5128a1f121228722a0d0c915fa2ba45158b51068e11fc735453d96aa2d2c9018b2c8a771bac1a29166843b494c34c821c8a731ad4840452d8a5a2aac2bb8a888a5b16142bc8cbc8a4b30ac48e8c1e8a471a2c46c4517a30a41fc749451198a20d1c55844ef98760d1c54d44eb8d6e1acc56744e79f7e2b92269cbf523122952120c241227a236a266cded0bdd0c3656e8ae315b60c3457344cb97ce29247e88bea89731ae465344b78e161a9a256c9d5249a272a054cc1d186a30bc054922e89473f3c2464497a95a51b2247cadd11ee2b6a244c6b90d662f7a243cc2d11ee3082242cf9d0d31120e178821b0ec106160c289cf183e0ea461f448193a2308452f83a9189111fe35c908088fb29dc03b8a190e7d1036206843688f70d148f244799746023465944778d7e090420b84da883b107456986bd163d11ce90c895b0afa28ca1f9c3f31a2a315c0ae8ab887ff048c09583152322066c05d83fe88e32a442bc85831649117601b8b2115aa36bc516426fa22a09bc8054445968e2c64593932b11ed108655288f714fd0fc61f88b910d6a2ee220fd0bd24c9107635b86b515890c5e399858d1bf60ff42a1427184e20c5a20dc25d2189106667c8137140d0e661cc862e88274c9c3b944079bda10e21f1c10707c5101612d80f088070e7c7614401a276476c2f743ff8d4208421c1c12302560e0a148c2d91dee0a421f9cd1d1a2a3414508883f180d0fc635e86b7199d0f6622683b520e90f5e16c8df7032e37ba1ead28718410ef683680431bdd0eae22083f909e10e9e68d86b919850e667928516822b) (ReplayFast.packedGroup 6 0x1c6c7518afd05f20d446ea82b28197505406541b19016143c22d8840819703e458d80f9019600040d883d7000a440c4478857110a3f14446877b0d8611fc57c8b4703a6090c37884cf1bb6476416292c30a1e1d7c5e582951a221ccc1fe82b90c0a3f32121cc0507e6344a0e9c6c30b1a399c05882f90de2376c8ec82c50d96166ca3a81a5240a027c0de41b1877a03e423f824301f22be2065c0cb01f22c6a065c0010aa2000406580f903a6291447d81b11809016616c80590c7e4cfa0e9c00101f2032c36183bd11d6074c121cdc1144d074e38d830881971ad435893670d6223ac3a89103110e1ffc07c8c05077a315494290ee800716041d6938711ed0006a0a80f9000601dc0008681163e1c6c0658b2d0252324c515858512b5032e2c083ad1f8e256a000c0f90006032c339912d0e76070407980770e3600040c48129049a074c94d895b0692289a0e9c2d9025218143b6858f04d60994a3e81351b0208dc301881080031c6c07c8003019644b439d81c101e601dc0e9896112b634fc1a2834916522d1c57c8a2705b23e54034811f167e163400041d38e3644b433980f916362ca42c0895b1a7e0d141a4888715f2289c41a824305661b6470c85bb09a506261fe8667014d03ce567868115a5000e0658189000a03cc0948e1d04ea1c6c3899103110e000c35d827b205e287488188870e261aec8178885107a103c319857d275e261c73e8a2111aa28140eb81371062168c4b181d30cde14cc15784a684f72c642058a248007440c447885722221cec002812900063874566827b136228cc95d8b8884f7440c4478857110a20f41938005081e18cc35c857d08e60b2c13d8989145e28dc1a581370b46208429785330a020fba13dd103111e215c13d85a3257647644df427b936a0ea45d042758e3603e4389873d110e223c42b827504f60c14a468a26860b27cc54192bb195d09ee94d8cbf1ea216ba13acbab137628ec95d8b9e81e7062406580f3151a03e403b91110e36440c08c8383110e223c1a2838d10ae178c814919b04ea2c4c5938b2d23b2166c18e803284eb20d45468eff1cb20eb458a87331e6d03ce0c48a8d019603e45a38b1b16522b3c2738119111e0d141a4885715f2289c13d87eb23b209d459f400185b204940b790e7000203ca13dd103110e20d488880f92052466c77f8f370e66340a0c4c0cb0e761db40029111031204a4182418981f201dc0c48383071a09ec5228b1e84f703e41c69103110e218403b842104f617b430c44218b02111213dc0f9071a440c443882900ee046413d84210bdb0eb4222ca451659108623784bf26a50e3688188870e3631d408c88cd190a23dc50e4383958a2324563418981f2062456743058246000c16c9029025609ac75c826528fa04d48e1823714e10a461148dd083131a1c88880f903122f9c0d88b97179a4eba0c4c6872222032c07c818905220c140d8cfaf06a206c2148c0cb22221a1c0c480f9275e0d140d842438b2640a43f2919b1e6e0e34383816f25221a843d341b1800a3ebc9a98e19148a0d3425784e918aa111c034915a8313440c44388350e3603e439d8003179a0b649d781b106921d0454e88cb0841032e07c873b011e032c07c8189222204a439d80031bca01dc8818119111a1dec1218349144e289450e8a2921e609dc3788c92848726545668a15159e2b4427a82430b421624565424385b21cec45a839f06561ce4148838304ca04d20c4c0cb0e7600140949111024609ac001812b05b602ec132947d048621b2065c0f90e76023c0c4871b01f2111434a8077151a440c446877b110e1c4c34e902f0f1e150c2f6902901962c4c595939b1659032e16c9103110e49343f580cb162e0dac99f469d958a23dc563469581f2440c446877b169e2c6c9cd8b50831303e403b9103110e22343bd86950d3e06249268b1f0d3a2c720c4cb2b0d3a2cb2065d103110e49343a08b1f162e2c740c480ca8d3f2d3c5a8869da41222ec9614695a206222444380f900ee1c4c63a93af190a324c34a928f0d2f2874a4a8ac48d2b29bc513468781f201da161c2c30701197604280890ad5093e711824e841746142839168828b05141054647a1a251ac2f446038b6a114c3da45ef9ada17ba2f2c6cb280516be35e93ae89a723ec6f69352890b1c2c96b445d9e864a048a7845c822b1cdc08a44338c5e10cc315447b83da164c8d2445da4660c4a217c7130e36229211ac235081110661e583b92141105e21785e4816316fc04c858d01623f6489a825705290fce1a89214865f02f48c5430784a23362143ca7f14fa3edc5404151889e4334a449469096224ca07cc0f9128e097c80d811f053a0544002941524b63e7417584172961097ea3680f9000a0f0c1de85ff000a03e445b84270796494c096810d282a1cec29192ff0e7215241cf80f9000a0ee4a0a85230e3631bc39e8887106a0f0c929859b1d5e0a1c29086cb111e215c3638de7286623ac0548e1f15b903e607c946c849f456c22340f9860e03e2108c25f139103e607c824f023e40a477b829d05b21cec1978211226251f4242432f81f2093c77b829d023e0b640028f9d2262105ca3e424f849e0c1e00282cd8d7e5292127c24f28d90a7630086030035093e07c80050e3631bc39e8887106a0f0c1cf81290d7e4d9c54685211656)))) (q (q (ReplayFast.packedGroup 6 0x1ae416587210e7a221c4308619074e50d41d68885107a22cc2f890f3000a321436188eb063a014e16c825d1bee014c9b0802702f10c76000822104360f5474c831d07c20d1c61a89cd185a415429243e1931e296c28f8a8a87ab2a4c1a38c32874f0e7c002876d000215c4233845f0eba1b0c9418bcf18ea01241378e9305de4ce46ee431da3d20f7a165c6b90002084c1ea9435074e154411086c30d72084c38d91031166221c44288611f8a18641d6831d04ba039c16543a78426323c38d8e2f073e0eb41f08e9305de0e9a1f0cb5f069229221eac001042633b45ea8bc31d261c6c8f643a99e1244ac42f43a78a760e36825813485770b9415d43838886091c356434b802a014a19ac127275d0cbe3408b1e863b1d4c2658bbe861b29341a38bc086131acc1d34307998215fc54241a78d72069c39f42cb84462d6a15dc60d28f908be2c6822e85334a2c74b429585ae326a0b8c01102e1058635f8160850f15cc93f40ff8c1603fa00ec509003904ee09d864a80e71c3c03942758e4a0f8200cc6b3003107d62c193fc82e3030c0b840cd8cba03320e9c56f00d50586069931e827f1c94930410f821e3c6a058c587249d014e96c8e0b08ad000600080f90e7602c400280530ce61a0409f812907ae4da40478ea3165a2bf45a5949b06a22ce47e486cb056504fe07c8681282a0ef42a080cb8d861c4c4758ea308fe28ac57e8ea71685027e1a88e1f0b72166c73640678f921722029c0b1220622343bd94150e36000407c805300ce1b2c09f812907ae027c1628fe10abe36d430f8beb12122f7a04fc0010d8602c409f809907ae04a403386cb21060d34757859b00a65054a3a8905052a027c12d811f02c247c40f183810eb203340658db52701058607c81f51b6a0c3209fc0670d96014c00086c3220622343bd8005282a03e41de813f058a3f840b086cb1d5e166c88188870ffe1c6c12386a503a6176c3da8314827f0ef43658eaf0b36420c3619103110e1ffc44280f9052a091c12b86a503a609d43da8315050e36d463c93af1fa20ca4526813f14950a1e881888d0ef61b2c3528eaf0b361ed418a86ed097e221441e80f90e760ffc9d782871c3a09ec26783d4850f1a4ca3486db178e187213ac71b04ea032e07c81f480cf014c00086c3000a06940658287059e019c14c8d61013e047c15d4067834a505407c8005050e357416283d702521b0c8818885107a22343bd88870ffe1c6c12381d305960c1c7f080670d9a12fc184831d072e3fdc092811f21fa376421c431da20622343bd8fe10d9a22147e2871b0c461bc465c83f317b90c2639d8bbd246a0c243028dd1095a1882184c8f718490c1e38d82428597047c09281bc850f06943619475120a01bc04f811f017600ac353838f072a11d421c4243965a23dc58f40cb80021b0c065816181e2010c14c40cb81f2000402980cb034a50546ae82c5077a1b0c88188870ffe0014123808703a605840cd83070e360c540339103111a1dec443884510c20b2c7e882431c3a0e5c2218309050e118c37888c71546104437e85548487440c446877b1fc21b3412186f1155d0b2e9d783152206223c42b8885107a22343bd8887108a0c7470e839704f6110c37882ca863b440c446877b1fc21b3412186f1189d0c5688188851f8a221c38990c9275e144417f941714a60fcc55442ff989216842e14161a206221c3ff81d3110a1fd4446877b0e361cec93d85db1fc2019c36886cf0d9a0c547e885c506a20b5470f9171066a0bfc0da807d020a0c743cf90af02c215342d08aaf0caa104218ec4d109ae2a0218ac71b00ce49ec9d7873b246a0c543028dd10a4a13e41814315a4f61c6c47b8242819700041de81a500a61b0c88188870ffe0014a0a871b01f251d44828295069e091c0e980cb0246066c095907f23b6196c3538ff708710c1e3a9830718f10c26881888f10ae221441e8887108a20a49d783091fa20a1c6958aa309de293482a8990861309ec69582cb89020614143427b988613bc5e0905513a5032e07c927b0bb607d47e8854280a700043619103111a1deca0a871b0aa24da447583bd00a61b2c841834d01960b147f080ef04eb36d424740ef8e3631243a08c3481974da436187e50eda0014a3a8905052a0e041a786a50d46079c0f785e101de449c21c405380024da406582d11efe00040d294150e7603e40658d5d058a1b0c3f2857126d20ef447585512206221c3ff87130532091c02981d3049a090c30283971ba2110c13a8fd10b8a263428f8a7c84eb1c6c2438741036109365439417184d090e88188870e3642743668c251fa22a120e9c75109121acc12894a080a7000436181a5282a032c6ae9369077a23ac2a89103110e1c6c73180530c0a0e5c7fb92f7286619c438482f106e6094a0d8d103110e211438d8c2b26f23ed4243405381f20f74162873b0d2606c487e805283631ae443086a70be2231c6fa80670981032e9b483bd0d861db4a0a9475052a095c89d832f1efd02c600080f9019644b409386c303a604a49b48d3f110e221441a8fc507ae2b945948b47062a02c459f81b11635074e00281270e36000407c873b077a074c2a8929b011e387417c8af90a72090a0e9c0f9163603e45e68001077a001438d8d3f110a3f140e986b515f2090e7bb8a2683a71cec04781270ce6) (ReplayFast.packedGroup 6 0x21840a880cb0be21c34305860d0c0a185451182130f1a0bc43ba8761214e2a543668a928197054402981890ea2460c002813901ae1b0488188851f8a221c422860f01960a546988290852b1c6c39d878d0b4208f4365876509fe0e5ca028d6108860ae46be8dd106522972148d103110a1fd47e2871b0e762aa4525829514be36d41a882d521ee1b2c17d82911531032e02986c10e36288c3c685a10d961d94353889d0886032c6be86cd0652299a0a8c0532306289206bc44f0b16399c03580a301ae1c2c5b640d7a546035c12d830e8147028c1e291a282730014029918303121d4c3609103111e215c4428fc5110e2114444911102a20b2c1a4834702720c0c30283070b4208f417e84f509fe228c4da43078c0a001438d8b7305b226dc95d8b9b11461ccc5c981f58e2213dc0fa430380a6440c0c4875302a2460c002911105960d241a38139110a3f14565878d0b4213d44de86cd137d04e600291830e362e945ba82d902722e74451874117290b2e02986c1220622147e28887108a222451282cb0c0a288c11e82fd09fe228c51042cb8ea622147e28887108a20d4444805314461e342d086cb1b060c0c386860d0ec2429c1658dd714690c0e3c686cb1b061b0439d823d05fa13dc4518cd326f50546888800500a6460c0c487532206223c42b844f0b160c1c1a48347159a0c0c06b90cd0a1a1b2c4188b711ba60542183d1832206223c42b8a250606035c866850d0d9620c451043038606001217ec78d0d9608f435384fb088628d416c9298859713ec50f429584ba03fc36081b5113a3f0436580a324ea4b1211ec78d0bca467a0a8c58b0d8205420dac25d1136382c7c28e228313062400281b504f6014c644844f0d82141c45183c10f6a511c0e28c14836b00140c480530d82440c4439295275e1acc14a81b5169608f417e82ff1dee0b2a17ed103110a3f141a89215168508f6359860f047a2ea42d084f500150b2e12e88711f0a0d343488e22836b4ebc35981b4852b4ebc3598053052a0bf403593af0d662bf416580a880d70974438846900d50bf60299103111e215c5ff82fd0607074c16542fd81ae433428686cb10622fca165c44f0e16350214ad3af0d66440c443929515a505460a892a301ae4334132830f012e47c20e9c70b0c16183497681d3078a428a13dd27d0afe4aaa137c26f0ae615e4558426f9a1a15fc554424d86622bf20dacbf914a62ffc2d084f51389069e5d28b7321ee2e6a0c4d18300a5061628380d7a19a372c3658d208153440c44387ff1b6a094436582472009014e30780a9065e035c3618001042606243a890f30ea6183c002821b0152014c38a871b22063f744438885111e21147e28857026a09bc74c81b5034e066c70e82cb282e06120d3c7150c1e014c05481892206221c06b800104261d4438d8fdd110a3f1409a81b50ea60014879826f049a3a6437e86c30442086c0d39417060630720d3d103110a20f437e8a470596069c52c830f07fa1ccc04f41b58ea61d44540941718450626307800101ae086c10980a900a606d4a1a828724f645d438d818922061b0c7ee88851f8a04d40cd81e1059506d6307847e81af183c054832f0c1e02a402980d6834f2634523905714f906260008213275e43cc18340d7943a379456294b507a502a600280a90d0219cc029873b0002035c10d8221034e023c5a58541052a062444d89e71671069e39d80050d0244b469f8887106a023c5968605052a51ec1d08b3881af02a43408c9300a6379435c910a8153035c02980a90002084c35c9103110e21844478857110a20f47e288450e3622cc2f8821b21e6001409a81a70b0a37049d788f303360c540da8e1d04f606160c28480836b485c62389d7099e07542ea41a7a206223c42b8885107a3f1438d80010436069c74c8e1d03360c5417e928b036a4db217ec4cf23b2143c2d18a98836b0c34277827b0a3e26420d3cdeb0336032a0bcc5a323b102a635c80530002084c881888710c218641d688851f8a1c6c45980d7026a440c4478857143e370405441358d860b6444d825d01cd035e029871b034e000410986b92206221c02990f30e3622cc2fb80491ede089c17788850fea3f1441487bd0dfe2864101886d1b02056c1a6908323e650c425487571ec2432c06b8e7d05f60bf415681b519261924407889481972abc5288aa707e62992029c0cb065e001406580010e2604d410d822102f2014c0f285171dee25144ae88dd1d4e2532029c0cb0002084c0bc90f3026a1c6c7ee91030be2221c38d876d0e261b0c3ae88eb0ae2014c13782cb282e30843a08c1c8597440c4428fc50be21cec5238a7f14b20d446da906b28621b2c2d482b91ba229f2137ca85282e30920bcc13501961ac435988eb0e3632ec2a88741194d04d600081350b1e00140248227040a2f3c8888fe91ede032c109807721e61db4881888710c218641cf8e9305de195c86293392542079c0f786af0d9647c49bb8ccc826b032c3899103111204d43a986971f3104d6000821300ee31d4a1a40cb8e7604d4340808f0c0a05e436180cb11d6014a0bcc6811456161475186b9192639aa09ac00104261ae416587210e7a221c4308619073e22cc2f880050eda0e9ca1a81790b1e15445e780491d2609bc99c82ef1ede1abc09a86cb26ee3baa0bcc0010426)) (q (ReplayFast.packedGroup 6 0xe00781290e76025c00080330442086c0079103110a3f1406e800300b2215416c88710d9619941a687668007025c307847f00661b0c04b80010442086c00780030232166c75786cb023e06f2001c0970002084c7ed86fd0be243cc38d80330d86037488188851f8a221c42288350442086c002800f0c1e04c40018135047a257c311812f013e189209ac95d18422f5c09a822c8263025c00082131fb61bf42f890f30e3600cc36180dd220622147e28887108a088410d8005001e069c11e896d0c462f94617809f82620ff404f41a792d630b45f18cdb026b0ff4399809f87be1c3c04f40dda20622147e28033012e037435986b905fd037601986c3012e000488188851f8a221c41a88610442086c1098005001e183c7ed86190be21bf409a839f0362069c00180dd036a257c097862d0a3e32b20dac8851f8a221c422949b047a32aa0d8c73b0b1a399c18781190b3629cc85b8eaf2016110436584390d2606f416e902c834f1cec88188851f8a221c422860f25c21704668887f1f5a47cc3658693072e110c2aa81b106a22f8a08cc58d240a0332019c0970002003c307803301af032c8888bcf009201a4002805306ba134a065c1ed0eda0bbc9504033801e04a404b860f00ee00041098fdb0dfa032c0199103110e20d4546851c8067001404b80010426183c03b90f32206003c4478857164e2cb45958b1323b20ff4399859b1bf600ca065c0970002084c30780771fb61bdc06b80ca82170bbc0fd40dd93e2526c4f740d7a206221c41a80030c1e2a3412181190c4e526c58a40cb812e440c4478857164e2cb459181791625025e0078599012e029481e80d701ce032a06bc085013a2412065c005014a1b241348599081e060406582bf01ae1d741bb82732816377c6ba8f2701ba3d12073c005023e049408580bb07b2018a06bc0a504d2060408594431aea377c0fd88828197042c7b24097801e001404b80a98eda07b47644097801e04a43609103110a3f1444388612222003c2cc800501961aec054806903a6035c0da80bf0136139404b84910cda047c226839f1bb2014c073861281af003c0c4910308b2035c16c86bb034e14f45a58f951685069e35d8005081e069c5a4890f12262cf4366829515c5069e35d871b0fd646ec5a090f30d9a069a0e9c60b0c1a006a06bc6bb165a2cac45a92ef24120e7c25f904f006502a606580d70c0a074c30286c1220622147e28887001e0014114878f068a15ec0548ae284532bdca4d8af307fa1ccc47a86cb1d5e1e342cd831715e9074e56e8af1068a02a206bc0cb0d76035c1819103110e183c0e9878f068a15ec5a4942f0bbd074e35d871b15f62bdc87986cd2376069e13b909c81af1aec1818add15e250bc59540cba206223c42b80d70195039e13280e681af2b1c5668005001e15ec3f58acb03a60622065c6c12206223c42b88850fea3f1444388350c1e003c00283070612181406b831501962d94a4d8b6107fa1ccc47a86cb1d5e1e342cd831716c5032e302871b0e760b541a88db51c3e032c17d86cb045237440d3916126790c565ba949b0af62dc4937839f214e2dcc186c50d25d90c26184874f0d66155a184c30315a22afca178ac0860f2e545af8b6f1c3e0d442d080cb17250c0e30d8afc85ff2f7c6618cb112c620c487b834d0d964aa461342fd8d8211242589406841f0fdc10742cb8d361a4c1fd843881bb0a8c06e410b8d92166408582ef1b9d0a163ab8380836b47c40da424d8892388a01dc4930076122a0fac44f252106d636090050d4e098c21d41898b32113c86687ef02de374c28541398d82113c866813923e2522209cc599089e05a42b540d78c1e1d4418c80a901ad04be8818887110a3f143078309184604bc7ed825d02721b0c0734171a6ca388a09cd103110e218438d86c307ae0974954821326ca0d0485c816723e2188a097ccc3249a3392029c053214103ce0e6814905ce0cfa077c15d22d9035e359833a8197420c14291f280a709948a3400f80a61cec307800f225a1a0400291830e363a8c515808f169618142bf9063110e233407980cb02a209345a140cb8c0a1b042c5806b0146113c8718ff1210e4a8c12d802b02e247c47e78c10801f440c4428fc5110e20d4430805303121d448c180050272035c0658347036a003c2f8870d0c161834302861504260bc43ba8761083603bc57a878d214e1b341ea400f836a0624065834700a6460c002813901ae1b0488188851f8a221c422873b0c1e0b2c698815105fe003c3c685a1047a1b2c27a84ff1ac20ae46e889ce801f1b046988151068e1d44881888f10ae1cec00786cb1ac20ae46e88c3925762742007c0052206223c3d6888d0ef61c6c75788310dda166c61c85cf11461ccc61681f5001e04bc0aa89d0859706d40c480cb068e014c8c180050272035c88188851f8a37ac0a882ff15ea1e342d086cd09ea275a0dac18901960d1c0299183000a04e406b81b50e1a106c57b41b58312032c1a380530ea2460c002813901ae103c3a986c12206221c42284590e76183c0da8d3102a2310c628830d12a2253c14a86cb072e358422182b91ba249642774295a20622343bd90831d5e1bb49628355036e16ac148c0eb1ff506d68c18deb15ee054616c81b48197014c0c487512306001409c80d7220622147e28887106a) (q (ReplayFast.packedGroup 6 0xff468482f300a20b740428087010602248968de31af23c547ae8f571cee0364a2f84a1103e20743d481431c660c447a481af05510b7612b85fd226207fc7f58d0884af44c489e9137018a0512124d169238d07f63ab92f304920dfa01fd131007e0c6c214843100c227e4805915103fa51a412b42bfa06a152212bc3b316a907f601f900b28d2018417781ba803f007c01286dc83773bc431a863680831cbc0dd8041021a5072020c1bb28761cbc7ba875703fa095c2eb8485008218a212bc74b1eea1d5c0fe8257007e402c05e83210291095e318862b0796010405c88a083fb06eca1d872f1eea1d5c0fe843d07960f0c21f84af09e202e42428f9d114214dc810862a83fb06ec21e83b91eea1d5c3a5923b0a9218ac19091571c8d06ee7ba87590e5e06ec0fe94c51d6a0c8c0e641fd87fa3dd43ab83f9063617fc9f481fc83771d2c397853522620fac18d41a5825a0124814409188c602420b6c4db25d104e638a86b310b902661099130809b2a3404c804c8263113c0384099813202d691c8004813302d4026c1310ae20cbc7338c89009a09a404b816d0132085ca0a40b599120cbc0268269012e02d439d844f00e2125a098c0b500064264644832f012e3f2c09c8c89065e01341348097026104e6644832f012e132417441318d9605b404c8130816b0cc454688ef1911026616e82be809b322454684090cee0a7409c804d19be216c18f80b504261c6c0dd8e2f073e0162026cc8902722a3433b80a50d9215c4227816d23463b3c73381a50962478412b92a32912026412d804d124d04e65468677191215c4279844f1d9e399c0d284b1014a468c0b686c923c2095c951825b0132013427383b500090266364844f253a3b3c0528dcf01320274726813884af1c34382860d0d463ecc46941a5814a468c0b6844f0d9243340d286ab0e161c343828257288e13447d9947489e732245468677053a102466f800310b50ba61748c30842f085c10090848813102433b44ef864a0e6a204ca8d08120cba273c30f270a00aa0b6c16d0a2a511a264c7270ea60d443b184c911510f46723825e819b49ac85a85ff254609941e880cc89bf0c3c8b444d18b323b3c7268566853b134414e44d38d1e0012268c0890172031c47d8ecf26ba0f0c279429d8d8e088c14e862f099b0f0c00244cba792306a0ecc08f03b10bee0ea82fa89834d4c127ce19095e001403484e9049d10460ea857f0bb10b7e2a685c083d307a406a41639e86099416f8f0b0982104418f8163209504561ad82df022a06c2260c6050e6a206416f8f0b06b60c7c5c187111c42165a19dc35b063e0cea256d12f2435058e2ff831f282a3fac0b144478b2607b42238f710341072e0e58ef8894f44c418d804d0d7e087c64180e2894701ac5044491844603e217bcda305ee3722150c79716d5024e1508092891f1d5c67a448d8ed61d12243c50d019112162a385490a1a40d2240c1cf269911ce04180890921104e84d877087cb049ca1a42898d66104a06ec0dd012d07d6144922682c3148c00240dd8b1a1b0422781f50fde374c38585dd01b901c6038816121a501161e1946d0bfe48e4362948900e2379c06084dd05fa123402283e488db15ec7419499115111a61fe873329010a2e2d985870515119e29b853f204108f64438885108a3f1411e4235a29e08d4236445f8ed23f5a02bc9870b06267a028c05100ae35ba22ec6bf07dd116e43e90c685331c1c14c44459cae10e221dc12721050516024821f028a3faa210c7050909106e36b94088823453c9da833c828b1c2c30087371fa60514015440d8b42419c853440b99464afc36f92968813162c48842fb9cde419485341bf89c6164452181bf05f6172a1ffc58f09990fee1e38ec287e72d6435b8ad487df17fc20443e1873e47021edc09721690f662ff90cc87a7168c1e7c5d11db6489a1e2c4b3224d0eee0ff846c833f18143cd819e874f0c4c868837e872728b41a38afe86df1c545e8435d86b60cee22e873516fd0cc65a6857b165d0cbe1978b270aea2cf2197c57326650ca62d1872524ce1fb486c431da10a01da18cc2d7016a049408f90e9276d0c5635986bb15a50c2630291f101aa51cc3384307933a0eb44cf4303975e27040ea8a4085ff11441db931685f71b04060844909be24ca16ec3c50142468a15fc21901424b7c8d142998e161c3c440429787262052143c7150d660a1a14ac6cd22fd0a1e39486cd050d0a2686b8814850f168c89f41e1a516078213bc9870af2268a0f0c299050e07820e2c6c1089e413c26e94890e16511c6e581c527a1090e8f89004845b0ed402c40ff876a03fc226828904ae128a114c08701060a5a0e9c40d0f4906f63618461072d06d6387879083630d6c8da41a78c1e185c30c85f30d66159209ac6c1079e04d402941898d8211341da9406826b1b041dd844d280d04c605d90cc825f0f6c9f141198b32028490540e7811e48b206ec6c1202e1a9c3d5809b23b9035e1b786a6813f1134015409783ea1c2c0c440598d821664263935d089a018a001c00f0c1e000c8c1936901ae0002001c0030d02003c5a58d3f110e20d402c8b1f16160eb48fd4059800634fc443800f02521a045a5873b0c1e023c302912d165a31cca4d8b3901ce155c0c487eb1685000e00780970002000c019c2ef1915) (ReplayFast.packedGroup 6 0x1a3c9804041800a01044d08083135a1c7c058871320c622240e4899d0d6a29ac4d18e5f26de267a0e4c04100ca0014362859124720f0c1a9408380ca00143478968808301940208ebd000901060028041133e07244ce8581135a03e405888bf0922089410f89950366020c1ef89a8839301944cf804103921c5c73089a30aea21644438d3f135907264d680b10d6e072210cc223226101960588065061a086439682c884332694326821905ba268402683d313510c3603293e900090b76032804180820012164c68909190866032817982760012032c9ad1a7e221c0bc89a5135a1c4c07c8491043e26540948987291a0864032899c8433265445f948d133a08643b04179935a26940268179133a03e4058864d0d6a1c6c28792ef221641244d189a90b36168c2fe89a10a1a1ccc8108491044a4eac164831714310726248899482f326b402689a5016200140bc9239078626844d48d3f111e215c90485a1061a268a0bcc9ad134a22f445c840f05ba01340bc845924720f0c4d48c6b0e3e1cf44478857110a3f1490992bf25f6168c9d286d50da6437c2e84179934a26b416e871f02f20e7c6b881c882f326b44ce89a50e3e31ac39e888f10ae05e405842dd878e3a4c63689a30f120b7432641c9933e0134822401f88b2183c45f82a713420c844d287690b1e50eca4f85bd0392109c1db9293003e1092190c4590c9a521415389a1073e0cac3ac9320854f02c433a85f306421da4366838b13463a4c1cf9139054e217c25f8fc50762290a1c5c57709fe16a40ed9227115221844228f9f10290c8622c80b1134a193419089a30b3a076a190ce93073e5212058c0b116b24c8c59c832506422ba44d5944326ad0c86058907316b105160a285fd1fd5046e28290210715032e16b833d0ee240a4100914f02ea012449340b18e76046c24b8887106a0c8459c80cb169647fc59681290161046e1d2800500062d4463681290e36046c39e43a5965a032c5a5832129362ce2190c73b016204a4596832115d2000c5a88d3f110a3f141e88b430a1a0e921e8c0cb169648543f5835115f90e9607c82231a7e221c3ff8ad30b1a0e9457e8d8f0d7e392423c432182522cb449182d70e6e049c66b811f24e2121c5a142c19e160c8200fc011003d05b6160816c85ff142417f43158d021e82099c513026503de2ba80f6850718244b7425f8dae452a070c60701c108563b6881084230314108420f807a195a0dfc029042906ce16b91e8834b1ad437841a38c16083a083c581050503d6302810681b73bdc73f40b1816226aa065c0db19160c7c07a8b5901b6248c0018b51098203e424880ca81eb036c1928c8a81b726ac515876d124602c4991832509de00145aa9073207210d43a48ae9288619cc34782131f4e1c1c25780f516a22cb42f9831120f62b4c18a8c93163e18542c28e3e81632d64515871b01622cb42c187411a7e2d0c44388350a420e7c06d8b51119a0eb456984a3163d02c65ac8a2b03462d440078497111e215c0d28b39257602c45a541a596b2068c5a8800f05ae048c09589230a0a1cdc06441a396b2046c7e19103167231b40df411b89222b4c12f821f044a1c4c515892311120cbc58f86c5079a06cc3b040db9456160c2488c6b19261bcc85a841c816312c45ac876d1246001438d83e5165a398c3a08b430b0e143491085b3051602c40ba8173181e491408d80db1c5a0c841e881a50d26023c1b481a327190f960028a2b1246163c451826b22fa2c7c000847f16a21614109821b0006324c1f244b196b22ce43b68a2b1246001469f8887106a4624596858f0256048c135864700520b6c1e88b510006049c18f94151eca0c4487492890d2512be1799323000a0c942778b3928862d5412081370e5612c425790a7168512c627c88391066213c41e852f0a62166c2d18b4b2072483470d86730d1e2c7c31c8dc716a112be9918b390ed6462451591e1095e1afc5a844afa8f61b0458f44a19b8e0eb49964291a20622343bd86cd2106482421f92c323de0a4224bc12722050a460db849d05460a421c1c15707060772247c3b91c81115e0698456837f19cc89681270cfe129c0e041038782228c2718ec3037e123c2838f2f2166040a23ccef7041a4652032c12900c9108e66b941505ae0c7c2118dbb03fe0a62197c349065d118e40a886110ea217c7e286b30d9a481ca429227283e1bba21fc6cd0cf64b12218c4791541102662089db026e2f121f5d2b925f10e661e383ea8307060c1cc40418d1e01021f5c68b06350f2e0b1800286a7138c803806f06a50cc69df862a865f161435e877286470d7c1c043219c460cf20dfce9d037d0c46095826b0052086c92842e9873e31aa11ec4fb04790b7638f83cd18d61e2492f84bf08864142154c4eb08fe1acc59482a91a7e221c41a90a705d2221c41a80a50e9e14841cf91a285530aa416e871b0e820ba63598b3e85bb1acc59442a98d662ca43a78d3f110e20d428e86f920c6221c41a874f05520e7c29042a989ee418c359888f10ae221c3de874f0d621d446e59447209e468c97685dd02b6022c0c78aac84af1c7440b8640846751c431d8233104106be73389268287356c6bd40d989a61d1a041c6b70cf64eba028c1cd289a4c1c2b4403f807e27e489888ed028900fe898803f0a52103c0ff82570c66))))) (q (q (q (ReplayFast.packedGroup 6 0x49c0c2827a80930d2435d800f024e50d48798bcf220615fc35d888710c218542f8804d04f62d24024820a855b418473190188317062c3dd9128843b0d844064057a26a015a07ec2872222087410d907f01f908761439111025203f41e483b711461d84361840482ff430c7bc82be81fb0cac3ad821d04520ab4176875905de05fc2418fa708b60fd407e8438855b0ab410ec8a3050e3874a4f800905a208743498ecb075610f2156c32b0eb63b1ca4e88a31d260a6c1a7887b08720fd43b080290d86183412d8288813f022404f42898d52528c35642878a0a4eac09586c3024603d2120c42928390826711833e834f371c37e851a80130c94004411780aa518a05bc0b7041251fa08ac1171e790066897832280130014839839b22221dac3a48709050e322c15684351f4e01243a6868f0e0a460c0048d9b032a0b249b986c31bee4ce4356948904ee43741be40098ed620240d3839b20e609043a680050d1e10d410980b100320a241438b351f4e510c64586cd081e1d2488886730e0e0c442c78ec30cbe01dc21384170b36489c456877b0dde0b141be84c5022a04dc0048d42855b00a41358e62850f10d410981a70ed602c400c874d000a1a3c4048b35086a084c0d3876b01620064366874d000a1a3c3a487190e1241cc1438e830ec60d34a14837d04ee0cf2143c4350426069c3b580b100321d34002868f0e9219cc3838809055a2d1c1438b28855b1b34002907b02522d1c4578857115a1dec6ed8304851310d410981a70ed602c400c874d000a1a3c8398ae4838b229442c9196834f1dac3a686730736071416e82ad1916001421a868f0426069c6778ce915261acc38a82890c2a1bf41648cdb071a16a47c88c328513069c1cd82ad0512322c0e28a93194a1dac3a680050d1e33a438a8cef0d66213c40383d505920e320d3c43504261dac3a680050d1e1d24839839b22220ab464582dd0ce61c643838ec30b1e0c1c87c831120f60e7c20b820100ee25e42cd830d034e300c55a8a0d17623a9466341a7834e217c7e282f6861b30246668abb14263a945db42f784821d941a6837d10da0b1451e87f3204a0bdc5ee858514a10bde93b82f708ca3092183c76b101241cca2142ad85ba07143b587490e0e0e6c4049073000a0ab483d830d17d10ab63b582dd0736202483982ad07362d242be876b0e9a00143478749086a0e6c83982dd038a19cc38c88090b460c1c6048c0309122fa42678129209a510c4e18fa70d9607ec09f852b274d0c1e16e876b038a0e6c4049073060e0c36a21935713f50c1e3b5874d000a1a3c3a48435073641cc12086730e321c144049443060e4d5c5094307861a1ae42d184cf209a1b2c183430da6ae2832183c4cf0d6a15f410983070a2e3a4c100839f0d5e18642218867105a21ba183c5a30b823bcc1a6813e838b071416ec76b10120e6c59b42c98ed61d34002868f0e921c246458587251a366a0e2c5190ed61d34339839b09f2001421a868f04260a1c0e28d1f1a460a242b282a7199907161cd81c50ed61d34002868f169d07163b5839b0e9a19cc21a821320e613e440486b3038a0a9c156cbdd28864d5c4fa42a7875a4c4428d41c58d661dac1cd874d0ce60014347843504260a1c27c87170a32202414482a70c320e7c0e288ef071a17ec6858aaf1f222bda153c519009a219c41d8efe85131dac3a680050d1e1d243848c8b08be366a143d1ff106a214c2bd85a31dae174c1a6848084ef412c87a4233855a08ca13ac2d70c7a120a12ccb6700062daa116c57f0b4609d420540cb8bfe39e41f794690995020e38a905280cb01c407c405784360a6a020c35125b9007e00f804100ae23bc4d6405780ae032c058405780ae007c094804c80af460c020c99d00ae02c400f8041134e4c8c2778129134226a491f899e80af01044d380b10d66007c0328715135a1a04881888710b21604094899e803f007c02b80650082269c38a80b10d66020c11689a5064a4c8c3b58329134108b60588115010701044d386b3003e015c0328083135904563b68041134e0c9427789a9086a084c00c40cb8082269c359806501071a049d7401f800a007c04183251359020e06580650082269c0078127275e1acc058401f819601044d3801f135a003c0938082803f01044d3822d022a1a3438780b1135241ec00f899c822b08b498e8114845b019402089a70e9640e480789a1134a02c414389a8822b019402089a70e2a1a3405882891351020e0658041134e003c16b80828197261c2c282771d3a2672041d103110e1c6c0328041134e22fc39f92950d7226544ce801d0905019602089a7117e01944cf8083135a04a44c3800f068e266418f835b022a032c1ae408381062674032899f0082269c99189a109de0a9c4d44083800a01944cf88bf0b2a0f0474e812920f2261c1a38349133209644ca406580ca01044d38083135219d4058408380ca020c27789ac810701044d386810161019628c87530ea201044d38065135a020c183926e810701944d68041134e000c0418995068a058c4cc408380ca26b402089a70006001445f808313320d1c4c3831f039308b4031408380ca26b402083cb134d0196991876b09de0c944d089a90082269c2f984f91e22041c4d2918313390106002804100ca020c4d68491132a0d2406f89868107) (ReplayFast.packedGroup 6 0xd2456540e7863e335c358917901ce181405d810d0841039e18f9415044641cc16481110e6a039a164c6b1028e505410d8363000a45e466b802b01fe088c23f414782c645e4a0a821b063e335c16b82c905aa1e4411a831302120434167814685ab31c405d42c999ae0b5c302873501c61c4424c82ac85871834012826505ca09dc951926283af48dc05840eb81d6075c2ec42bf8e2a1c5c5a98b2f057b029c00242b785723552155c4bb0f610a4e37186e9085d0a4641181ee85070ee48d0427f8b1a1b24052844b076a124a11cc6cd0e461dcc452808322fe44fc4348875036e0de437782ab047109e627d85a107c22102043c08701121eaa13bc2e50fa5096e8548b5f292a292212cc8891401095e15b82c284ab293c12c8bf72929085e06180c70b9107e60fc912481271b3433a85f30d660bcc24b8257241210fc879843b111a024c432877b21ca013c961849b01d6085a0edc5a103b5093e35a895a847f164411f424b800a0c7c00b411782fe4182032c065022d092603282908477019499440e580ca039211cc0652825085e032913283df01943d141eb80ca1e7a0e8c065212503ee3ab87b706fe44bc07d9142802f074400b868b0bfa1cd41fb866305c623b47239130802f1a2c2fe87350cd240ec00b823b07ee17f4345866924721afc4768de7066209241878ff683a31a2c2fe82830e6a23b418d81111f3906ce1d085fd044d06c66aa8b568317062c1be418f889a01120c5d02904ee21b20bfc21b0472096c8ea411b99fa2b8206ec0e316b9033647d824e80eb06042a680fd125603342cd8d0f0622163c13582ef04960ddc1b980751c5a079c0f784010526138412a80d4819b05741a385790a9a03f4053801f019a4d2c7658c81119e062c6b18d051a0e1f0416440cd819a057473a8d2d01fa029c18f837706d2345c73d8351180e2fd45f086b9259103360ae801f1cea0d1c2bc818101fa396c0ea831f0496280c60084ff06a2200a053c8ed078e048c0538509086d029e1e38ec3014e03345a285a116990336053859b0b12159c22a83c7024610da053c3c702463a4c09588a1078e3b0c05388a3036609e48d88e4707ea41d40bf84390cf212ac81b85c70a91029e1e3812b1142029c7238278814f0e6434283c71d86170417782ed0e222d5c39c86bf05fe08d40d194891de23d5431d8f6b0db63a541c3408180ca118a03fc2d91136097484a8367205101f62d286d31d5d01ee2bf81d10b4e174a03cc71b03a2169c95340738d82112417e86a680cb06c403290630e3606c2032c88710c21ef43f4884500ca03340d8807900fa02044c1800305ae5054039897f03d635f42ae8971130225dc2c78737023501ce0d88983000650541098cd70796254c03c807b00fe01cc012821b042e01dc49e834504fd01ce0d889830006505466b807900fa01ec113830f00e61d443a786b9031e259c05388e0819b22147e28887108a22240d8871300f201fc0668005092203e4109821f044a24f406e897f0cfa22644b3815711c2083608f8197841a391a0a2c6bf11d5037616c81b100f201f404081eb253225c40f28980819b254c0d88887019a21143ff87e900fa020403d807f09225054109893d068a0ccc13f87010e9e1af42ad8967026225fa066c1b109221ffc4a980cd01ba24b2066c07d00fe0d1419982d51291019603281b10006033448c40dd80fa01fc3ec40cd836212440d88003028a24ec8e680f9110e211403e8081019a24dc0f5893101ba24bc774876d1afa24e206ec08100fa221c42281eb126220a44078ed1127103364428fc5110e20a4066892f101e23ac49c40cd8bfe06c41ec858b25461b2c15e90d301ba4b9406641458362000c44388290fd22224040807b00fe1adc0a2821304fe24641a4834511aa23c406f82d9122634ac94c88f9012e242a0a2c1b1000603e448c4065910e218403286b3028a01ce0d8812700f201f4040807b19ae0c7c16b94150436084c7848615123e17c439a8711057e39c46ee819700e50afe39a811108c200aa0a2c60f036201f403d807f0796335c18f94151ede373473491bf032e423a032c887108a20a43f481b100f201f40408919063e1244a0a821305ba47340b1814500ca24d42ae893711d60afc49c42dd80f601fc35b827f068a058c47842c98e2a46da15fc80f089e24ba14ec6cd016108ce89d8e8682e3382c361825d02e106c60048928814f01e403d80a5053a049c39d8cd7063e047c6f191990d2502862e085fb1ed1012605081290362000c24b88870142012435d82690c1e1c4c000821321e60c7c16b944b02c608cc0538b5c846728f45428ea1155d06c6001812705e61c6c05080490d7609a430781b1282a001418f8cd705ae084ca258227081e228c8798fdd16ba3bc40f98a9f155e1bf42fa88310b4608cc26a41b18252028600182690c1e505418f8cd70426512c7b78f4305ae049c050804d0d761c6c24b93af1fba43cc44383450dfa20d428e8b5d1865028602686bb04d2183c00181270e6e5054002831f19ae2e0c109944b0362089c1a68205014243cc1a291031fb6221c37e88350a3a30cc105c3fd1f990286093804d0d764eba04fc5990d82501c24a80a1013d01260c0800f00920616109941480930604134860f0092003c09383490d7650d40009103110e218430a85f1009a)) (q (ReplayFast.packedGroup 6 0x330c073921880bb000c02e8497110e20d44308127034e017401a80210d8601848bc8497110e20d44308127282a335c109821b1dfe025430a86b301ce046c6584095892e221c41a86fd0a3901862b887e50099017602e8035162501760998035024e183c39d809505ae0084002860f0e6a4464a0a821b063e0b5c09286c322f2037402e80610ca206f2099c03502da125c44388611112049c01087130002084c30a8f090be2058c110821b030a45cc1b7885900b22c9c2c28a7b0266237c26f4185806a0004010822102c605b40938497110e218410986150be23c241ea873518c1046e16b8737036a047c06440a3981e016201ac003024e183c39d8035012b1a4c18f8f64806b000c66b8021000a000c16b86c922f21cd4302871102fe0f7c16b87350c0a1c440bf8035282a1a0c156403581461262010c0350d6600840018497110e218409382f30c1e1ceca0a8cd7063e084ca2582271ede42e430c8ef103e608140fc8f150d261cd40e98b8306c602543ee882302361b2c6e8800c8237049c78a8497111a1dec18a8f17217e193c7874095892e221c43090b905e608c201ac0210006125c4438861024e183c39d893f030a058c5bd941519ae0c7c83b82271ede02ec08d8693176e3c2401a831d019e0d8404a832c823724fc66b941520ee02ec1138bcf000a046c4f4842326f901262b38058804301240018497110a3f143078005282a335c1249077044e0d341b18361004237b4706831f0eda471452191ae84931db4a0a831f05ae0df4a259077062644bc9ed423d9e9a0162108ca15158e4624564420b89222b42103d2a904ba1b0c3558f85049907960058004835b141c3b68587000a43e40959245035a29c40f38214835b00a405f8210834b07b414541038692459202bc0a5000a1b2413f85bf237a047c02b40eb88720012021d1d91bb6069425482a501d5002e00480432306081c0018129035a3a7402c83c10b2a228c38d8813083e07948318887110a21147e2800b0d92082c82484bf0916110c7da810317e1082e57b927717f9002e38d9063110a20f4444888705f2107c389805914c6095442c810300164be41384207a30604a40d68e9d00b2010c1e0859511464abc00f80a71a1e081c23e86c109fe082c221848b097e174442888531816301c52a8fd11789082e1f5826d03aa2952103caf718020c0468041e59a1e000c5e541ad825206b20f0c263058106b636083c1003a165426382c30ec104260d68af68087078402184dd09ca228c16b812b0246505418f8813044e512c010821d113e44bc08441e18782165436484c7282a086c83c405780ae00aa021ce9d0085074e16b8cd7282a0c7c8749288808741ec02183c10b2a1b04245844d051a01bc451870b03a64012021d07b0d820a3402183c10b2a131c4518dbb040e0c7c14c41d3888a0aac22041b58e1606d20d8c58b00b106ae563823d1599060e07c867d113105b635984b88207387c61e40eb8afa476491780eb0356074206cc6bf02da0ada049c77d214501660048103030617cc5a280030126125c4438861024e183ca0a821321e6185c35d839f17520c7c06c80590cc1060e5a281030006183c06c890d1682060c002919b0235060e5a2810300061cd448681270e36036409494150d062c9447b8b1682371cd466b831f282a2e0c8748319069a082a081c11b0206058c57a4103830602c459f8b45020619ec0d88b24830703640c181291649060e0c181b1967e2d1400280f901b2037c59e8b41043e526c6848b3083072d14881888d0ef602c459f800501f2046c06c80df11da48dc366834d15ea2cf41128ddb00a6063c58b411b800a2d1459f88ed01f2046c0c7821f0036036208dcb3f168a03e406c811b064e060c881888d0ef6221c06f86bf0362123c094804d03a60d145d28ba917164e6c5d341d38e26107442c41b18bfe1afc14490d308ae01c20c1c5ff0d7e31ac637800507860ee4144818304c2434a08dc4911689045e36586cd0361040e636800481b300245a28103022e092406c8a2301622b2c35b8335275e003c08d8293167e0a04002410383a6045c13d8471020600120e9cb7903a6036419a800f000a4ebc1248b3f144602c408d82930501074e20e811784de039c13780d9066a15c413a800503c2124439d811703ca138c164836d050e0f040e942c981262d020f2ccfb01263194553411784de036419a82d7000a078439d81170002088410d86c322f219940f28a76822f09bc06c83350ae20784238800509c61b24239811720f509d6137800503c2124439d80d912fa09d419a8571193229b427183c11146149c08b81d38d26074a13ac0e704df124413741e189220784137c00f167d078624882490e26125c44381e1188a2a9420f80e7282d0786002812709221cec06c80e7066a09bc02681e10126228c18f80a104b31b0c8bc827481431a4c050424984920cec00742498162001459f833b01f242242488acb0d6e288c483840f0e361c4c06c82c9168219ec8d9825904910b2606c839913f22c94238846b16610a062488acb0d6e03e41098713050210fc58b92391681036606c8b3f059200245a242c9859203641c6831f001d0b26511834715e9036616482cf0922088c16a834701b22aaa16ac0d918950b3e1678a39068e2dca167c3450692297a164ca2326c6) (q (ReplayFast.packedGroup 6 0xf0c05886b70bfe06ac1ed8058800f1334635400380421c6c8c9800303020004019802106922394002800b247232140b1820b211a02c403c8e7d00fa4bbc91b843f09ae0d540e840038e36000401080f900060d244728ac51a7e221c446888f106a21943d6885700f6001c0c08c85069200142078001043e00cc16c809511d200842bf801f02c608448c481d5082250e473e81b3098614740ac839f075e0e8c10586fd235231ac072822b0c85001e69f888f10ae22343bd800500020084636801f008602c2001c0210afe442a000c021000600e458d857d00ae289c0008acf00ee3492000c05d000600e4000803300420b6410d822110e20d344b18b350cca001a02ec0030e3600e402b8001144e2c6c48d803300421c4c8818887110a52347e28acf05b208844388df7069a1d8c90f86cb00b205d46b5405780660084001805700b20174756878080bb166c2d18d951669015e69f888f10ae000c01c8b1b004216848ec80b0807300840018d3f110e223c41a884510ae00e451386c100ba016413c805680bb000c01c8a27006600842e680968073000c69f8887007200cc0108713205e2b3c002800b16521fac0358058807300e469f405780ba001201cc8851f8a000c48d8033004202c4275806b040e34dc02c403380ae00cc24881291432001400580210b9a04a46f28c6d092200e202bc03300062be40948003144e0084002800b163615f438d847f1eed00ce01085cd0006013401980a11236289c57c8b290e36418c44380dd016202d41a2949b159e2cd46508059024a015a05ac0210b9a013405a40dd80062c6c010871b20c6223c42b888d0ef600142e680b108fe093c26791d9068a4b0c287859b0b462b3c5a78059166a000410d873307fa1634902850d044208bc2a581af0399028601085cd009a12440778af115820284077802115e234fc4478857110a3f144438845106a23cc01980dd0ea2526c579811b004234fc4478857111a1dec07c821f012a00142e68aef0162133c8ec92c30a1e166c0938afa81df00cc06e8491004203bc3a88345158e526c564811d158a02c469f888f10ae22343bd80f9043e025400280210b9a133c8ec92c30a1e166c105812780b24814684858d035d04760108d3f111e215c4428fc5110e211441a849111d2046e362827903060162077c0ef092200842e6804d083a442a077c71b092203e400280210b9a013436283c318d61cfc88180b102621adc2ff81ab00b1037624880210b9a013450f8a19142a028605080dc8067000c0c0803314320d1c2488af8806700842e6804d000600cc57c849122162b04050c6b7016100ce0588021000600cc0508b29000a03e4248871b045a48e410f8b23083a342409391ee814300842e6804d014202d6154910a8143008401985cd009a037435a80b5014103769d782e9122d00ce01085cd009a000c0198b4f04161c6c08e40338042000c38e867b23de1ad435b80a100662ca42488ac68143000c58d8491083900ce38e867b0e7a221c42282a90302008400283c3216a03bc02c4021800a000c0588021168e03e42488225043e2b3435b80a1006628946f28d24806700cc2948005016200840018b4709222b3435b80f9043e089448a890f02520134593910b1a7e0d144438af7108a058c2ff8ae31a122d2491b9209087e4bbc1a6835506ae0b1c24e841921421dc411d83f527aa056c27d934481432b3435b891500062d1c0059239009a2d24885923725de0d241a2834d097e289457b8189214100ce00280b10042000c5a38491159a1adc3898b331f862224019800b247201345a4910b292a48241a28a250b522bdc04b80588067221c41a888900062d1c2488acd0e262c641978a250252013477f8b2680430014001802109224da448d8a2700662cd47e18887106a4624594800b06220bbc00040338006124438d800501fa2ca43a080590d8623aa010c00501621c4c01080330ce644b4093867b2306000410980a118d6129c35f85ff01be0e7c62f908d07062c72050c1270ce6362c0034033800a02c40018033159e13ac8818887111220d40508a270252069459480cda14e0162050c0030e260d2419780b3163601760058b28806703e48c180330e36001475e841d18ea1cfc64286bf11d61d0402c4021800a00840058129083a017435f8ed080bb000c5678a271d623492010c0b1003e000c01091830e36418c4438885111220d441e805d01422ca458d84f90b021472050c1270e2631ac06f86bf073e31d4475904500b2415412d405d80061c4c59a805d159100868818887106a028401080cd043e03e2066c003166a2ca48c18b1b0b0250da050c003012a2ca459a8003012a46240928a26812b089407c4021a2062224001871300422cd4564918300bb037c58a832f14410086010822723060002010d103110a20f400f802120aa051402c4021a206221c41a876d12ca10740108add15b6462472f8a171ffe00d60669352804303e41258163063e071c38183a70d7e061a007c31f0905000e001800f0d72049c24b888710c200d4000821300ba3c24010860f0e7604a404a400f80ba04a400786b30d02000c01a8001042643cc010805d0c1e1cec04ac21b02c60c7c14386c30aa245e412c819b014101867d289e8801f0f2c02e812900ba00d4010800f024e309c5438551068e) (ReplayFast.packedGroup 6 0x1b240528125023e43044c2800509ba139406d80cb01aa3be415a919c8197059c9b08f9b0a9d018e398808f0e6a0704896941505ae038403140938102259404085ff0d7e522406f876d0eba163c0c28e631be5005604086c70126032c00a81648197059427080c1010208fc36393690eda45142ff818b019618bc2f3825323c60dcc92d418b896a035a0c3c0d10182031c1e241658d320592065c223010100560409369047e032c6f38df3004e005414140cb8d8e521c0654165843202068c181b50002023c0b280cd26d202c409a801d04d21c540f0823903a2058c04a8081075a154403e4165811e1a4c0da81e1000217cc38a876d01620a74066809702ca20546e3839f00fa163c761832b0a12083c10f416590be21844318fc510ea0cbc91386ed117605c20a0c14102a904b69a78197033606941a89324822706143b681e703ca17a2080c163222204040b882d9030a1f940b783430d42099400d81bf045903a600f818702b203a409980b5238a0eb409b93468203058c0c2876d207a1f9435f800522220064080886d04ca09ac350818105b200e40c5811302ca37b44bc8e6307ba033401b842c80331db40f38018822706140e191b88203058c0c2876d207a1f9435f800505b200e48888ded0302062c4bc836706d217ac1ff81f501aa04040368195025a0d0c08986a10459062e00281850fca1db40c5835f042a37b40fa91ea8237358c08d8190831303a404681888237046c046811c822b05940e681150825096e2b0878506720c2c7254049834e012212ac59b0091054e7608e5502a63682127c5531ce509362b9857702e5004600a8011009610da125c1b1044e08ba124c40f09b1090e20783ec847715342e342318a9a41f20bec54d02f901662b48058845f15ac02c422d8ada0162113c44f00b10886229805882d305a402c41f788aa01620fac5b500b107962db8058838716cc02c417582ea01620b7c16f00b106fe2898058835b145402c41a98b1a01620d3c58900b106162c380588307143402c400f85ae003a0bdc6b9054d057e9b4847a807302fc01c40d981b211da09dc6c322f1029e09d80a682a3070c25641178aea103207fd369088d008e01180fe821f3bdc0a840f188224194a1c40ad822e1d8a049c8eb00b1001e361825d1182382c1eb8007069603c200ec1e5003a05c42c28185035206fc110918501261d4c056801f031213b40d68226815b141c00282e10a2d007611081a9021e398402c8579034e00740568092821f043c0498733044206a4a4f85050b7a06fc8c28c0f02f6115430281111f760ac2087c2210352527c2828093079a0fec1df81bf03ee46142d6409383ca06a40498221037e141c1fd80048127078400081e5037e08840d4857102be043c002850703060d348c28ec307ce0edc7e08092821f07940af8001044206fc28381e103523b0c1cf81f5290a166c25f810f1e99060e201829682bf057c2c28182844f04742c280e483cb07941104225872e0782110c1710b0601f20d4c1a903ca013210fd0bb000901d607e807502da021c84f8090842300dc71c420d80fa002c066420b85f6007a000c00116a504260008108840f000415f41178002045a102c001057907fe000847c80eb000403a40a78002029a0fcc001086107ce000840883e3000415041e180022d5a0ebc00107e5074e000865283a300041c941c780020c0a0dfc0010a5906f600083f0836b00040f8402f800200ba023c001008d00de000803683670004a5b41af80021f120d5c001256106a6000929e834f000447141a5800233520cdc00117e9065e0008c40831300045f0418780022e420c2c0011965060e0008cce82e700046624171800228b20b6c0011565057e0008abc82b30004520415580022fb20a4c00116990516000892a826b0004492413380022e62098c001175d049e0008c00823b0004614411b80022df207cc00118b103be0008c3681d300045b540e5800229a206ec00115fd03360008b20816b00045d140a180022cea04bc00115a902560008aea8123000455040878002295203ec001165d01ee0008a9680f3000467840778f5e0552035d20500b10176283805880af02ec0b8405180b211547f7404387f2101a01cc0d303c10086302808704be008406a86c11faa0b6439983fd1e7a052424240338d8204640c480528043181404380bf019e098c121400785a244d471181730681000e68481ff13f100060008491000200cc01085cd000600e40218059012e235c0039103110a3f140c140439d6e00842d085730072000c0008033064e34fc28787810f06221c44784bf093e0d3436582af108a215c73780e90352379c22180890aaa1564281815f215e07ac47e813511a100e601c8d3f110e20d406680210072000407c80030066010c46b8005012a0b6433e949b1442520c51485ff00a2024c1dc83f5037d01461a681d68087047c47681968073000407c80331dee00e402c820d00720164002840f000203e410f80331dee000c38d80210b9a37949418a1f0b1233841e3801f02c6288402882ef0ec2285c2d18137220a368c1c290491c5203a4048403980660b640028003000200842d08039143e31b48818eaf11121b2c94c84431bcd00e60108129162602c4267850e8007000c20e80030d62000401980210b9a001c88180050016)))) (q (q (ReplayFast.packedGroup 6 0x12c02f851b106620ec7e288970046074406e936921ee0522017c019019a01f4036804b00be058ca0a831f0426088c000802f014213e40bd851b0ce620ec44b806303a100be09d94150446000410982d7063e02c439b806107120782015c1f702ea00aa011c87104ba1b0c1a680ac8033012c017803b02764df436480050e321c8c0f086050032505466b814706c60444011802a807702c4364803b08860154017803d00ae0d340a380dd00d70d4404a4057803a017c0e888a480ab1b2c3668224807700ec01ec07f0446000410980b1007a1814087403d83c2255ca0d403b80aa1b2401d81b1005e4df400e813b044e00f404a80dd0162017c1a3835100e501560178170807b335c0a38e3b00a900ee017803d007605c201ec6c91faa032a01dc02f2306007402f803b164e03bc2d083471fc6015a01dc03b068e00f201dc05f10ba01ac82e815d007500be36480051fce02942cc802f0392021404e82288157380c029409f810e024484f80e4813706040fc80b5069236da017ce4906ee0dd4177802e81331dbca0a408b82c20052030ccd705ae01840bf83de80e71c9c032807311490196393885d114a1ff4365806504a101b6066858100f90196123861080bf017c0584045844e011202fc05f0d6a033202fc6b30002075c111805e80ab059411681ad0055013e11881a0806b166c11e402f850a0a6a00cc7270129004600d807b012e00cc00881e102c602c40398005003201f40b880350e2e00ba01ac0550d6e1c8c16c801d006614a403e8171012a1c5c0599495045644fc4528897052a21ac43a8837069a06dc17a8849093a1bbc19f886d058e056c123806503d607bc417884d104600d4421804f09fa090a01ac6b70dde0b1c24e87170be217cc00086bf006a055c6ed8213245616c201ac0cd049201148b68226803300cc00880b10d6e07840b180730e46001400e852900fa04d40b880950e2e02cc89f88a5100e21ac43a834d036e0d543dc886d048e0064163802f052a1904322849d0bf20a44121402f8ce6023c18d91310bfe1afc1cf83c304260e0c06640198d6e1bbc13e86730132023a008c2d9003217f4a418f3d030601e416c86bf002209940714019805e00cc42382d90e663bdc3028f3d0e22060c00280792096099413183df02c6007c08a82b91ba2006401a8149003a05c42d08103003d00d60ac813305f604c200cc73305b218143889331006600648c18ded10ee47c41ee806d006901e616c8078811306e40ef403380660012034c02505ca080c100936103bd00ce00480331d7a02040348e1c806701a42828469001203f400581bd0a0a0784053808f02520074019807b812e0d240b840338e46000438a829f073e149c0d3829d006644fa03cd36103be0d0a034c06902f20814034c505050e1cdc095806902464eac0a280ba80d3443c907405781ee15640ae807a80971c5c03e403d84162bda01dcaf7244a03ba01ac53501d5006e01a86bf003500d600d9367006a166401d816b000a0f0c0c78436806b4d9c01e803500fa15d400d80b102920334267804a806b006c0538004806716840a4401b803600d40b18069029e00cc0d4805680670b7c0d58021806e394200dc03500361664360803b22f2059c0b5802105b2001401c8fcf0066046419c83e2804300d40b1801b0b321b0401d81670042001200dc0350252022402b8079019a04a400d807c80f300040f080cd01162c9c03c84cf03b5006e16c86050e661c440c184f72662000477b8035003609dc28d815b106641748b68148811700040f0808f0be61282044c12900fa06a427d875b05b20004092819904ee038c0f0808f0be6041c066405380a617a2039c6cd03c101ae2ba923c80af05bc0b2827705b23c2c00d40538bde10aa025c5a125fa0f3c1cf80e1000900f60b7806a80774a0402b818b04ee01ac8bc875d0112030401e804b03424bc48d2825f048a0b6419f8e4900e6097c848803b0e0a061c06b85488077007c84891ab04be078406880530e22009c09085ff1c7a022c04f81bb007609048e8408b87f204ba039c2df03563d8a029c0bb005603241c88072809745e43ae803d01a24a040c5827700d60604193837104e60ddc19f80f30e1e1c2438681870d4e1b5c25e82450a9606ac7188f291e8e39d477981050546448201ec0c100ae112422884ab096646941b88053009600f4075408980ae062c0359179030a0684978808908ea022c04d80ed1be60e541c780ea813f38d477881430c763a6c715408b84ee3df4055820905ce027a044c06b011201a411d4089831645e40c292f103424a0413b806b011202f404d80ed0ee2392404591ab28b206ac6bb801e8117015c0c59177066e0d340de81a101164bc413b806b22f202e4086801f1aee06ac07194890e0a151205cc24d0056032405d94890d4e1ccc32c81ab073a0e7c04a81490162033483584cf230e11ba044d179031601a406a406b835201ac04480b90186031406380db26ce457a035c1a90eba062c035822101b608b425e84b68317098c1a183410e1a3d6a035c1a902ca09dc0c281a125e242847e0802b068601ac08681cb003e03b41b581fa830b078c0f44165837e07dc11640579c0a05ac04282d9024a015c44d40e19c82078206dc16f035208ba065c0050016032c0a48171041601f2065cef705b2) (ReplayFast.packedGroup 6 0x214c7cb802d83364aec0934029803e000c01981f3023a042457b80f9099e383a012c0030066053400f81ab05be05f403a81f30212384a011c0030066053400f800b0a5640c4a078f6d047a01d40d581f3023a2bdc72780f88033048c00140178252000a008c0030252000c019800502460534888800d0016007c00b802312f200640088087012205b409b85a31b590046001800d2222008c00c8005001625e400b8123003e00940ea802900ba01240fb876104ca21b4008836b06e236e2008c025000600348888023003200140538123002e002c4bc801f03aa00a411e815b00ba01240d3801d0366000438a80330eba1a84436809b00220d340d7813e8053000c01981ab1b7e378404493bc804b00340a44023802e000c00280a7001606cc006801f008e006c0a48003000a029c0008715003e00860ea801d000600cc42e88971f8a1efc42b818d2576056c0cb81ff033600d493b401b800600cc04f816c80330b6401c860500660b7c539852b00ce1f240d3805d23e212d43e586af045a1d5c0fe82d304b60e0200bc003000a002c0e9401380060014005803303f200740538001003e004c04688cd02e6214c95d40138006007c002800b006607e40c481370262071c03b92ba80230d246d8400d801a000c094801d000a163c3b680a700021c5400580330aa206f402381710022225c3df811b039e014c05589728023000c0028551001a04a405380010e2a05c4091858f00ba044c7618177073e08b422180030a32025c0ee820c801b000c09480051dee09ac012800d0202099403c400d80063bdc135821b00fd000e103801b0162000c002831f0026005c0f086cd0e460b5c66b8011064e006400680470046017c42c88a5227e071443a834d0b361d643b686ef058a0dec804813d1c6e1294025401b8006001418f801300220c9c00c800d008e017c339807d007e00ea009c00305ae0c7c00c800d1b35000e04a80b100220c9c00c800d008e008c001800102721ff404188a9108e004c0f0805f06a2010403282510d96091c30286af0886211c000800d0032025c03e8171015e0332001c01303c2004419380050162000c345801b0d9603648989409063619ac87a94610765006e008801b06a20064193801303c2007c0028003269e0034023802300be010445288ab0e2e1fe478c81a4803700640088327002607840028003001a011c02f808702aa29d40cd401381621b3400d400380060b32006c02907d201bc0068011064e001400c80b1024a047c8849115201640fc05d80bf005a004c1b286cb0d9a0e040f087570566067c010402d863e4eac863804f030500a600c8125023e00a4a0a8e5d282a084c006873705ae0c7c0088327003202c405d8c1701921e440008b8328963dbc0c1838906c60d8420a81e1061208c423380c120b21f1c7b1824f005900a608f8125001a004419380b1000a0064888801301761b2c36681e107fa1ccc631802111ea43a43cd86c10d5e110c01482eb22320e84388823703061f1c068804300fa00c40a44029a2224b3c928894101f5004e04a872700250086302943c80371c8c009c0110046006402f809700fa02541a2871706b10036009801b0032031405f80cf01a600340a7801100520d3403e80a11dae0522006c31f19ae0b5c10e8021023e00349ef84a524e603ec11a4021863e087400683128027004c00d801900420304068803d108e007c01790772186052c08581cf2896011418f8299033a064c7b1804b83560162022c01900220c9c011805f21ba08440f88351068a066c9338126805f00bc010403d804200441938019007a434c017c011064e505486e80d1029e00ba01ec41b08b900be008802980d60842010c011064e001400c80b1003e00f401088ed0d7e17fc022818500a25054a5284332886078436d86cd02a5008600d801900520044011805f0002211c010802f068a1dcc41b80a10b462c9ca3d8172805f00bc098403d803600f2022c5ff00e25294a4440298026006c00286c122f200a401ec1ab0043004c7b1831f28860082014c6c10496089c0b48fcf00b60352009c01b00220c9c0588023000a006402f859b05be012c00986c1008a089c02a8847170a12f436d803d01320d149a7913e8027012c16f81a9042e29cc00c90b70026061406a81692349004e058801905a612f411083b31bce1a4c30286af04ce004c014900b07ba0b2a025c0cf20d100f600c8131026611b405a401b803607b43b68005003213842c980930c0a17a40f6876d000a23ec27184e902be05446f6825709c2164c2b186af024a08cc799826101fd006e00c801f0eda060400883270046017c8e2859b0b3e037c0008081013203a43c783450fee04b478c8140802301f406e801b0032004402f807b0077028453a8170805f168c05a4023809a01b400280a900390066058805f0032033401780950e4e008c000822302c2022c89881e1029219cc36684cf10e60d4403f80dc804700ec01780950e4e0064066807d0162012c002805f075a00f40a49369002a028c0b88ea7108203744198fc5004500f603e8019019a0eb401d80b100da133c00f8521022e03c441c8835030605c44158853035221bc8ec844304a900ee050803d0076000201ec07d0162058404581e102921b34236403b80fa13e401780950e4e006406680b100da)) (q (ReplayFast.packedGroup 3 0x6400b9111179e417c837806900b900360068019000600cc003873922220bc40958011016e0aec1474011800e000c00280a7010200140018017008e029c00581b300021c5400f801b002600840a4400d800a000c0198019002e0534888801f00161c3c16c82db21f2006c009897905d600dc6d1400780060014005860500223a6400b800d05b24b640038e0b04ba37dc095821b005601e40138df2801b005c008800d000a0064011c01f0006002c05380010e2a06d400d801d006605340118025005e08f40ad81770cf200a41a3941710ba214c3fe90ef005900be00f801b003a000c019859b216e00a41a3941710ba) (q (ReplayFast.packedGroup 2 0x58c023800b03660074a0a821303b10036001800702465054109831f0252335c00280a70002039c3618259027603d41dd814703c2023c349800f1de20d340d186350751001e00180050016001c8888019002e003400a8023077a000c16c812b00661ce410d828e801b00440068003000a029c01980070e72) (ReplayFast.packedGroup 0 0x240018005014e00040198007001a02640f085f30252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33738 : (runProg 6 (evenMask 217) (s33738,get4 s33738 0) p33738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h94 h96 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33738 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4869 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z5492,Z1805,Z1805⟩,⟨(R u121 Z2541 121),Z7176,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,Z5005,Z1102,Z1102⟩,⟨Z1963,Z5680,Z1963,Z1963⟩,⟨Z2677,Z7383,Z2677,Z2677⟩⟩,⟨⟨Z386,(R (R Z4152 u20 20) u84 84),Z386,Z386⟩,⟨(R Z1366 u28 28),(R (R Z5127 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2097 57),Z5800,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),(R (R Z7623 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,(R Z4663 u120 120),Z652,Z652⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5248,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2365 62),Z6856,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3341,(R (R Z7791 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z907 90),(R (R Z4912 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1834,Z5534,Z1834,Z1834⟩,⟨Z2598,(R (R Z7234 u44 44) u108 108),Z2598,Z2598⟩⟩,⟨⟨Z291,Z3878,Z291,Z291⟩,⟨(R u7 Z1135 7),Z5027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5710,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2755 117),(R Z7450 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u74 Z473 74),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u90 Z1424 90),(R (R Z5146 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2162 u10 10) u44 44),Z5845,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u57 Z3022 57),(R (R Z7682 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4759 u20 20) u76 76) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1713,(R Z5282 u120 120),Z1713,Z1713⟩,⟨(R u63 Z2404 63),(R (R Z6880 u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3388,(R (R Z7837 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z4935,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1870 u108 108),Z5557,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2635,Z7267,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z322 71),(R Z3982 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,Z5733,Z2031,Z2031⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7485 u44 44) u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z518,Z4248,Z518,Z518⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5167 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2236 u108 108),(R (R Z6760 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7729 u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4782 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,Z5424,Z1749,Z1749⟩,⟨(R Z2448 u127 127),Z6950,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3776,Z141,Z141⟩,⟨(R u117 Z1062 117),Z4972,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨Z2657,Z7314,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),(R Z4111 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R (R Z5094 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z5768,Z2061,Z2061⟩,⟨Z2884,(R (R Z7557 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨Z621,Z4530,Z621,Z621⟩,⟨(R u96 Z1584 96),Z5213,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2334,Z6818,Z2334,Z2334⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7761 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4840 u76 76),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1765,Z5462,Z1765,Z1765⟩,⟨Z2495,(R Z6998 u28 28),Z2495,Z2495⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3608,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R Z4883 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z5500 u120 120),Z1815,Z1815⟩,⟨(R u121 Z2548 121),Z7185,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨Z1969,Z5685,Z1969,Z1969⟩,⟨Z2694,(R (R Z7392 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4158 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,(R (R Z5131 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z5817,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),Z7637,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z667,(R Z4734 u76 76),Z667,Z667⟩,⟨(R u1 Z1672 1),Z5259,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),Z6863,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R (R Z7799 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3672,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z4916 u20 20) u84 84),Z917,Z917⟩,⟨Z1848,Z5540,Z1848,Z1848⟩,⟨(R Z2607 u122 122),(R Z7249 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z295,Z3882,Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5033 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5715,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7464 u44 44) u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4183 u20 20) u84 84),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1450,(R (R Z5151 u20 20) u84 84),Z1450,Z1450⟩,⟨Z2189,(R Z5866 u120 120),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z7694 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z5289 u120 120),Z1724,Z1724⟩,⟨(R u63 Z2413 63),Z6912,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3427,(R (R Z7844 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3739,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1028,Z4956,Z1028,Z1028⟩,⟨(R u117 Z1900 117),(R Z5563 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2642,Z7278,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z327 71),(R Z4026 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5064 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2036,(R Z5740 u120 120),Z2036,Z2036⟩,⟨(R u126 Z2818 126),Z7513,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4359 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1520 62),(R (R Z5173 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2240 u108 108),Z6773,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7739 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4814 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z5444,Z1753,Z1753⟩,⟨(R Z2452 u127 127),(R Z6961 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3472⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,Z4977,Z1076,Z1076⟩,⟨Z1945,Z5661,Z1945,Z1945⟩,⟨Z2661,(R Z7333 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4124 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2074,Z5774,Z2074,Z2074⟩,⟨Z2891,Z7572,Z2891,Z2891⟩⟩,⟨⟨Z629,Z4548,Z629,Z629⟩,⟨(R u96 Z1638 96),(R Z5219 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2344 u125 125),(R (R Z6835 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7766 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u96 Z798 96),(R Z4844 u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1777,Z5468,Z1777,Z1777⟩,⟨(R Z2503 u108 108),(R (R Z7012 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z4892 u76 76),Z859,Z859⟩,⟨Z1819,Z5523,Z1819,Z1819⟩,⟨Z2566,(R (R Z7198 u44 44) u108 108),Z2566,Z2566⟩⟩,⟨⟨Z269,Z3864,Z269,Z269⟩,⟨Z1118,Z5015,Z1118,Z1118⟩,⟨Z1974,Z5691,Z1974,Z1974⟩,⟨(R Z2713 u120 120),Z7428,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4162 u20 20) u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1384,(R (R Z5136 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u121 Z2125 121),Z5823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7646 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4744 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),Z6869,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R (R Z7812 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z4925,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1857,Z5545,Z1857,Z1857⟩,⟨(R Z2612 u122 122),(R Z7254 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5039 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5722 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,Z7474,Z2772,Z2772⟩⟩,⟨⟨Z496,Z4215,Z496,Z496⟩,⟨(R Z1470 u61 61),(R (R Z5157 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2213 u44 44),Z6377,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3048 121),(R (R Z7708 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4773 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5298,Z1734,Z1734⟩,⟨Z2423,Z6918,Z2423,Z2423⟩,⟨Z3441,(R (R Z7851 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1048 u53 53),Z4961,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u117 Z1909 117),(R Z5569 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2646,(R (R Z7287 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4049 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1222 96),(R (R Z5068 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2046,Z5753,Z2046,Z2046⟩,⟨(R u63 Z2834 63),(R Z7525 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z545,Z4395,Z545,Z545⟩,⟨(R u63 Z1566 63),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2308,Z6788,Z2308,Z2308⟩,⟨(R u62 Z3192 62),(R Z7749 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z762,(R Z4818 u76 76),Z762,Z762⟩,⟨Z1757,(R Z5451 u120 120),Z1757,Z1757⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6978 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3823,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1082,Z4995,Z1082,Z1082⟩,⟨Z1951,Z5666,Z1951,Z1951⟩,⟨Z2665,(R Z7356 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4135 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5105 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2080 u120 120),(R Z5786 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z2904 u64 64),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z638,(R Z4579 u120 120),Z638,Z638⟩,⟨(R u96 Z1642 96),Z5226,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2348,(R Z6842 u28 28),Z2348,Z2348⟩,⟨Z3318,Z7770,Z3318,Z3318⟩⟩,⟨⟨(R Z806 u76 76),(R Z4852 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1791,Z5475,Z1791,Z1791⟩,⟨Z2507,(R (R Z7023 u44 44) u108 108),Z2507,Z2507⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4907 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1825,(R Z5529 u120 120),Z1825,Z1825⟩,⟨Z2586,Z7221,Z2586,Z2586⟩⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R Z1127 u94 94),Z5021,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5699 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7444 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4167 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5141 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2136,(R Z5835 u120 120),Z2136,Z2136⟩,⟨Z3018,Z7654,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z685 74),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨(R u65 Z1701 65),Z5275,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2394 126),(R (R Z6874 u44 44) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3382,(R (R Z7823 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z4929,Z958,Z958⟩,⟨(R Z1866 u108 108),Z5551,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2629,(R (R Z7261 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5045,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5727,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),(R (R Z7479 u44 44) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z509,Z4227,Z509,Z509⟩,⟨Z1487,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1487,Z1487⟩,⟨Z2230,(R (R Z6727 u44 44) u108 108),Z2230,Z2230⟩,⟨(R Z3069 u127 127),(R (R Z7719 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4777 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R Z5310 u120 120),Z1741,Z1741⟩,⟨Z2432,(R Z6936 u28 28),Z2432,Z2432⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z4968,Z1054,Z1054⟩,⟨Z1924,(R Z5584 u120 120),Z1924,Z1924⟩,⟨Z2651,Z7301,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z335 7),Z4054,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5090 u20 20) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2052,Z5762,Z2052,Z2052⟩,⟨(R u117 Z2864 117),(R (R Z7542 u44 44) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4504 u120 120),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z1574 u32 32),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2319 u61 61),(R (R Z6802 u44 44) u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3202 126),(R Z7753 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4823 u76 76) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1761,Z5457,Z1761,Z1761⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z6988 u44 44) u108 108),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1088,Z5000,Z1088,Z1088⟩,⟨Z1956,Z5672,Z1956,Z1956⟩,⟨Z2669,Z7364,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4147 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),(R (R Z5109 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2086 57),Z5794,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z7605,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z647,Z4614,Z647,Z647⟩,⟨(R u96 Z1652 96),Z5230,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u62 Z2358 62),(R Z6846 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,Z7782,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z823 1),(R Z4861 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1796,(R Z5485 u120 120),Z1796,Z1796⟩,⟨(R u57 Z2521 57),(R (R Z7027 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z4874 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,Z5494,Z1808,Z1808⟩,⟨(R u121 Z2542 121),Z7179,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5006,Z1103,Z1103⟩,⟨Z1965,Z5681,Z1965,Z1965⟩,⟨Z2678,(R (R Z7384 u44 44) u108 108),Z2678,Z2678⟩⟩,⟨⟨Z387,(R (R Z4154 u20 20) u84 84),Z387,Z387⟩,⟨Z1369,(R (R Z5128 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u57 Z2102 57),(R Z5804 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7627 u44 44) u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z654,(R Z4683 u120 120),Z654,Z654⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5252,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2367 62),Z6858,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3351,(R (R Z7792 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z908 90),(R (R Z4913 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1837,Z5535,Z1837,Z1837⟩,⟨Z2599,Z7242,Z2599,Z2599⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R u7 Z1137 7),Z5029,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5711,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2758 117),(R Z7451 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u96 Z1427 96),(R (R Z5148 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u74 Z2171 74),(R Z5854 u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7683 u44 44) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z705,(R (R (R Z4760 u20 20) u76 76) u84 84),Z705,Z705⟩,⟨Z1717,Z5283,Z1717,Z1717⟩,⟨(R u63 Z2407 63),(R Z6907 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3390,(R (R Z7838 u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3733,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z968 u84 84),Z4952,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨Z2637,(R (R Z7268 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z324 71),(R Z3996 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2032,(R Z5735 u120 120),Z2032,Z2032⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7506,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z519,Z4323,Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5169 u20 20) u84 84) u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2237 u108 108),Z6763,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3115,(R Z7735 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z745 71),(R Z4808 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z5425,Z1750,Z1750⟩,⟨Z2449,Z6953,Z2449,Z2449⟩,Z3469⟩⟩,⟨⟨⟨Z156,Z3778,Z156,Z156⟩,⟨(R u117 Z1064 117),Z4973,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z5657,Z1937,Z1937⟩,⟨Z2658,Z7320,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R (R Z5095 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,⟨Z2885,(R (R Z7561 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z623,Z4532,Z623,Z623⟩,⟨(R u96 Z1585 96),Z5214,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2336,Z6823,Z2336,Z2336⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u96 Z787 96),(R Z4841 u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1766,Z5465,Z1766,Z1766⟩,⟨Z2500,(R Z6999 u28 28),Z2500,Z2500⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z4886 u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1816,(R Z5506 u120 120),Z1816,Z1816⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7193,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1109,Z5012,Z1109,Z1109⟩,⟨Z1971,Z5687,Z1971,Z1971⟩,⟨Z2695,(R (R Z7393 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4159 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1374,(R (R Z5132 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u121 Z2119 121),Z5818,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R (R Z7639 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4739 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u1 Z1675 1),Z5260,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2382 126),Z6864,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z7801,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R (R Z4918 u20 20) u84 84) u120 120),Z935,Z935⟩,⟨Z1851,Z5542,Z1851,Z1851⟩,⟨(R Z2608 u122 122),(R Z7250 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z296,Z3883,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5034,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),Z5717,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7466,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R Z4184 u20 20) u84 84),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1455,(R (R Z5152 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2207,Z6005,Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z7699,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,Z5292,Z1726,Z1726⟩,⟨(R u63 Z2415 63),(R (R Z6913 u44 44) u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3428,(R (R Z7845 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3752,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1044,Z4958,Z1044,Z1044⟩,⟨Z1902,Z5564,Z1902,Z1902⟩,⟨Z2643,(R (R Z7279 u44 44) u108 108),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z328 71),(R Z4030 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),(R (R Z5065 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2041,Z5741,Z2041,Z2041⟩,⟨Z2825,Z7516,Z2825,Z2825⟩⟩,⟨⟨(R Z541 u76 76),Z4362,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2241,(R (R Z6775 u44 44) u108 108),Z2241,Z2241⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7743 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4815 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z5446,Z1754,Z1754⟩,⟨(R Z2453 u127 127),Z6965,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3473⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3786,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1077,Z4991,Z1077,Z1077⟩,⟨Z1948,Z5663,Z1948,Z1948⟩,⟨Z2662,Z7334,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4130 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5100 u20 20) u84 84),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R Z2077 u120 120),(R Z5776 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2897,Z7582,Z2897,Z2897⟩⟩,⟨⟨Z631,Z4560,Z631,Z631⟩,⟨(R u96 Z1639 96),Z5220,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2345 u125 125),(R Z6839 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7767 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z799,(R (R Z4846 u76 76) u120 120),Z799,Z799⟩,⟨Z1779,(R Z5470 u120 120),Z1779,Z1779⟩,⟨Z2504,Z7016,Z2504,Z2504⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4895 u76 76) u120 120),Z864,Z864⟩,⟨Z1821,Z5524,Z1821,Z1821⟩,⟨Z2581,Z7199,Z2581,Z2581⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R Z1123 u94 94),Z5016,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1975,Z5693,Z1975,Z1975⟩,⟨(R (R Z2714 u84 84) u120 120),Z7438,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4163 u20 20) u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1388,(R (R Z5138 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u121 Z2126 121),(R Z5825 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4749 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1695 65),Z5269,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2390 126),(R (R Z6870 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R (R Z7813 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z4926,Z943,Z943⟩,⟨Z1860,Z5546,Z1860,Z1860⟩,⟨Z2613,(R Z7255 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z314 7),Z3939,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),Z5723,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),(R (R Z7475 u44 44) u108 108),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z499,Z4218,Z499,Z499⟩,⟨(R Z1472 u61 61),(R (R Z5158 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2214 u44 44),Z6629,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3058 121),Z7712,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4774 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,(R Z5300 u120 120),Z1735,Z1735⟩,⟨Z2428,Z6920,Z2428,Z2428⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4963 u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1911 117),Z5570,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2647,(R (R Z7288 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4050 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2047,Z5754,Z2047,Z2047⟩,⟨(R u63 Z2842 63),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z551,(R Z4411 u120 120),Z551,Z551⟩,⟨(R u63 Z1569 63),(R (R Z5181 u20 20) u84 84),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2310,(R (R Z6789 u44 44) u108 108),Z2310,Z2310⟩,⟨(R u62 Z3193 62),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z765,(R Z4819 u76 76),Z765,Z765⟩,⟨Z1758,Z5452,Z1758,Z1758⟩,⟨(R (R Z2477 u44 44) u64 64),Z6980,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3826,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1084,Z4996,Z1084,Z1084⟩,⟨Z1953,Z5667,Z1953,Z1953⟩,⟨Z2666,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4136 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5106 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2081 u120 120),Z5790,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2933 57),(R Z7594 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z641,Z4590,Z641,Z641⟩,⟨(R u96 Z1649 96),Z5227,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2351 62),(R Z6843 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,(R (R Z7772 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z811,(R Z4853 u76 76),Z811,Z811⟩,⟨Z1792,(R Z5478 u120 120),Z1792,Z1792⟩,⟨(R u57 Z2509 57),Z7024,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z895 90),(R (R Z4909 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1828,Z5530,Z1828,Z1828⟩,⟨Z2589,(R (R Z7223 u44 44) u108 108),Z2589,Z2589⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R Z1128 u94 94),Z5022,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),Z5700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7446 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4168 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5142 u20 20) u84 84),Z1392,Z1392⟩,⟨(R Z2157 u44 44),(R Z5840 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7667,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u74 Z689 74),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1703 65),Z5277,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,Z6876,Z2401,Z2401⟩,⟨Z3384,Z7825,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,Z4931,Z961,Z961⟩,⟨Z1867,Z5552,Z1867,Z1867⟩,⟨Z2632,Z7262,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5048 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5729 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z7481,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z512,Z4231,Z512,Z512⟩,⟨Z1490,(R (R Z5163 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2232,Z6752,Z2232,Z2232⟩,⟨Z3071,(R (R Z7723 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z736 71),(R Z4778 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z5419,Z1743,Z1743⟩,⟨Z2434,Z6940,Z2434,Z2434⟩,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),Z4969,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,Z5653,Z1925,Z1925⟩,⟨Z2652,Z7304,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z336 7),Z4056,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5091 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2053,Z5763,Z2053,Z2053⟩,⟨(R (R Z2876 u120 120) u127 127),Z7546,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨(R u96 Z1580 96),Z5208,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2320 u61 61),(R Z6808 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3207 126),(R (R (R Z7755 u28 28) u44 44) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z780,(R Z4824 u76 76),Z780,Z780⟩,⟨Z1762,Z5458,Z1762,Z1762⟩,⟨Z2482,Z6990,Z2482,Z2482⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1093,Z5002,Z1093,Z1093⟩,⟨Z1957,Z5673,Z1957,Z1957⟩,⟨Z2671,Z7367,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4148 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R (R Z5110 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2089 57),Z5796,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R (R Z7608 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z649,Z4624,Z649,Z649⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5232 u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u62 Z2360 62),(R Z6847 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,(R (R Z7783 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z825 1),(R Z4863 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,Z5486,Z1797,Z1797⟩,⟨(R Z2530 u53 53),(R (R Z7031 u44 44) u108 108),(R Z2530 u53 53),(R Z2530 u53 53)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z4876 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1813,(R Z5496 u120 120),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5007,Z1105,Z1105⟩,⟨Z1966,Z5682,Z1966,Z1966⟩,⟨Z2680,Z7385,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4156 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5129 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u121 Z2112 121),Z5805,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2955 121),(R (R Z7628 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z655,(R Z4722 u120 120),Z655,Z655⟩,⟨Z1659,(R Z5255 u120 120),Z1659,Z1659⟩,⟨(R u62 Z2368 62),(R (R Z6859 u44 44) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3352,Z7797,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z910 90),(R (R Z4914 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨Z2602,(R (R Z7244 u44 44) u108 108),Z2602,Z2602⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u7 Z1139 7),Z5030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5712,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2761 117),(R Z7452 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4181 u20 20) u84 84),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5149 u20 20) u84 84),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u74 Z2180 74),Z5855,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7691 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,Z5285,Z1720,Z1720⟩,⟨(R u63 Z2409 63),Z6909,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3422,(R (R Z7839 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z4954,Z969,Z969⟩,⟨(R Z1896 u53 53),Z5560,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨Z2638,Z7270,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z325 71),(R Z4014 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5062 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2033,Z5736,Z2033,Z2033⟩,⟨(R u126 Z2815 126),(R (R Z7508 u44 44) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z535,Z4328,Z535,Z535⟩,⟨(R u62 Z1509 62),(R (R Z5170 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2238 u108 108),Z6767,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4810 u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,Z5429,Z1751,Z1751⟩,⟨(R Z2450 u127 127),(R (R Z6955 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3470⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3780,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1067 117),Z4974,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,Z5658,Z1939,Z1939⟩,⟨Z2659,Z7326,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4121 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z5096 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,(R Z5771 u120 120),Z2069,Z2069⟩,⟨Z2888,(R (R Z7562 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨Z625,(R Z4542 u120 120),Z625,Z625⟩,⟨(R Z1605 u127 127),Z5215,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2339,(R (R Z6825 u44 44) u108 108),Z2339,Z2339⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7764 u28 28) u44 44) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z788,(R Z4842 u76 76),Z788,Z788⟩,⟨Z1768,Z5466,Z1768,Z1768⟩,⟨(R Z2501 u108 108),Z7003,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z4889 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z5521,Z1817,Z1817⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7196,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨Z1114,Z5013,Z1114,Z1114⟩,⟨Z1972,Z5688,Z1972,Z1972⟩,⟨Z2700,(R (R Z7407 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4160 u20 20) u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1378,(R (R Z5133 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u121 Z2121 121),(R Z5820 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2962 121),Z7641,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z676,(R Z4740 u76 76),Z676,Z676⟩,⟨(R u65 Z1689 65),Z5262,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2384 126),(R (R Z6865 u44 44) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,(R (R Z7808 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R Z938 u20 20),(R (R Z4919 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1854,Z5543,Z1854,Z1854⟩,⟨(R Z2610 u122 122),(R Z7251 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z297,Z3884,Z297,Z297⟩,⟨(R u7 Z1148 7),Z5036,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5718,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7468,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4195,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1461,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1461,Z1461⟩,⟨(R Z2210 u44 44),Z6281,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3046 121),(R (R Z7701 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5295 u120 120),Z1729,Z1729⟩,⟨(R u63 Z2418 63),Z6914,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3437,(R (R Z7849 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),Z4959,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1903 117),Z5566,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2644,(R (R Z7283 u44 44) u108 108),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4038 u76 76) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5066 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2042,(R Z5744 u120 120),Z2042,Z2042⟩,⟨(R u63 Z2830 63),(R (R Z7518 u44 44) u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z543 u76 76),Z4380,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,(R (R Z5176 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2295,Z6778,Z2295,Z2295⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z754,(R Z4816 u76 76),Z754,Z754⟩,⟨Z1755,Z5447,Z1755,Z1755⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,Z3488⟩⟩,⟨⟨⟨Z180,Z3787,Z180,Z180⟩,⟨Z1079,Z4992,Z1079,Z1079⟩,⟨Z1949,Z5664,Z1949,Z1949⟩,⟨Z2663,Z7337,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4132 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5103 u20 20) u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2078,Z5777,Z2078,Z2078⟩,⟨(R Z2899 u64 64),(R (R Z7584 u44 44) u108 108),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z632,Z4564,Z632,Z632⟩,⟨(R u96 Z1640 96),Z5223,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2346 u125 125),(R Z6840 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7768 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u96 Z800 96),(R Z4847 u76 76),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1787,Z5471,Z1787,Z1787⟩,⟨(R Z2505 u108 108),(R (R Z7018 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4904 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1822,Z5525,Z1822,Z1822⟩,⟨Z2582,Z7209,Z2582,Z2582⟩⟩,⟨⟨Z271,Z3868,Z271,Z271⟩,⟨(R Z1124 u94 94),(R Z5018 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1976,(R Z5695 u120 120),Z1976,Z1976⟩,⟨(R (R Z2715 u84 84) u120 120),Z7439,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4164 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R (R Z5139 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u121 Z2128 121),Z5826,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7650 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z680,(R (R (R Z4751 u20 20) u76 76) u84 84),Z680,Z680⟩,⟨(R u65 Z1698 65),Z5270,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2391 126),Z6871,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,(R (R Z7819 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,Z4927,Z954,Z954⟩,⟨Z1863,(R Z5548 u120 120),Z1863,Z1863⟩,⟨Z2620,(R Z7256 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z315 7),Z3947,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z5042,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5725,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z7476,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z500,Z4219,Z500,Z500⟩,⟨(R Z1473 u61 61),(R (R Z5159 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2226,(R (R Z6673 u44 44) u108 108),Z2226,Z2226⟩,⟨(R u121 Z3059 121),(R (R Z7714 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4775 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,Z5301,Z1739,Z1739⟩,⟨Z2429,Z6921,Z2429,Z2429⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,Z4964,Z1050,Z1050⟩,⟨(R u117 Z1914 117),(R Z5574 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2648,(R (R Z7289 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4051 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R (R Z5071 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2048,Z5759,Z2048,Z2048⟩,⟨(R u63 Z2843 63),Z7533,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4476,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u63 Z1571 63),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2316 u61 61),Z6794,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7751 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z771,(R Z4820 u76 76),Z771,Z771⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R Z2478 u64 64),Z6983,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3827,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1086,Z4997,Z1086,Z1086⟩,⟨Z1954,(R Z5669 u120 120),Z1954,Z1954⟩,⟨Z2667,(R Z7359 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4142 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1352,(R (R Z5107 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2082 u120 120),Z5791,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2936 57),(R Z7596 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z644,Z4594,Z644,Z644⟩,⟨(R u96 Z1650 96),Z5228,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2354 62),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z7776,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z814 1),(R Z4854 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1793,Z5479,Z1793,Z1793⟩,⟨(R u57 Z2515 57),Z7025,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R (R Z4910 u20 20) u84 84),Z897,Z897⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨Z2590,Z7225,Z2590,Z2590⟩⟩,⟨⟨Z289,Z3876,Z289,Z289⟩,⟨Z1129,Z5023,Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5705 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2746 117),(R Z7447 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4170 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R (R Z5143 u20 20) u84 84),Z1393,Z1393⟩,⟨(R (R Z2159 u10 10) u44 44),Z5841,(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u57 Z3020 57),(R (R Z7674 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 Z691 74),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1706,Z5278,Z1706,Z1706⟩,⟨Z2402,(R (R Z6878 u44 44) u108 108),Z2402,Z2402⟩,⟨Z3385,(R (R Z7827 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3716,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z964 u84 84),Z4932,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1868 u108 108),Z5553,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2633,Z7265,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5054 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z5730,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),(R (R Z7483 u44 44) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z514,(R Z4243 u120 120),Z514,Z514⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5165 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2233,Z6757,Z2233,Z2233⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7727 u44 44) u108 108),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4779 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z5420,Z1744,Z1744⟩,⟨Z2438,(R (R Z6942 u44 44) u108 108),Z2438,Z2438⟩,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3767,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),Z4970,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z5654,Z1928,Z1928⟩,⟨Z2655,Z7308,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z337 7),Z4080,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5092 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2057,(R Z5765 u120 120),Z2057,Z2057⟩,⟨Z2879,(R (R Z7548 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨Z609,Z4524,Z609,Z609⟩,⟨(R u96 Z1581 96),Z5210,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2321 u61 61),Z6812,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7757 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z782 u32 32),(R Z4838 u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1763,Z5459,Z1763,Z1763⟩,⟨Z2488,(R Z6995 u28 28),Z2488,Z2488⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1098,Z5003,Z1098,Z1098⟩,⟨Z1961,Z5674,Z1961,Z1961⟩,⟨Z2672,Z7370,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4149 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2091 57),Z5797,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),(R (R Z7614 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z650,Z4628,Z650,Z650⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5233,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u62 Z2362 62),Z6850,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3337,Z7785,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z827 1),(R Z4866 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1799,Z5488,Z1799,Z1799⟩,⟨(R u121 Z2535 121),(R (R Z7032 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3603,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z4881 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5497,Z1814,Z1814⟩,⟨(R u121 Z2547 121),(R (R Z7184 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5009 u120 120),Z1106,Z1106⟩,⟨Z1968,(R Z5684 u120 120),Z1968,Z1968⟩,⟨Z2683,Z7386,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4157 u20 20) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,(R (R Z5130 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u121 Z2115 121),(R Z5814 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R (R Z7629 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z666,(R (R (R Z4733 u20 20) u76 76) u84 84),Z666,Z666⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z6861,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7798,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z4915 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1847,(R Z5539 u120 120),Z1847,Z1847⟩,⟨Z2605,(R Z7248 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R u7 Z1141 7),Z5031,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R Z5714 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7455,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4182 u20 20) u84 84),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1447,(R (R Z5150 u20 20) u84 84),Z1447,Z1447⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5860 u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,Z5287,Z1723,Z1723⟩,⟨(R u63 Z2411 63),Z6911,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3425,Z7841,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z4955,Z1023,Z1023⟩,⟨Z1899,Z5561,Z1899,Z1899⟩,⟨Z2640,(R (R Z7274 u44 44) u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z326 71),(R Z4022 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R (R Z5063 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2035,Z5738,Z2035,Z2035⟩,⟨(R u126 Z2816 126),Z7510,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z538,Z4332,Z538,Z538⟩,⟨(R u62 Z1510 62),(R (R Z5172 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2239 u108 108),Z6768,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3119 u122 122),(R Z7738 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4811 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5443,Z1752,Z1752⟩,⟨(R Z2451 u127 127),Z6957,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3471⟩⟩,⟨⟨⟨Z163,Z3782,Z163,Z163⟩,⟨Z1070,(R Z4976 u120 120),Z1070,Z1070⟩,⟨Z1942,(R Z5660 u120 120),Z1942,Z1942⟩,⟨Z2660,Z7332,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4122 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R (R Z5097 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z5772,Z2071,Z2071⟩,⟨Z2890,(R (R Z7563 u44 44) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z628,(R Z4543 u120 120),Z628,Z628⟩,⟨(R u96 Z1637 96),Z5216,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2342 u125 125),Z6833,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u96 Z794 96),(R Z4843 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1771,Z5467,Z1771,Z1771⟩,⟨(R Z2502 u108 108),Z7010,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3611,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z4891 u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨Z2560,Z7197,Z2560,Z2560⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨Z1115,Z5014,Z1115,Z1115⟩,⟨Z1973,(R Z5690 u120 120),Z1973,Z1973⟩,⟨Z2706,Z7417,Z2706,Z2706⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4161 u20 20) u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1381,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1381,Z1381⟩,⟨(R u121 Z2123 121),Z5821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2963 121),(R Z7645 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4741 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u65 Z1692 65),(R Z5265 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),Z6867,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z7810,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4922,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1856,Z5544,Z1856,Z1856⟩,⟨(R Z2611 u122 122),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z298,Z3885,Z298,Z298⟩,⟨(R u7 Z1149 7),Z5037,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5719,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7470 u44 44) u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z493,Z4211,Z493,Z493⟩,⟨(R Z1469 u61 61),(R (R Z5155 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2212 u44 44),(R (R Z6333 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3047 121),Z7706,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4772 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1730,Z5296,Z1730,Z1730⟩,⟨(R u63 Z2420 63),Z6915,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3439,(R (R Z7850 u44 44) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R Z1047 u53 53),Z4960,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1905 117),Z5567,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2645,Z7284,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z330 71),(R Z4042 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1210 96),(R (R Z5067 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2044,(R Z5750 u120 120),Z2044,Z2044⟩,⟨(R u63 Z2833 63),Z7520,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z544 u76 76),Z4393,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1565,(R (R Z5178 u20 20) u84 84),Z1565,Z1565⟩,⟨Z2299,Z6787,Z2299,Z2299⟩,⟨(R u62 Z3191 62),(R Z7746 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z758,(R Z4817 u76 76),Z758,Z758⟩,⟨Z1756,Z5448,Z1756,Z1756⟩,⟨Z2463,Z6976,Z2463,Z2463⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3789,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1080,Z4994,Z1080,Z1080⟩,⟨Z1950,Z5665,Z1950,Z1950⟩,⟨Z2664,Z7347,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4134 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5104 u20 20) u84 84),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R Z2079 u120 120),(R Z5780 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2900 u64 64),(R Z7591 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z635,(R Z4578 u120 120),Z635,Z635⟩,⟨(R u96 Z1641 96),Z5225,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2347 u125 125),(R Z6841 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3317,Z7769,Z3317,Z3317⟩⟩,⟨⟨(R u96 Z804 96),(R Z4850 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1788,Z5474,Z1788,Z1788⟩,⟨(R Z2506 u108 108),Z7022,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R (R Z4906 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,Z5526,Z1824,Z1824⟩,⟨Z2584,(R (R Z7211 u44 44) u108 108),Z2584,Z2584⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R Z1126 u94 94),Z5019,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨(R Z2716 u84 84),(R (R Z7440 u44 44) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4166 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5140 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2131,Z5830,Z2131,Z2131⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7651 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u74 Z683 74),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1700 65),Z5271,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2393 126),Z6873,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3380,Z7822,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z956,Z4928,Z956,Z956⟩,⟨(R Z1865 u108 108),Z5549,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2623,Z7259,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),(R Z3976 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5044 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),Z5726,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z7478,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z503,Z4223,Z503,Z503⟩,⟨Z1484,(R (R Z5160 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2228,Z6725,Z2228,Z2228⟩,⟨(R u121 Z3060 121),Z7718,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4776 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z5304 u120 120),Z1740,Z1740⟩,⟨Z2431,Z6926,Z2431,Z2431⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),Z4967,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1919,Z5575,Z1919,Z1919⟩,⟨Z2649,Z7298,Z2649,Z2649⟩⟩,⟨⟨Z334,(R (R Z4052 u20 20) u84 84),Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5088 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2050,Z5761,Z2050,Z2050⟩,⟨(R u117 Z2863 117),Z7540,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4492,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u63 Z1572 63),(R (R Z5185 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2318 u61 61),Z6800,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3201 126),(R Z7752 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z776,(R Z4821 u76 76),Z776,Z776⟩,⟨Z1760,Z5456,Z1760,Z1760⟩,⟨(R (R Z2479 u44 44) u64 64),Z6986,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3828,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1087,(R Z4999 u120 120),Z1087,Z1087⟩,⟨Z1955,Z5670,Z1955,Z1955⟩,⟨Z2668,(R Z7360 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4146 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z5108 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2083,(R Z5793 u120 120),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7599,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z646,(R Z4611 u120 120),Z646,Z646⟩,⟨(R u96 Z1651 96),Z5229,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2356 62),(R Z6845 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,(R (R Z7778 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4856 u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5482,Z1794,Z1794⟩,⟨(R u57 Z2516 57),Z7026,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),(R (R Z4911 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,Z5533,Z1831,Z1831⟩,⟨Z2596,Z7232,Z2596,Z2596⟩⟩,⟨⟨Z290,Z3877,Z290,Z290⟩,⟨(R u7 Z1132 7),Z5024,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5709,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2749 117),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4171 u20 20) u84 84),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R (R Z2160 u10 10) u44 44),(R Z5844 u120 120),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R u57 Z3021 57),(R (R Z7678 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z696 74),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨Z2403,(R (R Z6879 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3386,(R (R Z7828 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4934 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1869 u108 108),(R Z5556 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2634,Z7266,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,Z5732,Z2030,Z2030⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7484 u44 44) u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z515,(R Z4244 u120 120),Z515,Z515⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5166 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2234,Z6758,Z2234,Z2234⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7728 u44 44) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4781 u76 76) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z5421,Z1746,Z1746⟩,⟨Z2440,Z6943,Z2440,Z2440⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,Z4971,Z1060,Z1060⟩,⟨Z1929,Z5655,Z1929,Z1929⟩,⟨Z2656,Z7309,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z338 7),Z4084,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R Z5093 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2058,Z5766,Z2058,Z2058⟩,⟨Z2881,(R (R Z7553 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z620,Z4528,Z620,Z620⟩,⟨(R u96 Z1582 96),Z5212,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2323,(R (R Z6814 u44 44) u108 108),Z2323,Z2323⟩,⟨(R u63 Z3231 63),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z783 u32 32),(R Z4839 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1764,(R Z5461 u120 120),Z1764,Z1764⟩,⟨Z2489,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2489,Z2489⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,Z5004,Z1101,Z1101⟩,⟨Z1962,Z5678,Z1962,Z1962⟩,⟨Z2674,Z7377,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4150 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R (R Z5113 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2095 57),(R Z5799 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),(R (R Z7619 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z651,(R Z4639 u120 120),Z651,Z651⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5247,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u62 Z2364 62),(R (R Z6852 u44 44) u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3339,(R (R Z7787 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z840 65),(R Z4868 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1802,(R Z5491 u120 120),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7173,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33738 ok33738)
