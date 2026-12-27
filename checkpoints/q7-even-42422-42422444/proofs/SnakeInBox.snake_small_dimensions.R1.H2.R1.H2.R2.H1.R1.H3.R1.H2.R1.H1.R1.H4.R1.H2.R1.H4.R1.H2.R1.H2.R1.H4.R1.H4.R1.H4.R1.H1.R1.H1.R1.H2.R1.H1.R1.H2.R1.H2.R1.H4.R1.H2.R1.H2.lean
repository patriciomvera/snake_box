import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s37502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 1026940568519524363) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490641) (lf 7969714098252183502870) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 352267) (lf 3244383) (lf 352267) (lf 352267)) (node (lf 10994520702001000833034) (lf 954875276826345496) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 100344827939109294114947084) (lf 8191020976244990836744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8781695141208057757862) (lf 7969849208440028119066) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879456905) (lf 85771235328024) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 9150566931048665137180) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7453340364479616499720) (lf 1728707) (lf 1728707)) (node (lf 974965) (lf 1044953867785797668) (lf 974965) (lf 974965))) (node (node (lf 85232590957989897477251082) (lf 837769595577647158) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 8412634131997808754742) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625000986) (lf 7453340366678639755276) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3285391) (lf 999910180299456586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335429) (lf 3195197) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 123154631360608) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027382981) (lf 8486529211176512684116) (lf 14027382981) (lf 14027382981)) (node (lf 6778806307) (lf 828759098526138390) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3408231) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538124898317) (lf 125351842578456) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898083468) (lf 828747002958528520) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016103) (lf 7969741125347505913888) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013723795) (lf 125353386082328) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8486322023603420708908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990910679573217476) (lf 828743704692031500) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135255098540210) (lf 1044936279760633894) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1286173) (lf 1116992771199516683) (lf 1286173) (lf 1286173)) (node (lf 17248542881) (lf 1008906379606097974) (lf 17248542881) (lf 17248542881)) (node (lf 6510321755) (lf 7453160227091591118868) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 8781623067663315697738) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 6778298373) (lf 136347495825419) (lf 6778298373) (lf 6778298373)) (node (lf 15638143185) (lf 9150612004428334268512) (lf 15638143185) (lf 15638143185)) (node (lf 107598678076771388835266596) (lf 7453376400973216923670) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 7822239228152575868956) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 101164196855816) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 7674755349754201849888) (lf 7584194661) (lf 7584194661))) (node (node (lf 117108525670533) (lf 981870490002604060) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 918828889500385324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716423) (lf 693631310845132812) (lf 16577716423) (lf 16577716423)) (node (lf 2023607) (lf 7453277332776530870314) (lf 2023607) (lf 2023607))) (node (node (lf 121506840682651) (lf 1026922978950807610) (lf 121506840682651) (lf 121506840682651)) (node (lf 13356277955) (lf 8412670162993851039802) (lf 13356277955) (lf 13356277955)) (node (lf 15101304989) (lf 8191075026037589147668) (lf 15101304989) (lf 15101304989)) (lf 3424537))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (node (lf 7046750245) (lf 94565516541976) (lf 7046750245) (lf 7046750245)) (node (lf 13893214411) (lf 792724801734443046) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118569510) (lf 891797393312612378) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 8043699236229295472668) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771728) (lf 828759097586614280) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584210991) (lf 1044928579017981988) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143619768329) (lf 954857684640038919) (lf 18143619768329) (lf 18143619768329)) (node (lf 11584834534455803985946) (lf 9150593961442522431532) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1549304248956297240) (lf 828753600296828940) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2105565) (lf 7453340386469849055280) (lf 2105565) (lf 2105565))) (node (node (lf 6375612447) (lf 1117004865827602439) (lf 6375612447) (lf 6375612447)) (node (lf 11953940561512599404548) (lf 1035930176393625658) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 14967070879) (lf 7453340371076686266388) (lf 14967070879) (lf 14967070879)) (lf 3277089)))) (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 119855828041818) (lf 53328528777241) (lf 53328528777241)) (node (lf 1468216364241534982) (lf 1035940071998275660) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 123709622460577) (lf 792716001010810902) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1400971) (lf 3375457) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 1008922871206674456) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082829) (lf 675614713312362504) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 8560199061995336056858) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 100064886702104) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 9150593952646429409308) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 7674755336560062316552) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 828759099599880230) (lf 974931) (lf 974931))) (node (node (lf 120407194837147) (lf 954863185889493046) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 8043735279319965663286) (lf 4228309039) (lf 4228309039)) (node (lf 122610379350171) (lf 7453376395475658784780) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 7453376422963449479230) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 14564335815) (lf 9150621005030519259220) (lf 14564335815) (lf 14564335815)) (node (lf 15369789603) (lf 891813891356016662) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421184014633310388236) (lf 6715389547731715719196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6376005711) (lf 720650709586149384) (lf 6376005711) (lf 6376005711)) (node (lf 16040960171) (lf 7453277327278972731424) (lf 16040960171) (lf 16040960171))) (node (node (lf 7748434236364146507923) (lf 9060614168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 7822257251347178405932) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573102740) (lf 7453151215494289850380) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023543) (lf 8191210143922015158310) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 918836583665713163) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248428193) (lf 9150611981338590085174) (lf 17248428193) (lf 17248428193)) (node (lf 6510321749) (lf 8559964871516177481748) (lf 6510321749) (lf 6510321749)) (lf 3162383))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 6912598055) (lf 1008892084880637976) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874766020804) (lf 1035953266137808996) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 129757943210210) (lf 8191264178321450680342) (lf 129757943210210) (lf 129757943210210))) (node (node (lf 1433745) (lf 3449251) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8486322014807327686684) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 972852292208590856) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 8560262115688654241824) (lf 7315693613) (lf 7315693613))) (node (node (lf 1237015) (lf 1026906486276390940) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8412670155297269645356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060294) (lf 7231817308207136849932) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693419988264583256) (lf 7453367404769078444074) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506840682645) (lf 102263641997370) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 8265123232001670463546) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 909808493555646484) (lf 1826911) (lf 1826911)) (lf 3244315))) (node (node (node (lf 1237127) (lf 3178841) (lf 1237127) (lf 1237127)) (node (lf 3288637449) (lf 1008906378532012056) (lf 3288637449) (lf 3288637449)) (node (lf 14698537163) (lf 5460866824533992112136) (lf 14698537163) (lf 14698537163)) (node (lf 135805726957799) (lf 7453232287984164061210) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 918820093407363100) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 8560081958509419560968) (lf 14027432081) (lf 14027432081)) (node (lf 16040911055) (lf 909823886718533668) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233365) (lf 981879286095626284) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276699) (lf 1035922479812231212) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885013) (lf 7453250294686092181516) (lf 16711885013) (lf 16711885013)) (node (lf 210014640652382) (lf 8191264192615101841456) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 4228112407) (lf 981901276059746388) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 8265096220299510841420) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 8191264177221939052564) (lf 53332690018337) (lf 53332690018337)) (lf 3260711)))) (node (node (node (node (lf 548875) (lf 3506487) (lf 548875) (lf 548875)) (node (lf 10625756950164884652056) (lf 1117012562409111563) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12027736546106338197510) (lf 8412697198885266473044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8302034753247350751392) (lf 6494001593950499291158) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 1117009263874179096) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 828744803935240200) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642343) (lf 909815090625413152) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 112159514787864) (lf 1812127763) (lf 1812127763)) (node (lf 1507506) (lf 9150620974244193681436) (lf 1507506) (lf 1507506)) (node (lf 102762974726248130400632900) (lf 8560262102494514708488) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 8560081975002093977638) (lf 679987) (lf 679987))) (node (node (lf 120407194820755) (lf 1008906381418037302) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325103) (lf 954863184077553718) (lf 12819325103) (lf 12819325103)) (node (lf 122610245001371) (lf 8191264172823892541452) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7969903274725300846660) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 1117018059967332363) (lf 12013854883) (lf 12013854883)) (node (lf 14564253833) (lf 8486529214475047567450) (lf 14564253833) (lf 14564253833)) (node (lf 1859779) (lf 999900282413105174) (lf 1859779) (lf 1859779))) (node (node (lf 7527046286980775231620) (lf 3441009) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 8043555121041219354652) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 7453205256490795139080) (lf 7449731147) (lf 7449731147)) (node (lf 16040681643) (lf 909828290536620064) (lf 16040681643) (lf 16040681643))) (node (node (lf 46731190542357) (lf 774704906874748956) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107859607) (lf 8486340038001930223660) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054535) (lf 8559955859918876213260) (lf 14967054535) (lf 14967054535)) (node (lf 974951) (lf 7674755353052736733222) (lf 974951) (lf 974951))) (node (node (lf 51129505521677) (lf 981886982408585274) (lf 51129505521677) (lf 51129505521677)) (node (lf 140750240481440) (lf 8043699252721969889338) (lf 140750240481440) (lf 140750240481440)) (node (lf 6241820701) (lf 6272613642368306118676) (lf 6241820701) (lf 6241820701)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3457357) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 819749693805658136) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044953874766020744) (lf 909801899371872264) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 61029942616135) (lf 6272613645666841002010) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 3187075) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 7822257242551085383708) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434573) (lf 7010510420318724866056) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941677) (lf 855775192826560548) (lf 1941677) (lf 1941677))) (node (node (lf 10256524826167014998022) (lf 1116978477548142603) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 8265123224305089069100) (lf 1531963) (lf 1531963)) (node (lf 1108007568620961942) (lf 7453205258689818394636) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1153058410315055288) (lf 7969903260431649685546) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990879889489084564) (lf 1116994971498381370) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 9150566947541339553850) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 7453232284685629177876) (lf 6510338079) (lf 6510338079)) (lf 3375389))) (node (node (node (lf 1677795333) (lf 3359067) (lf 1677795333) (lf 1677795333)) (node (lf 1333122667527847972) (lf 918836583665713176) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 44535388921925) (lf 666607514057605128) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805324288167) (lf 7453250302382673575962) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 100064886702087) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795126800) (lf 8412670146501176623132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 909828288926007304) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913489) (lf 111063023042596) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573015638421454856) (lf 1026915282369413164) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 104466155454618) (lf 7822257256844736544822) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272277) (lf 7010555458514021908492) (lf 15101272277) (lf 15101272277)) (node (lf 2105593) (lf 936856486981271620) (lf 2105593) (lf 2105593))) (node (node (lf 10805829783) (lf 1035944471588290644) (lf 10805829783) (lf 10805829783)) (node (lf 14295867589) (lf 9150539935839179931724) (lf 14295867589) (lf 14295867589)) (node (lf 12986944728738600517664) (lf 828747003898052630) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 1026943869671735392) (lf 10805829789) (lf 10805829789)) (node (lf 1695943) (lf 8412724220483030745172) (lf 1695943) (lf 1695943)) (node (lf 9445746396616225063072) (lf 7969741119849947774998) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 112709673787525) (lf 3457381) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 1035951066443415576) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 7969669054559328321544) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161893) (lf 828753601639006240) (lf 7584161893) (lf 7584161893))) (node (node (lf 10403094675) (lf 119856096296984) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 666609713080860684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 1035927978913873974) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819308705) (lf 981884781841825846) (lf 12819308705) (lf 12819308705)) (node (lf 999920078253801626) (lf 6124994653782087483412) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 8781560015069509140550) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1017911383730471075) (lf 1117019160485757030) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14027366537) (lf 9150621008329054142554) (lf 14027366537) (lf 14027366537)) (node (lf 57731139018789) (lf 7453340372176197894166) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385035) (lf 3359091) (lf 385035) (lf 385035)) (node (lf 1062946280693907596) (lf 774704905331245084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 8560009900915381501960) (lf 14027448523) (lf 14027448523)) (node (lf 130857723052202) (lf 1044936279357980704) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10537312403) (lf 837755301658050588) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 8043699245025388494892) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564253847) (lf 7010438364923710062604) (lf 14564253847) (lf 14564253847)) (node (lf 2040055) (lf 7969930279830390702118) (lf 2040055) (lf 2040055))) (node (node (lf 85837127663780156267462668) (lf 1008908577555300363) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5033730115) (lf 918836586081779770) (lf 5033730115) (lf 5033730115)) (node (lf 14832853197) (lf 7305631310497920057364) (lf 14832853197) (lf 14832853197)) (lf 3227927))) (node (node (node (lf 13221666949) (lf 3244369) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981531652230) (lf 981879282806915096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 936825696159399948) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 65427854647335) (lf 7453205266386399789082) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 8486340029205837201436) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418129) (lf 8191102041038283653128) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 1044926379994693668) (lf 1957999) (lf 1957999))) (node (node (lf 819742003734659206) (lf 837764098019508268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 9150566939844758159404) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 792710503452672012) (lf 53332287332377) (lf 53332287332377)) (node (lf 892989) (lf 855785096081817648) (lf 892989) (lf 892989))) (node (node (lf 1302559) (lf 1008918476045942860) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 9150593969139103825978) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025195727) (lf 8560081965106489327636) (lf 123710025195727) (lf 123710025195727)) (lf 3522845))) (node (node (node (lf 79174032212100) (lf 3490139) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438747504683) (lf 1026922976333217816) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928820162629) (lf 7010429355525432049672) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407143297191) (lf 936849887898239002) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715085) (lf 123154362793995) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 8265123215508996046876) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1044936277747367944) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510992464) (lf 909835981346619428) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 50031738724379) (lf 1116987273641295879) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 9150422830154240180278) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 882806691430170636) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 1044943977549987910) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 1117009263874179083) (lf 12819095707) (lf 12819095707)) (node (lf 14295801989) (lf 9150566957436944203852) (lf 14295801989) (lf 14295801989)) (node (lf 123710025212113) (lf 6493974572352735019030) (lf 123710025212113) (lf 123710025212113)) (lf 3244331))))) (node (node (node (node (node (lf 90117) (lf 3440941) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 1026940571136852058) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 8486529206778466173004) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025113761) (lf 8191075027137100775446) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 1008918473160097816) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939107644646129676) (lf 8559955857719852957704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076843046387410583718) (lf 7969876230037792391194) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940553) (lf 94567060045848) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 8412724189696705167388) (lf 1466515) (lf 1466515)) (node (lf 1728659) (lf 7969849198544423469064) (lf 1728659) (lf 1728659)) (node (lf 958563) (lf 828755801064947750) (lf 958563) (lf 958563))) (node (node (lf 85232590957988797898440714) (lf 918834388602028086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638576148527) (lf 8486421108292781178934) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287955624935450) (lf 7969849200743446724620) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3318163) (lf 1071984267011932264) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 3309885) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 1117015861950873696) (lf 15100813469) (lf 15100813469)) (node (lf 14564253893) (lf 1026937270790029396) (lf 14564253893) (lf 14564253893)) (node (lf 15504023779) (lf 7453277321781414592534) (lf 15504023779) (lf 15504023779))) (node (node (lf 112710479093893) (lf 3424615) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403964941) (lf 1117018059967332376) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695823) (lf 7010456377123196321800) (lf 1695823) (lf 1695823)) (node (lf 16712016101) (lf 8560036935707285307424) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161207443) (lf 126452897726488) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 819749697698054188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573217428) (lf 7010429357724455305228) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991349) (lf 1071957877524906022) (lf 991349) (lf 991349))) (node (node (lf 18143888236565) (lf 1116992772475125814) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416589985) (lf 9150593966940080570422) (lf 12416589985) (lf 12416589985)) (node (lf 6241869909) (lf 7674521155976508391444) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 8781650089261079969866) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 136348770959472) (lf 1368103) (lf 1368103)) (node (lf 14564335753) (lf 1035951067114553440) (lf 14564335753) (lf 14564335753)) (node (lf 107598678076773038304034852) (lf 7969885235038023893014) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1187979) (lf 3375481) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 8043600157037493141532) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 855758700152127496) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 7969903254934091546656) (lf 7584194637) (lf 7584194637))) (node (node (lf 14295474325) (lf 1008892087766876188) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651925158) (lf 9150503889449974857772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966907031) (lf 6272586616372495335436) (lf 14966907031) (lf 14966907031)) (node (lf 2039929) (lf 8560081977201117233194) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1035930177937129530) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8486457139288823463994) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 8560009907512451268628) (lf 14832804045) (lf 14832804045)) (lf 3490073))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (node (lf 3288653833) (lf 1116987273641295896) (lf 3288653833) (lf 3288653833)) (node (lf 120410282221763) (lf 1071947978631921702) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407277777123) (lf 909811792090529818) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 3359103) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 8265060165114212745244) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 7305703361494888349704) (lf 14027448525) (lf 14027448525)) (node (lf 7449927759) (lf 101166881308708) (lf 7449927759) (lf 7449927759))) (node (node (lf 48930482233367) (lf 954857684640038923) (lf 48930482233367) (lf 48930482233367)) (node (lf 11584825526706189451290) (lf 8486529189186280128556) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900407449987481624) (lf 7453232280287582666764) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1941725) (lf 7969849220534656024624) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 1117004866834595916) (lf 2080595991) (lf 2080595991)) (node (lf 11953940565910645915652) (lf 9150620990736868098106) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1008928926708908190) (lf 7969849205141493235732) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293473)))) (node (node (node (node (lf 548871) (lf 3359031) (lf 548871) (lf 548871)) (node (lf 53328528744465) (lf 119856096477274) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736546106338197510) (lf 9150621000632472748108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141302345441441) (lf 101165136379926) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1663115) (lf 3408225) (lf 1663115) (lf 1663115)) (node (lf 11611234467) (lf 1026937269984591896) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849541) (lf 6124994647185017716744) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454243941) (lf 747685501624156192) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 102263641554968) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8486529180390187106332) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 7969903241739952013320) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 7305703377987562766374) (lf 974899) (lf 974899))) (node (node (lf 102814874558611) (lf 981884783385329718) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 8265096208204882935862) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 7674737324360576057356) (lf 121510733373595) (lf 121510733373595)) (node (lf 3482023) (lf 7674755366246876266558) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 125351842578443) (lf 2885984291) (lf 2885984291)) (node (lf 15638077639) (lf 1117009263874408532) (lf 15638077639) (lf 15638077639)) (node (lf 1892579) (lf 909828289865531414) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3342703) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307651596) (lf 6862963500321660567580) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747535) (lf 6125039683181291503624) (lf 7449747535) (lf 7449747535)) (node (lf 15906463915) (lf 8560081971703559094304) (lf 15906463915) (lf 15906463915))) (node (node (lf 1220629) (lf 136348502523928) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8043618180232095678508) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054547) (lf 7674512144379207122956) (lf 14967054547) (lf 14967054547)) (node (lf 991351) (lf 7453376409769309945894) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 918836587893719098) (lf 18143888187405) (lf 18143888187405)) (node (lf 104465954111648) (lf 9150620988537844842550) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510321741) (lf 6272586620770541846548) (lf 6510321741) (lf 6510321741)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 6912663591) (lf 1026906483658555416) (lf 6912663591) (lf 6912663591)) (node (lf 972891882010476680) (lf 9150621013826612281444) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 127558718603460) (lf 8560199059796312801302) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 1695889) (lf 3473785) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 819740901605031964) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1044909887320260616) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 765703198936973348) (lf 7315497005) (lf 7315497005))) (node (node (lf 30238247673875) (lf 1035913683047514123) (lf 30238247673875) (lf 30238247673875)) (node (lf 1515703) (lf 8486457131592242069548) (lf 1515703) (lf 1515703)) (node (lf 999917878626533526) (lf 7453178237092054122508) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1693419988130267224) (lf 7969876238833885413418) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 121506840682637) (lf 102263910432826) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 6494001592850987663380) (lf 53332690034767) (lf 53332690034767)) (lf 3277083))) (node (node (node (lf 1368199) (lf 3227993) (lf 1368199) (lf 1368199)) (node (lf 7046832165) (lf 1026920777309929496) (lf 7046832165) (lf 7046832165)) (node (lf 14698504387) (lf 7453115184498247565320) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 8560036932408750424090) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731785) (lf 3473791) (lf 2214731785) (lf 2214731785)) (node (lf 7583703087) (lf 9150503880653881835548) (lf 7583703087) (lf 7583703087)) (node (lf 15101206673) (lf 855785093397463048) (lf 15101206673) (lf 15101206673)) (node (lf 16040911023) (lf 972874282441244708) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945329673) (lf 1008900883591462956) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 9150620983040286703660) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843417) (lf 7969759128750899150860) (lf 1843417) (lf 1843417)) (node (lf 210014640652350) (lf 8560262124484747264048) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6375596055) (lf 981901276328181844) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 8412670172889455689804) (lf 15369543875) (lf 15369543875)) (node (lf 53332689952801) (lf 8560199058696801173524) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)))) (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 10625756950164884652048) (lf 1117012563684425818) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893165251) (lf 8486484175180238897236) (lf 13893165251) (lf 13893165251)) (node (lf 9445746397716005191840) (lf 828753600967917590) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 81000833945388945089052676) (lf 3375461) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 1026940568519524376) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 7010438362724686807048) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584161895) (lf 972865486348124192) (lf 7584161895) (lf 7584161895))) (node (node (lf 5570224147) (lf 116557292929048) (lf 5570224147) (lf 5570224147)) (node (lf 12349489300) (lf 1116978477548830748) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726248130400632852) (lf 5534689831825006821388) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13651122103079349665842) (lf 855785095410728998) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120409073901723) (lf 1026920779659116598) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9150539923744552026166) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 8560199054298754662412) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7674755370644922777670) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 1117018061242564708) (lf 15235080355) (lf 15235080355)) (node (lf 15637995657) (lf 1026940569324912730) (lf 15637995657) (lf 15637995657)) (node (lf 1859747) (lf 1044936278686892054) (lf 1859747) (lf 1859747))) (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 8264916049926136627228) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 7674566185375712411656) (lf 6375989319) (lf 6375989319)) (node (lf 15235375275) (lf 936849888300892192) (lf 15235375275) (lf 15235375275))) (node (node (lf 46730922074117) (lf 774704907143184412) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015642841255) (lf 837764096207568940) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716441) (lf 8781316788803793485836) (lf 16577716441) (lf 16577716441)) (node (lf 974903) (lf 7969903258232626429990) (lf 974903) (lf 974903))) (node (node (lf 85837127537679366701088780) (lf 981886982677020730) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140749837828256) (lf 8265060181606887161914) (lf 140749837828256) (lf 140749837828256)) (node (lf 6241755165) (lf 6493974571253223391252) (lf 6241755165) (lf 6241755165)) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 837764092583575576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044953874766004360) (lf 720652914045222924) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 61029942616103) (lf 6493974574551758274586) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 8043618171436002656284) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192783) (lf 7305658325498614562824) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906676941) (lf 891803990382395428) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632915856673923078) (lf 1116978478823964700) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638710399027) (lf 8412697176895033917484) (lf 34638710399027) (lf 34638710399027)) (node (lf 1108007568218308758) (lf 7969714092754625363980) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153058409375531192) (lf 8191264189316566958122) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 990879889489084556) (lf 954875280248963148) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412128323) (lf 8412724206189379584058) (lf 46734412128323) (lf 46734412128323)) (node (lf 6376087631) (lf 8560036929110215540756) (lf 6376087631) (lf 6376087631)) (lf 3391773))) (node (node (node (lf 1677860873) (lf 3391835) (lf 1677860873) (lf 1677860873)) (node (lf 1333122667527847944) (lf 954865381221548056) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 44535388921869) (lf 6124985639985762959368) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608413863) (lf 828759098794573850) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 100064618266635) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 8486457122796149047324) (lf 11879702701) (lf 11879702701)) (node (lf 5704933395) (lf 936849886690279432) (lf 5704933395) (lf 5704933395)) (node (lf 62129856913457) (lf 127555697704996) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573015638421438472) (lf 1035922481355735084) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 104466155389082) (lf 8043618185729653817398) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711950553) (lf 7453277316283856453644) (lf 16711950553) (lf 16711950553)) (node (lf 2105569) (lf 1071964475802632260) (lf 2105569) (lf 2105569))) (node (node (lf 12819112095) (lf 1035944469373550603) (lf 12819112095) (lf 12819112095)) (node (lf 15369609413) (lf 8265123241897275113548) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738332016672) (lf 7010456384819777716246) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3522857)))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 1035951068658057312) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843527) (lf 8486511196778003169364) (lf 15503843527) (lf 15503843527)) (node (lf 1859683) (lf 8191102048734865047574) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3506533) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 123152819290136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 8191029983444245594120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121032805) (lf 7010510433512864399392) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013707411) (lf 123154362794008) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 8043600165833586163756) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510599237781) (lf 6124985642184786214924) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859795) (lf 936849888703545382) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539944263818) (lf 1035927976698888203) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17248542905) (lf 9150566945342316298294) (lf 17248542905) (lf 17248542905)) (node (lf 990912328639266970) (lf 6493929535256949604372) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326217) (lf 7969930299621600002122) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 6778298403) (lf 1117019159478976523) (lf 6778298403) (lf 6778298403)) (node (lf 15638143173) (lf 1117012562409291866) (lf 15638143173) (lf 15638143173)) (node (lf 59930162274341) (lf 7969849206241004863510) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (node (lf 129753983303820) (lf 9150359765465805717532) (lf 129753983303820) (lf 129753983303820)) (node (lf 14027448519) (lf 747672307484622856) (lf 14027448519) (lf 14027448519)) (node (lf 129757540335786) (lf 1071957877122252832) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 117108525670547) (lf 837755301926486044) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 8265060173910305767468) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577667223) (lf 7231799293808627335180) (lf 16577667223) (lf 16577667223)) (node (lf 16712130743) (lf 8560262118987189125158) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736230924) (lf 1008908580441292858) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5570601027) (lf 9150503897146556252218) (lf 5570601027) (lf 5570601027)) (node (lf 14832853149) (lf 7453205263087864905748) (lf 14832853149) (lf 14832853149)) (lf 3277079))) (node (node (node (lf 882786900221427845) (lf 3260753) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8486322024707295297670) (lf 1008900880973791256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175202411205714526218) (lf 765696606900404250) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 108203214782563847118798918) (lf 765696601867190298) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 837755300114546716) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192721) (lf 8560036922513145774088) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 792726996127137828) (lf 7584211047) (lf 7584211047))) (node (node (lf 18143619768341) (lf 918828887084204039) (lf 18143619768341) (lf 18143619768341)) (node (lf 32439015923739) (lf 8412724198492798189612) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 855760899175383052) (lf 66526426865689) (lf 66526426865689)) (node (lf 761917) (lf 909828291610361904) (lf 761917) (lf 761917))) (node (node (lf 2214846491) (lf 1026932874555457612) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128261) (lf 8486529196882861523002) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025195679) (lf 855785094202769428) (lf 123710025195679) (lf 123710025195679)) (lf 3178785))) (node (node (node (lf 1138699) (lf 3539291) (lf 1138699) (lf 1138699)) (node (lf 32438613270563) (lf 1035930175722176536) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535388872717) (lf 7453151213295266594824) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 972878684917268506) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 126452897726475) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8412697168098940895260) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 1071957875511640072) (lf 14295916739) (lf 14295916739)) (node (lf 13577312605488510992432) (lf 972888576092618788) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 50031738740763) (lf 1116987273641295883) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 7822338321638029361206) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 909828289194442764) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 1071965575314260038) (lf 3227907) (lf 3227907))) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 14966579355) (lf 14966579355)) (node (lf 15369543813) (lf 8412724216084984234060) (lf 15369543813) (lf 15369543813)) (node (lf 123710025212065) (lf 828750302432985110) (lf 123710025212065) (lf 123710025212065)) (lf 3260715))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 1035947770123173978) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 1026932872743518284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709890961569) (lf 8560009908611962896406) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 1026932871938015256) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114897932) (lf 5682272789415183171592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266164902) (lf 7453376403172240179226) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879587985) (lf 94567328481304) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 8486511165991677591580) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 7453376393276635529224) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 7010528451209908797478) (lf 958547) (lf 958547))) (node (node (lf 85232590957989897410068490) (lf 918834388870463542) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 918834387058524214) (lf 4228341815) (lf 4228341815)) (node (lf 12765561280206010400794) (lf 7453367388276404027404) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326211) (lf 7453367415764194721854) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138823) (lf 3277119) (lf 1138823) (lf 1138823)) (node (lf 15100813457) (lf 1117015860944044043) (lf 15100813457) (lf 15100813457)) (node (lf 15637995717) (lf 9150611997831264501844) (lf 15637995717) (lf 15637995717)) (node (lf 1876195) (lf 7969786155846221561878) (lf 1876195) (lf 1876195))) (node (node (lf 112711552835717) (lf 3457383) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 1117019159478976536) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 7453178234893030866952) (lf 5436465227) (lf 5436465227)) (node (lf 136355080093924) (lf 7453250305681208459296) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013756563) (lf 126450682494987) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 9150404810258172526636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 972894631594852500) (lf 7231790286609372577804) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958565) (lf 7453340380972290916390) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 918836583665713159) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248493745) (lf 8486529194683838267446) (lf 17248493745) (lf 17248493745)) (node (lf 6241869901) (lf 7969669061156398088212) (lf 6241869901) (lf 6241869901)) (node (lf 3293453) (lf 8781695125257353756746) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (node (lf 3691307043) (lf 918820090991050776) (lf 3691307043) (lf 3691307043)) (node (lf 15638077577) (lf 9150621011627589025888) (lf 15638077577) (lf 15638077577)) (node (lf 130307766132933) (lf 7674755344256643710998) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1187975) (lf 3408249) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 8264961085922410414108) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 891787497707962376) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 8191264183819008819232) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408773) (lf 1026906483658555399) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 8043735273822407524396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716375) (lf 6493947545257412608012) (lf 16577716375) (lf 16577716375)) (node (lf 13872496543863466164312) (lf 909828291207708714) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 121506572230805) (lf 1035930175722176523) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161584323) (lf 954865383100809274) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 747678904554389524) (lf 14832803997) (lf 14832803997)) (lf 3162395))) (node (node (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (node (lf 7046832167) (lf 918834384642424856) (lf 7046832167) (lf 7046832167)) (node (lf 13758980291) (lf 111063023394890) (lf 13758980291) (lf 13758980291)) (node (lf 128108608643271) (lf 6272640667264605274138) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8412634117704157593628) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 7453277314084833198088) (lf 15101206735) (lf 15101206735)) (node (lf 7449927727) (lf 855780690384781348) (lf 7449927727) (lf 7449927727))) (node (node (lf 48929945346057) (lf 954857688331354156) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834533905444192282) (lf 1026915280557473836) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272277) (lf 7969741114352389636108) (lf 15101272277) (lf 15101272277)) (node (lf 17181802716) (lf 7453376415266868084784) (lf 17181802716) (lf 17181802716))) (node (node (lf 4228112411) (lf 1117004865827602443) (lf 4228112411) (lf 4228112411)) (node (lf 11953940565911115702276) (lf 1116994970223247418) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1843297) (lf 7453367392674450538516) (lf 1843297) (lf 1843297)) (lf 3326241)))) (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 10625473221738958618640) (lf 1117012562409111559) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1468229558381068294) (lf 1117004865827897420) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 141302345375905) (lf 909809593067274262) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1155085) (lf 3440993) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 1035944469373550616) (lf 12550774955) (lf 12550774955)) (node (lf 112713566560397) (lf 6272568599774962565128) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755045) (lf 765699900402073632) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 102263909990424) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1026906484464451612) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 8191264170624869285896) (lf 51133264076869) (lf 51133264076869)) (node (lf 811091) (lf 7453277330577507614758) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 981884783653765174) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 8412670160794827784246) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066955) (lf 7674755338759085572108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7969903271426765963326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 125353654616164) (lf 2886000675) (lf 2886000675)) (node (lf 14027382921) (lf 8412724223781565628506) (lf 14027382921) (lf 14027382921)) (node (lf 15504007363) (lf 936849887629803542) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307602444) (lf 7527046286976412385308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214727) (lf 6493974564656153624584) (lf 5302214727) (lf 5302214727)) (node (lf 16040878283) (lf 882806692772347936) (lf 16040878283) (lf 16040878283))) (node (node (lf 46730922074131) (lf 136347495104523) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091751) (lf 8264979109117012951084) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352199) (lf 7969660049559096819724) (lf 14564352199) (lf 14564352199)) (node (lf 8121147495) (lf 7969885243834116915238) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537319477269) (lf 954865384644313146) (lf 33537319477269) (lf 33537319477269)) (node (lf 140750240546992) (lf 1116992771199991862) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510321693) (lf 7453178241490100633620) (lf 6510321693) (lf 6510321693)) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 85769423388696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476048404616) (lf 1117018059967430756) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 129757741859012) (lf 8781559988681230073878) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1302667) (lf 3506553) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 9150404801462079504412) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 6494001586253917896712) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 792724797103849508) (lf 1941733) (lf 1941733))) (node (node (lf 30238650343447) (lf 85771236016156) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 954857686519414828) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621060246) (lf 6272613637970259607564) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1153058410315186392) (lf 7453376411968333201450) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 121506572181645) (lf 1116994971229945914) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 8486484160886587736122) (lf 15235375299) (lf 15235375299)) (node (lf 6510338139) (lf 828753600833699860) (lf 6510338139) (lf 6510338139)) (lf 3293467))) (node (node (node (lf 1630343) (lf 3277145) (lf 1630343) (lf 1630343)) (node (lf 7046733833) (lf 100063074762776) (lf 7046733833) (lf 7046733833)) (node (lf 8043708269824413548682) (lf 5534689829625983565832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777063) (lf 6494019610548032061466) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 3506559) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 8043735265026314502172) (lf 7583703085) (lf 7583703085)) (node (lf 1008921229322190992) (lf 882806691161735176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 131407076245678) (lf 1044931877552914468) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 48930482233353) (lf 1008900883859898412) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 1116987273641852972) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711950553) (lf 8560054939110678544396) (lf 16711950553) (lf 16711950553)) (node (lf 210014640521278) (lf 909831590682116158) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375858207) (lf 1008922874092453972) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 8781559987581718446100) (lf 53332287299617) (lf 53332287299617)) (lf 3408169)))) (node (node (node (node (lf 548883) (lf 3359035) (lf 548883) (lf 548883)) (node (lf 10625756950164884619280) (lf 1026943869403299936) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630403) (lf 981901274516242516) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005126304) (lf 7010510428015306260502) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81000834017446539126980612) (lf 3391845) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 1117012562409111576) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 7453160220494521352200) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032807) (lf 1044923081459793952) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570256915) (lf 116557561364504) (lf 5570256915) (lf 5570256915)) (node (lf 1458324) (lf 6863008545114027376684) (lf 1458324) (lf 1458324)) (node (lf 102762974708232082422267924) (lf 5682263784414951669772) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023651) (lf 882806693175001126) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 1026920777309929483) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 8265123229802647207990) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 999920078253867210) (lf 8781559983183671934988) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 7969903275824812474438) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 126451354222603) (lf 12013887651) (lf 12013887651)) (node (lf 14564335813) (lf 9150612001129799385178) (lf 14564335813) (lf 14564335813)) (node (lf 1876069) (lf 1071957876451164182) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (node (lf 96768634470540) (lf 8412490002516081475612) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731143) (lf 7969714090555602108424) (lf 7449731143) (lf 7449731143)) (node (lf 130857723248842) (lf 972878685319921696) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 46731190509573) (lf 819740903148535836) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841239) (lf 9150422824656682041388) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967054487) (lf 5682272791614206427148) (lf 14967054487) (lf 14967054487)) (node (lf 7986798647) (lf 8191264187117543702566) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736280084) (lf 1008908577555300359) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 8412634134196832010298) (lf 1597507) (lf 1597507)) (node (lf 15101305051) (lf 828750302298767380) (lf 15101305051) (lf 15101305051)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3178833) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 918828887084204056) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 792710508083281932) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 828750302701420570) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 8264979100320919928860) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 7453232278088559411208) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 909818389160312868) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256632915856606773254) (lf 819749699241558060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638710399003) (lf 8486484153190006341676) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 747674506507878412) (lf 1777753) (lf 1777753)) (node (lf 958573) (lf 8560199070791429079082) (lf 958573) (lf 958573))) (node (node (lf 990878240020267148) (lf 954875280517398604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505150531) (lf 8486511182484352008250) (lf 55530505150531) (lf 55530505150531)) (node (lf 12913153249393756454942) (lf 7453250299084138692628) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440925))) (node (node (node (lf 9739988966106397196292) (lf 3440987) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333122667527831560) (lf 981886979388424216) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 59928551710789) (lf 6493920521460625080328) (lf 59928551710789) (lf 59928551710789)) (node (lf 127008828350631) (lf 7453277323980437848090) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436219409) (lf 102263641554955) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 954848890426392604) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 972878683709308936) (lf 6107586627) (lf 6107586627)) (node (lf 62129856716849) (lf 882809985133166628) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1035922479140667403) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 8264979114614571089974) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 8560081960708442816524) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 909835988728627270) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 116557293158484) (lf 14966595743) (lf 14966595743)) (node (lf 13758931077) (lf 8412697194487219961932) (lf 13758931077) (lf 13758931077)) (node (lf 12986944727638820388896) (lf 7453178242589612261398) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 1035951066443415563) (lf 15100813471) (lf 15100813471)) (node (lf 1892551) (lf 1008922872280514644) (lf 1892551) (lf 1892551)) (node (lf 6913040483) (lf 7453250300183650320406) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 3539301) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131661) (lf 1117015860944044056) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 8559964864919107715080) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121098345) (lf 7453232291282698944544) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161191059) (lf 123154631229464) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8264961094718503436332) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 6272559594774731063308) (lf 119311307415701) (lf 119311307415701)) (node (lf 1859763) (lf 972878685722574886) (lf 1859763) (lf 1859763))) (node (node (lf 8043618171440365453450) (lf 100064618741814) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819243169) (lf 8412724203990356328502) (lf 12819243169) (lf 12819243169)) (node (lf 999919527894007962) (lf 828744804740546580) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178765) (lf 8191291228506517274698) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 3020201989) (lf 1117019160754192486) (lf 3020201989) (lf 3020201989)) (node (lf 14564237449) (lf 8486529217773582450784) (lf 14564237449) (lf 14564237449)) (node (lf 107598678076773038304280644) (lf 8781505945485701529622) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (node (lf 129754184654988) (lf 6863008536317934354460) (lf 129754184654988) (lf 129754184654988)) (node (lf 14966989007) (lf 765686706262540296) (lf 14966989007) (lf 14966989007)) (node (lf 130857051963562) (lf 7453340377673756033056) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14295408787) (lf 918820095219302428) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 8412634126500250615852) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005383) (lf 7453160222693544607756) (lf 14967005383) (lf 14967005383)) (node (lf 2023655) (lf 8560289140584953397286) (lf 2023655) (lf 2023655))) (node (node (lf 88521223397525) (lf 1026922976333217799) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 8043735281518988918842) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 7674566191972782178324) (lf 15101305045) (lf 15101305045)) (lf 3293463))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 3288653861) (lf 1026915279751708696) (lf 3288653861) (lf 3288653861)) (node (lf 12175256455500754599946) (lf 792721503199559712) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214782563847118798886) (lf 792718200034066458) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 9150422815860589019164) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 7453250292487068925960) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856897071) (lf 855777391849848868) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 13745439023113) (lf 918828887084204043) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455804051498) (lf 8486511174787770613804) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769369) (lf 909804095509135372) (lf 66526963769369) (lf 66526963769369)) (node (lf 1711431637323710524) (lf 1044936280431722544) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 2214846487) (lf 1035940071326973963) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 1026922977138868282) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321375) (lf 909828289731313684) (lf 15101321375) (lf 15101321375)) (lf 3211553))) (node (node (node (lf 106507) (lf 3162463) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 102262098051096) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 7674512142180183867400) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394310) (lf 999900282681540634) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14026940557) (lf 136348502523915) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 8486484144393913319452) (lf 1499315) (lf 1499315)) (node (lf 14295916691) (lf 7231979435594699227144) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 1044946171204288548) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 85231410240267290920763402) (lf 1116987274916986924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 8043699250522946633782) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 936849886958714892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 936859785516154954) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 1008926172627337306) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 8486511192379956658252) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179345) (lf 7453205264187376533526) (lf 123710025179345) (lf 123710025179345)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 53328528793625) (lf 1035947767908483083) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 765694402843934742) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1269899) (lf 3342687) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 1117004865827602456) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 5903633718300100444168) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 7674755346455666966554) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14027071633) (lf 100064618266648) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 1008892085954936860) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7969885227341442498568) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 7453250308979743342630) (lf 974947) (lf 974947))) (node (node (lf 102815008792731) (lf 954863185621057590) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 9150503894947532996662) (lf 4228341791) (lf 4228341791)) (node (lf 122610379350219) (lf 7969876222341210996748) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 7674728344649111994430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (node (lf 1008894837821505680) (lf 1117015862219309152) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277897) (lf 1035944470044786772) (lf 13356277897) (lf 13356277897)) (node (lf 15369789635) (lf 882806692101259286) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 136347495825432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 7969687068957837836296) (lf 5436465223) (lf 5436465223)) (node (lf 16040960227) (lf 7969759139746015428640) (lf 16040960227) (lf 16040960227))) (node (node (lf 14161240211) (lf 7516389383) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 7527109346167288709164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990909030104334484) (lf 7305577262904345001996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958549) (lf 7969849215037097885734) (lf 958549) (lf 958549))) (node (node (lf 33537319477275) (lf 918836587625283642) (lf 33537319477275) (lf 33537319477275)) (node (lf 17248493729) (lf 1026920778115612726) (lf 17248493729) (lf 17248493729)) (node (lf 6241869853) (lf 8191029990041315360788) (lf 6241869853) (lf 6241869853)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (node (lf 3691372583) (lf 954848888546885656) (lf 3691372583) (lf 3691372583)) (node (lf 15638143113) (lf 1117015860944175200) (lf 15638143113) (lf 15638143113)) (node (lf 1062977070778040516) (lf 7969903249436533407766) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1302673) (lf 3424633) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 8412535038512355262492) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 909801896485879816) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 8781559994178788212768) (lf 7315693645) (lf 7315693645))) (node (node (lf 954848892909928580) (lf 1026906483658555403) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 8265096202707324796972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577519767) (lf 828747003226963980) (lf 16577519767) (lf 16577519767)) (node (lf 1693419988264583272) (lf 7453340383171314171946) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 88521223348365) (lf 1035930178205564986) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235326147) (lf 9150539925943575281722) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 792714901499183124) (lf 14832738461) (lf 14832738461)) (lf 3195163))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 7046750217) (lf 954863182198259736) (lf 7046750217) (lf 7046750217)) (node (lf 14698520779) (lf 909831586185822270) (lf 14698520779) (lf 14698520779)) (node (lf 128108608643239) (lf 828753601236353050) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 8486421093999130017820) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 7969786148149640167432) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143398363182) (lf 891809487940616228) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619751945) (lf 981879285827190828) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 9150611975841031946284) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777877) (lf 7231889365801174908940) (lf 1777877) (lf 1777877)) (node (lf 7449862207) (lf 7969903263730184568880) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375596059) (lf 1117004867103031372) (lf 6375596059) (lf 6375596059)) (node (lf 13758931139) (lf 8043735291414593568844) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 7674755343157132083220) (lf 53332690018385) (lf 53332690018385)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3424567) (lf 286731) (lf 286731)) (node (lf 87046200935750735069642768) (lf 1117012563415990362) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1468229558850871302) (lf 8265123246295321624660) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 9445746397716005191888) (lf 972859988789985302) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 116555749425176) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 6493929528659879837704) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047274597) (lf 792721498568949792) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812111379) (lf 112159246352408) (lf 1812111379) (lf 1812111379)) (node (lf 12416606357) (lf 9150611967044938924060) (lf 12416606357) (lf 12416606357)) (node (lf 48933972254741) (lf 8781559980984648679432) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 7969786164642314584102) (lf 811059) (lf 811059))) (node (node (lf 120409073885339) (lf 1008906381149601846) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 8486457137089800208438) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 7969903243938975268876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 8191264200311683235902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 1117018060974129252) (lf 11476983971) (lf 11476983971)) (node (lf 15638143175) (lf 9150593986731289870426) (lf 15638143175) (lf 15638143175)) (node (lf 15504007331) (lf 972878684648833046) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 3408241) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 7822194192156302082076) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 828750301493461000) (lf 6375989323) (lf 6375989323)) (node (lf 16040878251) (lf 891813892027105312) (lf 16040878251) (lf 16040878251))) (node (node (lf 46731190509587) (lf 136348770959384) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 8412553061706957799468) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352151) (lf 8191020978444014092300) (lf 14564352151) (lf 14564352151)) (node (lf 8121147447) (lf 8191246172719034187814) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537319477261) (lf 954865384912748602) (lf 33537319477261) (lf 33537319477261)) (node (lf 140750240546976) (lf 7822338323837052616762) (lf 140750240546976) (lf 140750240546976)) (node (lf 6241820749) (lf 6125039689778361270292) (lf 6241820749) (lf 6241820749)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3440973) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427555) (lf 1116978477548142616) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044953874094915720) (lf 1117019159479058534) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1892455) (lf 8560262110191096102934) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 3539321) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 7527109337371195686940) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412365) (lf 828753600028393480) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941709) (lf 101166210138148) (lf 1941709) (lf 1941709))) (node (node (lf 84022336846697872777953286) (lf 1116978478555529244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2039993) (lf 9150539918246993887276) (lf 2039993) (lf 2039993)) (node (lf 1108004269683425430) (lf 828750301761896460) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1153058410315186360) (lf 7674755355251759988778) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 720662262378037388) (lf 1116994970222805003) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 981886980865081402) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338127) (lf 7010510426915794632724) (lf 6510338127) (lf 6510338127)) (lf 3326235))) (node (node (node (lf 1122313) (lf 3342681) (lf 1122313) (lf 1122313)) (node (lf 7046832137) (lf 1116992771199516696) (lf 7046832137) (lf 7046832137)) (node (lf 1679437) (lf 5903624711100845686792) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 828755800259641370) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 7583703057) (lf 8265096193911231774748) (lf 7583703057) (lf 7583703057)) (node (lf 1728595) (lf 891813890416492552) (lf 1728595) (lf 1728595)) (node (lf 62129856946257) (lf 104465953177636) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573015638421454868) (lf 1026915279751708683) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 104466155454634) (lf 7527109351664846848054) (lf 104466155454634) (lf 104466155454634)) (node (lf 2040025) (lf 828759097855049740) (lf 2040025) (lf 2040025)) (node (lf 17249018081) (lf 909834889216999492) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829787) (lf 1026937272601968724) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182403) (lf 954875278705459276) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517712) (lf 693636808403271702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424553)))) (node (node (node (node (lf 548899) (lf 3391803) (lf 548899) (lf 548899)) (node (lf 10625756950164750401552) (lf 1026943867054456843) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15503777987) (lf 9150566961834990714964) (lf 15503777987) (lf 15503777987)) (node (lf 9445746397715736690848) (lf 7453232285785140805654) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 95117487743109) (lf 3424613) (lf 95117487743109) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 1026943867054456856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 7674521149379438624776) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 6494001599448057430048) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 119855827861528) (lf 10134659219) (lf 10134659219)) (node (lf 1507476) (lf 7527091331768779194412) (lf 1507476) (lf 1507476)) (node (lf 102762974726246480931749908) (lf 5903624713299868942348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 1026920779927552054) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819308721) (lf 8412697182392592056374) (lf 12819308721) (lf 12819308721)) (node (lf 999920078253867162) (lf 5903633724897170210836) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 8191264204709729747014) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 126453166243942) (lf 15235113123) (lf 15235113123)) (node (lf 15638077637) (lf 1035947768579670106) (lf 15638077637) (lf 15638077637)) (node (lf 59930162520133) (lf 7305766419586253045782) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 647185) (lf 3506545) (lf 647185) (lf 647185)) (node (lf 129754184655018) (lf 8486276978811053899804) (lf 129754184655018) (lf 129754184655018)) (node (lf 7449862223) (lf 8191075019440519381000) (lf 7449862223) (lf 7449862223)) (node (lf 130857723248810) (lf 999900283084193824) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10182728842672787832836) (lf 819740903416971292) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577667271) (lf 6124994649384040972300) (lf 16577667271) (lf 16577667271)) (node (lf 16712130791) (lf 8560199068592405823526) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 1008908580172857402) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4765294659) (lf 8486421110491804434490) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 7231844334202947633172) (lf 14832853205) (lf 14832853205)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 954857684640038936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50032947060803) (lf 101164465954828) (lf 50032947060803) (lf 50032947060803)) (node (lf 61029808136231) (lf 7010483408616565243930) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 3391869) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 8412553052910864777244) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395921) (lf 7969741112153366380552) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 972868784883023908) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282159251) (lf 819749699509993516) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 981879284283686956) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769429) (lf 765688905285795852) (lf 66526963769429) (lf 66526963769429)) (node (lf 893021) (lf 8781559999676346351658) (lf 893021) (lf 893021))) (node (node (lf 990879889489035404) (lf 981896878281670732) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021443) (lf 1008908578629353530) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321435) (lf 7453277320681902964756) (lf 15101321435) (lf 15101321435)) (lf 3490077))) (node (node (node (lf 9731907717) (lf 3473755) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 1008908577555300376) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 828743704423596040) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 909828290133966874) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 116557292929035) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 9150539909450900865052) (lf 97318457409680) (lf 97318457409680)) (node (lf 1745107) (lf 999900281473581064) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 909831583300042788) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 32437673631771) (lf 94567329038380) (lf 32437673631771) (lf 32437673631771)) (node (lf 855786745484361882) (lf 8412553067204515938358) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52233044189211) (lf 855785093665898508) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 972886383511928902) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 1117009264881107028) (lf 10671579287) (lf 10671579287)) (node (lf 15369674949) (lf 8486484170782192386124) (lf 15369674949) (lf 15369674949)) (node (lf 123710025212121) (lf 7969687076654419230742) (lf 123710025212121) (lf 123710025212121)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 1204357) (lf 1204357)) (node (lf 10805813393) (lf 123154362925152) (lf 10805813393) (lf 10805813393)) (node (lf 15503777987) (lf 9150593983432754987092) (lf 15503777987) (lf 15503777987)) (node (lf 6778806339) (lf 7969759134248457289750) (lf 6778806339) (lf 6778806339))) (node (node (lf 112711552868493) (lf 3359079) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 1035953265466703896) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 693629111821877256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257893) (lf 7674593220167616217120) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403111059) (lf 125351036649479) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 8412535047308448284716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510330671253) (lf 6493920523659648335884) (lf 121510330671253) (lf 121510330671253)) (node (lf 1728691) (lf 999900283486847014) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539877081226) (lf 1116992772206690358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17248542897) (lf 8486511180285328752694) (lf 17248542897) (lf 17248542897)) (node (lf 1810525) (lf 7010438369321756573716) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 8191327257303536304202) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 6778363941) (lf 136348502524016) (lf 6778363941) (lf 6778363941)) (node (lf 15637979273) (lf 1026943867859796064) (lf 15637979273) (lf 15637979273)) (node (lf 107598678076773038304280612) (lf 7453367393773962166294) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 647215) (lf 3506547) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 792708304429416456) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 7453376406470775062560) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 954848892238331932) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 8486421102795223040044) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161600663) (lf 7969669056758351577100) (lf 14161600663) (lf 14161600663)) (node (lf 16577781943) (lf 828759099868315690) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 1026922976333217803) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570617411) (lf 8265096210403906191418) (lf 5570617411) (lf 5570617411)) (node (lf 15101305037) (lf 7969714097152671875092) (lf 15101305037) (lf 15101305037)) (lf 3326231))) (node (node (node (lf 73735) (lf 3375445) (lf 73735) (lf 73735)) (node (lf 2617548809) (lf 1035922479140667416) (lf 2617548809) (lf 2617548809)) (node (lf 120410416455883) (lf 855771897982861344) (lf 120410416455883) (lf 120410416455883)) (node (lf 108203214755541699262988326) (lf 855768595756777498) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7600842271574581133446) (lf 3506557) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 7822338307344378200092) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540220432) (lf 7969759126551875895304) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211023) (lf 909820588183601188) (lf 7584211023) (lf 7584211023))) (node (node (lf 48929945346069) (lf 918828891312324652) (lf 48929945346069) (lf 48929945346069)) (node (lf 11584834534455804051482) (lf 1008900882047959084) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1549291054346960920) (lf 1044912086343516172) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2105581) (lf 7231979457584931782704) (lf 2105581) (lf 2105581))) (node (node (lf 4228128799) (lf 112159515082828) (lf 4228128799) (lf 4228128799)) (node (lf 11953868503918561476612) (lf 9150611983537613340730) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967070927) (lf 972878684514615316) (lf 14967070927) (lf 14967070927)) (lf 3244321))) (node (node (node (lf 221195) (lf 3211615) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 1116994970222805016) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947140) (lf 7969660047360073564168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870068535266394278) (lf 7453340374375221149722) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10805715081) (lf 85770966892568) (lf 10805715081) (lf 10805715081)) (node (lf 1532083) (lf 981870488190664732) (lf 1532083) (lf 1532083)) (node (lf 1794259) (lf 7305766411889671651336) (lf 1794259) (lf 1794259)) (node (lf 13577312604388730732592) (lf 972891874627551268) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 85232590831888008332066826) (lf 837769595309211702) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1423171021246398492) (lf 8265060179407863906358) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 12765570287955625001034) (lf 7231979437793722482700) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 972888582535184458) (lf 3260675) (lf 3260675))) (node (node (lf 14966579351) (lf 1026940568519524359) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 1008918474234003532) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179297) (lf 7674566193072293806102) (lf 123710025179297) (lf 123710025179297)) (lf 3326251))))))
set_option maxRecDepth 524288 in
private def p37502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44be78c912d863a38aa424c829109144ae3ce87c591a21f12894c07d01ce0a940228090a24f04340ad814ea24b00d42025123810e07ec8885121820a0b5c17b511f83e2037a88ec41d0a9d410e0809042a1034204141511b81ea12a406047af8f5e030288cc04f1fd1445e027806720ed44560278ffc8f93018c3e45113821212ec06f5111821201e625e80de805300a40108078a21f056400f9036a21b0204828510b906a1e4a884c05f01061e1c8735105a20a0302883c5c90aa5441642187aaa20742cc10a5101877a117287fc4cb0aa543f63918fb8a1f7042441c50f9906e210e46988429073022416a80de8f5b041411347a981821ea43d688d111821e4c41c80750012102287bc06b05ae037a87ad07b042943b60f2807f21d943ce06590f181ba0bda877c8e70ed143b6088831d20a143ae141801302f943a601e8094a1cf129402f905ea1cb215426f47b38f660302871c7f911821ee486f50e185320bda86fc05f02c2054286ec0c721b7036417b50cf818e033486750bf8bd642fa86cc79710b1435e3c3840ea1ab1ea406050d38286149a45dc8d911761c4a868c3590719433e24780aaa19b017c0208074a19717ac27050c980be05840a94825915220923e4c11103c602041ac831d02fa42ec82b87c88ef3006406087790eed431e44287fc9063230441850c5822e410241fc829107d430e41388850f99419e83380c0a1831eac060478186b203043c0817c9fc303047f084dca17f03042708fe19fc21ea285ec7970f4142ee088814e84fb0d6413e50b9810209f285bd09704e21fc446550978e46425a85ac8e7102f236440b50b3a0ae1f7a858c8a90ff542be03390ad80a240da848c067212142ae42e88290f4d42a613f90a7812242963fe88850f49428e16b8252a1431d1c84fc75d118a236446b47f1916a1fc284ec0c701a6417284dc41d0aa51d2639184f10ab6168c3a4478d8f1a219a84cd0010be1425e3958746a12b239c439c8d910e5424e82b87f8918f232446347b18f620302430c8d910c14246080905ca11f1594291508d84460ec2845c1f9072942263468fc8a10f0bec1c2835ea09f03e48275085897e037a841c4cb0bc5419607b9064a07b031c066903ca08301a40fe9040a10303043bc87f68feb23443fa507f8bfa153a83ec22d0cae09323f3c8c10fcd41ee3ef879791821e5a83cc06102a141de07b8078a0a30184828481591ca205283ac0db07291e7e469879e9f9b1c4c3ae8fcd117141ce471876ca0e31c8c81388e38eba3f34471506f9f66224a836c8d30fed41ae11183b2a0d3076c0d280c10126419e3d488d10f394196042804f01511e1e41f80c10f0e1eca831c7ad0181102e1db80c108161eb4830c8c110711fae3f588851079417e1de8410a0bb014403c505b8116416625c80dea0ab41540605053a0a6030282bc8c10f7141563dc88c10f59414e3d7866f029d414606087ad0efb1df43dc8154a09f02140e3903c8f6f23443db504780c2411a81fc0c1207e1e4a826c8a90f95412e41a87da908f234c3e3483591a220d23c0c7c70ef3234c3d5400b82fe1f1c3e587790f021eac42380c100161162824c7db041d066e043819aa08f0444822c0c10f5a1df43dc81508fd3045c0ac47bb8f7622a43f447b58f6e23443c94137841a04dc3ee88d30f691e0e3c187eaa087013c03c5041865e05620cfc087023e067a81fc8d10f5140f602a80a8a077031c0648394916723ac37d878b8f1622ca81cc72b0ed63ed43a2503781fe01e281ac3f70a4140ce043819e9f731cac7dc503187e2204e2e185208f1f1e3c409502f846208cc390500d8b8e40323a4c51310ce1d243c6c78d119940b62d682090be140ae04e84a0a05305e40da479191861e4447190278e561db2812c2fd0625408e39d8771069a1d42810c79111c6407e399876ca03b13dc2e2901b8286148a405c8e510153ce61258f38a03317bc80bc86111b2222a80ac7230e9122f645e8712a0271f54431c8c910c51f0e3c687c2a02321e4448881a90e32394438500f844618623c4c789101e0c8a806c21f013a074a805c2df052d402636785b908ce125a803c7690df2401647188e51159400e2f79001918e23244464fff8a8614f40944ffd80ce040403c4551879215427fdc0c70196178a7fcc0cb01b6089a000c009000a0004253840902a23fde41d866f91521eea332c6650cde1c827fac2ff06213fce06880d700713fc639286431fdf1d7444b88c911b51d3639c874c9fdb132c06f47538ee21d4a7f5c0ff03e2089a7f4c0ff1fcf019c03c487d91a221f27f2c117028d3f8e2df84a09fc3234442a460185b61bb22a8c08b098211b22a5c5510e2e152a2fcc6010bf21d927efc1f5044e1dcc2fd87649fbb10842a54fd981160f0c7ec4fdb83ea180c25e85e29fb3121c25c846c9faf1c7c1884fd58e5e15743a44fd38b8e1d927e8c57f1f9f1d744388fcd91ca23527e5c22f052d3f2639187470c7e3f1e462889591b222527e2c2a7100b1d7440288b511b93f0e36b8fc18b7e1d927dfc5a10b013ef627284eb01bd3eee391872b0d061a1c34486d91f731d1c7dbc76b1f6b230c7d9c8e511c53ec609381989f5f1c6c38b86830cfa0b941294fad8e461cbc3a444fd89f613f401c4fab845e0b7412d4fa98d8616ac23f4fa7849609c23a2c7230e89) (ReplayFast.packedGroup 6 0x20864428820910722a4441486d915221b23f0c8a90fc11e1646987848eef234c3bb482f91a620ba3aec8e10eb9235e46f875c91ab235c3ae48bf91aa1d7245cc8dd0eb9208e46d875c8e2722fc389481f91721c4a1bfc81f06fd2086411837e8f0b20841bf40198f0a00623bfc77f00311dee3bd80188eef1ddc00c47758eea00627b3c35903ca0b2c1c64dd783b645623fec06b21451fde044900a88db022c23640b1810a02c2056c0850159094e035825284b701ac12d425780d6095a12ac06b04a909660358258852f022414b47ab81123f2a0acc06902b102ae04280aa8153021405440af810a02ba3d2c0871f6106660438198832f021c0cb419d810e06720a8c06b1f5503060a88dd71e4a3d8473f8f4700c60b0c03f822d1ece3af40ed80f120ee360414e81a504fe1fdc3fe88d3110a1eac3d280c1012200f40238f851a0141de7b0907722893d9e7a3822d1cfe01fc7b082c31eca37847b38d8101ce0a7402181a921513d9e8a38e2380d2388a6ebc1512176375c7b38e7519ca3c347a08d7300fe07941678359045a038c14187fd110a1f3489b91491d520694871829f1dd140de0b6820e9ecf3d9c8679037229608b413182c5196244e4635503780fe0b147838cd51d3a358c1ac80ed034a00f414e90369ecf454c7b390cfa2aa39a27b3cf6503e20b1403481e506b23d9c0ac82c5045a042c86182631ed331ec0d48c6a9ecf02046b18dd1053a043c0d48281216205f27b2c1f10fd301a43f44dd7a17605448678e7519ca3c347a0807f03ca0d6402f82cf045a0a0c3fb87fd11a622143d587dd0f9a455c75480eb018245646eb811701d601fc034815903fe446c7b481a1096606047b285cb0a72083c0b68f66a2b301fc08781a302f9455e03481f102b2007c085914ea19f42ec8679153a2963c1a8a0c6310071433e85d815122a6455c8679154a237031c02a8085207a450405550cf845a018c04082c500d20d6414187f70ffa234c44287ab0f9a456c8ac811702b2098c0ff80c7022e01540f282c5010a32c468680f12236030468484b30ba634140c085390a7e06840a380ab219e204a8adc2c5045a043c86181a304c632c28acc26318f5455e04082c500d233547348e9d01da07941ac91571ba2045c0ac81ff1e6a456446987f72269456602f87ab0fba030425985cf1e56085429c816d1e65455e0b381a30f8e08328a9d0bb02a2454c11681f1058a01a40ac801f0216453c8aac2631949453e07c8085218606848a75153a176454666a82691da9453e05580a9229b1ee411351438ee63f0285dc15100d242ec73a8f0d1e8201fc0f28359059e08b414187fd110a1f3483b8d73226e452475481a52186043c8a18dd6a29301a40f88158a26f01fc085811702fa06a46eb50bb82a242ec89b90aca28742740ac4f4d895212cc7a7842d1e99450636b82b68e9b15bc3a65137a14e41dc89b8f309d0b040c2198e87094e3a1289cc0e7053a06948715137858a08b4887806904ba056484e90eb2186043c6e4510f8216045c86190eba1d606940d18d28a1d735440d48dbaa1c702041ac82830ffa22143d290c3000a0242861c08103ca0d648a0817ca1770b147838e69010207941ac90a71d3a03c483b8d63053a069414087fd110a1e943e690ba8f8f02043f087dd1152234c3fd87c721d541de027806920ed429e03481f1221d40de85382808f731dcc7e1415182a21ee479290371ec13e167c28439084e3e2c2538f88a06f097477b4e23809e40da3dcc7b91cea3c347a08e230f9701fc0f283590222018c167822d063a453a3dcd1170f721f2c856c25d1dbd1f2e3e590aca1770244002817ca15b097470647cb8f963cc612e8e628f970c740f4822d0102018c162835922a11ee616280671e0e39a470b8d63010207941ac8111053a0a043fe88850f9a05f40d281a91d3a42b46e8477d83ca018c18e90ba82a305448a442f180fe450a0a8c2f10efa3c347838cd51cd2385c040835903ca04443e5818502fa054474e90e301020b1486141518342017c04082c501f244d43fc88c10f7244dc79a8f3102a144de3fb88d30f5644e289ac08121851f2e1ac8081058a1f2c45487fb21870a0c7edc22b1da93cc60b284d11e6520262e990508efb44d48a691368c171814305876489a307d42ff822685e3452486185750efa44d47868f0719aa39a46b182c501020d6402f80ed03ca00f414e82810fee1ff446988850f5620243d280c121d202440d28e9d22723cd416282f109a23f6c798513981da017c16285d301811df689c914900fe07948a68f0d1e0e335470b8d63058a0d6402f8111053a1df4140514d83ca01fc03182cf229a3d047118359045a4546088914f85061df63be87f8a29b0b3c03181e500fe452c1ac822d05061fe446087b904c632540888154a297098c66e51499e4a451e7b0914584c63402861d0c3227339a489bcca504c639d2861d13900fe079489b81e500fe0b3c8618f411c460d641168111228706148a0d0b10505430e16782632185434616785e3094643b2861c1e500fe337464a835921a204448618184a27f178c89ec4ff0b3544ee36882b8a27344e4734831d1be944e603f81e5226a44de7868f071c2e358c162835902220a740c28281216342c43e55135863a388c1318c94904f221441351338ec20eb2898c26319e1)) (q (ReplayFast.packedGroup 6 0x32546cac069223d362600382c9045a02040318067223236041ac81e505061fe4836905721821df42518d3d03e2037c1b9890c84fb068400380c105b63d6c13e8c6b226e3e8213ed13105b60b24116808100c609f489c8d811b2a0d64141906d218212d42168d8884fb0b6c164822d00c644e413e8d8ca2730b6c0d09065226f0acc35c513183ca076c75e512fa1d60d6445482831a7a1fe47d5d0570ef93e860d09065015232c402a81a318f53d6e06082f3074635ec8328cf084fb02046c08d9506b207942559080800f030413e8fab19aa001c6b180e31e0e3c941658fa11cd2001c6b180c1034a3d6c74e511387463d9c18c8f65225d001e060800704fb0e5c78c400784fa3c1c7348f25000e39a478390a31d3a3c9413e8fab19aa03ac7f691098f2601d2856c39d1e4909f60608f19072e030407d81a11cd2428c74e81a31ba2015405482991f5633540758ed5007e3c1c1158f25059609f43fc879700e9428e7ad80c0800f001400388de9fdb0d6416587c50fea05f4009828282fb0d640f2817c9f5739a40608f411eb63a7478c8d6301ca06947838fab072e3c927d5c2cb1f4338fc76a4f5b87463c627a0d11501813cc61c980de9e1b0b6410091109bd708046f54efd828e046c1884efb8dda3ba631586ba9d53159c27b90309d0b17b426e4e75876e1022672c6d1057503060608f5b018233947a24e4b8996446a6f5c2e71fd9364631286ba9ae718ac3414ce5818239dc672822d058635cc14e827f218e039c0408063018244240ed81a522721ec46f5804719e23dbc21c8f7d094e109c7ba4d73818235ec67280c1222e44c2248cfa1096e3e7a060c0c1092236447868e751e8235cc16483991d5206940728ee91c7f0a7c8514deb807a038c7d54d9189220304672806305863cc40788d911ce2352c040822d053a09fc8368deb1b5a43146fa81dd218245541618e711a9608b46f58dad00a209947f38e851d1137ae07881ab008644da6c8c2631b2242b26f2c47b012536468898d911df6451477e8043008e09946f290c51c9610fc71f4de59bd610fc6f24efda28e34f40b490c51a513bee07882c31df631ac14e81a52146331a77dc16301e20b0c8a3829d034a428c1328efd088e3bea6c8c22d03b601fc07882c300c644e4635914b1a7a43148208d29021605a46c785350a7236446c484b320c61dec1db843d1b09452e161822d2272058c8a3cd8f04ca111c6c95113858608b412e80f1222635728a2cc6b192a010c8628c7aa2270a740d2911304fd44e607881a5226f0a747d54f3181823cc41cc8e589e63339488490ac99cb39a47988f068923445c2488ce51e1944d62f6820e9f9719bc3bf4491a22e3f2c8a941cd81fa073424880aaa24f205445f4fcb9f96449a859c5e9041e42cc83c51279e6239a2872c84121c9446e17386eca227076c3fd820d8fc20832884cf31018209747e58e9104c609741169109215e331a884c2c1073235ec6ee829d01ce06a40218faaa2030bfc1ba50b182fa42c414150ed894e3afa874c65521c70edc20850df892602b286ac6d1056d433e0fe87e8a1971b0444850c390aa137285dc6cf0ec93cc67988e9d22a203c416091171ac60a740d290a31da942a643885cb0afd429607e848f0159428e022822b1f570244852827e9e630b047988d63053a039c8a890af1ba206a402180910f3a1fd47ed827e9ec31b0c7e643c7878e0f143904f31a2324542060c0c106323eac7988f611cea3d047d4c2cb06b207941168fa9050541f60288fe6a0ef06a41a4506991ae223c2f74f319f563cc4856505d90a6235a798cfab20ba030418c8f31045a0b0c83487fb104a09747b38ef6a0d30a0c13f8359053a360282ecfab222e4174672cce504be3ba282fc11102a941767d58fcba22e3f2a805c74106853f2e12e8263198d3ec682b81548693043c46f434186821c641a447eb8fd610427d5ce691e4a079478382cb06b2030418c91351f531fec412838c901307b4404400b8106002a7c2c2cb21c52396072906891c312b488448df8596430a13ec08104f9237607784dc91b712a486548d98106440246ac2cf21d9234e032907c91a312bc82f48c983ba449a460c06d222522f60ee90de916b01f4874407580be01d2320c7250c8105f603f817c812b01f404a427f810209fa0bfc07f02fd061603f8184881b0194206409180fa024222dc08308b51026032840888230194208440f80ca103a0c0c07f03010936031824c82ab01840aa415380c2054a0a7c061029d11660418458812701f404948ab89aa3ea228ac7270a29146639385188a2f1c9c28b45138e4e144a141c08105051176041845c8e8f1c8c3a3474b8e461d2a288c7270a210a060408280830701fc0c146438e4a190a31ec7250c7918fe392863e915301a482e48a5919222f2451c8c91145203e464880e8fdf23243f747c191921f0244bc8c9112d224646c88d4909b2364426480191b220023e9c8d90fa51dee460877a90d72304435484191a243523bac8d10ee920ae4688840903b20ac40e48079056201a3f9c82b0fe51f6641587d8911f22444474879912221e2433c89110cd214e44888528faf22443eb489f916a2292428c8b510a1226645a8898903f239440f488791ca227a414c82911552216414888690df20a4437485d90522172419c8291065) (q (ReplayFast.packedGroup 6 0x34026d6c055198f31ac71f8cc69a0b076c1168063042212a42538d0d1a0a1f2c2a18c9498a30c747b34349a2ae31441a44cd5822a0b240608cd5212236b266ac10120fa0b241168cd51c2d37266ee8eb102d23dfa66ac067208643ac66a83971b9138fe0d28e3e9b5b39646d68e63222a352c0d58e3e9c2f445c8758e169c47044418e880905e137460608115059208b46e890af194a0e747a08d009c2f3e146bd4dd181820e8c67880c1074639dc06081150746445c1ce8f5a9b9345446c04cd591be37240878e3f1a5104560038e69022a335402f90a31d3a03ac0b3816d02c23c646e88f331c2e431429a8f251e6a388c25985391e55388e74e81db1fb608426a8d04f00aa0acc6a8401781020b2c10887b3002e20fc204478181020b2c3c041158182424408a421181020b2c1ac9080822b03040038ed5045604047348dd1021e045474e815b03463c6470b88df21523c9208ac0c11daa3744734822b2232358c83b90ac800f001c108811519bb455466e4115842204540608e231d4a039488a8d689c47084408a8007223235a40748f4f1b1b3b7c13084451ea935460e685ca98f70e5c7584211822a0844075800718f6097c7484c7b8422001c060825f21d9172e1d487648423045400380c10422329488a8d4b01d23a1c731844504c23a22108c1150182172c108477d8566437a2e5c5cb072e0e743be47c78f8e03940798d8c8f8f35440748ec08efb35ec0728eb08b97445c6284211822a030463d8e230422424463580e51961084671185cb18f6001c08a80b7016602d40609115196208b4680835905061fec41287f920c2237c00a87c70efa045c7b38319049605640ff8d0d0822341429c8d0b0bd20842711cc7b01820e8c8578cf08b9731ec0958007022a038406085cb2272388c8488c6a9c470304003811518f604ac2e58e2319e202d4070812b0b9644e40d088a91f55388e0708fa1056601548488cb101e634240e691448b97172c1d18cf098f7001c1168115016a0304711834918f644546c4cd89021e237c6c080e51d7936266dd80e51a5131ee00380c1022a02d47118c7b1b113d6e7b6822d0f9131ee1d180c0869334041a48c7a9c47388c875911522ad388e0d08f5b07463eac6bd8e2319e13eae1168fab0efb08b46808c9506b21df484982829f5735ec832829904fe1fe47b68fab1c55455e63d81a3196104de278857e822b0454003813722ab097c76f4137822a030409b83971e893bc60d481a51baa42bc752417d85fa0c4209bc0c1022a33747a38f451ce244546b490911baa06a4021810f03ca0e8c09b8ea4822b001c06081151de205f2106c075041a1e628a9c4a910813bc612f83971de105f608a817d000e357612f8e6282fb045400380c11aba03ec082817d1b023af40d282c922a338fc77b5147807a11ec889c0751c1b42f4049417d859208b41ac82830ff21fec3cb904d04be05f26aec115000e097c77b80c1000e045412f8e0d059208b41ac82830ff21fec3cb904d222605f60be8d5d034a3a42889c007059208b41ac82830ff62094060811504be383488983a30f931f246bd4dc99aba41dc6e44e0d9dee0b24116835905061fe43fd879720ae41343be8e0d21da451c0bec17d000a01d28a5c1ff02b1451e0d08ef11d22068c6e4811700aa02a405581470566170c8a2c3a50ec943b61d18ef0a1c31b3c35d47c9a0ee377208ac007018204543e483971ced1f263e48c51872e33c23e4cc510f9142c6870827ea1534104824c01f1fcd3fb63db904898a30e74164839718a23e1671f8ef09ed300747f34e7fa1da3b026fac6250c8d31460d28eb08f93445c1cb8d7a822b001c164822d0102018c0608115020203ec0828109194a34046588c6b226234241ac81a50f8e42c41418fed041e0014836879d2182133c0494115800e0b2406081151cfe329413e8e59222a352c6288df50f9206ac4548dac98a30c7488a8d4b04fa39640ef8e63059208b414f827f0ff2415c0a947c99c7e398a13ec3a31ced045600382c9045a020403180c104fa3da489891390f9231446808cb106b2237c7c28fed0f8e0a0c002811505420a8c3ce820f0ff641b404985ab209a430445f90a903011f261648e3f1dee0b2471f822d20ee1f2470688a91b9144e604682c9045a06948758cb11d7a0d6414187f920ae1df44548dfc9ed30b241168f5b1ed234041ac9077228a0a0a7b4c2c91c7e3da477b513785b60bda7b4c22d20ee42bc6e44f5b811a0b2411681a90b9634047b48f4186b20a0c89c87fa8b97172c8578de08b970b24116835905061fec41283a32226377213ec007059208b40408063018209f489b91311e8234046358cb106b21f2404287c70506325410787fb20da01a482690c10302128c2e58d0d03fe150c06f8d0505b612d46874f41800e08b47a08f5aa26f09f400382c9045a030489b8d0106b2237c141810f228b1fec63d9139904a444a89bc27d000e08b488c8f5b9b02237c3e4810f1a7a22a46944d899eda08b446f810f1bb909f60608007059208b4040806304fa36248988f5b1a0231ac1ac80851f420a0c15987f920da415c860877d09463254034912f81be07fc68684b7223f3bec6874f5b859208b488a912f1b01362613e8007059208b404080631b123404635835903ca021414187f920da415c860877d0946) (ReplayFast.packedGroup 6 0x357636687649a971afc3b24d0f8d2e28a42b890349a1b01fc041859f0b6a16f45038c6513e5342640a87d09a0b0a3435b4d018b722774678cca51469337684f874499ab0a341b747058e0a1d72663c28d19630bfc1b74ca5810601f426a8480992b21d463dc8c7202931ae3b9876498cf0bec1c2836498cb13c42c248e585be0dac84548df810a03e406f48d18b8e403406f808503a520262dc859a8ff7015c05547f98f3e20da3e5c06111a23fdc0aa438d858a0e323e4c62b0d691f1e2e081d68cb301042088617a21601d2308c04f015515de2ef84ff0b29124636b849e86b7163c3d243578c2e1d843084349824a0bfc0cb42f183ee056213ec1e9063a053a108c4ff0b6a175c2ca4203823207bc0de8196830303a4023847b012904563668d908183065c0cd81270b29001e0608007022a3c1c66e8e7103023a947a28edf0202019c03f80632122410c6ea8fe71ad205a40ad8049003e014c7a88e1d208214d47a4844308623d1c66a8f4f059e11ec472418180ce36347a7818101d2410c6b441819ce23d3c080806700fe018c88c8fe91ad20e7400e803b00a63bc47a38f49059e079423d80930f3a21042518f4d09563d4c7ab81f50f910456003818100e606040608dd1022a329472c806701ca410c6a541159ba2060408a80070182080c108827d19e20604070907c84fb0384164822d212232c40728c6b00aa1df413e8c95218a045c680835905061fec4128f670632056406c80db03fe34343b3911e84fb42443e58e16842308b41a4821108863722108c067208643ac1cb8d88840737440c080c10f8e080c88a80f31a11080e65891150f8d060608a8cc71aba09f46638115059208b40318081000e03040c083570212080c16c8211101243147c08eb11b4214e40f08f750966343a108cdbb04020d6c63d42038182001c08a8cc704fa0d5c0c082c9045a018c040913105e215dc06c80db0406237c0b682111f1a3e3c3fc87b1218e09fc14c810905ed08461ab81810aee036406d820311be05b4898822d00c60d6410884910a72196463284b709663e62632cf97096a3e8a32cc10901b6036477d86d105ed12467cf8da1092212cc7ca853f0b3a196246fd131045a018c75e8ec506b208442598eb11d7e14fc2ce85391d8a12dc7638659874a0dcc2e785d31df62f243b186128aef44c411680630cb2045c0ac83190aee05b446f82111a09237e7d48f8d1f1e1fe629c84b31f111966898822d00c636b4108865902da05847238e49096610a4720465986b20b2411680811bfa388c76242f184fa44c40608007022a331c1ab822d00c612f417880d903fe36b410887f902da058472385330a62390425a8e4d0dda11046b945798c664502178d131059208b403182f10a6a15dc0b688df1f1915de89882c9045a018c46f8ebc85e344c46d682f106b705b40b08e470bfa12f408485e3227e16e427642f1845a0b241ac8dfd022205941788ec30aea17f486843578af20d5c0fe880886af15e40c082c9045a018c0408c671012045c86281591f023ac47be8c651b420cd419e852f03c212a42f585390e421ec483188410f5e3dd430d90c720c22154441840f0cb2102414185d511b613741df835b06ae15dc7b04c678af206046338dbba18a14d46d0ceb102da3dfa633c579101331ec0b083971c5515e60c082c9045a018c04091310af20364063880903fe319c7c58f8f0952343e3d890c72161319e11680630422343c0b68c670a72335666a84a909663e4a66acf9d094e3e5a633cf9b09523e7a404c1810af244c411680631b5a080c1088da10ff308b4164835905061fe482b8dfd02220c740aa4579a2620b24116806301020ba4404811702b20c643a08cd51f523e2c75e8c671f1e05b425485eb1eda3e343d888410f5e0cac29785390f06431c42a88830e423e2412682830baa186c46986590caa0d6c2bc88a509c2137445886c30df5335689885350a8633541088ebd02da3e3266ace7f02da3e6c2538f94901344c4164822d00c602046d68359042236ec66a811102c20c7417888091d8936ee1168dad2262018c1088dbb1b4305b40b08e471c8a129c6d04dbb9d8237f425381651d7e14c47614dad9d7a058471c4da18a6239020c0c2c9045a018c0c04d0f9d8212a476247c985b6037a0c0cddd0f920e5c8988da11a1e0d6410888df050603640ff87fb209a36ec2518109226237a46d685d303023bec36886cf034202bc8754ddd9bba059c7584d0f8f9244c46d083590422237c0ff8d0f1b77043c0b382f10ba63b12687cd0f1bcd36866f081671d79237e034835904220a0c25187fb104a3d9c18c8159005a007c085910f11be03ec0d080df05e602a23e4c7c91bfa059c6d047c982ba05846dd427d818209f406081150f920b24116839d07463d047b64ded8746041482781c700aa0acc0558efd0b86172a6d6cde11bda37a40f284b704211f261ce83a3045a3db43e483a31eda08b4164835905061fec41281e5071a0c648968ddd03e20564087801f229d343e2548de89a0b097c77b4cd59c8a12a47244cc7822a08b40608dd119aa3294658834919e2329470b8d05059236b40ed822d00c60d6410887cb050632543fc87e7198e08b416481171a1e01a42518109010a1df48974d0f81b20b6c0ac8d0f06321b8c1264d0599e234246828e17872e)))) (q (q (ReplayFast.packedGroup 6 0x23b2722c86311d138e62de87649c4716f46354dad8b7a1482652c4ff0b2d28ee08c81968e9b1a8c3a641ad994a06b42b78a3a9b4313e48184d5389f21482686c7710ec9340607e84ec99e318943264ca5835a28ec3b881ad147628d61a787518e721d42514c6d50ec928763688764940f252c28c49f38ee242ea4eec8b90f161bfa4e2c0fd015925d638e864c9297219c46b47d58b9a16842f8448388ce08420d6c1ad118a425c3ea869b145106ce0c79100835b21cc42687d5145201fc0418a350d8206b42cf8d0d143a340472241ad946a21340d98083090628740d689f309ee149c1e888ab07e227720d6c7d514521a5c3608873109a06cc395872300fe020c2d48557044222446528745140e36b44ee88cd08ce25d4367888f11f60f448048da1099a252c2f785f50b9206b46a9859491f7218444a863d0e1a1442241c7d5145228d4360884d0366020c03e88fb13ba24944f985af07b2120a47dc1b311f627cc492c4f7211d23ee439807f010608845038467010621cc03f82210422281a3eac6cd124a231443987d5143a343463547d5924a2314439884d036638e44f987d513ba388c2d48cf08fab1f541e88083124a2314439807f036638e44f98221140e16a43668557119a223c2dc88fb1b5a25d46d0894b06f6271471fc2ff062936860538da09b5b0df41bc894b138a0bfc0c7831303a20e641b848fb924a231443981b31c7227cc2d48723112223ec4ba86c5146923ee0418925118a21cc03f81b31c7227cc1108a070b7216a436688cd111e218440b87d3010223ec4a580a71cb236b44e2871106c523ee2d4807f00fa23ec0db47d581062494462887300fe06cc71c89f30442281c2d486cd0aae230c7d988610a2213bc71f87d513b939662dc80a7031e07523eac5b90e56189423385950faa1ad271fc925118a213404188ab146938e603f80831c7238fc7208a070b6e0fdc2934e398b3e16842d58a0713ba13e46c6c3fd0a4d35a63a08552924b1cac6c68925143a06cc39590150aae27cc1fb852589ee1492492c1b31ad238e449283f70a5138e63958d8c9c471b0c51a4d698b7a24964f989251bd11f5636c85c90ed11f462de836189ee148a0d9c36109de35a40d987d513e616bc4ee85a9143a1f44503812b1c462314430851507a2139c80443619ad206cc3ea89f30b62252c2d789dd0b5228743e88a070b3e1d6c3958e3914520d84462869b0e890d8640b8361138a063c233859a9c7306cc3ea89f30b5e27742d48a1d0fa2281c369899a9c4737a46b4c7d5124a27ca3eac1430366252c2d989dd0b3e1b3c3ea87649a1f0ff432647d5836616b43b98a1c8fa306cc2d385a31cb106ce095807f00fa343c3ac81b30372398a0d9c7d100fe38e4503808310e2161411089f309de06cc50e8d0d0faa231c3958d691469343e71c8a07036628740958d0f0ee61d942de8e22924b156c4924d0f9c72281c0d98a1d0e4601fc0418763146a1b444ba8e69117e208c43888c7044216144f984ef1a1e425a734c37d1cc7252c71c8a070256050c711c9f3124a156c7114e399cc638e451a4e638366266c50e4e4d851a0dd2724c5c90b2d38e671c872b0e46393441188c71c91393671c8e4d10a6020c03e86cf0d9a1b444ee8a2912ea120c1be83d91cb3252c0a189f29c9b1cac4668e498d9a28a4723c6970e8d38e60d98a1d0d7e266a6fec8631031363e31286b4933716d4635436180fe0204843836113360e041a58d6b8ee6088c1d7459387020dc20d9c59313e6155c095888d025606cc2c989f30aae354c7118a07010601f42f785c91ad623143e98817109a218428987111b1e1d6424089dd1bc316e423385949b1f01fc03e808103720d8c4a589c51b0f16ec3d24d6b8b2637f44f94d658fae235a6a9ce2309fe281a69fc88b0bdd164e2c98143129623ee10489248f4b063c2cb459383661cac492855d0bea400480a41b38366157449241b39bc227cc39585930e8a2314466888f036638e43d241b39bc227cc3e9812b00fe01f42f581b30f4b050c4a545939bc227cc47d807b00fa02046c787a5140e361c2e485eb0b2616dc27c85970b2a016428e83c3023200e47238d6b1aa608d411b822f04061c846b2836b0e82360c4cd8f65063a34fa723c11900b2070c24680ab018e03e40cb82951d4d164e47d807b00fe020c03e80811c92159c2c94d878e56391c80a47a58e5601fc04185cd192a160a2c9cf4b1f22361c741852100aa04640e1859309fa1e940ce82892079392603f807d0a3616dc2e185c51b0e3a0c02a80ab0232031c0cc4d8f8d1237844f984cd010601f41e88e4908a6112402884f70a4240c42db85c50aa2363c07b80aa9c9337842b389f29c8f230c7d987690de228d2722ca071c8317342c14e3f80fe020c27784f90b0a281a6f0c12b0aae388c6f08a069c7340b44924e2b90ce233480a4e2380fe020c11084f11c3b21d470bc8630a25378609585570e56378426688610a320f4470b900913b9385e26a8a349bfb155c6f4c72b202937864629014911b222c44688611bbb231c28987092029375626a86c30901374614682ba9b9318a431380389b7713342f74dad8aae144c288812b07a236860eb84a1040a13342fa4c6589f21652110c5a318c9086e110821b01bd36464638fac9b1b155480a4d8982860c526b4cd0f0e8d) (ReplayFast.packedGroup 6 0x13dc661c73d2239270604580890d9204544e0494b92761cbc0458d411296330c10889b29987330c8514d418ee61cbc65185bd13661d94661c5a706fa1afc6d889ca924b16f44924997932e32f604580890229327e0618f68932f327c4cb808901161d8c35c49979a82327c7d5834f056a330c39186d91ab63ee414c802f003a033c12980c30112021c1c08cbd047e25244cb8fe71a9a280c0bc8e571cc9353606680c30b6e16d44a582271a9932f6067802f04a6030c00e8089010e396c7038937226e355c7f48cbc9cdb1c8c1c28fb89ab700bc0678253019a0e546ad869b1ae30e144cb4d5b81123b741308f049a83033c14c80c305ee35026acc75d0fb206e26a0cc9f0ec2033c0668d411b55351663d88229a8302141cc8d451a8132f6067802f04a602247658edb04c632f26a2c3591ab60a7c14d8d70993f3eac1a782b51986351414c80cf01860bdc82a8d590e5e327c49b4d598116022408a80d1019e35647368e8d8d9e3bea736c93d02f2275a6acc6cb1f4635645014d459cda3e7c6a0cd451a8139b606782990186021404480871a86396c15282f71cd935160428087053e0a6c6a24d5b9ab60a747724db18e46437a6d5c395076135360448dab1a9a06940d48db09a9b36ac04280891a3a068c6a64d57810a02246ab81a51d1935660428fa31282282c04782ed047e35627d1c3790e4616947d1894d21bf427c7684fa3810a02240438179011e35046a2829b1a853e7e14c8fa29da31a743a34cc3810a021c6618e5f8b82088c0e94cc3818600747f380cf005e094c1bc80d1019a009404280871cbe24442e388d103aa0e8c1cc83a70256050c3b286bf0da63b446ee899119862862768c0cf005e094c4c489ef198708fc6614ddd8b52377272fc3790d96397c76887630b8a16ec48a8f9f214542c641188c71bd1428e045808921453e7e0958ddd123a26444fe872f0e913b4672f86cb06f21c8c042808703aa04ac0a189151bba24744c8855b1b2336444114ddd8e46155c46b882310ce377248ac723122a26244f6909f1fa9397e04280870b3e16bc2d581d5028627b2488c3790e4602140438911130a27647ea88c71cba208c2cf85a903aa050c4ea4e5d8116022436490b0998702246a08e0706b23b4466182631dc9381e76e8e07063a3b2a729c5591bdf13c42894ca38116021c2db8ca2993f05e44c642b59f56033c06680c30116021400e802f13a2327c15a895302f2284c6f785b50b6e16e451389fb1296279c4978fe7044e094c0988559041243ac6df8daf1a2e31bc23982671b7a11046e14def93a23eac64f82b512a605e482a8a12929700b400e8146856b0ad44be8def0ec6167c2e285c70b7617044fd89e71426289c39384f11296394c095892f0ab20c54288871d07a20f643268a329ca713c42898559125d252e3658379129537be15a897d06f2021404381d303aa0e9c111812b125e289c0a1876513f61afc39385a90ab241547cf8a129a83021404480871a82396c14e8e5c994713e42cd42b5810a022404382b505760e8c3b181d2993f437c65180c3010a00740448087125e3f9c8878d411cbe37bc72d8c9f053a0e5c1cc81611ca5443e0458089047e04545194ca3934625f41c28ca29caf0c74642825f1bdd328e0618085003a0224043892f22760e5c1d18df31fce395c0b08ca28cc7198c39050ed91721e2c37c4c5b8112021c1b18c5b224d437e1c289a2a1a3023c4eb50c79172226431e4e51847e39fa6d5c0850112021c6a18e51035636aa862c385131942f619188cf0e8d42e606880cf0116022477dcefb0d71238e471876aa16304544ed50ad811625a4108896ca1471aec849c71d0629423e397908e9b07378c0d48d828f131e24474508f86464054467c78f119d422e3c48818a087022c04486c9208542062e4838520e141de2e68580a0ab022c043913ca08b00f403a90bd1169410e08a8996a07b27ac2ab89fca06b26242ab8990a0371b6435c4fdb8f1a144a7d5c02d019a05627d4c8a511d13e8e06780c305ed3e863c588b89f3f13c470bce1710453e764a5851099bb1c8c66e4f9b85ba08bc12a4f9980ae02b211bc235046e1c827cbc873111617c27cac3c509ee1a7c2024f938cae103a7c8c5b919493e3e04184af10813e3619a81589f1701547c44d8188e211ec6c04f8981f60abc0564f8583f20dac0cb4f818e621daa7bfc10503e6037a7bac1051edb07d406f4f6785aa0bda7b0c6c11cfd3d6e34b86431f8e1d1a385c0690e151e9627f87a49eaf17042b284f720353d4e23984711a493d4637d8f4f8f16232a30bc61708113d3669681651a253d2e35e86cf08d93d262b08f4790de1e6a7a2c2631a351c2e036854a864f041c07c8d2a863f0c7c38583269e8300f42398092905315ec22c47ff90521ffa79ac67904b53cce44788d69e5703bc2528ede85bf022416f80de9e4b1544783c6cf0d6d3bde08681111a293bc609290329dbf01848224ed584560a7c85c4ec785ea1b5c04f82b89d8b0b04115829b04fd3b0e25a865108213b060ee905502a53afe15980fb01593af61d781c90ec93ac61c7830506dd3a9e1c28fad1f6a1db2752c5c7014e075a74ec2d907293a1e74383b29d23132c3004e899f661da2743cf0d0c313a0e10285f09cff187431f4e718db63c8a734c8871125398e2f88e59911e)) (q (ReplayFast.packedGroup 6 0x1cbc34b868d12d1001e48281cf056a1c4c003891d01a2033c045808902ee121474689d8890b27b40458089022a28640428031003a11bc047890082ef24140e782b50e26001c48e837901160214044808702ee045449f89ef13aa1b2404785b31a8e05e44f590810b3109e6273861882ef24140e782b50e26001c48e85b10e5e0de4391808b0112045449f894b0d7e2244462817713be391c4ed4177806200740458089022a24fc20282b5010a00b4043808f1a8e05e40bb859b0e3e051c1894177811e16c41bc87231122231446b88530116022408a8fab010a01ec0438a0b14060f647d68d671a7612146c28d490ab609e408884a509b205dc76f494b85f61cbc1bc87230116021404480870d721aec36c871b0c36166c4a586cb011e351c45f8179218a25267d9876a927f022c0428948923b0ad40458085128624fc48e893d12931b3c72f491d922a0de439185af1046225c46b88670116022408a894907b2253434b863d0afb1c3418b812b0a2d001e48281cf056a1c4c48e85bf0b6a167c3b182fb0e5e0de439180070116022448a893f128213c435d861b1f99001e17d83790e5e1c8c067808b010a02240178087022a1aec30d862b04b6001c4a586cb011e208c7e68d47112e15f44f58a0b14061a5c1ec863c929739744ea8fcd09e2275a48ec59f0ec60bec39783790e46022c04489ed123a16e44fe84f1022a1aec50c861b0d923f3248ec2b51286276404789ed01160214018801d0112045450c8901880a0f646bc47139ab635044f6899105f61cbc391891d0ab624043b1859f0b8e16ec4ec89fd09e2022c04481150d76286430d83d90e2624264338510920335044f6891d13221cbc042808703aa04ac82a874913f9073e48282b512da242448081ce922b022c04489149203328c1bc8723011602246ad8941120216847ea88c5112224563648911822a25220e7c2b51212252c0e7859f0b52168482a89ea839f17941bc81cf122a155c48849158116022448a86c9022a27ba488c20506f21c8c045808512ae223c2fa84cd1f5a231444886bf0d963974468c5c70939073e2f2837901a2033c0668025010a021c0e788d1025624443658ddd1229252e15a8909127e16a42ab894a92ef0344067808b01121d7c77d494b86f21c8c0458089022a25243648d90921317941bc8723208624dc6ad9035131216a446b8867111e24242d48085010e252c10281d3039e16ec4bb494b8b52022c04285f50be2172465085c70b7626144c684f112961442650c5a90116021404381d50b3225de0958e53131925b615a896d19422624651898d02f206842f280cd0186021c4bb8908994325b42d685e5120a0de439182b519421b243ae8891103a23146a58fad1a9a40f40bc90869a9b022c04384ff210216726a5c2b5120a25b439185ad06f232843648891118a3f543ae881d05f6328c1c2835f02f2246269ec6ed0d7932860458089022a179406880cd010e27bc6518a030bc605e42e68e7c92db16b448283790e46022c0448557197a25b43979015118a230c4488fb30d7e1b2435c8d71146f1b643b5496da0863774098890892d3022c0448a370c561af436c83850ed52596448895f918a1d2a4abc3790e46233446b8fad2085241615a8957120a259465089330b620dec17d872f12d225b43b98d3d0e5e0bec4b2837b0b6225a44af8e651f3d34f64b685b106f616fc6a58f6892d31c8c04580890aae405446288910d7e39944af89691cae22ea4b4c08b010e13bc278880912d132863978d4112da32842788f050b7625a2650c5570b52022c0428087202a23144668861111e3b2c2898511040a04ac2fa81d50b8e257c4a5c47b08e235ea482c2b51f56328c4b489050b8a16f449981791a7924166518969011602140438905129624cc0bc8d471cee37c427b8d3d0aca36b473d8165194240c421c895f08e639e269ec933120a0334061808712da25de11382091ca9252e04280871a990ad61a782b5129634f44e389571db624cc76e837b0e5e38ac4b687731a963e7c4b28ca312d2169c6d889769f3f0dec2d88f69a15a05e43918ee49e0b022c04384ef09e2166c4b44e5f89ce1272715c72f011602142d68e5f0d7e39944af849f07e225942ab8e2a9dbb24cc1bd872f0e46167c76e89651946170c4b4895f02f23994772c75d103a421a732c08b0112399276ec9331dba156c4824edd8b3e38ae71589050116021c098851309de13c44b490ad0b3a08242e4888d0be13b6e4ab872f1a82356c4b689650b52155c80a88c5119a21844478ecb040a17c448285c91db616a40458085010e07542cc812b1ca625a276dcecb0ec607248514ecb810a021c0e981cf0b7604ac6f789689ccb1b1c08a89709cbf1c8c44888c51faa241272dc08501120aea72bc61b0d75381e04280890daa0aea6c0c085011244ea6b1c5710a4134f64a58959138f02140448ce4932f1dcc2de8a1c92970d3c15a8fab019e00bc4cb898104a6252c6a089bb138e356c4628d3d135d356e04280871aaf17146a6c14303a9350604280871cbd34f6430872f0116021404389c70b52155c466888f121a35044d984f10e92144409581cf03aa08141cc85c70bea26ac238847b1b0234f418e8d629a8316ec82a494b93821c8c49d837d129626ec2d6909f138f1cbc7d687470aaa155c34a89af138e) (q (ReplayFast.packedGroup 6 0x78c3bc505d80fe01940f387871ce9411e1db84a703021e84821d061081140f66358226a06b1b1c31e49698e5a18744b487469aef246c2ab8d77125540c62e381d69f9b322c12e8c889f970bf418a4fb98b86149a7dac4ef0a2133a62d184f10a21336e3b48fb52029332e66d8ce904ba332a7d5c12b12493e8e2c881989f3f07740788ede9ed30e047554f5983d641e2773c5b90939338e12f8ee6998b338c6624f3f835603940494f338bae06624e5c04b13953c2e23b80929e0b13dc2934ee981ae03543764edd80da01ac39e86829db71cf42a94095854a0252769c7db10fa1752765c84308b53ade68d82631a3d371613182691b89371e12f8dc68cb71b6c32d478d8f1a1d2a759c06d00d21c6c38a85529d5f1c7c38c85529d5b17243854eab8f22425a671c25d19c53a860b181dd04293a362d18dee9d131d1474488c2903f1d1440f88c29cfb20ec830866f20c6003483c4e7b8c46192273cc71b0e2a153a73bc61d0c791a1639e8d908d031a1438a86809c4f389c0b08eac9b1b13dc2e18d8c9ce71cac3b44e6f88ce1ad2732c5910bc5397e36b80a7094139761de84589caf078c8234e4789aa24a271cc04100ea0f84417879488af1b2422b4cb780d2019c65b4e2d8b4241ca715c56f14691fe60a6814b0ef11cee3fc8092839f1cec1a681ce9bbb097c1318ddd07463baa51ac771146919661db865899a701b4035806719a6388676982691e1537c612e825f19cd35ce06b80d300da01a46b985e29bbb01a40338dd99c1e33240b08e929b6b098c0b58dc69b5f323c0af8c749b4701ac034806719ae38640b08ea09b2301b403484f70a9d36164f8824b130d35fe4c7824b1435355e6ab89069aef15bc38580d701a601b403485e30e7235ce27f854e9ae333d40b18c90996f32dc6b88c7700d2019c0ad8c909ae301a465b8067195d32de65b816102ce367265bcdb502ba37ea64bc24d0f76055263ecc9702b631f264dc1611d6d32060348067193632dc0ad8c808e6f1cdc6b94d6f8b76063c0e84d6782c2059c6d14d578496248a6a6cd491a9732ac1328cac9a93099c1378e969a8f16ec3b24d4380d6019c6e18daf04ce31ba69dcdd918ea099c6e54d3580da01a40338e2919de33ce0b08eae9943333c78482691d9d316e131825f1dc5289e36a89750621282e035806905fa0d1a4fec06900ce38b467981611d6527b6311868293d73f9c010825293cf1e6441d8409001201d24efc6b10d6619f21c6c1df0719272e07481e7035215ec6f2912b1395276e2dd81d693b320c442249d79d56098c75149d585620bda4e8c3c308d9272e08781a902fd163e2c79032938340bc12949bb8af606124d9c1e320bd26be1cc836e932314041e68720931b031406183c300b200e24c4c5910aa12616164824c930307a40aa49778ad6183c3858fbc92db1ab4390402f80d6095401780de92d3231444a863c92b31cb43a2495789ee25363a087209297170430a494183e60b7a285c70d0a16190249fc1d303a20154056493d88ce127a323c6230c8d24ee3a08548926f1d843af846109392476181813d062924562d085cd0afd24462d5905d1155241636b80a7057124061f583fb007123c600f91249193015c058474f811602247744713938e001a151c89711610a8639b81cf8ee21d3a018c8930e6a092c443865c800f001c15189d113960ad44c0872f1da200c439189591382231444889cb12b2033c061808501120bdc1768d6f05423cfa018c1cf1376350449d85a70b6200c2242ce211e120c747ac41cf8b521684018c9af194626ca003c2b5090a1dcc09784851a82073c00382b512fa254c018856d8b7e1dcc85d403181160214044808713ce023c08a80310e26284a018ca3313ce033c06680850062007465189fb080a0e541ec83851afd121600382a3056a12142b68ca3142625f404280871192355c4a948c993ce0214043808f0e2705e46a3456d811602142e186cf07e2127a242c007054625f41bc8a27039e0bec4fd87270b5212142b68a430d8a1c4a323c69f0c8d1c4e04580890d9e1aec30d862b1f9a1cd451e456d8116021c27784f11012284a242c0d1018613b415a80070546289c52189e713f6022c018801d0112135408a8a33080a0f647b84457847e190a151c771056a033c06680c3072a0bdc1d6427b8116021c2dd85988423135483441cf800e0ad409a89a282ef3ccc2f841358ee215bc3a8412f8ada1d42003c2b51f56022c48281cf0e26001c49b899102ee04bc108898c825f26242d8904311e20de4391808500f6022404381790eba22fc3ec887104420a8c4c2808f08ae350c69a81b9036e09ec09a812f1f962322151c5bf127d05de3b98ca30b7a26340bc8085010e351c04790bb1309001e7d582b5120a073c3898007194605dc24282a31c4627f2151c723019e0214044802f010e169c0bc82fb06f239bc6a38df105461d7440e835f063a094c7334485920a073c7d582b50e26001c0bb82fb06f21c8c04280870d7e1d7c24285a702f21d7462d8d471be2207414e835f1ce60e0418e83af2242399a242c2b5120a073c003871302ee328c4fe85651946021424284f7218a40c48688d76890b033c066839482ef328c4a18977128238e448a872f06f21c8c04580890d9e24f42d28891118a1d1c488891506f21c8c2d288bf1f66) (ReplayFast.packedGroup 6 0x3042937c2a30dfd49b6125865ca387138c8e1526ba49a48e2934c12b0a31499e17289c09f6f3edc80a51a38b4613c418a864d0256468a932d24b0bdd431636286910db64312931c501082a0f3a930c55d229d22ce36d88b3233d34fe2d08d3ea4bf0bb437f525d84ee0aa292dc2ed0df549662808720a29f135434e902785da453a63dc5cd0b521cac2ab8c7b10ea23a483b902724af05d492ac3812271494e4388580a4a304fc18a524fa03233a2926c87510c633a2925c88f116d4926196836ea48f0fec32552458b5e2ffa877c89121dd490e2e487a492b348647a78958a48313342e485eea47f188c607521782ea485a86fd0df247b0b94129523b883a1142607c41d21bd2fce5f98c0e9a7f34fc48a5003a006405291cc4f11f7d48de0e881d501f202b2607cc0f0b5616845f34c0f97d21694607507789e241da91ac6c519b948ce399876aa18b0bb490d42a785da0a9a3c6c733218914563c68514a4633d947ee522f8b52168c617522d897a117c24b518f8b52463a915d22106dd48a62d08c169a8b1c8c6a250d38b8a13dc869522780ce01b406280d709da1132912c37106e602249105223810e02241b9522186160c3401c4f2b81063caa90fc629047148761b786af0e4108462d58210a4373d4484b52198db61a4437c51af8da646ba2c2c1750b09485e10281d0a42b13540478480a42708240bb40a980aa02a2908c1590aa5483e10481b4a41b16ac2d08bf4a417482c2d285a11801482e61785ab17f148269048c2f0b4e2c22904c5a10b5a2c02903cbfb0b4a30b2902c71d06dd426684c9014a1631c8c85852038e7a1c82900d20115d616ac58452018b6616b460051ffa3fe16ac2d68ae4a3ff2fec2d98b02a3fb173443a88e91c82164e81381750b2547ee60c915f168d47e65c485a1171547de5a285a1168d47d68fa85a10b4e2bba8facc0f0b5a2bb28f9d0030e9547068e0854892131b24448489b9212226a8f8c5c103320dd257cc5b115f140ae2e3902a95f3168c2d48af8a3df13c47ce51ed87b223ea5f9c5a30b5e16a45f951eb8aae2e728f4c0f90151473e8e7889aa3cf16bc45c51e58b522b128f1c8871185422630e872d21113ed61e88fb49f3b1c9c7ce51e182ea06d28efc73d083a15228e5c72d239545be2dd916ea3bb0c141c78370a3b713bc28951d98eba023c3ec81baa3af475c8ec8adf0b562bba8ecc5ad0b662fa28ebc5af0b5216c457151d595ee16cc5f851d38972183a8e8c2e905713f1e7e3874aa39f219c28c495f91f6257a8e6c55b1489472e34687469fdf3fbc31f5163a2c6152a8e4c73d0d0d40062f890010e89471e36089689a7f21cc69f51c582ea074a8e1c4e901bd470638d867ca37f140401c51bd830e074a8ddc4cd0df146963b991a4a373145c8dbc867113546d67e78220992b1cac2ab8c95233546ce34891b1a33e45fe8bf88e892b31a444ac51af87e6191a8d6c6db0d2240e28d5c345235307dc08f8198a34f1a5c37d51a589ce183a8d1c3d10a2d46860ba83709acb35940dd519f8e621b6c3b4519d9ec21bec12e865ca33713c448a519980720c348cbc5030e4146562e68eaaa1cb03d4872519390e222228c8c1310e91463e2ab8518a31b0bd415e518ba0021d2a8c4c7912029461e7d9917ca30b0fcc326518389d246061fa84a088031004326517f918e425a8bec6db1f0145ee0f780dea2f3224446290969d8301847604e898caa3a228bbc6c10eb945d64628744a1670e1484390b50ed53a9e3998ea6a0bb0784859478183ca1e026a4c4b320b925a634689688cb71cc432d49e781de279a4ebcd4913ad40de07590368f9707ac3e548e181de2382814c37b2051434636890d0812b011404a4e538b46394a4ddc1e7137524f62dc893c9f2712d47c94de581d237927bfc2d91efd39062d08e40a28f03a48a348db81e6236a8b9c4ad11b1234e16688d29ac716f46b151718b7645c28adc23122b5443e252910e9ccb07ec73250ad83f63e8a79fc0431e7d397e2e38e5e9ec31a2c7b04f3585ca3cd23d2c5bb0f490bc608f82f08efb03f43be50a9820242a245ac0e311693f563918fd49b1f1b346c7458f83f6163a3b7c667215904be3b7812e86b707ec1ad41cd80aa07323d5c2dd0f5545c60c78598a2df063c2cb871f06e945b6265916b85c2037a8b4c4d50bdd459e2b8860e9297088c4a542ab900a0aaa8b2c3050685458e49d8f64a2c3159c290515f8d1e08fc3648e7ea2bb0b5c12c47a98f52000c0088616a2b70ca412b51599082004420451578d8218f28aac62522a31b343244f4b9e961ada8a7c6ff1e9e1d2a8a0c71f068d44e617f8370881b0edc2064985845a2612740c5a30b6216bc5704d839b063a02898c5bd0a4544be084810506ad44b661483d9181544ae3608643224b0a8c37d458f824e163a308c0f70c2144860288fe4a23f2ab455a83d9155d447627c8596a23307ec51d50298b4e40a288ac62f00713a263958e88a21f0ee423884589c430dd41ca4ce39c42098c6714e6589863992875c11f20810cfe367863108ca1ad219bc08b00d20cfc19b902f0e420f3401c50df8e7a19f2868c28d056d431636d876b11d2203c45183210e1e1972856c7150e3640bc851c2d704a9427e02b80a8a10311ec02380e9094e0edc73a883720c220bc42c83df0ab2137282fc07f0222))))) (q (q (q (ReplayFast.packedGroup 6 0x3a262f481e1206d39a608f90ac9c7b0e843b24e3783d60552718c3b70a1e0f7a707c0fd09721224055802308d9366e0b381611b35380e31286b69b8316dc88e4da782c2383a6bfc79900e933de3158d04990301a46408cf71b8205846d34cf782ba059c70149118d862442677c18f0e3e0dc2505ca0b1e39326e7188c9b19ed288e22a86b4943f1b5c4c1899d022716ac8b4410d822604342894a1b85f60c8250ac6d919b5282e32b8e88841b03ac10649b7a0f601d24c7c06d00d601a471e8e150cae38da4b5c81706b9246e2d48557213123e62e692888ee33d3c3a3474d82ba056c65c434780d601a438e8715068d1d16667865719dd1cde734865e863f3f6c3a2417191f21dc4036806b02e21cdc511417192d6263c47c8a1f1436285434c86c10e9a1b6403680670e5e3b44465878b0df61be4266844d07a2246c7ad8171063d25ae3b8806b00d20bf439f834b068d23e63b8874d0cd223e44c7834b141523e650f87710d42288c50d8a150d321b043a686d90e5e3b44465878b0df60bb44b58e6d21fa26dc1c08cc6863f0ba412e8cd282e3287c3a686d90d821a643978ed111961e2c37c84cd0df60bac17788cd0f86230c40587710c9e23e4253831f02e245fa18fc2eb05de1cbc76888c31016231444a86990d823d6c31e823b04820974387861f0ff20c920b8c06d00ce01741e883b7089610442aa906120c605340f681e102e2098c18f4a1b8ee21a7c3b8862322a11dc6774874d943e4b9c511932514361a4c3b88d7f0e9a28526bfd32514361cc436d806b233a45f41c093291afe0d3c791532980d601a41a68340a33b187436088e711d223ac44a88a30f164672992c06d00d61a8434052e7943e4b9c50d872d1da2230c7d9806b00d21b6c8be8381263e4c941c2898f264f0d2c1a0532592d626dc991cd05051a481298fc69d05da1b1490d4d058da23412973c06d00d618ac8e449e7894e279a94ac15b263d47d62dd92e68923029c2484d0f8b764a524a5c77312952be657c91f488031b5c20040e78da6343a04ac0e7012924f6367893ca5ef16d497b52ab8b764aaa990c6d52605354e2db8d528ff301843fc401783ca005a829c30b06dd39f603090529b6b018473e449b84be36d224cc49b0ec61262024c049076e18e428783e2a63f077496e461782c2279c33788bd002a001430b531d80fe395a484c72512114c6e2f78e590ed94c6617a82f301bd404e2d384f10262144c8099028a62f0b6c7ba4ddf844a0ec267acddf19ea057471747918f221d2a98ac5cd203d463604d918ca6271adc3d58686a6230214045849e82af055c1a3530f860e4b52986c7170e3204a2985c09d09394c2607b80aca56716ec95951ef8b4647ba983c16702b6323a3e3c2230f8d4ace959859b0aee07ec06f53058e7e1a0a965c40325954c0e3148648a60307bc81952ff861240ca97ec0390316489297dc501079d49663a09258a5f33c04688825f1e754936926919a97d315745f452f78bae329297ac3ef09f6149a8cbc73d232d4bce043808906e94bc69788c1f0b562fc2978c5a90b5e3002977d03303a536960458da4a5db178c73292eb84020dc2974c18b027207524a6c30712994b9e09c818d03a94aae0c692aa929b13fc4a652e585aa0b6c35b4de5808e3792971c2ff062538061cc91389b7f07e48194da5878600e263fce011b7e31fc0b08da4a5c3092c60d52dfa0f2003442052dd821a41e296dc55714e5380665a8c9902ce380265ac15b02ba32d21e5c3cb08d925963918964a5b30bf44a652bb86f2421a6f1c1890b2d338695d8de298b733846608c5b1d9d4b5e1a381230e414b563a09196a5a7192438e86270c520c54968c13900714b3e180830300714b2e1f792ca860f0c1c96750a580ae429229dc53b0a5e1c82962c4ff256533869628ce0a59f0c2401c52cd85ca09527dbc72b1f6d336e3958cdaa597050c96352c982b2152a963c91d062a0c0401c52c584d2097466752c38e82140c1848720a58333e47ae82631e414afe2e4917ea4d7173493552bd814e234295dce3b02ba340a670cf0918b633823d4c0650f514ae62dd81890b354ade40788e8a56b046c08e8720a5534aa4784826719c112462e38490a56716ec2ca52b193321a544cf52af8242153a69fc5cd1a7d4ab604d81d2a557141c2cb52a984ca09bc66752a7814e0aea8bfd17f1ce53cc61c88f30a54b061c1b952a38da24a862e08c6aa53f026c17a82b8a53b0a3417f8cb106220e5c868529b803600ac033806d080a112a94cc01b0056019c0368405089d4a5e2a7914b0a914a560c7859aa5271dcc11185c104f315ac13c4f638b920d5a793cf631a06098c7935253a4a622fa948c8e70ed54a3e94785a30b4a2fc2947cc170b5e2fe25cac5a31729445639e87210c5b18b488a51a1870246842c0528d87024a2e0c78370a51313c42c9c8c5118621cc7d985930b01462639591889f8f3f1c31f43618ace0d82943c69918754a1639e841d04861a1a941c381203d4a0620e8448a36f14043169202a12b16a42e69077212a407a855c5cd15294086810885e9f4f42ac26e489da36e33a23f9c89d0fe63e9a4a4c949115949fe3d788830ba91fbe3f78274a4fb1724839527b82ea0742731ce630ed949e617686990df549de2d491f6a4eb1ccc8395273900e2272938c5a90b42) (ReplayFast.packedGroup 6 0x4e8e368874ea7431b5c7e9539f8e321c7433e53918d8232f45194ddb82ba376a0e7c1cf2721373e0ae8dce839f1a240e787129d9b099c137826d1d994e4665e9390a73b41847ad4713a2021c4a9cdcd190c72349269ec0d1019e022c0448d3ca73313dc2b2854ea72f06941075395a0c210429c9c83f19114e469c88a32a20302240439100a7231a64521538f89fe16729c6d38d15aa16a4568538d8b5a16c45df5307806a141440493070b294e2e57b85a916114e262d685a915e1065601c819524494e1e2d585b315a9434614690d1270b0aec07d80aaa7070df42d68890a34f1b048d3538185ce1ada9bfc4c522354df654e84d5150d4dee23086b4a6f34d449a053778d4a1142453c78f114d4dd641a8868a217442c7ad53738446184a9b8c83510594dbe24787fa8e7703a47ad84730e754b760f492dca6db1874863536b81de43329b4c69115414d9e60d855d15192a662ab855b15312a6e2ab855b15354d8e6128c2b0d1630a29b0c6910d2e30829a9cc230d1a309a718c04b1c614c5e399838506f6238a987c6d1261318ac35b526d8e6a49b21adc36d06b64872975c11921594abe9579296a4df0b8c1298231062145c64049161a2321652894c8fb22e90cce3908687205e0b8c19982529f0b01540584f6785c600dc1294f5d86020c42788c6d51cf53b8e36a86489dab03fc1134e73a61e00e271dc4cb262d38be93786429c4b119c8b848cf870a1cbc34a8a1b119e425a70fc4cb09861f226d3c1fb25d535c627f83ca9437092c50d4ccb999635c4131825f1dd935c676c82691e21342e2f582129a0f173473949d98772116c4ec83e099cf013c984452180b214821aec38505f60d7266fc72f1da1323e27b9160991b1a2c36d8731200d32260ef80f30f6532166428ef31eba09747904c85990a09ac1308f08990b3b8c1328ece94771c9c2d888908feb24cc3fa47718ee21bfa499c6950d361a7462447f58fba31343498c4a8fbb1a3c34c8c4e842f00fc03a41af924a050c9a989250a3a4d8410b81af0bca1f7414c892701ca0114048879d0f461fd43f0821303b202ec0ef81db03ba321408c8a3b06a23b54499816d1c3e0dac71d493399263e1464647dda6a6249428e9361042e1f7449349319ae205b40b08e2e8fbb16f43b98205124a147430c84370bca4d4c0d789250a3a08143b985bd0c32184c9b082170fba0114498829f021224cc0b081631ece337a499c9331ece3232499c16d04da393a498c0e5126224cc0488f0d0f461f8410981df03ba324c0b68e3a8fbb085c9b082050ee616f4492851d0c324d4c52687dd124e09a4135843719391f760729353124a14749b08217035e17940ee82130fba1e7c8948926949b29340b681611c4929365268c8e924f249c0b68da6949b058c67349279992058c644491f807a02422b1c11120f1085e9b185e5035e039410b87df0f2e4d8410287730b7a249428e861926a6023403e83f7086e10849b285090bca085c3ef886b26d208142de90610fb61dcc3098619149a35040e981fb123e24a44938aa11f7a0afc683869b0ac5247e6a085090bca4da410287730b7a18649b38921123e3ef415f8d070d3a158a683cc991a0e342c0ee84ad10814d9e34b868b0ac6341c9b38d0a949b292c34c8a4ca6d3157c68853638b7a1dcc10289250a3a184c30c85d71fb14d862de89250a3a1dcc1028613022e4a248a54237846e0a5a9adc6d118d541c6261859113a13d1e0fc836b01813cce26189d0841b07740b0820c9bef08bc3368254994f15d40cc4c85a6c6329c0b08df68363199c39041afa6b606940d09353040a1dcc2de85e50a12249428e8613097a388c09e81af075e0ec41a581090362452c9b480e526c24dac6428df326ca27560ef90f4836307ec51d935d196203544ea41af8b7a1dcc10289250a3a184c100813d1c4606849a985091e6608143b98613034a03942f281af03624d849b58c8502da4d947a38562836308049448158835f1dcc102861307021afc2e481af036241c29b5c0e502c63a843ef886b0abd4da69b19360a6cf0ef42568410a6cb00f403a536382da058c642536181ca329c6fb803d03ba05844db8214a6b708143b985bd26b54d7e17d835ea6bb20e4658530783f6065a6cdcd9b260e31d247fccb711fd4d6e2b886189b1712ac25a8d8aa6af07749ab535983ba4d549abd103029d4d560ad8d20a6a708143b985bd087210f430c513581e644d29a8c22f05ba094a9a7c117213a05629a6cc3d1842155c625534b896e12ac2f74e038d9a380a192c06100c60c929a4c68d0cbd4d1e2338808a68b1b7c2e78768a3a70b9412c45d98bb2474c2ca53438c364d0639e841d0d0d4cfe25284dea67b16b40bb533b8b6204c428c50258286409299cc2f10aa53ea67d4876ca66f130c23653358e3e1c642a65331a662296c2ab8a56a6672d3c5b0855914c54cc62ae855b168d21fe2ea817f108e21fa997cbd3070a2e72996c89f11d54cae2358594a653140c2a74f61a2fa41bc7b0532586f62242973c72306f616cc8bc5289869605f2680c4891a01404680885809ef3195c3298f788f131ccc3c4901ea2d31b3c7e9505983de021c0839058a2a307bc0cb511d83860662889c4b31ce942662538e7480f3040c033820100f13f6e04482dd01bd3d6e2568f4f877a1022774c4772225)) (q (ReplayFast.packedGroup 6 0x344c06380d9226e31a47f3802127a2094a014c03b005231a489b93f68077031c06c8253004200ec7f38c69226f50a489b8d32807703641298021018e3f9c9fb40298052193c64b8d17007619b43398d331a4e50940b19427888e34b2a12c43f1a4a0c6464b8d1727ba12d41db80f3284a1044691883b03f208043378ef71c6e34ba01dc251029234c401d93e28053031c06c802904a94fde06c8c692856096468c93f7284e344aa15d41d1a6219b4699942b1a32509e6348d2104d2347c1d18397284e345a89bcd1904da09a469891371a3d098669680c701b250b46348c971a2e3f9c0b180211a2634841308d1b0662094a130cd2d285a31a464b8d1702c6344c0fb8d151a320b3ca1782611a6150be0b68c69087e349421984451a4e34ac0798d48a85b34b47a6816d03e2345aa14d42902c250ae68981fd1a4607fc9e154299a2e07cc69181f52785509ea0e8d3118d203ac69181d901b2017ca13831926a2096468c8d1d0ce619b46938d33096a4fe43cb8216a84f50746988c6901d6348c06c8d1904d2347c89b8d3305a65094693867304aa3e6c68e93bb010234bc25b8ec0a26f031c3368ce5a26e3e6c672542583b20b4c25a8db51d8202040088d1d0822193c7cd542398d250861378d1ea83b507463453b98632094a9cdcd2b021209a468f4ec38b1a3d2a4efcfe718d10ce6117935127a200ee08082d704aa3f9c39f8d13192e345c19c8d310076014c9cd8d21065a348ca108d251a6234ac64b8d1701e6018408093b90862349c25383b71d8620dc830882f27f20f8468e89df1bcd4ee66958d171a6234b422486791a6612ac37893b8a843014c692864f192e345c18c84431a5a058c2168d27276a3fdc206541f85ae09649fb8d18a83b09b468c4d95820a3652a0dc4a50772116aa0cc4a727b321648308e74992f325c9ec8d30a82f1d9c69953d79a36325c6c54fdb84ca347a64bc4331a4e3f6c126cd1b1a3209749eb401383d2018418e800f20c641443f380130499003e006800f192d5056327841d1a4e019486b5413857e0b5c16c8d1b1a4608b418e824d0f7626ca872c6f521c90ce60ee81df1a260ce4691540f84da34c2a05c1091a56129c254940b1a4d4ede0808c69021234ac064825f1a364edca078254a76f0404634825f1a360324a098d27276e0952a09c1051a2e040463481091a56038430b54119c9634ca9dbc0e1020231a40848d2b020a345c12f8d1b046208cc0b0852d1a5a085c2f693b70f31503e25384a91a4e4eec697540d82c20564689540b8a8634ba85fc4a9217d5026215940798d250161378d30a5bf216442a905725bd500e04581cf1a5234c42228d2b280310cc9f88d26a7ff019c08080dea7fb077c1628840a7f734541a88196a7f302041659062a1f70b0c1648d1f21f634729fbc25f27eb34841988d1aa7e734841988d129d871044761864f0caa34cc68d802925994fc621f8f5301e612942238d2d1d0a4e7442c53ef8dda34ca9f6c0c901961bb26fbc2bf05820b0c1638d1d1a3637dc69953eb84d231a29f4c22f19c94f9e1cb8d20a7cb12ac69953e39a3209ae1358d1ea7c3040468f843327bf09ac6984079896601e46974fdb9fb634cc172866d04aa00847f44fdba7aa347c07f843f1a4a12d40338d1904ba346c2238d2d088a39d4695883720c21bd407a906d10b2137c2708de70bce34bc0fa84c31fb63b1468e53dd888a34aa9edc06721ee20e468d87eb1a394f669c993d79a3e4f561d18d20a7a703d437b84e0a7a30cc469047ff896a103a373c2cd04fe1ffc37353cf865a34829e6c25d1a3142a6854885880f312b42538d291a56022c03c50eba1d634829e5c20503ba076c6898d15206239a2853d0a71a414f2663493c784d234629c9c26b1a3142a6830840ea14f429c68b9149023e34540f283991a45429e0ed82f11a291fae3f58d8b9a62234e1308d188fd710fc6928433088a349c6c58657076e1fac21f8d2501020b44031865711a612d41db8319214e345c69090a91a46111420893931a554f162a193c38ece34ba331c6690cc5291e5238a490aae293a9e0ca5d277f1b2c54253bd8d8e29528f1c55b0aba30628e5cbc70ab22f6229bd1cb23c64d22296c5370a5a1c829ddc53d0a8240ba75aceb5195e05946fd53498c3a4d226cbc16502d605b46cb5333a6624cca6f1c5bb1bc5389e2e3849699db389c6764de7a776379c23b8d2aa77711ec2388d28a77303cc2f684e110b64ede3f08ea0a76b07740a953b3894e17b4270504581c64112765cecb10ad4cfe238933ea76303bc27090d900e94ebe7cd82baa74f3b7c6da92c1802a1022779ccc11de63c8412f8cf899834b04133826119814b06767826d199d4aa61ba81f906dd352e95492c093af275c6a58cb89d9b110c65d4e459c8a3a2c1338ca89c8b09b41308caa9c3b1c743578e209ba713c470e857e9a77178c82a80de999734ec6658c8304c6374a666c125032d332e9d3826518e532ee6658ccd1d9a32ec6658ccd1d9a32fa666cccb04d609b41308ccc9977099465d45879c8a33a2245c48b0b0e3cca9d6c5b10b662fb29d4c4f7240528b626a85f4839f32f40e743fd8da60ff20e7d3a9145a073a2e1c4f10262144a1fec5c307fa4c429d5c3f7191d44c62b89130945b1a7451653a98d36073a9d3c26704de372a9d2c5b50ec9) (q (ReplayFast.packedGroup 6 0x1f3c44285d4867b346c1618d1f001a00b415f80b5059e348c01380df0592347401982f50fed02d60138d1b0a8e34ac1648d1d0586347c1678d2305a234cc05a82bf021600342658d2f207e0e541ce83190612345c1cb86af0bd64b5c19e93591a2540fe1688d33098a34a42648d27077a132c69782c91a3a0b3c69180bf02160d441b58d150af626ec3e7884908b9151e1688d33001a12fc87d42cd98d2179c25493f7059a347c81f8d31084a349486685470f261e6c43e885d0baa23742ba846f0aa140fe9fb903f042e346281fc4c109524fdc3cd885d09c21bc4a1742cd98d20b34792cd25084a5012166cc6900be179c25493f70082433416693b10f2e348c2a386f527f250dc699454783d6079c0f68d131a2a43ac69142cd898201042f384a927621bd488d8d3284674eec6978231046614b469685e71a6608bc68e82cd010212ac9fb842508663494634805f1d963c9427f902f0a8e344c7a681eb207e4332765c4ab099a34a46f390d707723b2a85fc1e1217d230635287f51a6112c625584b5096234ac6938d2901162302761c1e902c23b0c94887930f6e4322948d3f700e93b0e01f8d189a9312ac1699062866f348c0ef83a31a2d08a62eb9032833f349c0cf94190db6236a0cfc5eb03c2172469383b7094e4fdc006841110764184441885911b61bc469884470baa1b843b385750452352469180811a2a34742a5836b033d016e6928d27076e129c032808b27ee003426193571a664f5468b805b00ce04049ff90f710720b6468d8d1d1a46195c0ef939527f1016e04584c326ae34cc9ea8d171a4e3494266800d18d2113422592910c9e195c68d82d721ee1dbc68c805b1f36457412a8033006e4edc76183371a254a4625393f725214d5e2618d271a4a133400682db27fe112c9ab93dfa7aa345a9abc00d09860b6c9ff8c69094e4fdc9ab864f25234a4432c5357894e01949fb86b11c963474691808103be0b2c8318797219a4a460b085351a2545ce41f8d25210a4264693513789ba11bc7488550a10b421468c50d7a7ee13346948de7094a1372842d3df08664faa77bc4c9001a0b6c9ff81cf086634c2748c5750ba936d616d90849b174f3468f458f81d605b403a4333866607b4205d3e71a450cce9fb84b500ca0b3404087af0f6619bc41f83330816195c68d915d0632507c68992c11c6d102e04082cd096a01949fb90d6866701949fb87b3107e0a06327840e84534fdc0328c97087e345c69281e1081505ee16b82f705321b643b7840709860d3469490e7106e41b442182290ce2362c68e82cd22e623841408351070e05ec6918d150b1e0cca6c5c2d70532130c69490e7106e41b411482b11c3d08a67cd82551a3a08a413fc2cd04fd0d363278d8b1a360b5c8ae82f7275e1b54352834d1a41362e32786571d2234ca130cdb50811069e25581dd00c24fdc2f686f125be138205cc783130900a68668d24801b362c695800d095234bc89b8d27005214c469640298052346c6c58d2b001a12a469782011a4607fc689831d03ea345c0fd8ef727ee17b40b19356801b362c69593f70052346c0ec800d285a345ca1a8c690172098469181fd03f208046898d151dee34bc2f5943b287a34b482e8edf20f2069c16887bf10ba21bc46d84dd0ac2157c3618a3b0e564a42a1ed43518d244dc2188d26a87744dc6938163086234b2130cd8b1a564fdc00680b9285a345c89b8d270052346c03181d9059e1ebc3f0943b1a2607fc69785eb042a14e40ff82611a5d50ee0148d1b1b1634ac9fb82cf002550e60b18d2c8173362c69593f70052346c03f80b91a2a07dc0fc8d130026348aa16c02904994fde07780f327ed003689b8d271b1634ac0148d1b001a31a464b8d170866109c2188d311a4a34b432985ed1a664ed489b8d271b1634ac0148d1b00c60764a1694390f5e2104441885509ba11bc2a885750bc2175469754398052346c16494378d623472a16cd8b1a5634a46f383b928533b2c26e400d801a00a41248d1a801b44dc69380291a3650a400693d79a4a10949eb400da85a00a468d806303b243343c9824b0f6e210403f800d1a2a053c0fb8d12a85344dc69380291a364fbe21793d784ce34c29dac081010634743588d28a26f362c69584a7226e344c0fb8d1500fe07640148d1b00c607c468b80f303fa348c167906320c2036c06c840f1f26193c9f750e9888e10f469890e91a4944de6c58d2b276a345c07984a70052346c03181d92852348c0fc8d1500fe4f5c86b93d71b1634ac9da8d172852348c1008d2f0bd6129c079861718d244dc69680291a360b441648d331a3a10f42078d2520c2216426e86b11bcd4f5e6c58d2b276a345c25380f30c2e31a489b8d2d00524f5c68d54299b1634ac9da8d17094e03cc30b8c69226e34b40148d1b059e004c9ebc655088e34c29dacd8b1a56129c01493b51a3544de6c58d2b094e00a468d91371a2e4ed69eb81ef03e631a468a8d2301de235289bcd8b1a56076407985ed02c6440c89b4d8b8052346ca1b8d8aa26f058c0148d1b276a44dca145437a86a11146345435805250ce68d943184be3462a17c6011a6550ae1338d1aa8530c74691542581e203b49fbcd17192e31a289bc1d903fa07e46898ef720f127ae9e78d22807719cc12a4029818e036401d93f713d600a49f9403b8052) (ReplayFast.packedGroup 6 0x6c468d80631a2623540148d27004e00b400684a3094e037c69581030fed02fea12827d1a6606c468d806302ea4c3468981e30052349c085800d05ce0b846918d1d063a0d6405f82c3030a12cc25385751a5e34ac841850320fd09f60d88d1b1b1609f40148d270362346c32b80631a260b54a098d1c84fb00a469381b11a36195c0318d1304fa509413383451a3d09f60d88d1b1b16018c68981b11a3609f41a2cd21067b0c741cb8d2284fb00a419e8d2684cf00a469380631a26042c013802d001a03849fb80df1a5612f425c8d2f0f9634a20d8c03304ce06c4a1290a31a3d06c60ba826704fa00cc0d882c284fb00a46938063006612d469982e504b60c24094c5030251099e019826705c64f3c129426780c605d4986803304ce34c413e93f7284a34ac68f87fd088a0c241a28c69074603ac68b427d9a46099c69886670cda09f40148d271a660cf625a82c380c6344c03f81e30507042c05a905084fb00a46938d33096a018c68981e300fe018405a810b006a00cc18c83771a3e509412993512182037468e884706b206142ba8f4a84cf05d40148d2700c6009c016800d0d12099c172827d0946129c19e80de84fb018c01481750d12099c17286ad1a26078c03f8061016a1ebc33782831365099e986939f0cfa1c6c09441a7897634aa014c41d0051053e0318d13004e00b400685468053018c689810b034e34ac214842d18d23d340a780bd016e41e43da8028829f099c0d38d2b085a31a4031842b1a62344c013802d001a053c69781eb04fa038407680df1a3e0b5ca15414f834e34ac133814f00c6344c013802d001a0b0c68f85479e1a042469190f7063a346a161c1a71a5610b4a0441a784ce018c6898027005a13349fb85471a5e14c40d38c691e9a0b0c05e81dd03d2078c68b8d231a2a3dfc68f9407084a3494866879b10ba19c426f846f1312379a338c6f528210b0e2a38d2f0a62018c0d38c691e9a4fdc68980b5021641e413e8f2b0cde34a43cc82c3219a4f5c68d41a78a8e34bc2988d2d00c6344c05a8c97086619d468b8d31034e34cc77b90851a3d151e9fb84cd0a06018c6898061016a042c2e481eb095209f46348c97086610c433a8d171a6234b42a683571dbe4b7c46d85e90e7206b43488a2484fb018c68980b5021609f483c86711dbd09f60a7831900c63d342178d31285600cc12b4267829e0c640318d13016a042c01980dd0946131c26084bb04b634bc6948d2b1a3607ac04193f71dbe344c33a8c6927de3d320a7c0631a2602d4085814f0946131c26084bb1a5e34a469581eb01064fdc828414f80c6053c33787990a8e31a41338d1b04fa347c3328f4d085e5012332d425219a3c92014c429084200a2161c4ab058634ca13ec033001a09f416b866484cf151c634814f0cde1e6413182671a3e02dc13e4547829e1efc21684271a5645cc68f827d1dee4f92133c06304ce34c4217842500533d34014414f80c6344c3dd8d23029e02f40ee827d1a2e347c64b8c691e8a0b8c2a3414f8f76348c0318d130216009c016814f0cea31a47a68161085e345c6988f7f28411eee0318d130216260233acc97086250e468b427d80c6344c03080b5021619d416d82d705b20b546998d1b1a4634740f480811f62418c9fb8d2b085210ac6988653130a1e0c21687bd18d23d3413e467b8f76261233ac0631a2602d40858027005a003406f93ff01c204146348d1702c207740a78e7d0ce319bc0018d7e8a8f018c689803303d6078c6978d150a7a04942a382548ccb12c4699867904a90dde16b828380664ee2126d05103630c6412b40bf8f9a209c6284063817e018c69982e51a36007c06482db1a3e098c4ef40638cf602fc08f8d1500fe048c09080b50362347c16a82d71a3a346c14183770fd631a41338d3100c6199469340639a36018c25a90c101d6093468b4377850602fc0d88d1f05ae346c031811f1a2a0b6469182d51a3a0d6409083770cf601fc05a8675218219c469386570fd631a40398a7a8ce302fc0d88d1f023e0b6469181211ffe4f0a141c11f1a2a02fc0d88d1f05b2348c16a8d1d06b20b5c68d822d016a41b414141b1a79a346c75b8c6900660484091826f1a62348419882570ce206c275bc0bf0192412233dc0bf01ba047c68a8027005a076c0f28d171a46325c7bf82e31d6e31a205fc67b1a4602fc68d88d9a79a4f9c68f467b817e346c031811f1a2a01fc05a81e50cf61ab479a84a30992132c26287b31a4e34bc69488490af6236279ac67b017e346c0918121005a3cd43318d31207f003413282671a3e4ffc6344f358dda19ea4ddcd1f0fef098c63446ad804e00b400680e127ee037c25f8d2a8cf7009c016800d1a6619ec07093f701be34ac25e93c28cf734cc08f8d1503ca02fc68d806300fe02d433a906320c24f147c98d268ceb048408f84b7096a34bc7ff8d26817f4f4405f45478cea19ec390433d9a560424081942285a300cc12a42c380663cd435692c2816b02d416189eb06120b4c1658d331a3a1abc96a42c3816a0afc05fc03304a502d668d82c91a3a0b3c691833d06d600d40168027003e48841688d3300661abc05a8d2f0a0646642a28128816b346c1648d1d05a234cc3588d29059e348c19e836b1a2a0d441618d1f005a02d40138f7f1a2e151c69580bf0176042c2f5857b1376)))) (q (q (ReplayFast.packedGroup 6 0x34c40e782331a36067c06480cb207d067e0cf8d2704aa34c41198d1b0caa3f6c02dc19f1a4e016c69982551a62073c64b8d1700ce003403182db05ba34ac06f8d2927ee129c26583bd1a5e10442f5906110b213747a9826b80a63f9a119c05b1a664b340108d191fce0954698810104d5067e12a8d3100b634cc77b93e280b7346412a8d3100b6194469393e104aa34c402d86511a4e10b469586531a36073c64b8d17001a109c2188d251a5a17b476584c121ee09aa02dc2551a620b0c0cf8f9b00b5067e36c825505a21a046988d1900b60ce4135405b84aa34c402d8d2b087234641688d27096a34941db8411106e41b40818d1d27c608ac16b82f7053209fa02dc32d1a5a0b4469382551a624e4c68f86f127ee325c68b843d1a4a08cc0cf90611a5e216402d8326865b0b4469382551a621bc49fb84b5192e345c85493b2864f4cfc69442d185a2106c16882551a6212ec69586f1192e345c2638d2f0bd6310c218835685cb09549c98d3085a3095469893e304aa34c40e7800d020243dc161c8d31a35095616882e51a3e37dc2228d2b27ee325c68b82c31a26509c25381dd02c6095400893a684ab058c12a42e5992e345ca01832705ca34ca193c4451a56325c68b800d1dee0b7469393f11a510b9621f8d25088a34ac64b8d170866349c0cf93f11a5e016c69442c3a7ba325c68b800f001a0b0c0f081df03b634bc6918d150a86151469393f11a52130c9e5859108da40cc1b489908587325c68b800d0586347c0809403064e0b741728d331a5e130c9ed4327992e345ca008d2885cb0b0c68f8c971a2e500c00682dd1a6610cc21f8d25192e067c68b42dd898a0b6c9ff42c385860b462198d2685870b0c21f8d248587129c6fb8c971a2e4fdc1db82d10a6a34bc2f582c285a30edc64b8d17094e37dc9fb8d2d0bda0b0e6908065192e345c007800d02b2410418c8d23081220ec83087e1104a418c109838d00fe06849fd425583ba0982119c4a721c500ee68c82550992503c119803a84ab0934006802e82ab0034263815505ae093401741558a62347c2a193bb1a263d3433287930f6e095c12a831905c6054c0f48d22805334849e38d1f0596020414180eb06320cc40aa8d131a563b04084800d094600a487b428382c24fca126c24d22b9099e8a58d2e849b041468b81091a5606c6690815586320cc41968d131d86348a0a7c03f0b1e345c13481051a3d04a6084862b01ba12e417b87c905621af205ac129020631a405a8d1f1a6212fc7a280c90cda1bb2094c0b51a3e34c425f800d0172049e172866d005d02d669880b50cda346c22280bfa86231a205ac4bf0c0102ce36882bc80f307847c74063821236d2009cc69002601aca1940138052003400982db222100a604581cf1a5234c4256842b1a4d004e9e48d1e801f00d40148d2700f2345400784a3096612b42538d2f1a5234ac2c8846d09ce3992007c0791a2a018c68980b50216009c016800d001e34bc05980131a664ed426580df017e34ac19391230206345c68f8c6902c23e7a05fc0131a6604a468d800f1a5e009c01680bf1a2e325c71d89ba817f02cc0098d33276a003c69781270252346c0148d2700c6344c03080b50216077430b8edf20c631a40b19061017d004e0078d2f0166049c03c8d150052349c0318d13003e009c0a78d1f224634ac0098d170c2e3ff463440138166003c697814f1a3e018c68981291a36049c05a80291a4e195c00981b0829f04a405cd3cd1a3502ce0948d1b0052349c0318d13016a02cc1268d330cae004c69182d91b1502ce06e81291a36003c69780291a4e018c689810b01664fdca128d2b1a3e053c16d82d502aa34cc68e87bd0cae02e2126c1291a36018c68980b502160b9c1708d231a3a07a418e910c825304a412682dd1a3a020405a82d71a3e50940318d1305c6348c0f49414849b04a416e8d1d010202d416b8d1f284a018c68982e31a4607a40858033049904a60148d2700c6344c085803305a2193c207883b0cde094c18c898113d5049e013802d001a03849fb80df097a34aa007c033001e346c09482e32772003c68d812905c6018c68981eb0052349c03c8d15024e049405a810b006638dc3df883f04ce414404080830022347469484110c9e096c359833b0e41099e01982668253003c68d803302520a0ca128d1f05ae099e133864f04a90a0e691810b00c6344c09481eb016a41449da94168253003c68d831900c600a42e480791a2a049c0198edb04ad003e0318d13001e0c7446c8d22801f4f3468f80291a4e04a469986570506018c68981eb016a042c133800f20a10a0e0318d1302160b5416c8d1d1a460c7433d8e3682534f3468f80631a2607ac05a810b05b61ab49da905102520c7413ecd1703630e746914129a79a347c16d86ad00c6344c0f580b502163b7c828833d26a902fe8748d2c80f30b0c691827d1a3e02fc0d88d1b0052349c03c82c31a4600b413e8d1f017e009c006806302ea00d400f828306320e549108128850701fc0318d1303c609f468f942505050b0e13e82c31a3d09f613e8d3300c6344c03f80291a4e02d4013802d001a0b6c356834501be4ffc082810918d2345c6958161094e395a1a2c27d1a66018c68981e300fe00a46938061016a128c26287b31a5220fc7a7407980f21fda161c0bf284a) (q (ReplayFast.packedGroup 6 0x16cc40282ac89470bb42514c9788ce45c4283814700b2015449e4c918d761ad463bc2e10dd925264a486f898d31b6c1414c518c1e48c43094a818c46480a503c54f022e4a5a4f6c6db22fa4cb432e49eba6a2277e12c82e306dd270614a823885b30b6417b80c71d3926ee74c8e1302c2333a4c8d18711250fbe1f78cf0825f0d3c09749898c3a0dda4c2c5cd205926062c98b448fdb1fb413849758d9a33c2498c385166922ee17d88ba91c313fc6f048d991622356451926c91a738ac2f2933289bf129c26f48c18c361c1c51b86b6914f069c38d9346909315746f4483d9d9e3bbc18e8e0a9073129c30b482983ba083a413c6d319e1209633691d28fef0df41bd8b348fd71c9c5034197832e06740fd85948fcf008401981468f9f04fc09c862c8f9703e405747bd896617a420493750abd1eee25c846c88eb11c423a90688f673a2483d858e8f0712bc414476f83a601540e8411d823a46fa39cca1b114e49b2356c6d11a1919f68b0913c8cf7372413346798232066233ac11903de0662339c0f90ce3015405542f985f20c5213ec76304fa199e4ba83148ccb4b3c39045478be2464c2bf453f8b4217347cb85808a5f1b3c737451f806e0a5c170833e8a07155c66e44b58c66069a258c4b1096a32b412f8e96896b09a412e8caa89633a3c65482631d15128e34c86c50db644948af445986f6351220dc6d11ba1102e26a86f887ff04fc71f43ada59e0c521c6d0930c950dde1ec9034869b0ffc7dc43458c461a7c923433d8ec2128219dc7090b62385a19cc74b02de1f0c46643378b661b0c4114333883a27b2197c5b1065d0cc620e856b0a950cbe0988e16865b2db45b084d516850c9e54c93668537022c2618f6c817302e46ba8d5f053635b2172c75f07590b4636186c117e90b360f78ed485930c1497f42c399ea0b0c6ce816b19210b0e0b2815f18ed0a965408a830aae2a1a151c1ef044d0a7e6298d6485071b04345861d0df20a8c31e427f92623ad213ec3ef0806147c963426d860604e418a42678daa193212ac6cd052a24046fa424da5760e140ba8e492311092600f8139246d08ce368828d0d7506c60a28e3e834f119c870419f828a0c520bdd38b0b6216b460f4155a45e48a460f414f8dae4af2094c4a903da2102093c119223902fe25480e908e615ec0bf87cf209a21243d184590012024a05cc0b91e860a7c77640b9854a0a7477040b58ec2075a03cc0f322a5016e02b8da480771bb426286ba805f021405192fc80531184009c6cf0f91003e2468f98801b00ec00780131a4e00a406580c90186003408484b11a5634cc0178d1b207e34c433586008077003c01d8d8b1a3500ee014805b18d234649cd802f8026349c02d8c69095212ac6978d330cf20552009c05b094e12d42598d2b1a66004c697400f805e02fc68d93cf001e344c01480e10192016c63482591a3209a41368d1f1a62042408286731a56345c30b8d26805f016c6349433005e347c01d8d2300b631a468c803f0052003c68981051a2e05840848d2b03d2038402f93511a3a4fe43cb9290807700a402d8c69017e346c68c939b00b631a401d93c71a3d00ee014805b18d204140d8400f8052038402d8c6900be003c006803b020a345c05a8835017201e4a06816d050634846968d1b065e14e46918d2703be0b3c8ac407980f208ca05cc029281600ea03cd3d1007600a402d8c6900f2346c126873d017101e6014803b020a345c0938d270a8634bc0f081091a5612a429c8d2d0bda016c634912f016a038402f8079083a2e7c0d68247108101e6014803b020a345c0848d2b024e349c29c8d2d0a8634bc05a80e100b631a402f864f059a34a41248078824f02d441a80290076041468b81091a56038402d8c69001e129c7c98f5b1a6634a43588d1d05921ea40f08266817302d441a80290076032402d8c69049a193c4e0853f1a4e502c20740b5805200ec02d8c69017e346c126873d016a34b4297902f0ffa02fc9fa40b58052016c6348793029e346201dcd1f0172003c00693d102b100a6014802f80b64f22014c05b18d2347c0cf8d31005200bc69580bf1a360b5c339803a805f347c006819f1a6200a425d823305ae19cc0174029834e067c6988d27005202d469984371a4a0edc02d8c69086e349402084411a5a12d4208883f0f360952014c0291a4e069c0068d2b02f634a40938d1d011220e487b8d1b00d2344c02d8c6902522384167840a825307740f4827c824f349c0d3805b18d234ac0bd8d2921ce20f43c181271a360b244c2812911c20c648538d12824f09dc0bd8029033e34c4006876f024e1af20bdc029001a022c87b82328253129c02d8c6927ee017c69083971a460cdc18e93f90fce2612014cd27005208cc8788763033e34c49d7866d1a6605ec0948d2a82f7067c698805b18d205ec69783331a3a4d449ea81b18362345a014c0dd05ee016c634827f0562347468c825f1a3634841d183971a2e348c01493e90ff909fe8a28d2084ab163c9ef41a7834e08ce68d80bf80b602fa0d3c64f033e34c416b8f9b22ba069c69582f705761b5446084412045069e327819f1a623e6c68e800d19ca34cc16b802f034e349c02d8c6906660d3469741a785ae016c634803b034d067ea0e805b833e193c11982e500b6347a119c2551a6204049f1419f84aa) (ReplayFast.packedGroup 6 0x9e6396902e804b09e406a80c505ee439c3228717069619144838131130e15c4012471781aa031417b90e706961c5a481cdcb1b8e31d238bc2050d7e267c4aa872306fa1b3c4c185b323b109e635f80d5018a0bdc322877307660d2c13c895506fa26744cf869d13061cac2d9902e8d0301b4035806719c6331466946458ad63ab4322877301aa0314036806b004e006c494892b0d3a337c8d9917f1d56231449186d907020e1444a868112161a7c3158cf705fe248434382f71206115c18a871707620f441118d63028d27c60a383148c8b15ac51785c90ee6035c036806900ce00ac00d8645193232e473c85d713e228fc39989f504f211b44f187690d8623ac3c58d0319ea3b747ca86892376112a681c0d719221b34352929893eb01b403586d90db6472451c49f18ab627d48d9911d13e132e664c86450ee616f430c8c8f00d2019c21b83f70d0a1fd465c816d02c6327264cc223004a01b403480270036051c18a871f1dc1191651782c3018a01b4033831d149a088c3018fdf08a2112c322802521e12936035806900ce12c452690d7124d0c76034806707460e5c6d18ddd19320c746814a2f8ad61c2a161c56b145e0b0c494870b0b9246cc4bbd11d12450b0e0348067004e006c161827f0446051c012c5bd0ee60354069806d00ce00944bb93ab0d0a180c9bb4a2f8ee60354069806900ce009c00d8025147e24ac161827f0446051c2de89772756364434285c9145e1fd43948d31147144be3eb81ba9d471a3c73b4e958d4a10ec4ba4e45896229340b68163124e09746454cb980d6019c7228e951972097c7515129894e1022892c57508d9447603680690e1639e42e48d329c87050c2944e1980da01ac0348e431c31435e035806721ad44463528cbaa21b029c36b82bca1f7101491347b58f6a158a6cec6c71b393dde0f0820e941701b40358a0b1eed43e617f928a9ad301b403580691ba235a2878c6cf253543ae1a3806900d643a66e892d899db01a40338ceca1cf01ac0338c5aa1cb16f48b3401181de0042721c6571c85438e297871b1bc1435e12e90cd84d2335a699c06d00d63b748e486891a65432630e868b0c7942a610f92aca14f1c7c83b90a3852a0dd2850c37906f62aea84fc71d0e321c7c3419267273d08de35a86bb05c208da55ecb1506fa2af2294c5c50a514216043917a8b1b1dcc3094261986a17346204011a74e004413042c98b220b221e5c58d09860f2a164c2c906de40ca83fc7250e4e3092739d2591ce541ee0d090aca0ef141c2828038a0bf1a6434d8c0ca0bb1a7461f505389561bd427050518c3207d430750499e96324281fc233098a3412724c6d10c660a2c35b4ddb9bb633aa30ace490c293bbe7778ae90b5a2ffa817c7232141408e044916ca02707e41b48ccca02340249208de09f0713fc2a64f799f063de4790500fa3aa16c42d78aeaa0170df45945005895643926f5c0d108d216642cd8deb0e361af27fbcff70ac53ffe72e90f91eb53f6e2d783d9239e0dda7dcc49d213e125a7d8cfb1180e1b2c5b34fb18d921b1c5a14239851608e27cfc46700253e6639885cd0ed93e5e104855920253e4e39286c126493e3e40b887306be1c447df4f7f89aa1bfa7b6c5571d19255e18380390c66255a7a9c72d0d2a1d1a73dc69f1cf5367e262846c98f331e40b28d9e98db058c6364f5184ee4c3a7a7cbb90d8e2f727a6c6c10d862ed27a5c6eb0f913d1636c86b49e8716c40bc84f11e693c9679287de9e6b40449af4f2b80fe15ec257927e9e4b415c2b14dad89ee36b229bc72d0a6d3bde5d985ad159d3bbe2d585b3160d381636d840a9b87370c3a68e0497d3156c5f44eed988e156461542cf8b9205243c442cb859e0b2c7814ee18e32153a76fcb91119e309a765d11922a20d5a0cbc1970b353b0e1c2901e9bdf076c6f74d258d8e34922e1c5a30b853b0602087b29ba7168c6e94ebb88c64c1a75bc72d269132363608c8c8fbb1a6c3ee45d98b6a176272ec4ad1cb93ad6238941a9a3b1dcc68e42dd81160b7274ec0e326c9340625c8d0098cb16dc6324673838e19ca33ac1bd0ce937d63668df49d2f03f49b7401780ca005a747c4c325d93a2e27f92b29d0f16b490a4e7d8d96453a117c22f20a539be030905e9caf1b149304e498b6a47c265ac15f196909e62df82789bab16ac6ea4e378bca49da71ac5b92459385e2d190769c1702648c144c98d6a1aec264916a9bef03e43fd4def81ca4e5a2b1c1e30ac5247e14e891e9bcf07e416f439f873e1d926f1c16320b9374638b91409b6b0b8c12c4d9d8b560f642ab91288aff15748c5902c88eb235c8f7887908ea15fa6c5c4cd08aa389a516c5ab145935fe17484cd0dfd35d640783209adb0e148d64d658e6a286a6afc5cd26351a8620e844a85431a841504d338db245fa205c6c3081534c636d919d233d34be3b985c11d0e35aa696c5a702f2494a695cf510e8d34a62e0900e8b0313c46f78581025649ea693c73d083a4702692c5af23d9348e3b590050df90cbe393832e9a43107439e84f70a910c7e098831e9a3f1c8c8bc4d1d8b824dca68dc6db1a3318749364d1786fa1b144114d15826205ba628cc511b590a9e36282a69a273aec71a816119f533d639e854e99e3402c0ac4ce583c2077c3c84caba56611a406f8ca98bc2378a402c37d011e))) (q (ReplayFast.packedGroup 6 0x1e944f485a90706154c39e8a05049600ac1d386ed1ce22822015c02b00361d948b486cd06390e0e27788f30a250d1e399892b1226246c2e485cd0f4a245a126c071040a00940b8824d068e244c1af85c90b9a1604483891709fe24821afc72b12350d1e126802502e201ac034855d070626b41a391891d4e0e049938986868f0e0c0128171049a157403882051092233444787d513d2231440b89ad0b9216044c38ca5068e0bec1c281750eb60d7a1c1c02502e20934038820500da01a4206872b123617242e685810706262a2c0c5c9069635a2206c02502e216a41268071040a1cbc48d8347804a05c403885c900da01a42e68347070a26c41c1c4ff194a154c101871906290d1e01281710b9a172406a80d306320e54126855d00e201b403580671f6e1b641a389b1194a3acc10191c91386092c4c78dcf19a10d1e0128171049a15742e68fad1186202c2e480d501a60c641ca872f00e2019c17d8323068e376c1018eb3194a1a021a3c24d004a05c42ae8fad1186202c3978a1b1f6e1b6403885c9074e1d9435f90b106f20094036806b0056006c75991c912e628a49d0831d8d4a43ea126c071040a00940b8806d00d224ac4fb89cd0ab216a4126834b133e1ccc1c28e630b92173450784ff0aa61cf451f8a3904bf092c349878c849b01ac034824d068e267a126c9cd01aa034c035806900ce0c641c283951e2633ac12f883c80e70c745264071858600940b880d501a600442aa838300e2267c4838987196e16a4395884902562314446874910c2262c8c784ff07a201cc1c0839524864622039c72b0b52035406283ab05ee2674513869d13263674808898280e30e0c01282c3002215540b880711256244c7d68729118a232c095881710c21e2c7b68917049a17248c48ea7070243e4485407180d6019c779806900d6019c4dd82450496091c69a8555034200940b880d701a60174344843b088233b44fe83b7081a129c41b90610f3e3794038820b040e17ac8318c9b11fa178c3c88ea7070243e447a4071996e01a40338dfb195e353c0398071038639bc72a4383804a05c416180110aaa248c1c1838700da01a442488c511962184439878b0c2e261c2c0898b09fe154c39e92b1133237844c18e05133916062d485cd0b01185e42488cd111e232c3c588c510c2205c3958eb3049a1e1c6408cdb1a6604ac37185a10faa400c9a5820b0c2e394c6c2461780da01ac03480670c2d1b8e66d872b00da01ac034806713d228142d4891b04961b8c801820b0c2f386c797861719b11e1e42488c31016232c44f88c510c21cac2e689e90b521a044d882ff0f0e2814125869511e6144c386871124da25563b3832091e704ac71f478780da01ac39e86871f761b641c08a09263e0dbc14689668d0301b403588cf070a281439e8fba849b3acc036806909fe1e949628ca50aa605d439e824d13861a5423389a71c0a2722126c2fb119e0e1412683651f6e25cc13b85118db20efe36886b6870f0354069806d00d601a4033899f13ee0e1c2e68a0f09fe1e942a98395139a1cf41c28a3904963a6c70a816119a10e1e4cf8733190204ac1878387141e394c42f8fb310e21db491c8381070a05d41b889cc870f267c06a80d300da01ac03484ff0f4a154c1ca89cd0e7a0e1451c824b1e510e0e0128171058600442aa892301ae0354069806d00ce01742e485e30a5627d41ca838711fa267c4fb89cd0b520bec1c28733203e4c6c3c488e711d223b40a68861101e223c1c185f10416058467f84a70f0e0efa1c3c05d0e5621248c48cdb0a22231446688f3130e25fc430888f0b52246c1c390030416352483083bf0d021afc50f8d4506f22552340d1450d0127d617f818f1a1e0dd487c86ab12530e6c3b2438385f6091c1c183208a233eb4466888f118a218439781a100ba3a9c8c48cdb07020e241c590f9135a23d42d4891b20064d2c1058c89108220fc49483bfa13244a41df851092531cbc06a80c50d02451435f8d4505ee0a641bf49239256244c48385a91f5a2314430872902560c3c2898f6d09de245c49085c91d4e4624946890a924301b403485530f4a1cf448588cf12451ca67d688c510e601b403481d102ea385c48b8d6f09fe242c4678ea71246172476d4011804a01a4033870b0b9235cc39e801104fe24ac48989231aee282a008c0250e1635cc39e87290b9205c4036806b00ce24844958913120e248c6ab85a91aee462466d83890dc60e2c70c8f2d19ae00448014921804a05c4490855d0ab227da490c0250e1635cc39e85c9149a0c744cf899923662672161c34b21d50096012834b05851c5e755892a8c8b051c7e540258c8a009449a851504461dcc38b85c114391c5e4ce899301aa0314035806900ce0bdc4aa82ed047e12c47048cbf02c2241a28ac5c10ee63572012c645004a1c5c4cf89070a2a24844c945158e2e1914012899d120e267c34e8773143a16d42de85bf1316261c4c184f10ab604c41ec851492431dcc36a87651cf616d42de89991316261c39691908e2f0d2c38b43479ba20d1c96c4717834201b4034802700360c5c18881470e324e62012c0250c8a1dcc38b92890eca26744cf8955132616fc17686c50e4608fc40289828e2f01ac03380d5018a0bdc65d8689004a191473d877325121d944ce899f12aa26642cf86c506fa) (q (ReplayFast.packedGroup 6 0x171c340468585fe0ffc726818b0d0924961bd8385262a17340bc8f8f11cd06be49285651b5a04ac0d74a1f89fe4d1a507c4f70b7a283a50dc5651b59283e492856518a1282e1be8908835f06d40d781b88af313c42bc4a098e7a28162eb8f8293fb16fc30c49f786f224224fac46b0d6927a605385c703a5274e1c28fb3102a407c2e489d326bd278e2e68e2c93a705d46e049cd82f2169c77249c98ee642324e1c5af1a3d229e40b908706ba05d413b88a6936318ac78349398446350449c8d1c8037006c75545858b8e16124d6c6e90dd6037a4d3c725218d1fce3f9915e933f1d8c15e499d8af63ffa4ccc999133a11cc2388d78933b3dbc23d8d7a933335f47be84771ee1031606281d4932735fc72f498f8fce0c524c5c6791c7d261e1128618815f03ec05749838db249b2008c011214d25fe008902292ef00448424973802241da4b3c0111ce5255e0088956929f00446f544c9802213224a6c011195525060088de6927300446974255802209521d6c011075919ee008867a8537004414d411d80220472316c0110c5924d600891148f9f00443e7427d802209f2332c0110cc900be008802e9257004482d405b8022016a031c01100c506560088194924700446e44921802234ea48dc0112331245e008935c92270044915490f80224c62485c0111c75241e00892fc9203004474548ff80224b4a47ec0111b4923de008894c91eb004479848df80224b3a464c011259522ee00892c6860f0044183489b8022470a446c011244121260089224907b00444804813802225023c6c0111ee90b7e00882de8f0f004446f421b8022086a394c0111e191c5e008912281bf004406f470b80223ef201cc011007113f600884fc8e0f00447d746e38d32115a342c1351a09030606085988d0300440538ea51cbe124482c81d48c8b12a426e46378b5e0f646ce87070e12226c81a46179a4a45d22c2c0a70922075422a85848be718ac98945c38b8e27ca2c4c1790b8637f49af458184ee1ada2bcc8bb0c6e33a229fc6d7254d149e146920504651216185840d852a0dba058c0b11192015429343f199de343a1f6c0b1070f015471f4383863a0dac9a3435f899644fa18ec6cf08ce069c35c862b1c950b0e6f08e250e3616e423381a71e8e1662126c4d507b20a0a0e4c01120ee4cac01c4177826a1c820b8cca3026b00442bc40d387fe034a06bd24b0815034e008916f1b0e0a2483b40c5a602075a055c3ed102501ce008813f25a10046008834f026a0042036c3b707bd01ae369914280d317247b440678ec20eca013c77320d50096238847b1b25006e2e48d1c80230044012817101a60314036806900ce009c00d8073125601ac50785b70b7216ec4fb80ab13c6089c0a3894f0ab231fc1048131001a36e46a1808f088210ec6de90471b6d01ae1618073133e1ccc49580110b3e00940b880d701a615d42e685e30e1601ac2aa856702ee093410281c10392398c18983851c022732126c02500e624ac0b885cd01ae034c2ba85e30e16159c0bb82c300d2019c1c38c9a82ef034c06280270036089c0a38c8080e70b0c008859f004a05c4013801b02ee0d7c1c1855d1092462446288cd0702218444785f1205a081403985b70b76051c18e8c810b1244e2039c20502e2157406b80d30bc632041f885c50a3601cc12643f18256009c00d8147038a44e41f88f6d130e3a9c4d643f193163a9c4d8438382e2035c06983f1122e178c38585550ace0e0c63d891287e31cac2cf81710b6e16e4489890f1aee391c801435f802200940b88027003617242e6835f122e01ac2db83f086bf00940b882c300221724013801b0e1601ac2b3835f07e316ec4f8435f8b921c2c2b38eb30aba17341af4177858600440128171004e006c0bb85c90b9a1c2c759806b0aaa159c18981470b76245c1afc787131505de39580110b3e1d84012817102ee0d7c1d7838123121c5c2aa869512ed0d7e0b880d3018a0814113891b0b8a244a0bbc55d109246244668381111e3a0c1d74011802205dc2b393ab0d0a1a920bbc011004a159c06b80c500da019c227845107e213b2015c37b02ed00460158027003600440a3806b0629093649a8209120d035633789e680d701b40348eae802300ac013801b0c8a004401580270036051c71f4011804a034c2e4802b01aa0e54126806b004e00ac00d8025028e0314069822702e200448a2855511fe32dc1c1835e80d71724069802b004a05c4062806b00ce089c0088555063a0d7c1c182091a9a15fa1c1c90b1d4e241a1afc5ad125627344cf8209068f1ccc1c28e62863b253c49a8ea71271093606a80d3018a1d7c36882f7044e0ec2038c37b1a5901761bd8f4280570094038824d005608140b880d701a601742e485e3031e47744c3835f133d01760b887a51d6601744c3899f18f6262a02ec06b00d20d2c874402b849a01c4102802502e21ccc1a3802b13ee16a42ac805d0f4a283c2e684f11cc6495c29f405d8e6605c406b80d30b92178c731838121f100ae012817100e2081412683471faa157446188cd1f66223c0158733040a05c406b80d300d601a402e85c90bc6246c2f8876d0be6336c0c788f70b560e041c4838b1c02274c80286cf0b961212015c02502e201c4102824d068e15747ea88cd111e1f54462886101ae0354036806b00d2) (ReplayFast.packedGroup 6 0x194432986551ef5194678b86511e4500ee01d86b69daf0b8414b4ec980763442727cd110c0200ec3188ff29be317246984d118d6e1ae4045813499933b2468881611c9d098e76b8df11992098c7754ed79e1e433476b4fdf81ba032c7ef82f705c918563b983930c2941ae01a8023028d37ae095830f1bd5416e7418822a0b3032406c8226a0a7436c113502581d60852811c4bd0c250ad61a591010569406e38e83cea0171b5c81e50058b62168c5804fdf81ba41d237fd2650dfd16267d99282820f041c27643b386f6162216cc3b305b20eba46cc8d908153f5655785b3166d3ef67de85b30b4a2ac27decaad0b4e2ce27d7cfaf0b6616945694faf9762169c5674fad976a16cc56b4f8f961a05e46194d699ad22afc2d28ac296e32c642d48b1c96df2dc45ba8b770c6e2dba7c1d1eb171915e643085789efb2254430863d0e1a145a2c2ce8d19d204ac2c246a1899a1a82333ce8d19d204ac1e886669c7738ec93885a318593dd630b8bb29ee330b42d38b029db716bc59d4a2781de01d2201ce07144e0c441f583fb11bd09f613e8e071db60c5497a840311bd3dbe1ba92a90cf13da6703826d062a1c741808f47907a099a7a1c3f71db53cc613b835c9e5f237c1884f2d8b7a4eaa6d3c69f1b4d36365f584d5183134b65d784d5177d2e262d689649327264c8864a4597162e3c7cc8b8887fb381c36a86490e3a0ff247fc5b114890ff692888fe81cf039c1fe8d2d1b193b6e48e867b04ce1c740cf468581c63b6a1a6c71f069909ee880868481a709ec06946378aae18da794c0f520a534c63988d30923f038c48f4e8581e63a12685c0f31a1520e60758838919323248694f0d8d3e48fa199c69f066534a63b98d289dd31b048644ebb8b723aea70ec72320fd245e47a891686b70dac1ad47398e6a1ce264bc5b9192d151e2d0854686771c0419d45038b52140a173c2e71c393b9603092de9dc30b1c8024edd8d32467276dc0471dd121fe0f3887e929b13fc4a64d318d3234c212ac08904a93ace07893fc80f3078403c40bf83ce02fa0cad22303293ab636890d09d3716e48b84e85894e3a12685c1e11a153a1e3658e8684fb381c13e467b9c0e19ea489d22312253a2e02c8efc9d073a0c1bd900a9d072b441bc8aae9ab70dec55448c99ab6232273cd20d240d0f1e1e38e7380b2101271bce371ac539c65d085a9172136768698d9d1b1139be82a84ff126939562d085ad15f5391e5ad85a916910d361808523069a237a5cad1f90b522e5271dd271183138de1fc83e90a4613f48984e2d883a1cf427b8a070a49386e11185c10f8e04640e94e198d362f7270ac4cd029d16161e8858491f31d6c47c4e0996060df45ad4dfd9bfa2b5c1be8b2e9bfb0de41bd8ab49bf72d241be8af09baf3a343ea8dd71c2d37ae8ed87209497292c1be8a5c9b7315ac6dc4cd9818e33621b0c5c506c1379e4a584351a39377e20384489a43159c6904ddd8e7a426a6edcb910ab629b26e8c1cf0d12357684f841711bd355e6ae85b31aad29162d78a449b7313fc2eb91de94d313fc6dc4a6794d2155c2ae8a6687c7006441983e29b4b36942d485b11609369660d85ad15e5340e6d293ad1a05373e5c085b3158d27361bd89cc9b934a2434d8ba69b8f08242fa4db9883a1cf499c938e9b6f36dc57a85ad183936de2d485b1160d369e20e93210c46437c1994d7d8ace1492675d1391962061c14980de812f025c15e4193832633ac2cc871f1b4d33ae0c9859a99c735f46754a6994d2156c5c5436182860d82657ccaf19c62fea6d6cb0b06fa2d8a675cceb15e136969d68af29b47368c55b837b1661368e1be837915b12e7e5cf8557171d33b68f18cec93e300d401189f09b2717146c94d9d87f20fa446f4d938e7a10742b384f7140e0d825bdcb7b16fe16bc5c54b7b8b5616a45bd4d91995213fc95592109b0f1c7c9574d8586220c5c09f88de9aff01cc18a4d739ae616b42d98b7e901320245c585ad158135f62d885af15c935ee2ad8aee931f0c044c74d79872632c26bbc70d0c8135ce55f85ab158935be6b78b7b0b662b026b7c5b10b5e2afa199c73d0665326e9c48c9b1831283e2eb8a0e9ad316cc2d38b7c92d725ac4734d5d95f616945724d578b4e2fd2404c5b123c906464b981911011353e71b91f70b462d426a6d2b5028d027e04f849c9a87243c6ef4d3b8daa31aa67fccff17fa16bc60d4d359a6a30742d58bee9a6b16a49224a9b953630742ae8a8e8c971b5415e438d839e1a24325838d1a5b189c6964d338d124552697c0c901ba13b2696c6290a45340e2d78ae699ff16a42d58bec99df0df40da4ced952e155c5454ceb8b662faa671c5af1831336610c85bb031224fa654c4ff1951335e34a83268cfb13e42db867c99730fd40528498942b172450a4523828a32e204cc5b91dce165404c89728a4314842914cd38e5616842e69002930f1c2c4c380de99a304640ce4cc5860a0e3c8d591dc997f0d2c81248058d96201265cc13d0071176e2da86190c26176c385425184a24c1265bc5c506c132be2d585a917d532ae1a58ff499374e242d88b029933140449a4c818232051a63ac3811181314631593a8949b088c2e087730e56006c30c8381099a27241748770947f43f4230901a947308245164a2f91ea244a514c62b26810c7e2ad831e8d03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d64699862512ea0f441f583fb12ca237c18a898f028e04ac08c8ead0a324bdc13c93308e6f1cac6998747118e1cda1a2c73d0c4635741a28d4d06291cde69992150e4618944ba91550d9a0fac1fd84251dd610ec34f843f0e6e237c18a898f1902051c08b90e71d5a152c97292f70b92098c8eb8a9b20b646c454c4fe9919e2c5a77bd09d1fd241f484880c91b552cce9c38ef68e6f1cdc59386c3166548561fb89749e9b3d349025211913612828d5c555198509e654d86c504f20c9a228d0af08a145ce34c8b129bf337e471f4f7588c2037a728c6c5235536c617f83752552262a3ddc5510f761132124c5bb031a09226bdc5ab0b522cda60dcbdd176a2f4c73e8b2e97fb309434c8c2a96fb2d8c1bc8bda94cb157496d4785a2be4cca3a5cb7f17390be63a588c510c2185c5c18a6516fa187417c46dd9836185c5fe4207a40a29e45ed8bb5137a26fc5e98f4d1b6239f42058a2d0f0a4d2c36e820b040e43025bfcb8b0c2e2dfa5ffcbff0d862fea5f0cb3317ba39445f0496592ca2fbc3658b4c92cb1b143618b368e6f1b2c3628bb88e5b1cb44b247358e6a092c347873722bd1cb6396902e99bb156c53b42f99d1a0be440f4ad198022fc42ac8a86958339cc18a4459a40a475c66e845923f22ba457a86371619291e523855d1af52afe3a58965118a0dec5608abf1a4a2b1a51cc72f23ae2b448b98f7509e228e2906cbd715b615fc53e4b7794f22f4c2ae8b76a17b1cbc17d90bca40f30243638c48a40b2f5c5dc8bdd0c6e2f126adc24b1aca0d547354abd957a0de46ad520397ca1a645ef4f119e222c042d28aea9e2316cc2d38bf899bf1a7c7884b7797a62ddc56b8bb514f2337c10488cd111e28b28fccbd706f62c1a6aec3450d3e35728fbc71b0c9947c611f8fee9ebb3d7412b51ed8e1618628eccea323b2224a17cc12b05f12b065c68ac11f262e428f5c71b0d692ebe53c8d2514e12b465d78bc5177e2b4451651e587e625d27b5cf3b23ca185c5c28f6b157d47965608b911ed70dec6d84f3b8d8e1b045c24a3994ea2ec45698a39179d3c0636682571dd64c0a408c16f0f86204212ecf3b1e024be412e90911ed52ce659c8617168944fe857913f1fcd476e8aa8eeb12ea10ec21f8262a3b3202c6b251ab85da34aa570cafb0c2e2b827b8d1ab16861b0c5b64e559caa3dc206bc0d71459475639e841d1b21474e3e78deaa39f0a347b74237862a1b3c2e3871f0e321c7418190eb046e028c23380c4a38f2c3c2d68c40a387445455351c18e16112a764c6a71d913ab687380dd18e5304e6098c0c8c83235c45c886711321904386861d0a2e30a26b3c2ff1c7e3ab46fc4c7d9ace31f28dfc28b227946ee1e88d62a37330942ac8c40a3571b2c3628c0ca33b11941f39262a3330bfc71f8ead9c9a070c20d4df99d5a015420d4db388a610642764d9b864e33b48e38a9a995b366c6d98cad02ba37e25ffcc3f0d8e2ffa8c9c055028d147e09a851f007127d66888089026a27d401c467d8cfa148a8c5c4cb1921461e36086c916d1460e3648b22a2f71b048a086c90aae2d325cfcb9f0d821b245994b9f965e1b145ee472d8e5a1cbc5cf517994f22f045e5919115ad45d65c685af170145ce34b8617159e0c7c53850c9977216bc5e250a1a142432240fc7230ab613c440f5171a696173c66d4a1f82ea287a8b7c62b181d21fe088887ea2db1b1c3648b3aa2d7171c233930b1299459e392936ca2c3293c2d68a9ca2b3172436c90e2a2a70f648dc8376a2a3405466b8746a29f016402a8fe2855716cc04782aa9b0f1c6420e8d86993b1cf42b3841d1b0e3142641d0c716da1b045b3474d993a1d3464151418d921b045af513f89d6186227ec14509f91a9e31986a6a14342843608a5c95731b043648ab88d4f04d435380891a21445636d8aa4a037063c2dd850508d6166a7cec71f20351fae88a913f1899142e45c87eb1f3a22642854ff38c62147e28f90de8d4f04d435786a7019e3fca6bac7330ed635d44745129a2521b1c3648b3688270f242098c90a27f1b043638c0ca27b4e1415b512996921b2c5f55005a00a305c2d38af6a24f4d4c6154ed78d9e438476b86b49ec32a9c5528f6115453f8e27386cf1fc5448e36493bea23b1a2c55351158d861b0460344fd89fa38da7c3c3d91f0d43ae17f88df0a3e43aa7f7c7251fdd43ee17890cf06e143c633686b68cfb11ac33e50eb8e3a437c46f50e996da0df458950e7852e00ea7f9c6311a223fcc37650df88ca438286dcaa5185215646224eed9dda2a9a86bcc231d1a30ca2bbc4690aed3ae6579837d1695304e1ec8c2a948b291460d9315182538ce0c390cc99f31d841d481d282c333e475c81611c65434686886c50d861b0459e50d1a1a22d943658c04a1a31b1c3648b40a19b0e4c89c50c9a1422982863c6c50d923132853c7190e3e153284dc7190e3e426a850c6c50d922a822a6c54d085e154a846c379224e4aea842c30302b141fe232811495a329cc1048ad0a0ef17346e950758e9e1b9a3fbd0a10fee2b727bdc46b11bd107e20f909e9b8711dc7ff4da9803e08a264ecdc302ce05846d446e78c563262341c52d0d0508b611686e69933465c64c803898e727446484c7198e20974639474d8e9a3272787c23f10093bae9a888251c05001e88080068cab3c740b28e128ca3) (ReplayFast.packedGroup 6 0xf541a888610a261cb438684f31f9208fc11d895d12b61dd41bf43d5912a0f5467f8b3f13ee2eda1ead15f1fd22c9a103c027159e081c60c8beb16920ce673e8c22840f2b3c0138caf0e56001c11e81a1212e231443083390256144c3868711040e04ac56782ff07aa30f46248b631806395c54f43d5a12e230c40588cb0f16227c462886107aa2e9c3a58e0517010f56125926d06421b6c1c0928b21ad0ce60138acf0e56001c11e81a11c7e081a120cb1f119e2cba11ed097118a2b3c3a1827923ae263c71f825702563e1411e8a4719da282c999423da3ae425c466888f1196227c4628895159e08f423c91290e5a2df475c861d23f6457c8449171223e295c58c8b3712c6090411d820924da0f542fa83390dca135c3fc4479a3ae425c466888f1186202c465889f118a218456785131a4a146438687110c763f2411f8b3b223e295458b8479167d18ee8eb8acf1bce45b436489650c76447c59f824b1aaa082475b90470be908f611e8c1922522bc46fd8b88847b475c84b88c510c2144c28c870d0e220eec11e872d1c12292c6d68615a12e233444791711186202c465889f118a1c8c30a9383128e2514563926d04961b9432f832108121d9c41f90011912400a30ad0971186202c465889f156a11e458f423da12e233444788c31016232c44f8de7047a2b946018b8117f611e6125926d12aa15fa11ec6cb08f22ad46e38b5a804f001c11e872b159e425c4628895004e15546fe86151a52347400d84cd09d613941c08dab139207ec17489170ee2376c1c28be08c2b15540038acf0e8609e44c78ff51c7e095c35282d91976114c86e90f309d6245a16cc2ff20fa01440648c811555009e56787431c0e1a94013915d0c2a36342e082230ee60c5416c856b11e118566c68e3e804f170411187731392009c3a383811b6a339c00d91890f8e386c0e98ecd0b9204fc77b830f06d61852703c007159e1d0c13c898f1c7e095c3528d8d8ad609726b6cafb06fa2d4a4edcacf21a123c697c825d19ce276a3a3c9c91b6a32ea307c0870116166211ecacf11e20f4439587430fea43440038e07034208f43a38d9b118a21845be8caf040e38fc307812b0a32435c5a48d8d204d2df6708896919fd081e3a187f50e561d1c466888f11961e2c8688caf21622df4103837916ca35b458f460f85fe406c560423d8ad609cc68e860f09d613942ee823d153323d454c460f8ee613fc2da85d725ee183c30981ef02b23f72708c89511f639dc321823f1695381e567874304f20bfc71f906b158137f6894855b1bcf4f0489193bc8c33408c30c4a238db2288a6e7cd410e1609ca1a0ceb123ba3e6c1a046498c9a10fc3244dbf84ce10ec7714dab8446170449f4341a3520d026d1c5ab13b9270e5c889c3170935be1fd83eb120d35a61cd89068aef32a48c685bb0aee25344878287056d35765a68ce916ad355e1c293149a07031c6d54cd986ba3eba060c4670a5e16e41198c910996036c060491b8e7a246a639c4670a5e32449f684bf1f712cce22a8abc959f0834703848b07fa09b41a282672512100c7b4883d061e08e67758238957b1b646c7448b891625d2555c3711c0243341c0870b1ec63aaa245c62522aa122c21d8425041a381c1fd83eb075a3d0c0a3811707e6337c36a8d330a9617248bf86d91b1e4cdc4cd8a9b23660c9a245c20d1dc6109421d8e0707f60fac1d68f43028e045c2a5820d08064a2469985c922fe1b6436a8d8f091645148ed4a99922e2722147c28f145d083610686278d9a39ea106c20d12e90d1638e86270c5235fa16cc30304460b6418781d11de236fc06c80c705ee2722139c56b1a510836944820c847b17041118de71a52177485292ee841b2a642aa8cbd07f60d141f588df062a04e44918d8507e61cac46481a11a6645543668eeb084a10fc9508a6726622a6c193915111961fc472882ed04961b6413882731b1e08f455585bb19b2351c8a28159074e12c41068e10955731cc79980db25912a661a28cbd07d636141fd88df062a04e449183f322aa1b34775843b087e098c87983a51a8e31ca1a2d2890689294e7cd9248868b32f41a28a5312ea38fc17f90fb131e3fd41fd883d0c4a45543668c81232e10ec21283710a9624a42458e4b1b1d294e1a28e3f197a24740a2892307ee19343b193aa868b32f43a191e504f309e41a249658d8e1b2458b4345868a1a6c34e8bdd21a2259439b8ce292cb1a2439187f522de2e9c58686d9262d1cde64e87f4868b1cac84b88c310160d1439b8abd14a625941c28e6d05f61cf420e8eab217a0c8436c85c90292090c2a9871b0d0d294e84b88c5112a2a647418aab164e34942ad8a5295570df422b83d9159d2a663ac9097118a225427b8567193a368c8af8ea31556294c1e88d631aa62cb45958a0f8b9a15fa39bc345212e231444a872b21a240bc39b8a991ad235bc6b98773141d2a66395902f0b3e425c461880b118a205c44a8385210e39b446782fb1d560c840ba86d90b92090c6528fbd047e115c7e483d10c36323c9a08d028e6f3ebc599873709fe175c3b9856b141e457c8ef8d02868b425c461872b1bfa0d14868902e8e6f2c9c2d98aaa868b355c7d68ce313a6373a13cd215068a34cc3958747118a1cdc13c89651a3e35bc4678d0292cb2af44678da284f321841a287570d7e)) (q (ReplayFast.packedGroup 6 0x2b3c5508c05184616bc2ad8d4506fa2c348b7856b0dd634742ee8dce8037107484f8c5080331a6c34e8b648023009c64e80070036009c16c80f100320044096418385fe0ffc737412d8e561b2411f8fc90c361572008d097118a225407884570d9208fc40080110eb611f415682ed1a69004684b88c501e21cac09686c9047e3f2430d88cb0f162b3c4fb8183045e481484b88c31f66001c54d8e3f02720ffc17f8e7d17221cf43738011090a30541c093148307143460e412d8e86475c5058a4715de2b7c73e8af480331cac364823f1f921c3484b88c5112a115c40b83d907ba08f40d0827900322dec5f985a30b52092439e8011176639b475392bb070a42f425b887e80230bfc1ff818f002205da00cc27903421cac3648fc90c42187c3869097119a223c462887310c2193c56789f70a2604ac71f8bb3134a26a45d79171025a1dfc3bd8019209a211441f8dd70306116c2088bb1083a47547308e651df109e63a1855b054908f63a191d704f223cc29b40f1a12e23344478007159e1d0c999823d22522d1c58c8b371af645c468f833901e22ca475385c90b9a47545a240f1834225844b18b47212e233444788cb0f160d444108b4d0816044c7bf8a2d0dc2174407887b08673295c59b8aaf041228b45a6423d8e864ccc84b88cd111e2314430872b0c2e2cec58b85a9047a0f545938ea70b9217348ea8b38847b2cec2d48a550e864ccc13c823d15590b6684b88cd111e231443080070036009c5678ced05b2135c60c833917d5135e013801b000e425c4628861119a223c16c8acf19da32bc26b84fd21a2347c1bc83d5176913f684b88c510c2001c00d8027159e1b2c68f837909fa39f45ee9097118a218400383d489fb1cf45e98ff523a638fa26bd097118a2184466888f05b22b3c6768caf0e8609e417f8e3f21f604ac28984ef09ae2fec5428ae5205a1cf420e910689af32bc3658d1f06fa135c70442d9959e33b46578b5b16922c7c16c83d5165e3a9c2e485cd23aa2d4a1eacff51c7e1f3c39e8dea85b32b3c52e874304f22ad411ec2ff1c7e40b409890fb0b92144c2778ddc845f0bb47bf4207a6a2472200dc773004e1d0c00d8f57000e24742b882790fa20bfc7fa814509fa18b414a89c11b6226bc12785da80371cac01389db07aa08f411f8fc90c36081c16c8615045e15ac00d8a4d17220e14864461587aa425c46282d90e56276c11f8fc90c3627dc1178479178908be00389db1c660ffc17f85c104461dcc30a8555003647b420e8c9907021bac11791c88c2b38fc17f90fb07fe15ac2e082230ee6293489f8e93124e2a3a16cc72b212e23144ed83d5047e3f2430d889508ae0f44003874304f20b6450585b30abb2fbc286c2ed263e42dc27ac6d925090b662b58e3f1fea1cac16c8af505da1a843b84207804e0f5411e9097118a276c44a8457000e0f64103850d0eb615ac00d8a4d09ea0e144e1450da12e231444a845707b227dc2b584f5803634a468e8a4d070212f427584f51771081e84b88c5112a115c1ec872b13b608fc7e4870d000e1d0c13c8e3f025614dc47f850d0ad638fc17f90fb1fea0b641038dd88a6f218450591cd0a2508f64ed8007159e08f45c6851b1bf6338c68f423d93b6001c0138acf047a14dc8ba851b8ad6006c1c2851a8a6f009c00389db047a2b3c68f83790ad6146e00d8d291a3a29341c084bd09d62f7427ac9c91c66245a11ec72b159e1d0c13c8ce305fe38fc68f90fb02560df452587490ab608f457043d5a12e231443089db000e0f5428d84f50a6e11e45a0453794aa156c3a18279155a0bfc71f85b1026243ec28984ef083a15ac67a451b93b6146c2b58a4d1699146e003874304f23f542b58e3f05fe43ec84b841d0e7a153c2a58a0509de17244c044f5a12e231439583d90c2e16bc7be85550256361c18a43d5800e1cac5678b49167a16bc4ed8d1f07aa2d9423cc56b14990f565678a5d0e8609e455a82ff1c7e464487d8d6d047b15ac504423b87b2190a013cacf0e861fd411d8027159e1d0c84b88c5112a001c48e8d9d04f208f4868847909ea0f5422b44f59c7e04ac17f90fb1fea001c6ce9097119a1f0c27a8b5d156e297c2ae857f041217240b98c8f0ace152c0378425040e332227ac96907ab0f44647423d8e86367413c8e3f028a0bfc87d9097118a22543958acf0ec6167c2db83d50a36434411e915f141608fc5828afd1f9217343868592847b08f45ae8ab714be283c5aa423da12e232c44f88c709ea08f458e8aa9141e2c6a11ed0971196227c1258d190a6e1b642038135047a1ad227aca5b14a2296468c91fd026a288a23cd0d1212e233444791ff1a3e3824525855d08f20df457284d79cfa2c3223ccab5167a08245168b6487ab425c3958acf0e86167c2e285b704f20bfc8688d1f1c12292c6b6855d0b9a15fc2c98b0b0e1a1c4427a8614847b3a3c2a5423b804e1d0c7ab80070ae224743e884fd04f205141808135052a27046da8cb0840f0e8c4d7935104c5009e56787430fea425c4628895004e2b3c3a1820719da1e1419342078e56009c84b88cb0f16231444a8acf040e08ec11e86dd184e2a345f68e57169508f68fd915f169a381459b423b800e08f40d090971196227c4628acf1a4a0f5471f812b21a22df41ee83d704762dec67f8d1b1a6908ee84b88c51a4a) (q (ReplayFast.packedGroup 6 0x6e68386ef19a5004600d869b0036425c465878b25121cac0088acf004a060c36c805b06c2466403482e9234e481454d8e6d16fe2e4431b8b8480d30044368801b00b646348cc83610342060c36c90fd070245fc2e48025212e232c3c588c5102e4a243958299159e02cc6c082b7222e028413b935105161ac43578279007203c403486f9047a26b410c83b10ec207245f9902f03ae39b453384b10bd62dfa0ebc82109621f8c6854069959e1d0c54d80691976098c20b843b25f5016e0c186d9004a0044368909711961e2c944872b159e37e40eb82e905e6469c157913d0576008c02a8315062e1c748a2803b0d761ba423685b700b648147368f3a855f1b648bf85c9212e231440b872b04ee1ac4078805b18ca11620ebcdf90db21b4405982b70c221ac416c8acf212e231440b827701e245fc466888f11961e2c395874323ae016c37c823d03ae3e4c7368a471ed5075e2e48acf16de34b45348a390ab6179c53b4183804a00443689289159e1d0c724818306720bcc0eb82bb261e021405082791c9d075e72492890e862b3c19c87fd05d246641b086d1212e232c3c588c5102e1cac13b82af01e2075c17c91a70ee21b6c1b28a29212e232c3c591a70db6230c7d9872b064e1b747bf8bf71aae2e0a1b2cd2d14520c9c30b8bb685f3481454d8a290e563b7c17c8617119e30220ebc5bb23ea172c0eb813f13e90ce672486d10166360415b911701424d4413c813500721ad41e183c91a0211349a086a484f300d409c83ac830700443688183227a0aec35b80552125060e5678011004a09e472492890ffa0ba46fc86d1212e231440b8277011203c41b2891d06720f5422c9097118a11e47c98c9d212e232c3c591a70db6060c7bf8b0488f3116464e909711961e2c8d386db03063dfc5ea4459a12e230c7d988c50e463bbc68f91f908224c945658d5715fd10465e785cd24190d9684b88c5102e03c4461880b11961e2c395874323ae016c8d387710dc21b7c36d84111f26291c55f838505f63a9c8478365064a07ac03f811108b21ebc826817f0b9a28a4582445989b2136c57144118e561dc46968a29212e232c3c591a70db6475c3958183064e185a13cc0110da24a2405982b70c2209e21eac75b19b235ca19cc5b70cfa27d41fc8f0485b32b3c3a18c9d00d109e69a88a29047b2b3c3a1806880b72a6c22c402580221b4484b88cb0f164a2439589972546266c6358df90b3e009436c90fd0702016c17491a701a639b46ed8f6a81a71cac5e78bc515b6464453e405ba5461b4463587730166360415b83b10c221ac4357821d044a182c3038df70992112a012c0110da2266c9519289159e1d0c72480d305ea1ff4012867100b60c52012c0111c924a243a18acf01a61ff417486d118d6167c9518df9212e231440b8723057609dc01280f1047a28a40c1423d95d24c945dc4183a12e23143958d2b0db62edc7c98ae681e31d6479d86c106ba3d3a012c0110da239249448743159e034c3fe8c6b0b3e4a8c6fc899b132e425c461880b118a1cac3638d1f01e241ac5148acf1ce633443fe82e90e861a9401290910f75009636388950d6a186c81a8377004a1dc45c88bc51ab6309a078d28913360c5438f87190e3a0c0c35a85510ad64a5a069ce49254637e4368899b0ee64a2405982b726a20a1c02d83150ce6340c338405b8c221c6438e83030d6a154402d8e0f0d0e1a9422640699f36444200dc011159e006c0348361254633b46f488c31f6646640694069a5122b3c3a18737159e00446fc806919da37a44618fb301a71a743a187f50d121cac6e48e19070a28dc8b740698da2266c34e81831619006e944801a804f1b442bb401b80222b3c00d8027170201a41b08c9d1806233c6fc8bb480d32b3c5fd8b81212e230c7d98beb0aae034c0348bb5119e0e147538c03262a172439e841d1b222fd2034c06918f62fd2069cacf1702425c462881701a5009e00d80f106c208f484b88c3159e09e40138b7725ce2b1c4678c9d161509e67d9875917fe1b0c7a78ba713a60ce211ecdf9002104b62e491d481e32b3c00d8011025a33b48cc81a1195e425c466888f11863ecc465878b05321b4411e8d1f04f203c416c83391efe1354205811305d248646698767056e30c439e841d26a218ac7dd4339974e355c61942d98da216ec82a857681e3425c461880b0e562e749978e6d119e0bec36c80f1187909e63958bd3137e26f45ee88211efe4d1451682eb05de33943d8412d9bf2425c461880b0e562b3c11e8027025a2b3c5bb423da12e231440b87591e9a1b0c5d3835d1cda233c13b86d9261e481a00dc01100364a8c5678b81212e231440b801101a72b946fc8bb506f639b4467835d0db23d44601401b8022265c00d4027961a4b9c5ee401b8022006c567802708f2350428d8ba680d30bfc06980692515060e3958c2318664644550402780222b3c00d90971186202c39586d11bf2266c013812da5ce2b1c73688cf05f60e1436c8b0b01e30c843159284804f1cac8bc401b8d861afc95086bf13361d6484b88c5102e2b3c5d38df917ba3e3c8434011a512004434d8011004e1a2400d872b159e0044013801921a203c46578ced1a8a0de41be8de90e562b3c8688caf1a8a1a7460d8c3f18462c3417f8e3f11f204e461985bb030503c634e872b0d12) (ReplayFast.packedGroup 6 0x1ada1ffc4e920550be636785c705f21b647fa83ff067e24a411e467f8d0e10bc33f46dd8b5227da350c6cf08c212fc7134413882e104a33ec6d70cbf171c8a2910c8c9f1d7c1d8463b8832112a31bd0f30c0118b64d6861e892f111424b462188ce343a30fc6cf1e0e1ad41498f7486bf1b3c2f1908326f5064e2e384670a5e38940c7819306bd062636784670a5e06244d68c908c2f0de44fb84d9172906262e384670312166230ac6350eb22e7c26c84108c1f4a7c47a42a58e862fa415245d394ca33745df45c58b8a13dc86985670a420fa411ec23d120d164e1788159061a0dc228dc6c923e112160bc8e1688b316e42eb91a488231b048c14355870a0ad681c91590f2109c61a68c50847b0a5448940998d3602620c8c62b0d9e16e416180a508ce3aec7a58013034e0a2c01c8191135a226c04f40d39056430a04cd09711863ecc465889f118a2184008809904e2146c1aa837b08b208f438e86310c6618ac1888315056a04ac29191cf01a6164c6838f6d0db6121211ec45901320d541bd80110ada09c428d86cf212e230c7d985d30e9e12c420886170d9e1d3c258837b0eb2183c84b88cd0f86232c3c5872b22fe1be42e485e70bd63aa439e8bbd047a426c0a48d1514e908f639084ef047a29d22e9c45901320d541bd80110ada09c428d909711863ecc465889f1a7a12c420885931a0e173436d857f14f5164e5b984791799116604c835506f600442b682710a36425c465889f08b21c743158315239e164a22cc09906aa0dec00887590ada09c428d86cf212e232c44f846f0c2a1d3c2588bc917ae11644dc89b50c1e425c465878b21fa45fc37c921b071207b42e980f51fc118562b68d3d0962164e5eb845908f22f52258c2ff04590d5600882710a36425c4618fb31196227c46288610b260d5438e86310c6618ac30a8d0706220c5415a812b0a463db457a86db15e50d562c9801101321d642b682710a361b3c84b88c31f66232c44f88c510e60d5430b874f0961185e683860f8db24de498744b1a12e230c405872b15fe2b0c307853715a50d5600886cf0e56185468385cd0db21db435a8d0508aa12c472086db06aa2b6a30acaff158611e457e4593802202643ac856d04e2425c461880b1196227c3958ac5160e250c23c8b050c56183c56a85379cda0e1417d86d9250a0c82052c0a507ea24f2138c0110ada0264367909711863ecc4628873118e001c29b827106fa0dec2c986150c56185c315872b16560bfc52c8ea90e7a2d1439084ef047918560089097013214dc2b6800704e20df42c988c31f66232c44f860b1a0e17342bf8a5f0db62982305cb1b16ae11e45aa45938ada1cac5a88ea914b646445a3427180221b3c84b88c31f66231443988c70c16164c31586170c56425c46587f115fe2ac498f82ed047e09c22c9c75b0eb2230c7d988c510e6218444a88c70022185468385cd0db20cfc310871d0c660c5409585231eda187c2c98e828c431b3c30bcea90c41182e84b88cb0fe2231444a8ab3160e185c176823f263e18ac138c4f504e114de00380110ada02643ad9097119a223c3a18ea90c5a0df41bd85370c0e15b4999860a8a6f00442dc8467212e232c44f8b1d165a2d7c23c819316ba18ac29b462d8ada3aa42339097119a223c46288950c5a181c2b68743148e182a316cab3160e185c98f86d90025188668386d90aba1ad427884551d060bfc8fe461f8e1a13c431f823f155d185e559915f16091856558915f15f9183e14682af0d9e08b4682888d0db202948e8921a8abb341c51189148a6f16e4367855c845b0a3466a903f1d8e23d204cc01109fa08b404c8ea915f102662cf875700221b3c84b88cb0f16227c23390551d5236dc40484791b4a18ac00981a709b21b649c6917f0df2064c14a85c9013108b627e80110d9e425c46289091a3e1b0411685370c2a185c30f84112202183a30fd0971186202c7d9872b070a0bec26c9315064218ac1258c368c2f1b0431a8ab916ae17342bf90a08c2b1b3c5af8a21063a183e1468cc71d8e0e0451f88f48a6f347c3608536845b0044116851b8586146c303431d8c1e2f5a161c28d198e0c74161460f89b2233c3158c428c1703c428d460789fe13ea28dc4670e361c7474d8314845b00442dc90551a3e1b0484b88c5121218d428d9141045a15546d0917a845b16e42338d1f0d9e425c466888f22e208b45cf819301e2157663981a709f614bc14a89731c1626b2078c71b0c6218cc80880f107ea0652116d0971186202c46288170e5639b41c2835d05f6233c11683208a6f2e645658ba10b9a15fc536451ba12e2314484851a8133133404c89ac8a37347c3608b228a1b3db470b81a30fa913f62b6801089f714bc6f086d9257d136684b88c5102e39b41ae84d78db209dc78344b78da20bfc66a828d18e912c65828ac915fa355c56c448595e60dec5e142d986160b6223ec3d90a2d11e636d82f888b32b141bd8b7487ab0bb47874383899a1724872436582563df219cc4cd1bbd0c7e30e873485f31a3c68c42d98c66270215dc2fd1ba1064600f8190855f18c486f40ab89f602aa108c6c3042109e60618d428337262c0cd40998186026211ec5b1063d075e0f38f2a839303cc85f4191819a06420c1c60f039103c61c182c280d3032c4a7405b82323b2a012c2ed1009)))) (q (q (ReplayFast.packedGroup 6 0xd84614438f8b5a169c622899b18710d0e3a08eb1060a0e3c1a58f9b0685256e5888b6b0ada302c11f8725004a313a275ce3309d62a624acc591266d17d610485ad0be9103e73a840f1ee6195c78a49559816467c606494f843e037a305c7410c150d061c7834b06810b7e10082de88031b1492d422d8c4a1004146907f111a08b24a3c73306424adc80f47918ab21e42498c3851ac923de364927891cb1a7472848099012299c5c985591745174e1c285d323962082422c9311649209e47b815890430e1453f433d8ebe0cf2332c54f0a9613fc7fd463ba08244e2316c5550c750db673f912d0c850a0e5c985a91745065e5d691e5032e2b3494991e5032e2b340c98b79050618b45924283908a0db41e891e5032e2b345d484670d9e268c0a784cd05062eac7a584ff2572226a1b6d1e5032e2b342338491164a120c0c9862d16f1065e5d68ba908ce068427f8821268e378441385c907a2251c77488e5175618ac009873d032e0db490e419793463aec0cb801f0cc9208636087251042226444b88b91a2e0dec59282c316f1251e08a90e1175218ac5d5863d8c7a467a413d3471bc207ec2e484670d9e268c71a8827201224f45d484cd01fa037c7a58c8d175525162dc86cf018231ca410c5ad10422e8c2418b9a92871b141be890909af135c7e2492798ba1f2c62a49138ad63472484c37d0e8d23fe39391e691f34c3c478c62b26f118b61bc8bad0d8a2114478862d17521a64251925b175622bc3158801034e09dc153462d8da646bc1f991f70c5923c64d1823f17520d1443fc6d3230920862d088211745211636c86db1f3e2eaa410c5a30b4e2e4c566882102861f1a410c82109264a82410c5651a51207e20e873d140d20265338a6e8b1b175c2da858c8ffb129423888dc89671edc41a84b325823d6224dc04100ea4dac0758e9e82cb05ac24d81651b311fc663f8d970fe232d40b48c868fe3365c6368c6e8fc7391413147d199c231e40b5815f19251d36063834884df1b4c7e04265995a1d3466589d704de09940ad8c8a8f9b36f4659815d1bfd1f0e78b84b31e3d1eee9c88a428f634df455346298daa18a432647af8b9a406474647918faa405c74641578e82055a3c2c73113d918b6312862c8eff0fdc6b1477592d61daa01dc6250075065e2dc8467032d1d3e27891ef20d23f441e88d8a8e971894297473f8d8a1a4c36d873e8e8f1b1439fcfa124b51cde2f78e59233d132626084c88e6b18ac3d590f08e5b185c6c2434186821cfc66246ef9cbe053c1e884552499142e392850a8dbf1b3c8b543098c363c1a0abc30902ad1b762308e268d370f9c248468787ea028c49e4413988a16ac60543cf8d9e104c23283ce8cfb2644774465b8db643b231ed06f1dd118d66bd8edb168d18b63678de108ce1042310c9ad1e0d185e1f3835280db4dc403646158112021415c460b871e45922aec6cf08ca0f9c7134537826a14ba296c62b135a303a281c5c70146460226cc28b0a7d12760c5837488f3406c7f9444d8e3604d40c693468823462c35a435f88ca00e20c9c6210e36064a1a9c6cf0b8e4c4424884651b0903c634d80f0830716ec955818281e3004404c85c701e2029c85d8339010e33e46c04339864e0be62e390bb05f209d46c2432788ca0f9c318926285f304e409f867d026a46746c24275874e3a92078c09925263aa43a1909711961e2c44f863501e215548bd8a9b266609d435283271b36187490c865b07a20ce213ac0990aaa425c462862b1b0e107439e91970e4213fc30b85d31c6605641af854a81e31b3c84b88c31f66231444a80070132171c07886c904ea38cc1a984110c5a032404e84e91c16127490892e908ca0f4447e823d05f218f2208c09903261b24367909711863ecc4628873100222542e3915f08ae08fc1e88fc708221c34621855d186d0d4e3188633063b01cc71f427581e21b2484b88c31f6623144398801112a02642e382750c560d4c22b823f07a23f1c208870d089a27dc1bc8e710b520c72226c6cf17ae15743038bce86a71b2404c85c708ae08fc1e8841117220d4c5e244118d9e409c176931f099a1a1a1a9c37909b109d607886c90e86425c46288950c6a1a941a9827522be2f8436e8c4284eb1b24367909711961fc44628895000e02642e3902705da115c11f84cd04ea0f447e384a100de186c0518453089a43ac2964353a12e230c7d988c5112a0d4c76f8bc486a71b248af902708ae2e3c5e184cd07a20e148048a4481e31b3c84b88cd111e230c7d988cb113e23144308895000e02642e383531c6603c4315862d0326032404e84e91c16127490892e908ca0f4447e823d1aba455c17cc29518e903c60038099082203c458e82f916b903c604c85a918f6182c078819288232d3458c847916950d4e3679097119a223c461880b1f66232c44f88c510e6218404c81a10dbe0d4c31586150822140c58e841d0e7a17cc36c917f1a0e17248ea8b1a8a0718ac395853688231cac59685a90a06257c41083d10f9a375c59584ff20210d4e44a863506a62e7c20888cf230d0d4e36f863506a62da459188cf17c10d4e39586ef1642294458e8b150c3a25a44ac91ad0a060d4c40f83d1099a402430546ef88f22cc45ae8385056a4c545aa46df968e2c645948ea7070a173415a8b448d0f128436c808d24ba) (ReplayFast.packedGroup 6 0x3e4784866b199e3a640848f1b01c21f540b688c19376229e29c8f1c8fab017c42c88550f2e01e400180748cd7042478d8f2927a63c8c790866b27d91d2e0848f1b1e3e12a4070807d0faa384c03081eb0e951f5606580c901861f5474c80ff1b2a316a43bd3d31027109479047f382d637323eacf1f03c201f40848f1b095203843ea874b908249fc42a857509ba11bc239874a8fab017c6678101086632123c8cdcd0edb1ab478c474b8aa23c6238bc1ab1fda4a5237ec7671e251b4e3588f031d8a3b3a084c1090206328204ac0951d9d1ab60d081a51cce04647d146a3a08a0a7431ac6b11e05187e7328e668aef3d6c29fc6b11e3114de29a89ba881f333c74e89bb0a72103c78b448b9d32333c4dd81670fd237321f9d30324790a0e39286c1117d08363ed80ed0bda08520bdc4670d9e1d6c1c2848b0db2438c35c85c904ee407c85a835c82ab0554008828282ab08340bd815507e60a0c2cf931f20aa1b640c686870a6d083610682830aee11e694480f0841b0a0c1f9829904190a0e715847906960a0c2cf815520aa4bc429f817b0d9e119c0c68687026a3d14245447982aa38ac2cf905525e20fcc14c817b08f236122e1c2ed047e1fca29fc1551c5605ec97881930d4505561f982990b3e4a2429f8d0d02aa03c41068e3a8a7f1b3c5f943f3a51218d41f9817b0b3e170c0c4c467029e41541d984bf0dae351c29f86d708ce41240a780a7221a463467c8717031114fe357853e8767029c23386d70a5e1ae438d8287268e0ecc05945c382f618d41f9838f0b8605540788e3a87e7170c31a817b1a9e187c0c983f325122dc40788e470e961b6424542a1869e0a822e1c6350b8605ea31ac6350b3e1ab4978928901e22b3c65746a3978e16a45ec461f969e16a45b0418d831a141c9a346018d4645522bbcc230b5230fa293c3d122550fce59485a9165905ee94483f3193602640bd859f13e6475a245c7330eb60e143b588a711cd0fce8eb86d30b3e122c686817a8767171c0a787170b290e3e1c7808b07e612421c7c6d5068a46121c6cc811c7d08e697282b6815f1b4414693230a4e131430082b6801b02bc5f1929d001903061048790815f313c00680af071a1b5411c8b11071e0dec9448bab0e660e1406088e30eba1b6440e8f311c05030611c8b11001a02bc36a928917561b0c6058625018230e4492806b18890e363938f43185108e600680af0daa4a2451e83fd04da3da42018345061e193411c883c86db16846af40af86da02bc61c800d0da24a245d582fb25420e14622931511da223c47388610b9a2a943c483611852436c729815b0fa90db60578c39001a1b44625872525122eac17d8b1106f605e41b68c2909e21ccc1c290871032206c40e88a510f223bc30d822108aa28dc35a436d815e30e400692891756265c4928c44815f0034625872525122eac1b68c29132e311462786c1071a2c441bd80ae871b25741b6c00d0da2312c9448bab1336311462787f506da2c4400686d1147a15da1b6c6c10b520e14399872506f628ec98b88b906da41cc47386d9113220742e4835d21c609dc60588c106ed0db6477875d0ed61db42d786d90b92438c605426f8e660e144f140af8b5a249445f89d318710036627800d188a0ecc60584d516d60db4588808f04de16b455282ed04120f5462583f7071a249c86e80af0f5a314a1c6c2ed0d8a0df41c689dc87ab1c941ea43b39d5209be1b68b11001a31142d68b6b06fa30a43938c4f0d8a22e4428878b04de302c8f28c4f05da1b141be8c4b0fea08fc7f7861b128509be17686c509aa3a1c11786fd08aa2af43fa422591ae04c4104912e801b2a9430f8c4b1e5a30a45b5836d16221dcc1378c0b011e1b2c2d8872706fa04c400681751ab1003630f8c4b1e5a30a41b68b1102622dac3b983b304de302c04786cb05fe16c42b5837d147a44e4866837507221c2c43b8357044a1f2c7008813001a3f5c20c916290ef0e047968c290e4e4a245d5873324f90ece30f8c4b1e5a30a49448bab0e660db45888b6b17c60bec1c28aa50262256c61c83b302f221dc95d81632115256e3b986cd274921de0bc90291a124aea30fc95b06db2dac51e836d0c3e0de45f184eb8ad609cc68e84bd09d5190671784cd04e5187e1b68b6b25263d5c6058c290d961c9c2d7861f02561454625823f225a190230fd28906da4a4c55282230b821f1c0e88ce705e215ac3f844138b9a466c51190ee86db4a245d587330c3e104c6058c4516d628f41b68be306c230a486d887718961b344af8c390b7643e480d89291b09257e4af817522720e046af84d5189d257e2e68e1710e6222c0898c4e90ef0bfc2098c0b188a30a489690db10ee0e049458371187205d49354877a5122eac399858718721e942e48c4f09aa4c6a2c3c58726290db69448bab18161b2c1bc887718961c9411f88b911320d843fa836c90ef0e1439983610d9a18946148727117e238c40a86d90b020d7230fcc4516d64a245d5895f189e1b1430f8be306f22584393895c8c3f313c6229289175628f40c98e33187221dc30f91e518951f7647a823c8c3f1f7430f487785fe21dc475931507020d841b88c2902ea385a30fc23f0d8a1b3c44c878b08ae18fc20083d10c361b641ff861e92c31ccc1c289e320e630e42e484672589257e62285a912bb)) (q (ReplayFast.packedGroup 6 0x1840ee87171dc2373479180bd0f421e8c82b87e10ac620a473381a1069102f601f871902123c6c6f281810342069414e8e671e060d6c88c4003800603fc74c80951e2e14c42a18f1d02c6384a04ac0531e2a03dc6b0804702123c6c23d9099106e210c3cf87d48007014c78a803f02123c6c66780951e2e129c05e81210a6a452c78e833521023c4c0018d60817b014c78a81091e36333c04a8f17213220dc3cf80cb018e03244dd87871ac211ec47740958a62150c32a405382123c6c04a80bd094e129478b8f19084a14c42a18f1d1c26014c08d8ccf0caa034a08dc10101fe0eaa069c0cb0192030c0698e990f1a352a069cccf02123c6c2f680d30f261e643db87e1117a158c81b810b20f6399a069cccf1d3a14fc6b0405382123c6c04a84a71e2e150c70985311e3a03840298ccf0caa034c1e58e9920ae17b43ef8ea0812b00fc0848f1b012a085478e85310a6a3c5c709811b087a333c03c89e71d3219bc106411b887a00fc667853702ba373408d80590a3a087c0a34215812a00fc2aa8053199e08540b6865502d63a6419a8f651b99014e2aa803f0e321c7c061805306d2153c1e0888d060e40ea1b4c03f0e321c7c19a81210a864a5a10ac095007e042478d8ccf01a63a6424d8e13066a150c78b89e70fc208540ed8e6706d240ea10ac5ed01c2085224dc1091e36034c74c85ed01c2077488183cb81a63a640ee81091e36038445e800500e9034e01f80cb018e03243c38d611d3a1e4c3db80d31c2608362b18e67043e404a069c03f066a04848a540958186032c06480951d321e3431a40959e26081404a8ccf02020eaa04ac1df000635840848f1b01c200f403c80751e39000e0848f1b01c203dc07d80f9199e3c2474c81df00f23c7403a8003041901e629886e51e2d01d62f6816d21ea163a01fc1091e36038403c80951e3a034c66783cb1ac203e474c85ed02da126c01f80750b1e2754789449b8956129c2528f231e2e3c6429e854112d901d61e58d6100ea3c5402b80951e3a034c66780f91d3205b40848f1b0bda03ec784807901c200fc2c793b10f361bd437b885d1e463c8426e8e4b08de3e54331403f81a6333c01f8ece841b05b402f81df1d66083203ac0951e3a034c66783cb1ac203e474c816d02123c6c2f680fb1e1201d424d87990f361f8442e866b017a409226fc4a51e310f2e03c80c3019603241e58e990f1a034c62d43cb81a6333c01e80951e3a01e40848f1b0bda163c0b687950f321e6c3cf87e110ba37bc73383cb1e2a137c23784730ffd137e0848f1b01c2031c79f809309ba3734252876c8797034c66780951e3a00f42c7879b10ba1e543cf81091e3617b403c80c708f637943fe8f3f0f21084e3568dcc81a7025478e807902123c6c07080c701ee03fc6b08e990bda0f2c78a847b042606840d581a51b9a399c35686791e3215d425280d3221d084e07b8d6102123c6c1e58f1508f6084c78b80951e3a03fc74c85ed00f203846f287a30f4e1f8442e84dd017a44d40b185431c250f2e10984271e2d084e07b8d6101fe3a6404a8f1d00f2042478d80e10186137c78a8053124e11bc2398f1907860f2c79989590aea399c0d281db042605fc085811102ee151470942138bda1f143ed8212924f042478d84a701fe3a6404a8f1d00f23a1442c885720c2210c3cf87d5001210223eac0f71ac203fc74c8f3f1b9a038406380930faa06840d28575110319e473344df81fe3a6407b8d6102123c6c23d94191d0902560848f1b01c2025478b80bb1ac222040808f09124e3c5423d84471e421bdc26f4927887a2202477c0c3019603243c68f0902123c6c07088b505da137ea0c84de9103030c06580790192025478b88811d321e3462d4881999e04243728f1a90ef399c3ffd0711e311f5607080c71e7e024c72e87908dcb14d4369c8391c2501d607b8ccf1e2e038402080750f26042478d8577906a426229fc0fb1a950256298807980f23c7c0848f1b0bd60b0203ccf1f012a3c5c05d8d6100f20b0674c81c9820a18d203cc1c900fa01940848f1b095203840f082c100f2418c86088550dca41b426e8ccf08e6040478c86d31e110b060e481091e3612a43ea8ccf02023c241608f030a7e216483085768a7f042478d80e109ba11cc29f47d583c2042478d84a901c2032c372885911021374237847308f63c6478a8e9113a11b960378205018e1e5c74e817d09150b1e78c83bd08e650a20e4cf23058e3c2408081051d3201940848f1b03921b8446d88590dca103e83087fe8393333c01e8e9903c23c8c03e81091e3612a407081c900f2418c378879320c23c842c78f1d0876103a163c07d00ca042478d82e9058e1bd40e48e990c6b03fc62d40bb81f603dc62d40959e3e1f5404a8f190176358407d863481773c7c3ea80951e3202ec66781010c6b18d478440bb812a3c6431a8f09020a02ea31ac2c7058218d479140bb812a3c6405d81091e3612a407088770f261e6c43e885d226d23060d28e6690ef3a6401e806f118102560848f1b095221dc42c88570f2e210c3cf80951e1203ec08281011ac23a64667803d11833a742c788c0812b042478d88ef1ac211cc04a48ef85d203dc6a581091e36109475a8f1490ef042478d80e109ba11cc2388d611e2a03ec43b8f088fab042478d8f1f09521d2c6b080f701f6) (q (ReplayFast.packedGroup 6 0x333c077815d1b9a19cc6f6846f1e123b841628f2320c61bb48308280805b007478b84a700ca005c01f8e990342071c0df81cb1b9a399c087802d199e03bc0ae816b1c263c740f88061008a3c541db85351e3e02fc789840900fe20dc830884720c635240bf82bf1e4615ec3c384c51e3102fe1ce8c5a80c3079c29a8f1e808b01142e58c5a808b015c24a8ebf18b500b688b8016803b005c88b8017007e3a6400e8dcd209e071c3398003005a07c48a6402d999e046c32a401d999e05740b588a71c25005e00e8f15005a049466786550846358401f8e99008a07bc73381f51e3e3c5c0308f1903e63c4c07f80cd017603a405f8f131cce1ac400b8f02824b007478a8109800609aa030c473133901160168e1301fe007478a8d61007e3a640228f1d0caa333c21f8f21084e01841ce8f1280c33c5c0e780bb00c203a403e81e902123c7c4858f230ca2103c6a441099e2e03a42f380bf05ba0b1a05fc7671e45011601f8e99003a3c5407f802d1c2610f4667815d1b9a0e7428e8059008a35ac77e404581fe00fc74c83a9005a384c001801d1e2a10f4667815d1b9a0e7478981e900c235840748227034206f475e8e670222011478f84a9017e1e0478c86ab1e050116074807d000614c478b84a70f023c0c16a897f05363c8c78c82d320ce3d02016c03f1d3207c400e8f1502121fa46e6802d0a723c740b58043884e333a016cd61007e3a640f881090fd2373402182f11cce06a407f8159005a02ec0748f1700ca011439d8f18808b00fc74c81f10fd2373402182f11cce06a40ac810b006a007c019839d1e2607943c08f0305aa2124022410982ae00fc74c81f101fe0e7417e8cf081ff000c00e8f1504d6316a07cca9b0ea63bb2070ca9b1dd900766b0847b07a2133401f8e99003a038407f839d01f103fe01f8e990176333c02f847b073a03fc14c81810f4e217446e85e502121eb40f88655208e3c5c08dc42f1de50426179803f1d320ea414c81810f3a3c4c05d8219121e042416582d305623c8c3b28ebd121613140e08dcd1e3e3c644e58e6682133c4c074807d007e3a640018841025207a40f28f1f1c26399c261811f05e224046788305260103fe01f8e99073a3c4c05d8ccf00be03a403e800301fe06846f2879d10560bdc86e82bf05aa210409481e903ca3c7c75a8e131cce3c6408f82c905e103fe01f8e99073a3c4c05d8ccf00be11ec074807d000603fc42b885510860bdc15f8841025207a40f28f1f1d6a384c7338e691e3103fe46e85e520a503e678980870112022c9118e671e0612641ac89aa81c3316c00ecd6101a600740288ecf1b9a03847908639190a11ec023803f1d3202ec07c80ff1e2e20c421883e50a1e3c7207fc47b01d200fc74c87a110b2379426e81a1035217941668e6681f311ec02383b707c215dc41640e1888e10cc78e90811e2d02ee25584a91e46242c78f403f800600fc66780bb1c26056c83e8dcc81a7000c7f340bd9f123b3c781804d0c7208ac1f140bb807e333c00180bb1e42111c06940bb817600fc66780e1017a110c78d40e1807e333c00180d39e3a05a44548dcc817b03cc0fb8539087a14d478b8f151e3e1f0c84c85eb20c221649e988db09ba3c2437884711e460b7478c40bb807e333c05d8dcd02d23c7421e8f151cce37340d185351e3e110c2188f1b0f8603cc2f58101222e358205dc03f199e000c454403f86220bf401f404580fa0a5c35882991e4602441699066807f00fc6b0806f040a05b478e85371e3e07840b38dcd137603ac24590cf05e214e406680d91cce3c5c3e181a51cce3c7c0228f1500b2237c1da83c308123c6441b857b10861172022cf13007a01f402f80031cea20dc830879f20c60244162829905ee3c2201fc71d0e3201bc102816d1e3a14dc78f81e102ce37344dd811701d6017c02a803f03fa07dc7338539008a159c6a640458f863c5c03f8f1300aa02140d08045046a00e41da840920c2418c1628f09064e3e2a022cf171e061e049fc80152085000e00180bb1ac100fe17e848a8007000c78f81c91d32042478d85eb0952038405e84dd10ae1e7c01f8093008a3b3a01fc0d31b9a072474c803f018e06840d28880817b042478d847b017a3c52069c1091e36000c78f81c91d3217ac25480e1008606ac0808f15017a3e9c04940bd807e042478d80cb08de11cc4e88f18807f15d405e80d31cce00fc6b081a5058100fe001803f0e3e15d4069859d1cce02f406180f91d32068c6e680551ef5034e01f80bd03421d3205ec2c101a635840848f1b00063c7c254803f01c2031c10285eb03c203fc78980bd1c26040478a85d5110a1f9410789bb02c610f478e410188f63e9c6f240ff80063c7c0848f1b01a6358468580031e3e07840848f1b0bd601f425480e10fb61f9442e84dd0ece11cc7918f190d620b2c3a5884100ca3c5a069c1091e36000c78f84a901f23a642f581e11da6342a05ec1211f1902560888e1280a706ac1094003807e042478d80531e2a000c04a8ccf26d61e4c3cc879b106a1edc41587e110ba426478b85310a863c7470983cb0ac63c4c73392dd03d204946e680bd1d3219d42ba8591221e3c6205ec5ed206e1ff40d090ad1e31025600180531e2a00fc0848f1b01c2031c08080f701fe02547848d611d323c5c03e847b0a62150c78e8e130bda) (ReplayFast.packedGroup 6 0x1d474c8fe51c2605040948ccf0277109c2a54129801604a409d88131e2d05060f5800b0f6e21f42b185d51cce15d433a413b81de12a42f3885510d2138434e8560825303bc0f580010966442203ac0790b92035478a80750a96046e21284271de50446024800b19022304524407583c23c6c07984a900f23c742f380d51e2a000c4548ccf0222137423787fb1ac200f403a411181e6002c42c810f8f2e042610b8ece81ab01e478e8f1b0016000c08d8f1f0bce12a40848e9901aa384c4548ccf26d63b043cd81a110ba047c46e40d583c203cc25485e7001603542ea8575021e399c08885631bc61efc0d0885d023e1372087c00b0232043c08f819909ba07e442c8ee51e26415c1c48152821f06840e181011ac10356079800b1106221442d87e509ba035441441098006043c08d8f1f00f23c7478d81091c26179c1e880490016158c08587bf0cde3c5c43787990ac24dac66784331e424a0466b4109800607c445481088237046c74c90af0006046c74c81f51e3604266678109044d046e1e880790006046c70988a90a86112a08dc11b024b02f4667411b83ba3c6c03c8f1d01e6010403a40d58342047a03ccf1b0006035403c80c482173fdc84c407982163c5474c80f300164dac3cd885d0236047c03c8f1f0bd6191208fc00308de11ec3388d608237002c0858f1526d61e643f08e9901e606848a38d610386399c0ed820f0bd601e478f410b9d3203cc005843d0846333c78b810b0342046c70985351e3e07842f5820f0fc2279a08dc4231e2e10f441c8cce8217108c78b843d199e016474c8049028e045c36940d59e360124005800302363c5402c843d084610ec6678f17023e13440a38fe51e3e042c70980d51eb1047e79081cf1e36333c077800b0342071c6b08e9d0f2a1e7c7a08f190786361208dc11b215e333a08dc00b00064dac3c987b70212089c0f881ef007e384a084c00b0342071c084410f9cce06f41514109a28e358207fc5e91e92163a07ccfe51c2503b6005848f090e358400b8f1880db412c7ad40578016279c41c866f1d32158c33a8e66809303b42b38f1d00ae3c6c284800b1d52012478b806d028204ec869843f07d2333c4f3866f10da157c2f685e71d323c7c33981f5037a358473380170ac63c64709808b01f205c4413406d80ae159c07680491e2e3aa478e8f1b0a12002c00186711ac201b478a843f199e279c436855f0bda179c74c8f1f03ea089a036d099008e11ec03640499d523c6c284800b000610cc2128ccf1e2a354c869804126d6154433887951e322664417804881db159c02b8ea901da0fdc07f923b0ea61fd479040ff8ace015c754810901d903e6236933701b6255c3f4854a81db3c7478d800b1e2a114c6a984490aa23c642388a830bda179c74c8f1f03ea434c76a40c5a0fa333a05fc0bf26d22a8a05fc68d223902f6001907c80af015c05e8f191e2a0ee4284800b191e07346b0804708ee0f7c4168833106a1e6c7ad8e9d1e2e10b466740bd9d52018e001806080af3aa4001805700c312e427640578872333c754800308423c5c28e8f1d0a123c6402b8f1f097a13b202bc3bd00161ef400b8e99009f19cc6b0404987720f7a022c017199d00fe2b18e66802f442c74e400b807e3a640058ccf002e3c740b58dcd0caa00b60be8f64802f002c00b8f1b08823304790400b802e3c6c22180171e3600fc74c800b0c063c7c78e84391e2a11142168f211e2e444c41b882f215e37340248ece803b42bc74c400b807e3a6400590af1b99002e78e80171e3610e478a803f1d32000c095815f1c2607c47f58529003a1d842e3800b1e3234bc495400b9e3a002c6b0847717d21d44568401d802e3c6c21c812b007e3a6478e815f1c263fac78a800b1ac2075408f82f10c1603142ba84ff085a24ec78b8e651b863c62005c0171e3600fc74c801d038e3734016846f0912123c78c8f150772002c6678443085a3c7478b84ad1c6220b441a84088017005c78d802d09123c64249846f007e3a6400e81bf1cce071c6e6810f039606840ae816b1c263c7403085351c7a172c78f8f131e1212bc2bd82c501da002a016c03f1d3200740e38dcd005a333c0ae8e1302d63c7400b8f1b0a6a3c7c0f88085008a018c1ce86fd1e45011600b8f1b007e3a6400e81c71b9a00b4667816b1e3a11046a5402d805a00fc74c801d037e399c03f81c71b9a043c00b8f1b0006013c21c8443088a10b478a85291e3a3c8478b850f00ca0edc05e8f0909da03e425f86f31e4500b601f8e99003a071c6e680171e36182478e816b0059007600b8f1b007e3a640019117199e007411386091e3a05ac6e684e70ce5007688b8ccf00be005c78d8e971e2a00fc74c81d903de07d40f981f11cce3c7c7898e1300fe05746e68d510ce63c24237848901da0b1478c83b9095e44143c14017802e0074016d117199d007600e802d002e00fc74c8003008a089c30285bf1e3a19c43f94045803a005c01f8e9903e607c4709815d226637b46e6401d808a1794016801d1e2e129c00b803f1d32000c10e80bf199e03bc07f87cb23d211bc02b84dd27b23c5207fc003007e3a6400b802d008a087405f903d0566316a05fc61120164192022c017222e007478b803f1d32000c016822703e2384c0f78e6700fe07cc78981d91ff241642538065002e))))) (q (q (q (ReplayFast.packedGroup 6 0x10b40008f1709ce005478a83b700ca00146b081c31cce01fc02a8001000600f43be8f890bf23b3c7818f1f009a08ac88988370eee22a404a403d888a321200ac0051ac2071c74c81c31cce076c0d08001002a00f421c8cce807b179400580eb007900560028d61038e3a640e18e6703b6068400085e500163c6c079820f0fbe1e5c00a8109199d005678d803f1e2e129c0028d61038e3a6400085e5001606840798003002900fe02180051ac2071c74c81c31cce076c00085e50016068478d80f3007b083c08787de803b11bc24684df09b9001600081a10bca001478a801d199e00f474c803f1e36038c0058e9d02521e6478f87e11eed00fe01f8e67007a3a6400e8ccf000a3c540008049086a3c72024c08701c606842f2800b00063a743ca87990f3e1f841078e8903be3c7c78984bd12821ca4781891f1e1100fe01e808d000217048e2403d803a333c01e80051e2a0684000800b037a399c97b803f1e36013c23784730ad63c642a88f331fae458a01fc0e300be179400586031fb23c7c78c801703ae15ec78b82bf123212ec10d401d803a012478d8001000a3c5401f80030342179400584271e2e129c00ac0151152384a00ac1dd105200543ed4049800a10e478a403f81d200b621c8f1a800b001407180e5003a333a002c1a1000217940028f1d007e384c016844308623c6c78b84a7020100b60d085e50016333c8a38f1b0c123a640168828807f001478e80010342179400580030a6a3c7c4548ccf228e3c6c3048e9903c2083c016c7df0f2e3a72004ce670aaa011c00085e50016013c8a386851d3a11bc78d8f190f3212e43f08def1d32180c7b287411ae24bdc2a88548800b00042aa89388003002c0018001000a3c54004802d0342012423784891ac2011c0278ccf085a22a478b8e13007e024c3d0879d20ae12cc2b1861f1e3d00fe000800b005a0684024846f001212246b080051e2a011c0278ccf085a3c5c00188a91c2602dc0728e751d3220ec0de866f007d013e74e80e31c1901260008063001100b60048001000600b42448670805b000c0628d610002002425c80051e2a00b42158f17076e038c00580031d9e13b42379045047e38e2016c06f1de500260008003005a22a40048f1d08823bca004c04f1ac2012401680510012000c01688a9000a1554227804f1ac2333c78a81a1038e3a6476085431e3d014602a8fe4809f00247908003005a22a40028ccf1e2a3c641dc800b01c611dc71c86391d9d0026001802d1152333c78c8001001610ac78b80091e3200042158f17095a001478a8003005a22a4667804100be020c042804f0342071c0e18e991cce03ac2c78ec103b61e4c78f8841097a07fc15f80de809f01540248fe5005b3c640028f150002002c0018e13009e110421584451e3a3c5c6678041005a005c7ad8d61107620fc338866f0f3611bc2b1858f1ffe399c74c857503de049a027c04f00a23bca027ce131e32001478a800100163bcc2168f171eb620dc41d879f0cde158c733804f034206f40e18e991ac2011c0728f0a809f002c000842d1e2e3d6c41d866f0ac6399c0248c80805b001478a8041001606843428d61038e070c74c8e670f6a163a002c001001610e42108ccf1e2e0014709802d1e32005c7ad8d6110763a5c33781c3007d00b66678f1701da018a002c001000600142438060800b00042108f170872333c0058f19000a00b40e18008805b002c74b8009802e3582002c049022e01640a38003000210dc79081cf005a3a6473381db08423c5c78c84ad0872333c07584351e3a002c0d080051e3e12f40ff80df057e1ea2002c06d1d11000678d80791e3a00042f68e99005a035478a800b000a021404581cf1ac23c64790843f084a333c00b8f16800b384c78d80791e3a00042f68e99000a3c7c06a8f150016002478b8075087e333c02b89e70aea19bc2b18e670b223c647ff801708de013a03ace1300f23c740048f1b000217b42288e9880133c6c06a8f15000201e478e85ed1d3201d425380bb1e2e10942138d4a8003035478a8f1b001200b47098001094e129478b8f19084a109c04580bb1a95000600480751e2e00040f18e6702233fd41014075800a3c7c0fa80d51e2a016478d800b00060f042128427098e3c8466781cf01de037c15f931d1cce0464101828f0071000678d800b000200543c98075144e333a03ad0af0013035478a80791e3a3c6c00580031d3203cc004842711523c5c70984a703ba00543ed8ea0802b20d43db8409002a41e2004cf1b1d32035478a805900f23c746678075001204446b0400981e6000c338846f091a3c6425284dd10b2215c3cb88430b1e002422d4075999e3c6c74c80051e3e035478a80791e3a002c0d081291ac2070c73381db226a01d47928e12825303cc005803d1d3a1e543cc879f0fc2024c7a08def08de21da03ac1a1199e001478f80791e3a3c6c00581c31cce076c89a87e10a86279c78b400581aa3c5403c8f1d1e36000c03a81a1000a384c4548ccf027604a474c413b800a00b470941298bce002c74487df0fca1f84435885d13ce158446d8f170d3a204a002c07503423c6c25480791e3a179c06a8f15001607ac09d8ccf02521edc0a090791d3200143d9413b80f205242e480d502763c5203acf1b095201e478e85e70b92035478a80590092) (ReplayFast.packedGroup 6 0x29c417e810f06c229ca087c6c70b5e0f641b28314821729fc084d2890131040634b8a7c81ff1b6420040f9870a48ca079d25112450126979804881df1cbc47240ed904a0fca060c131018103ae2d7847c80db1dcc03640e98b4604da072c62f04a100a6374802881c738fc11b40d58ee6261a069c7550af10316067828e817f1a4c46c40bd8d8608ba05dc6c31efd02de1528ad081530ca45294095a3c646e2049c5af22a5021631586a680f30bf46c340758ace38b2037d10119d501b6063827880cb15641bb83d91139018e26a8da2802f2184439801680c30fac323405f8d8a235a02bd29f0ec642a202ac20519dd014e7158bd900a611e45e9401b9eba006a029cacf0c022f62022c0451649014637c90ed11621c0c46a404fa6a20ada026c3930761012e3288f78809323d41b74045847e2ea2021c62b0b0101060cb8b9a807b26b467b402d8e4a235c4d388670af90076142839106e5006e12580008033063423386cf1dce053c36f80a3026a147c14881a680131b04362800916921b04362872b1da2230c7d980192142156c86889710ada2d6c00e802d00362d4a016c687089a181a00ec6c10d8a43442b68b5b0e563b44466888f11863ecc46288610fa642842ad87570eb22ad40168131143e483a004c0110012007401e83530d8227bc01e83e71b0900f635f865e803b002400e87571bd223144308873002e171c360803d1406287402083d10a3204ac75283a70e5901062e386c1143a280c1a98275007f124423284d900e500f64628861014e1d5c49e8fb5076628546f0401789e21612004c017001200746f488c5118623343e988611f66223c01e802d8d861b0436287570eb215b40168afb185a04c42fa8209231e06ec02381810f4e20cc28983bb07c100b63958749232233a4099802d160500f63608de911863ecc46288610d862a4c3958e8d19d2012c2b68a97005b4d144ec8c94803b1b0400e40098d822a2c6088af1001200762b68cec80131cac76888cd111e1d0c4c2856d0011005e360801d002e0b0c34e8bc1192e00b415a83851f962e3200ec6c105861a7453c8c97003a0ad4016c55508b233b200ec3851f9629aa00bc7570ab600746f488c510c2144c3848016803b156c360812b02621a7416182b515ae0e147e58ac6802f156c80a88c510c21b043ab84ef002e0f4428c812b02621a741618de109f60ad456b85c90c560e148d98fcb1749005e277855b202a233444786c10eae005c098901109062c0a00bd0150d82233444788c50fa61d5c35f87591bc24d1c804893d202217e40ba808d03722c0a00ac74519f5002e7ae80008013002460c8479183d00265678c1e800b0d2c17e8d850c624962001d28917162a240018c1f05420d3c9708f5d0015000e0788acf1831000618b8001000a007478a80031c26045c0048f1b023e286c8908ccf007a464c6b0400980123c5c215842d1de5000e0048f17017a000c78d842b1de5000e05e8ccf00060464733801d1e2a002c3da936a800700b4733803f024a3a6400e8f15002a3c7400280010bca002c00180170f321f846f78d61010a0154338814701560d34188403f805a399c00580030ac619bc3cc80c5003a3c5400280010016000c9b58e9d1e36358430680a91f8619c2016c111005a3c7c00a8f1d00123c5c00e8f15000a00042f2800b1d320d5c2168ccf0082005c07f879910da157c2848ff5033a325c008402d800a3fd488c40178082163a004c0010012007450d4009800a00246b0805501f200540a48017000600140048d6101521b5c203801d1e2a0004005854b0bae177409385f91cce042c78d4009802a101c00280010bca002c0168f1b0012384c2a585d70bba180c33c8e990086399a004c0170002007404685bf00121b3c24f4017807e3c6400180050ce235840058017018900fe00180050ce235840168f1b080e00042f2800b0012384c01f87c30c063a6402192eb1ccd010e7928dee801300b478d80151e3a007478a80050002002c8908ccf1d3a1e4c41a91131e3e180c0ff8e691d32014c004403f802a3c7400e8f15000217940058e75007e20ea016c01d1e2a001400085e5094e047c074941909b90076002800b02363c5c00e8f1b1d2e35840218f19008a00740164043803a3c6c21c8ccf0786121c0028e971ac201640058e9d0f3221b40218509080a10dc8aa4043802a3c7400085e50016157a00ec11b1e2e00140058003003a21643cb939d1e32010c6b08e9d0189010e2468670803b046c78b80151e3a129c00085e5001602f466780ef003a13746b0846f1d3a1e6401fc86d0022158201ec00b1d3a1e6c42e87990fc2038c00280010bca137425484ab094a3c7c7918f19215a022c3518e671e1237bc05d8e98803b001474b8f1b000619c400085e501de007200ac03f1e3600f40018001000a41f466785310aca3c7c25480151d163c5201fc429007b3c5c001800120fa333c0058573007a3c6c30484350bfa110474c8f150f863c8407586591bea02fa01ec00320fa333c25380151e2a10ec7794015800a00042f2800b023e4dac86c88dc800b00042f2800b034200146b08055038e070c74c8e6703b6005478a803d1e3603cc10787df0f2e4dac0698cce807b005478a80051ac2071c74c81c31cce076c00081a10bca002c01e8ccf008203ac4db820e807b)) (q (ReplayFast.packedGroup 6 0x20411f8a4f004a2a9a041c083251229ba041c0f1001a0c6404181018db223e2041c08310421ccc0778aa3154e1a640358a870d8e040407c894911ce1ec43b98a1d2546167c7c98a4e81e303bc55180830d1e18749448a6f1042092c3c28aa681df01ac5438083020203bc53186cb06f22a9c313800d23861a4c200878b11fe485454840ef8106040466f9289001a29bc09d8aa680d7020c0808aa700d62a8c8d7800d251204ec537406b80d6293c55387250d3203bc53182ed047e128c006862b0ada03c44a140ef954e1b04392806b149e020c080892f0dae4a2453789cd152a266c078931703224452035d28906c22a443938aa701060404077806b235e0e3c078800d2386298c34983790e8d03be53780ef152a020c410836115221c9c553810115461b0434c818914c608fc1bc8f610c5605ec0d1418994de03bc54a85c7031103be041810105f62084399836115221c9c55385750b4613c42b686cf153a42ac98a8fa911ce186c43980e908aa479435a8aa30db21b0434c89f7129238545314083a53a03bc041856d01e1020e17f8ff501062a8c553929d14c6128c00680ef00521b3c315823f05da1a64392892f1286293c2e39251125208f403784e90ab9068e17684d70e8d03c68b0836102a903be0418aa314c608fc55382ed0e4a2a1c4028081149d020e041929d14c5020e3138aa705da020c17f892f001a470c34986fb115a3ecc7c0838119620dc414a831512ea046441e4083954e24bc36286c314c608b45434017802e1bbc4458dba8103298c11f8a870d9602047ab8a9107b22a9c17686990c81020653180830ace390c1e8808081072a1c54883d9010308fc54386cb154e1ec417686991c5d01fe36784610d421ad2013c1a30102009c03f8ed10e56009a03fc07f034602060138479145501fe94488c50106009c07888170346265403f80ef137d01fe03f808118cd03be4618fb3051a009c3978cc707021dac12f86d9261e06b2041c02701e2020c567896e8107009c07888c5102e231c03f8083159e265407792bb00221b6436d89bf0ada06b417f8a171f3e47f450041a3959e009a0c6c2ff051a1b447268cd50b160e0451b86b883071c948bb409b8b924b1203ec09b0142021435a86bb051625fc0c1405f86020c52013c027025e017c4a8802700fa25ec2b689e5031a1b3452083d51461063603e897b004e15b44f286cb00be25442d9837d00fe020c635899b0b7a28444fc82210e4e3f3a03ec05f004e265c36889f900fa206c0c689cf0f7237e20c6c05f12a201fc040837b06c60bec94489a080fb009c3b9807f010621e411093a5142101ee81f86d1051a183a02fc05f12f6009c28a8a310d9201f4040823f14820bb434c82a910063d5c2b6889713f208ec4f2405fa546009e715892d00be009c7158a110b4201fc041807d1c8221ec3ec807b13f201d41b0897b12a20df410481b680f7009c02f8e2b142201fc0418e4110f223b443a88630b9a168403e872709e2156428985470256056c0b38fcb13424c5476187330702273c3b48cb122721b649a882f100f60c6c12588a5268606b203dcd37222e322a02fce2b1449009e71581a312a22894041807d031a27942d58a411baa213c429880f116e009c518836113f21c9c03d897b0492017c05e89cf0d1209540d9407b8806337c94e834b035a273c49889a0804f28940c689e5010601f40d189511482375442988b700f61a6405e802712f506360d1895100f606340c98687026a14bc0d382e11952226c00c41a3944a01ec04180810342068c4bd81a514824794518869908ce06440d686a5128a1b6c7aa86af1f4906960d1897b034a01fc041807d13ca29046ea884b102a06ac5188403253a0d2c4e789a106f6421a0d5c08300fa375442988b710a216b439286991172102c1bd86d90db6273c67b81ac834b06944f286c31481069652086c123ca28c20d1c1a30d8a29020d1c37d0b5a01fc03e81a313f21c9c3ae87d9037204c449641a38b5a01fc03e85b7125a08240db87d90eba1c949d58a30833f473c18a419d883a3eea0b8c5c70d9e389c25080a302e1066627389fc832f1b6c1264181997a1b548df803882ff31f43e6417d8fea459a09ec13b189901d603a83f907d204f438988bb027a1c4c1b0807507f20fa475485230da246fa03ac17d1d5204f403a8d7d1436159c51a82f51e861a9483e8db3089d05f664787631cb6434c7548d7d0ace354c15e8611039a112c20a8523006e1b44319828b02d905c6045835e82db1adc6cf86ba827b3f2c27b92d905fa067c368813d010905ae213843d265103961fd83eb060e107434f862301ca32620b2c165182d05a630e868f0a35059654a8559185d058e65b8cec8207058c01083011fce0c540648103269e096464e873d083a263c694866482c7095c12980c920fa057603c831482af23d41b84153a6a2457415b414786ee1c34075414182a2456c4ef413b870a097a09bc121232d013686e804c82670e0412f4129870a1ce2093c3e7079d0496893936126c5047e34b800c8217046c0b2810b02be3f3208dc9031b8a31c2088c61d0125042e0b28dae80bf0de402f403b8c4a08e401d4101821615bc080410f8e4a432a085ca350203040453c8acf14fd0406080810b14fe03c4486832706963612080c10b14fe040484b88c501e2) (q (ReplayFast.packedGroup 6 0x2fe41ec85af070a0bec39986c71426002409587cf1efa2034473832109ea1daa037c02f17f200fc61a86c70a120e1417d873300121c6438e92a1185e059426a8d251292203403c86d90642090c33f4061805e2fe401f8c350d8e0212027cbd1009e224c405893125122e6a027c03f186a1a3c0178bf900122624027403f9426002401f8c3b00c22f4466f9289001a04ec5cd4061868a09b436a82ff1fea337c7a38289243e02a40a9403f8012145461d8b59007e2f441bc802f17f230bc905807b00121c9c027c361182d00fe31286cd005e284c01f8295009e018432383fb1235013e017803f052a30ec00686db16b2284c0048121115a3ecc8be83811ade25d201fc6250d9a0454701816d00c24dfc658402f987600bc8f28c34805f002401f8bd1009e1d7c017808d07fe01cc037408d89c61b72039c03f17a2013c3af8009005e0ffc50988f4805f0fd4017889507a23ba40068a13007e2f441f3888d001208f40398b59011a0a54373408d8c56013c3af80090b8e4c241ba90e10316123447e82d90cda4a1c1cf80b8810b4a1c321403f807e2d64039c6cf0012171c509910d05f2451430b403f8d9e00bc40088950d82284c00489f706f23f4c943823f05da128c1538457055a003413b83d1011a4c241ff8fe3135a055410c8143016900be94388af0d82284c0048073005e1b5c72f84cd0df20264143803f0d0100be5ac802f17a20de403986c10e4a002411f84a3001a15b431581a321a60552039c02f17a20f440398277010a2d641bc823f08ae49cc1534085915e039c5098009029e119417c4073915e1b04004807316b2029c36b82b905d2026437d4073915e1b3c0a2402f915e284c004804f0ebe00bc07a80a3091a01cc15790e1111a127404240739426002414a8e3f07ce01ca07ac02f01ce013c3af80090b8e284c46880f5126e05bc149810901bd05be027875f001200bc073893711a203d42328a1307ea28ba07ac41b16b2013c3af800901ea0a540a2c09911ed03d6806821f0316263481840e787a21b042668fd90df231a436c8013001900be00486c113262d64073829501ea1b6436d833f001a00a401784cd24bd042610c91bc805f013c3af8a1300120cf481588f5005d03d6027875f1426002437c84cd067a40ac71380a308ca11843ee40e7809e1d7c5098009055e026437c84cd067a40ac71380a308c228ba04cc6d90db60622027d1690011010e36086c516a500b636c8042804f0f646bb80ea801338ac0138009009e30d45808725005a48240738bf90d8e22e4411889910c603d403a8c17250e026403540f58012039c5fc8027186a2c045ac83d51875039e004802d2412009c61a8725009e039c5ac86c9047e05a4006862b250e068c61d40e78012009c61a80e7053211bc004802d241230bc0138c35141a2c040278075182e01ac392875d0fb2208c431880f0f8208242ac8131036a4cf499d832f02e605bc19d81bb03d60f741eb871109e622d43d0879d20ae06943e289b3048a06141c28320805b002407a802d1e223aa480240f58012009c61a80e78d8230ea016c009005a039c5ac82ed187503c63b981be81cf013c004806b004e30d43928b01250e208c44b88630ada2fe404c8997182d02660988146805b00240138c35009e02642b68bf9250e30ec141810f102a22bc37d86d90db6003467b8997261e2f4460b827707b20d74016834b173502660048027186a2d6411f8725160220142b68bf8804f03c436a802704fa039c48e83ef028a0602013c601004e002461d4027a3ca02640788009009e337c084860122aa2c045068c1717f200343448a3b0e4e1cc436d865b115e43bc471840b0df612a407a81ed05d6009a084c6c30c022fe2078c009009e18045ac8c3b242a401460b87270e7e189c00640999d022f9c2d98aec8013042456780990e561c8c0278afb1da21a74463833717ea15b472a8d1f1d52002204ccacf1865013e07881dd05fe38ac0ed837d013230d45a983410da2331c1468ff5239e39341c083970732013c89d91a9222e2a4c1328cad0fe21a2422090fd02fe1bd46194099813238ac0ee81db06fa2d6417f819e813307747fa834b013107760ed837b03ba38ac5e841dd83b60dec07881091795076e0788afb1c56042458040f181e22b3c0ed837b0c022c020edc60117a103c694e81df19562b0c56781dd1602076c12580f083bf4a741be81df159e2d620efc74306fa38ac5ac41dd83ba0df41508b5883bb0a8458041db96aa0df457e41d991e24c220ebd191152d07569a89308823f1a2c08f41cf88f233b200bc559002d07361f5867a839716ec36b80a708c60f9c24f41c9851a071e17f8cb106ea070e1c081752129005e2e6801680bf017c12940898112022c87041c18616428a092c743269a04943488557187d06fe82880d4837b173464641b78d8635120d9c5bf1a7503960728646804f009c93f41ad804e1de20d5c0270ff1069e0138840834b009c3bd41058ebe0b941d790dd020a43da0c8c03705fa259a0a8c25b02a208c47104189a61200320bdcb0f188224945ef41218d261002031cc2d00c62fd2078c34f0542002a077c32b02424522041cc3d04962e72040c733216501ee26a86c312ea45541e8868912222ccc876403d851a18ac01e807b254901ae0358a8701de2a8c392808314c6) (ReplayFast.packedGroup 6 0x256567928908f223e436c80950d3a00443dc909711863ecc04d932f22fe341c2e4800908ce29a204dc0950d3a425c4618fb30e564a2420e873d00220234315876b1f761b647248252812b2b3c23c9289083a1cf400887b91d5218ac61f809118463eec2ab93510a223eda048cbdd070a2e9a047c62b26a2094c37583be811b18ac04480c901b20a1c310408583ae000a03ec5571bd2233444788c510e6218428640738b92018e470800880c3167c635815480bb36e4004405787ce12441e680230321015614584b480931654004403f8ad6470201bcea9002100ae0aa8d45024a40ba00cc02b001200645ef806b006e2c3c2d3837b02f200fc2b5928917521ccc1c282fb26be206440d880f0fae24c419181af001a0524612841d0a96172402e403f803200ac004803702f6018201bc02b006e01241304037805600241b08c250b46387400c8bdf007e0d2c5d48733070a00dc3b9856b2546088c0cc8b671f620de4839403780322f7c17d83850e6600ac0048c250b46310404a8036807f00ac0048361184a168c00c8bdf146600fc62080951b0a140431892d917521ccc1c282fb006f1e24731815b006d00fe2b58938806f4084729402b80c200645ef802b027a0032015c01917be0bec1c2873309fe01cc587873d083a36e40358c41238e082401585c923be34842a98555184a05240988811064500ae39987891cc600760a491aa80370c6400d4019803a023400c401b8036003200ec01900e600dc620806b00aa018c03a802a803301ac519803f09d60d8462080950032007402b403f80d62c3c01f808500f90236039803e810b1ee49518df880fb002462080c100ea309201fce3f189a2d9c8638b0f06fa0bfc035812b00fa00247b785a704ee0214754803f1c3a1f9c620873f0d9e453c83a800c810b2d9c62682ed218e2c3c1be8c0707da023c1558c5518ae0e5c86e819b227101f66268b67218e2c3c1be806b006e31048e38209003213e42db8ea90162301c04784d5053e06ec7fc81070fb231643ae405580e637e201bca3300aa13e43b985b51c6e06c42b885d9006e176c10e80d4806f00dc06480c480ab01ac0398b0f184a04c42d88e1d00c601f45b3837d0eba1f6497b856b02ea01542c6407d8b6a4d6a039c07306c201f46208019154501f6111856b0b1901ce2dd8073143901ee3fa82bb126901ce0398a3300f60bcc17a894c80e701cc3af807c80e701cc95183611882313460384d50b560d2c1cd8ba900d643e4399809517be0e1409d931b025a003203eca331b0a00d4282846b257201f203dc75f057901ce519806f814e4e8436b806f074a0af2037c1cb1b09018e64182c30fd5013e0ba827719f22412024c5c9122500665b3804f00322c3c641803f984a04c4104837d0bca02542d48e1d018201a43ae80090b921f648f08f90803300fc00c8bde807f013c2f28049007d0066641804f0bca025461285a91c3a2d9c1a883790d9e006400482610e9d006661285a91c3a179404a8a3308ce026c83484cd0031013e7d88c07184a16a470e8b67009e2c3c047837d0449013e0278e1d1f62018c5ef8c250b522d9c2e485e504c216ec6528175211a01869448ba8809f3ec460385e5012a30942d48e1d16ce01a4587804f001201841bc804917bd013e5b38e1d184a16a42f280951f6201a45878c07009e2f7c1bc8211189901a61be921280c717942e487a504c1018627885a908e901262f28095184a28cc0308c07009204ac0714061989a1734089888b111221cc7d98cab24722ea40ba9255203d015e6268c0709aa17940aa8c2500ae002413084f11a7e1cdc22a800d0c5608ca02bca33031e16ec146837300ae01a447a404f831e28cc80d81c1063901262f2809502aa309451986cf22d2064c00487af099a3fd42ae8503073608f200ed1690b8e28cc02480a7001204240c7801d215227a406f83a108be0fc2015c5e5012a2c3c10484ff0bca055470e82c31bc22f7c2e4802a809317940aa8c250182005c58740478b423efc90b85f080870a4c024403f8326002201ec5b9001100be36680ed03a900b62068194801338ac0178479005e2b3c004802d0ee6170401790bb002100b6619802d1796002401e8b53185a280c017872b00861a7498f82ed0db21b6c3b88c31099a13543158bf51e0e45a4367833f0a063fd414a8d68807b00b45e58a03005e1cac0048c331da21a7446588c3113e3ecc65586d1051a2e5c94f803d04f612dc4c18c30805b30cc616802f0e563b444618fb3268a232c3c588c5109a1a74016829913fe00240d086d1007e2fd473c82d109aa102c05d92190db21b841778c310f92115424088ab008e02441e8879d21a6069c60885d10aae47ca01fca0306720022016c02f0e561c8c0048b5306f230cc76880430d3a4c7c17688c511221b6c031815518621b3c65f8b97212e231440b8e6d005a0d72017c02f001200fc9058f57251d00fe0278b5900c22f441bc803f186a08fc0178bf90d8e1c9461d928705da060c7f889dd100e11ec156406180120bfc0308d89182d018601f8c35005e2fe41ec804f16b208fc030804f007e30d4017800917f22d645098895115e13ac6178c3b250e02f2027c04f23320022027c04f00ea305a027cbd125122e6c027800d007e30d461d928700e60c54368806e80e700fc61a9287005e)))) (q (q (ReplayFast.packedGroup 6 0x1ac09880ed00aa03f4006813b00b6018207ec12f003e04ac7e5805501fa0e041c28cc700c103f6095801f025e3f2c02a873319be00643dc80f5033a03b43b98a1d039603f447481010ed503f61ec8897101e218c8ab8ce90e1e0c8c0af806a803f244c095856b04461dcc0fc83b10f8e34a411185c103a207ec3b9861925421df400f80fd1a82245c11441f98f8e34a407e87730b82088c30c81d103f64a8c6a088f509ce36a44e241f78d3200620fac4b92249016671f805912e907ce01e81e903d907c62ba85e283df15d481940098b2e00220f6c599001107ae2cd800883d3119c00441e788d200220f2c46b0011078e231800883c3162c00441df8bbe00220eec5e10011076e2eb8008831f063c00441d78a0a00220eac5070011073e2dd8008839716d400441bf89fe0022013c6c7004d054617181508377440427540438192010a017c02f1e0101b6065806c836f1b047174193a44617120b9c6930b85049e318812682c7037482440e58daa03946d340ab9336002202dc00d026602ba016c17302c6016c24180090b4e053c2b280ab04e200b202dc02d02c636e40c9402d82e6058c0db819309f21dfc0068019036e064c0b981630b3e06ec02d84f9037e0e0465185711ac614841f4888d0059016e0db81bb003205cc0c984f9001a058c2b891311ac60f4431e8c690b92133402d8dc0837f46ec33e41bb81da16cc08941b79d5205ca0c2c7c9001905ce0b18173090606120b1c1631d5205520dac0d5070a020a0d8cf3d1e6e15ec73541af8b9a0d1a094c1250252029200dc0c100d50016002801a8033001400c4099800a0262020c005008101ae002806a808b001402241a5800a2112006c005001906860028954833f00143dd419d800a45ca0cdc00517f906560029202832700147884191800a304a0c6c0051ee1062600287ea830b00148024181800a320a0bfc00521d105ee00287f682e70014807416f800a3ec20b6c00506590596002939082c70014900414f800a254a0a2c00512f1050e00289fa827b0014521412d800a2fc2092c005170d04560028b42822700146064109800a3002083c00513c103d60028aea81e3001458440ed800a2c4a073c005157503560028b92818b00145a740bb800a2db205cc00516c102d6002897c8163001462340a9800a2e8a052c005177502460028b34811300145f24085800a2de2041c005178d01f60028b2480df00145d64061800a2b7202ac0051599011e0028af6806f0014615402b90e23ecc8d0901e802300141e883d9003218a41a28f4680174aac0044005959e00142f2800b08f200440b1814319d9004601b80890e861fd484b88c31f66001402a800b08f200440048cd31a0e465401586db09aa30847548c028057308c65f8090802300ac36890b90022002a01bc02b0da242e4002800b0aae00dc004801180de004201bcde9119a223c462887310c2001401b876100163db42e684f10256011a002c0550016022423c84fd187a286402988cf000a2e7201bc02b00164e84008402b959e4a2423c802b174e00ac567808908f231240158acf00aa11e44678bdc805700ac567928900aa022423c824116c500ae04492890e563b444618fb30d3a015423c8acf00161b141768771099a43145ed8ba506f23b0c01b85c9129600aa02acacf00aa002c0089169074a3fd202ac0890e861a943fa92890016440417f801106220d8418a91690ada05040e7825d07363b34051400ba512002a01fc419007d010e06e804280172b3c0548075015201f47a988c31f66002c04180550586004202ac0a900fa3d4c4618fb30016020c2f2869500c21b4485c847900aa02944b98ced1bc20ad42e491b30121018603e80850016179405486d100c23d4c465878b0d2a1cac23c80b1119e0dec5c08f83036e2e9a058cbdd1c0a2ed2042c479158e233c56b408388f200247cc85cd070246cc6638090801701f40548479001602140588b0280173d4c4618fb30da2022439584791336020c5ce800b119e014c663818d1251021639584790012021405480b18f72004203ec0a90da202243958479161601f461e899b1c4600246109191153d01f605480750bca11e40448ba5161602a43a18c21269a37a4466888f08f2022403e80090162300c624808908f213542fa8a9e8163022423c874305862f6c3fa83548153022449984fd00223aa40aa80890e5611e43a180a916c636b49a69235189102a623c84fd01522d6c8628c3e815311e427e9097119a223c0088ea919da02a40588ab5218a2c32058c57f130a01ca054c47914ba43145504095a2961fc2044c011015200a4367862b0112025439e841d0be61bac05884e70b7e15ac07840b181521b3c04a873d159e11e4944841d0be61b6475480b1016a155c82e932f21f902d623c8c23263e2d22058c0a90d9e025439e8acf251210742f986d91bd2230c7d9847919b63edc2e4932f11c2341c00440a9a51218ac17f80a901360dd489c935107021cf40ce409b8c560224014809b01be226c367914305fe1cf420e91970e4213fc0cd85c72056028c0ac89290cca49bc21d868281534a2436782ff013600a43158089012a031c8668d7912ee0a549a8804d0ec21b9c9a083f5070e1ac424f40a38d9e140c2ae823c813718ac04480c901b20a4c31040958c564e8c04a84b10021) (q (ReplayFast.packedGroup 6 0x27617f81bb0c561cf439081bf0132042409281c70d524de204cc2ff0c561cf439081bf09de46dc00c83d922020bfc0dd80151c7e35fc09581c101d605d4432885f113221c470b86e30161019600c800d0fea187403284a30161022e65583610ec6022c00740938376006400a81090226417c09285cd094600ac00688ad01fe0762045c1cf09e21d8c17f801924a238fc09581c503820dc483a8381001a1fd4088809280ff1b6c006405b8b4646d2025c039052a344435d84c5224900a60c7812903820bfc9798d7e802b06ec02584cd2332016c0148015018a32ac03e80b9016a05b42e380a303860002025d199017200a402d85cd002a0554062804b022a171c0008175247221cc44588d30bdd012e8cc805b005200540aa80c50172012c00c80bb26661734927873707a2048a025d199017200a42e68015018a05541ec804a80b700a48cc80b90b9a466400a80290d9e04540b686cd003203141ec81550172012e999924e8053466400586cd0032005406286cf022a0f640e7816d0d7e063c0aa8cab00fa06fc00481eb0b921154355847f06e616244254015a33202ec655807d1b26064c099800c801f00dc00a800d2542003a00ad2a1002a115431582ff0016000c2e6803719560354399873d083a1c84277891510f223b43b486d9040e026200ad1990c56002c00185cd006e031435a86d919560354399876911d61e2c47b84011a660062007c003001617348cc80c50db6467c475878b0241002e0c7800a800347748cc8141038242e43b2800f0196005404581d10ede24fc014825b05fe0dc4494802900d6433c000871500b601fc208854b23ca10ec21e87f502c1000603590cf023a00a400680db013a1c8417384190002012c0b58496813b04d401c8177078a01fa045c765002a036c8ee83a106e2164c38f87190e3a016c87f86b4802b036c06591dd2332118426084c3127e0e841b885931d5d003e8ee91990282070400590b9025e074c3b7808b1a02003c063809d01ee449431883c90786112c17f837106ea24a435890750a7600340a8806b0003344c00080150cae33cc714400f8382003c0568157061a05c2045c00b011638cc0f8408b828242e409781d10ede074c8ee81c10116031c07d80f7227224a408e81411df60d9c3b781d1038242e4061811700d641d4006911b192205446898715000215343298160818705dc09a8c910d6a19a433b8d4a811742e40a08e3301bd002e0e7800b0116030c06680cf01a203bc950892082871f8c035400b839e1d940a0800b03ce03bc0f584cb23d50506149837506e61c749c0400b839e04a40e0812f03a607443b78907111a00e41ba800b03aa045c16f81eb00d603dc35992b50a660e6c13f412f8432253a094c1d703ca07aa091c647001903f60ee81df124103be0c781cf03d902be34c80e0812b00c43668625192247944ba83eb224a02aa03cd155086e25d201dc0310daa02ac03c803a8127044c12f812480f31394065803103661b549518773143a189403c864d1b7e1fec1ab899f0746100a03cc4c30821016e06d80cb01a2132201dc031036600ec6c79125006a008c0e6403b8daa31dc01d40318ada00643fa803100b6044c006861d0e621b6c76e917d070202bc944812880b700c44cb80190fea00c43b9805b0396287202dc00d0c3a007c03c800d006e1cc436d8edd22fa016c94481b480b70d0c02d80d480f313c40494031803200340188079047e1b6c05d40318fea062400c800d25121cc40188095094601f204ac00d0c3a1dcc93688a1113e228c44a88eb116205cc08a83770df21da41c180c48063187405d806f0062457a03cc00d0fea00640c48e7f1126202c35286db251201e40378657000a24c404481411db101e605d831f00dd01363b9821d0099007e2b58079025e01ac095801f012a4cd42a5831307320d5c21687f0812b007c1c08079025e3eac07e812b1f9603540fe81590246477c006825f006d007e03c812f1f5603f4095801f012a050c077831482874cd418a40959f9607e406a401f80f204bc7d580fd0256007c7e580d50e66011c3b9819906ae184c1d8812d099a072c17480371c7e1b0c04181b502762734691800d1c3a1b6434f8d2680f3056c2fd8773025e3eac0af83b101fa16fc2fb876302563f2c174812d0b9200dc3618079001a1a4c459407980d6050c3158e1f25ca177403c919727fe02520afcfab025e03f40ad85f702563f2c06a8381006e097c0ae800c82b7172407e8fab025e007c0958fcb01aa011c0168c6b0d7e056c1c0815f01060dec0ed8179210e3cd440e870482bf056c100812f1f5603f409581430ee64b8c1c883990ad647b20adc12f1f56007c07e804702be23cc0ad837b0105057e0958e3f0ee604bc7d5801f076217fc10e812b1f9601ac07e8047036a07ec3e89117062a33346c1815f1a7206a46f941fb825e3eac07e812b1f96035404182fb036a0b3a0adc12f1f5603f40958fcb01aa056c2ff83a303f30c4c03c800482b703f4095812f1f56007c7e58c6b11e61afc2e4806b005a035404181b503f20bec3c4815b18bd07e60da927481fb03f4393812f003e04ac7e5806b0262015407388f302f6018407682fb070a1ccc01686c510461cfc839880f001a17241918149066104de17881370c750676199800c81fb04bc00f812b1f96) (ReplayFast.packedGroup 6 0x1ac00b802700263612013c1e30d35004e49483a7074a0132004c009253a002a004c0590162055401380370e4e00a4044801301da1d7444888bf103a222c4388485007a00240ba908700ed002605881bf0012172403580e12059004e044805902aa009c01b872700521d7440e8013014e4e8402b806f06ba013c8434057827a0d2c02b8d848027022405d80370e4e00a402c81550162009c2e3801300ef4a24037401385f60e14399826f211a004c0ba807680b315b4013402b99be00ea013d289004e00dc08985af0e4e00a43ae878f00de00ac66f929d01260032015c06f0e6600dc08985af0e4e00a446b8867004e1b4401580b1117e21c400c8191011618ac39e88f908261b640df88e30e420e1417f80888057044c01b801f007602ac66f84f100b1009e05d80370e4e00a408985af0eba1e3c0138627001a4a240378931011200040154027806e1c9c01481130b5e235c43388b9113200640c8823f0c86142c013801f015d024e49880888103169402e407f832a1a4c8d7800c80ef07a436781f303d61c6c20840518e66010c03f88e280871ccc45f88e3102a1b64021835c80271b3c0f4862b00261aec36c82770ee9010e13b89b08053010c0c6928900a21afc0558043031201dc01b80e112ea0624037819f0eae0f441f583fb253a00a4072800d126220344309269075901460218077006e062494e802919be00ec4ba928900a20f4403780e1070a161a021d1e500ee1afc3ac9289033e0604037804322861ccc8f2818100ee00dc00c80b10b9a07240448ec311ce03840694043807a06fc0f481eb02ea018c14381630d721c7436c804301020222031c06303b6077401e889b03d2018c04f80fc80ef1b0400c91e500ee024c2f286c3016d01de03b80930d8200640b286c3013204b404b85cd01360f44674885f1f6603940d0409b8d8225d400c409780ee1b0400c862504ce1b0c04c8077012e1b0400c8165253a00a48aa81bf01ca0034212813b087624ec092409780ee1b0400c862502ca1afc0df81df03ba026c0f2890f21aa0a2c14380df25b2025c32583ad0c9236fc7a3802f0f0e045c0a1409b80ee1b0400c862502ca1afc072841081331b048f2801880ef1b0403b8018812b17242e680628127024c360801919be479401d805081271b1435f818d228602e203ac12903d6075401c407383de074a034d15500310166075801880a302c43618108809b193c15e400b80020194005802b0686003417f8051009a128c1be801900aa016412f8381071a0dc2026c065001600ac006834305fe01f412f838100d60dc40348019006234c403a804d00e501a617f805919020c52028c065001600341a1802b00fe1cc417f802d00d2039c062807d04be0e040358371026205d4028818100ef47940c6405184961c9c3498a3b00a2208c46b88a110c61f5c32e866103721c34823851680d30194005800d068600ac01680690e7e092c39380d480d30194005802b001a0d0c03f82ff13d600b439f82ed18c218dc631402b85fe0d0c006802d017605fc037800502d2006403482e9062a0164366862500d60bfc1a189eb005501a605d817f005a00340b48019006e03b41a1806f000a01ac098800d04960bfc31286cd00d243cc1cb9145192202541b8845501c202c483b81e080d30164366862500d60bfc1a189eb1b9600ae87d8c8112ea45543248e0108761f8a005c2ff0016188c5409197037e024c17f86cd00b20a5483a400b8302019470e82ff0e7a4404016862b232e1c8427781bf083a024c7fa829505261b9c655806b026e4d4438393410d121b64005804d005603c448480b0805700b42e6802b01da0154056840080571734035837d00d222fc0158808809b039c06280c10171002e39e82ff0c561c848db8065009a15b43858331135a2b0403b800a81270bfc0494075801a1fd400c861d005a38fc0958075013202747ed809a813b01ac04c855926660df4078407582de006430e8e1d1172226403a81690189026e08a837d01e90266023837d018901d61bb863f047e0452032c06500ea3cb401880990ace4a2427b881e80eb02642b3928909ee207c03280751d5206342b39289001a485400c87f50c3a4074016809b02fe1b6c25180b9022a02fc03e409b8032187439288bf1fde221c022926d0db605a405d40998ace149403a928907f20fa400388ba81274aa46538374811700640be800c80cb15a451a404b81d2160c0bc80468053029436180888037000c26a8036802b006c029400f80a6466c041400b8a7a14ac225400180021b3400a800b254202c42e6804b00de00a400784f10b46000417f802b01c2022a00ac0650029022e42f866680cb0004025802f0d26067200ac001009600bc00a88af10c21894014800f00160bfc8d14015802a000420086db0339012e8ee830500ca4964025406583160c1485c80f30001012e000887f03160c1400590b924a2012a014c8c9000306ec01485c70d9e000485c81870316019417f80431136028c281836b1d9101960dd8cab0052171c3678001030e026a014c06b037632ac00a82ff06c20554045802900ca18ac39e872109de0264096809d0125026617f81bb0c561cf439084ef06c2055400a8099000603540cd80370b9a02f4056c02b1159019600c800d015a0194001803709aa06f2056c4a30225))) (q (ReplayFast.packedGroup 6 0x3264390824f037e35c40fa80db007e18b400480c520ee02e200dc0071fbe3cbc7b3810480170c5c0358fcb002e1b6400286db001a28a4005805e802f0054006800106a2001400780030052005c00d80c5028a069403e873305f635d407c89490486091412388e711d223ac2668333101e1e2c139801926660c8c37d80b911f6052c0a682ef09a6009a00dc00106a20014007837908021d1c45687270e023ecc0da876a802f0014344869900d100560008005001e000c349813b00fa03541bc87270e8d004670180190002001400a862b0021002e00580d900063f2c003806b01c60c5438e830302b2005c00a82d5062a1c7438c810b04c632ec33f8e94802f1bac16d810b04c63a5465d401580020014701801926820046006803102760052005c0d91f960c5484282d705c627247e5802f0032000c00083510486037406c80c9000e001400780e3062a13b438f915b0a5a330c344843b0012031408a816d034a3e1a004c9f7047e0bb43f64001801600040088727000a003c0018029012201fc8f2801909460034315823f034605ec0018091002200042b68053000a0bb48f28019047e01fc00480050006024400091e50032128c006862b0d9e42e40f48ed7004200cc18081bf126900268f2806b0ab200643678005001e00a42e686ff099a002422a8e27003a149a004c4f10b9a15648cd8dd30a8e21d40b387ee8003004400b801b00060004048800505da029400f8019032a0f640db84cd04e6002200fc06b00360004002851512ea455403c8053001210ec2ac8efe8037000c0008091000a08fc9448019010a00bc03586cd0a2a25d48aa80791cf6014c004843b001a156479c401780221c9c0078003000a002c030817b012202941ea873f0032004e313800c8017000c00540118006002c041400f82aa003c949802c801f00b40aa85150062003c040812c801f055401685150062168c02e4003a512000c00780050052004466f80190d32005c06a81251ace021400d80a90026135445781010df1006e06a8029003e4a8c00d837b00a9006e2d788b9104622644318146802f00440808011002e008c00d92a3131e00b400f8733000a337c00c86990006003c014802b07b23df445788e70df61dac1748381011e02cc03686110ce2046a015c02d01ea4c5c0524023801e359a00dd2a3005a000c0078029008e040498b8d670105005e39980050022337c00c8699001e005c096801b020200140148949253a06d200bc01119be0064007802302024a74083810902aa1ccc00286990052029400b838505f603e44308d75129223a4123824509a6136c407806b016e0c8c47d814d021a009e1eb83dd0359008e008800519be006434c8013001e359c080801791ce22bc00280290df203e4004401399be00641ec8155005234947be855502560572008c00f001a00ec39880110032005400286db0025005600280a901aa065c0924011800a00ec00686930e62003c014806b002a004c0548809024a135406b82090022015200ac00d0db60012009c06b02aa000c0078299000a00a409d825f1ace029402985d304be0e241c5813b0d26102c26a80bf01ae22c432d90070e1e0824105880f0b9e0c940d3837e8007003c00287270e0638740968cdf00564a24006800301aa1b6c05f400f801e479470e400f8026003c22a929d0046005c2668cb90029008e2b6802925121ccc384804101520154042809500e1005e00286d7001e115400e801323ca15b494e802d005207dc8769007012a005a00ec6d90db6061200ac013003a271c0078455131e00e41d68119002a00f403a40158026263c4e38005003a00e41d681190dae237c035928923ca00642b6929d002a41d40068df1000a479400c800f08aa1b5c006811f02a61a9412581b0803b049c38f89f0802f014c1bd80f0802b015404280a91f2e0352007d29d002a1b5c00780ab002600b400289c723ca00649448041002e014c36b809500c634c4046800c802f0014014837b070a014200ac6d7001e0014009814f00c24a2402a813b001a0234031400f80264a7400780610f72011c07885cd233621e44768ec325120152007c0130ada00b4014800f0006020c2e6837b1f9e012a007c00f06f60052007c029117e016c4388179001d004e36b93a1014e171c009872d010e33e430a40118db61a4c3989007081617242e688af039e06fc426804908aa22ac1e889748013014c26a80a4800b002400280ed02fe0dec94e8088800b00243ad8037027a0004044837901764a8c05880170226008c6c2803500224a24044806f05f60e1400291b7082e140420f801d004e10ec0f28f9c804f477c1678cc2803b17342c3801d0f11008e09e803700121d6c000808906f202ec95180b1002e044c1a5806b01c201bc17d83850e66008c2e681af06da161c4a387890416133c1ed83d3048a091c0d5402380120004044837901764a8c058834b00de1ccc1c282fb01c204f401b875b002e044c01481bf004e00d401181cd002201ec00c91d911f6003440688e7236e0c8c80f841f0292172485340278012000404483790176073c50e8009000202241a5806f070a0de405d92a301c204f401b875b0162005c3af839b074a004c88b80a1004e337c13683fd0cf6054c21d8f26804f0064202819119fa3d7c1348ef4802f171c36b93a1014e) (q (ReplayFast.packedGroup 3 0x23dc15380250d323fbc36c827706120492004c00500020d44001800702f6003c00580190506205408788e7101a3874004800d00521ccc17d838501f2010c1ae86d904ee0c8412180108017004c004c0050db60052003c06b000a001c0048fcb002e1b6436d800d22de28a422381028013001c64f911700d600041a88003000a04fc09c909d215e3f9c7fe81350192002400b83950db21b6c1d8800d0ebe45bc39a8a2880130d2c96c806700e606fa003d289001604e409f812b00d600041a88005001e000c0038017026a1b6436d800d083a1cf4786916f145217cc00c868904861eac36786bd08aa006c18783c7236e) (ReplayFast.packedGroup 1 0xe2b00ca4a2400083510006001c0bd8005001e00a400580191c3a043c0c188af100e002403e8055008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37502 : (runProg 6 (evenMask 217) (s37502,get4 s37502 0) p37502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),Z4627,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨Z2488,Z7198,Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u53 53),(R Z4849 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1948,Z6745,Z1948,Z1948⟩,⟨Z2662,Z7366,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z366 71),(R Z3976 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5034,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6850,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2933 57),(R Z7562 u82 82),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z623,Z4316,Z623,Z623⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R Z2318 u61 61),Z7003,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3324,(R Z7756 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3599,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R Z4664 u120 120),Z799,Z799⟩,⟨(R u100 Z1845 100),Z5774,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z2516 57),(R Z7238 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3786,Z290,Z290⟩,⟨Z1084,(R (R Z4891 u76 76) u120 120),Z1084,Z1084⟩,⟨Z1976,(R Z6769 u28 28),Z1976,Z1976⟩,⟨(R u100 Z2700 100),Z7419,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4026 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5217,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2183 u122 122),(R Z6891 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7595 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z652,Z4363,Z652,Z652⟩,⟨(R u96 Z1642 96),(R Z5491 u120 120),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u62 Z2351 62),Z7047,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z7839,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z880 20),(R Z4723 u120 120),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 Z1861 100),Z5841,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2585,Z7272,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z317 7),Z3854,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z4956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z6796 u28 28) u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),Z7474,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,⟨Z1388,(R Z5265 u120 120),Z1388,Z1388⟩,⟨(R u107 Z2232 107),(R Z6918 u82 82),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7637,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z682,Z4400,Z682,Z682⟩,⟨(R u65 Z1689 65),Z5545,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2390 126),Z7079,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z974 20),(R (R Z4781 u76 76) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u117 Z1900 117),Z6405,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2638,(R Z7313 u82 82),Z2638,Z2638⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨(R u71 Z1171 71),Z5004,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u36 36),(R Z6829 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 Z2834 63),(R Z7510 u82 82),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z551,Z4213,Z551,Z551⟩,⟨(R Z1471 u61 61),Z5296,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6961 u28 28),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u126 Z3202 126),Z7699,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4545,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1735 u36 36),(R Z5578 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u107 Z2440 107),Z7139,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R Z4638 u120 120),Z771,Z771⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5744 u120 120),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2498,(R Z7204 u82 82),Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3758,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R Z4861 u76 76),Z1054,Z1054⟩,⟨Z1954,(R Z6750 u82 82),Z1954,Z1954⟩,⟨Z2666,Z7386,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z370 71),(R Z3992 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),Z5040,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z6869,Z2136,Z2136⟩,⟨(R u57 Z2940 57),(R Z7578 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z629,Z4332,Z629,Z629⟩,⟨(R u63 Z1571 63),Z5465,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2325,Z7016,Z2325,Z2325⟩,⟨Z3333,Z7776,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z4675,Z811,Z811⟩,⟨(R u100 Z1849 100),Z5781,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2542 121),(R Z7250 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨Z1099,Z4922,Z1099,Z1099⟩,⟨(R u7 Z1986 7),(R Z6779 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2749 117),Z7438,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z436,(R (R Z4038 u76 76) u120 120),Z436,Z436⟩,⟨Z1369,Z5225,Z1369,Z1369⟩,⟨(R Z2188 u122 122),Z6895,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3018,Z7602,Z3018,Z3018⟩⟩,⟨⟨Z657,Z4379,Z657,Z657⟩,⟨(R u96 Z1652 96),Z5497,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u62 Z2360 62),Z7051,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z924 20),(R Z4744 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u100 Z1865 100),(R Z5854 u120 120),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R Z2608 u82 82) u122 122),Z7280,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3861,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z4961,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z6802 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z7484,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z493,Z4100,Z493,Z493⟩,⟨Z1392,Z5271,Z1392,Z1392⟩,⟨(R u107 Z2236 107),Z6924,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7661,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z691,(R Z4410 u120 120),Z691,Z691⟩,⟨(R u65 Z1698 65),Z5559,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,(R Z7089 u82 82),Z2401,Z2401⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3725,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z982 20),(R Z4806 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u117 Z1911 117),Z6713,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2644,Z7326,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z338 7),Z3883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5009 u120 120),Z1182,Z1182⟩,⟨(R u100 Z2069 100),Z6837,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u117 Z2863 117),(R Z7516 u82 82),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z559,Z4224,Z559,Z559⟩,⟨Z1485,(R Z5304 u120 120),Z1485,Z1485⟩,⟨(R u107 Z2271 107),Z6976,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7720,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4558,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1740 100),Z5710,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2461,Z7160,Z2461,Z2461⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3578,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z781 u32 32),Z4643,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1791 u43 43),Z5762,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2502,Z7216,Z2502,Z2502⟩⟩,⟨⟨Z268,Z3763,Z268,Z268⟩,⟨(R u117 Z1062 117),(R Z4866 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R Z6754 u28 28),Z1965,Z1965⟩,⟨Z2671,(R Z7405 u82 82),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),(R Z4008 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5049,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2157,Z6879,Z2157,Z2157⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z638,Z4344,Z638,Z638⟩,⟨(R u96 Z1581 96),(R Z5470 u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2336,Z7024,Z2336,Z2336⟩,⟨Z3341,Z7804,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4687,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1853 100),Z5823,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7254 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z298,Z3828,Z298,Z298⟩,⟨Z1106,Z4929,Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z6787,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2761 117),(R Z7447 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z453,Z4054,Z453,Z453⟩,⟨Z1375,Z5230,Z1375,Z1375⟩,⟨(R u107 Z2220 107),Z6899,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7618,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z667,Z4390,Z667,Z667⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5534,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2367 62),Z7070,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z4769 u76 76),Z958,Z958⟩,⟨(R u100 Z1869 100),Z6005,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2619,Z7295,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z3866,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z4969,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2033,Z6809,Z2033,Z2033⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7492 u82 82),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4115,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,Z5285,Z1447,Z1447⟩,⟨(R u107 Z2240 107),Z6940,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3120 u122 122),Z7674,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z701 u94 94),Z4416,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u63 Z2411 63),Z7101,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3451⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3733,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4815 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1925,(R Z6734 u82 82),Z1925,Z1925⟩,⟨Z2648,Z7337,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z342 7),Z3914,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u32 32),Z5015,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),(R Z6842 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2884,(R (R Z7525 u28 28) u82 82),Z2884,Z2884⟩⟩,⟨⟨(R Z571 u28 28),Z4232,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5421,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z6983,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7743 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4570,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1749 100),Z5715,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2477 u64 64),(R Z7178 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z787 96),Z4652,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5768,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2506,Z7223,Z2506,Z2506⟩⟩,⟨⟨Z286,Z3780,Z286,Z286⟩,⟨Z1076,(R Z4884 u76 76),Z1076,Z1076⟩,⟨Z1972,Z6760,Z1972,Z1972⟩,⟨(R u20 Z2679 20),(R Z7413 u28 28),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4020 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5212,Z1341,Z1341⟩,⟨Z2162,(R Z6887 u82 82),Z2162,Z2162⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,Z4350,Z647,Z647⟩,⟨(R u96 Z1638 96),(R Z5485 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2345 u125 125),Z7040,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,Z7822,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z859 u82 82),Z4702,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u100 Z1857 100),Z5830,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2576,Z7259,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z309 7),Z3833,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1126 u94 94),(R Z4934 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),Z6791,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7451 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u90 Z472 90),Z4066,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1384,Z5260,Z1384,Z1384⟩,⟨(R u107 Z2224 107),Z6908,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7623,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z677,Z4395,Z677,Z677⟩,⟨(R u1 Z1666 1),(R Z5539 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2382 126),Z7075,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z968 u84 84),(R Z4776 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,Z6081,Z1893,Z1893⟩,⟨Z2633,Z7301,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z4974,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2046,Z6815,Z2046,Z2046⟩,⟨Z2825,(R Z7499 u82 82),Z2825,Z2825⟩⟩,⟨⟨(R Z540 u76 76),Z4200,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,Z5290,Z1461,Z1461⟩,⟨Z2255,(R Z6948 u82 82),Z2255,Z2255⟩,⟨(R u62 Z3192 62),(R Z7688 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z705,Z4528,Z705,Z705⟩,⟨Z1729,Z5570,Z1729,Z1729⟩,⟨Z2429,Z7126,Z2429,Z2429⟩,Z3458⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3739,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1025,(R Z4820 u76 76),Z1025,Z1025⟩,⟨Z1936,Z6739,Z1936,Z1936⟩,⟨Z2658,(R Z7357 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,Z5029,Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z6846 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2899 u64 64),(R Z7546 u82 82),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z609,Z4245,Z609,Z609⟩,⟨(R u62 Z1509 62),Z5429,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2308,(R Z6993 u28 28),Z2308,Z2308⟩,⟨Z3320,(R Z7752 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z745 71),Z4583,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1753 100),Z5730,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2482,Z7191,Z2482,Z2482⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,Z4628,Z754,Z754⟩,⟨Z1758,Z5738,Z1758,Z1758⟩,⟨Z2489,Z7199,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4852 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1949,Z6746,Z1949,Z1949⟩,⟨Z2663,Z7373,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z367 71),(R Z3982 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5036,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6852,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2935 57),(R Z7568 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z624,Z4326,Z624,Z624⟩,⟨Z1564,Z5459,Z1564,Z1564⟩,⟨(R Z2319 u61 61),Z7005,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3326,(R Z7768 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3603,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z800 96),Z4666,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1846 100),(R Z5776 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2535 121),Z7242,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z291,Z3787,Z291,Z291⟩,⟨Z1086,(R Z4892 u76 76),Z1086,Z1086⟩,⟨Z1977,Z6770,Z1977,Z1977⟩,⟨(R u100 Z2706 100),Z7421,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4030 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5219 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2185 u122 122),Z6892,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z653,Z4364,Z653,Z653⟩,⟨(R u96 Z1649 96),Z5492,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2354 62),Z7048,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,Z7841,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z4724 u120 120),Z917,Z917⟩,⟨(R u100 Z1862 100),(R Z5844 u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2586,Z7274,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z318 71),Z3858,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z4958,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z6797 u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z7475,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4096,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨(R u107 Z2233 107),Z6920,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3071,Z7641,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4402,Z683,Z683⟩,⟨(R u65 Z1692 65),Z5546,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z7080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z976 20),(R Z4782 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1902,Z6445,Z1902,Z1902⟩,⟨Z2640,(R Z7314 u82 82),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),Z3880,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5005,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2057 100),Z6832,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u63 Z2842 63),(R (R Z7512 u28 28) u82 82),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z553,Z4215,Z553,Z553⟩,⟨(R Z1472 u61 61),Z5298,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2268 u36 36),Z6965,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3207 126),Z7701,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4546,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1736 u36 36),Z5579,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2451 u127 127),Z7141,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z776,(R Z4640 u120 120),Z776,Z776⟩,⟨(R Z1788 u36 36),Z5745,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2499,(R (R Z7205 u28 28) u82 82),Z2499,Z2499⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3759,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4862 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1955,Z6751,Z1955,Z1955⟩,⟨Z2667,(R Z7398 u82 82),Z2667,Z2667⟩⟩,⟨⟨Z387,(R Z3994 u76 76),Z387,Z387⟩,⟨(R u121 Z1279 121),Z5042,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z6870,Z2145,Z2145⟩,⟨(R u57 Z2941 57),Z7581,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z631,Z4338,Z631,Z631⟩,⟨(R u63 Z1572 63),Z5466,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2330,Z7017,Z2330,Z2330⟩,⟨Z3335,Z7782,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4683 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1850 100),(R Z5786 u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7251 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z295,Z3825,Z295,Z295⟩,⟨Z1100,Z4923,Z1100,Z1100⟩,⟨(R u7 Z1987 7),Z6780,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2755 117),Z7442,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z440,(R Z4042 u76 76),Z440,Z440⟩,⟨Z1370,Z5227,Z1370,Z1370⟩,⟨(R u107 Z2216 107),Z6896,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7612,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z663,Z4380,Z663,Z663⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5501,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u62 Z2362 62),Z7056,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z926 20),(R Z4745 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1866 100),Z5855,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2610 u82 82) u122 122),Z7281,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3862,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z4963 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z6804 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),(R Z7489 u82 82),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z496,Z4103,Z496,Z496⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5272,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u107 Z2237 107),Z6926,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7663,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z693,(R Z4412 u120 120),Z693,Z693⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,Z7096,Z2403,Z2403⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3727,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z983 20),(R Z4807 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u117 Z1914 117),Z6725,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2645,Z7330,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z339 7),Z3884,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1189 20),Z5010,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u100 Z2074 100),(R Z6839 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u117 Z2864 117),(R Z7518 u82 82),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z561,Z4226,Z561,Z561⟩,⟨Z1487,Z5305,Z1487,Z1487⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6978,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7728,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4560,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1741 100),Z5711,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2463,Z7161,Z2463,Z2463⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z782 u32 32),Z4644,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1792 100),Z5763,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2503,(R Z7217 u28 28),Z2503,Z2503⟩⟩,⟨⟨Z269,Z3775,Z269,Z269⟩,⟨(R u117 Z1064 117),(R Z4877 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,Z6755,Z1966,Z1966⟩,⟨(R u20 Z2673 20),(R Z7407 u82 82),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4010 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5054 u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2159,Z6884,Z2159,Z2159⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7588 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z641,Z4346,Z641,Z641⟩,⟨(R u96 Z1582 96),Z5471,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2339,Z7025,Z2339,Z2339⟩,⟨Z3351,Z7818,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4688,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1854 100),(R Z5825 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7255 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3829,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z4930,Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z6788,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2764 117),(R Z7448 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,⟨Z1378,(R Z5232 u120 120),Z1378,Z1378⟩,⟨(R u107 Z2221 107),Z6900,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7619,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z674,Z4392,Z674,Z674⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5535,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2368 62),Z7071,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4770 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1870 100),Z6041,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2620,Z7296,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),Z3868,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z4971,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2038,Z6811,Z2038,Z2038⟩,⟨(R u126 Z2815 126),(R Z7494 u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4116,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1448,Z5286,Z1448,Z1448⟩,⟨(R u107 Z2241 107),Z6942,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3123 u122 122),Z7675,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R Z702 u94 94),Z4514,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1717,Z5566,Z1717,Z1717⟩,⟨(R u63 Z2415 63),Z7105,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3452⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3735,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4816 u76 76),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1928,Z6735,Z1928,Z1928⟩,⟨Z2649,(R Z7343 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),Z3915,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1210 96),Z5016,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2093 57),(R Z6843 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2885,(R (R Z7529 u28 28) u82 82),Z2885,Z2885⟩⟩,⟨⟨(R Z572 u28 28),Z4234,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5423,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2285 100),Z6986,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7747 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4571,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1750 100),Z5725,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2479 u64 64),Z7179,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,Z4654,Z788,Z788⟩,⟨(R u100 Z1797 100),Z5769,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2507,Z7224,Z2507,Z2507⟩⟩,⟨⟨Z287,Z3782,Z287,Z287⟩,⟨Z1077,(R (R Z4886 u76 76) u120 120),Z1077,Z1077⟩,⟨Z1973,Z6761,Z1973,Z1973⟩,⟨(R u20 Z2681 20),Z7414,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4022 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,Z5214,Z1352,Z1352⟩,⟨Z2175,Z6888,Z2175,Z2175⟩,⟨(R u121 Z2961 121),(R Z7592 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z649,Z4351,Z649,Z649⟩,⟨(R u96 Z1639 96),Z5486,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2346 u125 125),Z7042,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3359,Z7833,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u20 Z868 20),Z4703,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z1858 100),(R Z5835 u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2579,Z7261,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z314 7),Z3835,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4935,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u71 Z2010 71),(R Z6793 u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7452 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z473,Z4068,Z473,Z473⟩,⟨Z1385,Z5261,Z1385,Z1385⟩,⟨(R u107 Z2225 107),Z6909,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3048 121),Z7628,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z678,Z4396,Z678,Z678⟩,⟨(R u1 Z1668 1),Z5540,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2384 126),Z7076,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3427⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3692,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z969,(R Z4777 u76 76),Z969,Z969⟩,⟨(R Z1894 u53 53),Z6245,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2634,(R Z7308 u82 82),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z331 71),Z3876,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z4976 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2050,Z6816,Z2050,Z2050⟩,⟨(R u63 Z2830 63),(R Z7501 u82 82),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z547,Z4209,Z547,Z547⟩,⟨Z1464,Z5292,Z1464,Z1464⟩,⟨Z2258,(R Z6950 u82 82),Z2258,Z2258⟩,⟨(R u62 Z3193 62),(R Z7691 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4532,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1730,Z5572,Z1730,Z1730⟩,⟨Z2431,(R Z7128 u28 28),Z2431,Z2431⟩,Z3469⟩⟩,⟨⟨⟨Z194,Z3741,Z194,Z194⟩,⟨Z1028,(R Z4821 u76 76),Z1028,Z1028⟩,⟨Z1937,Z6742,Z1937,Z1937⟩,⟨Z2659,(R Z7358 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),Z3955,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5030,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),(R Z6847 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2900 u64 64),(R Z7553 u82 82),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z615,Z4247,Z615,Z615⟩,⟨(R u62 Z1510 62),Z5454,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2310,(R Z6995 u28 28),Z2310,Z2310⟩,⟨Z3321,(R Z7753 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z746 71),Z4584,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1754 100),Z5732,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2484,(R Z7192 u28 28),Z2484,Z2484⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z4630,Z758,Z758⟩,⟨Z1763,(R Z5740 u120 120),Z1763,Z1763⟩,⟨Z2493,Z7200,Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z4853 u76 76),Z1051,Z1051⟩,⟨Z1950,Z6748,Z1950,Z1950⟩,⟨Z2664,Z7377,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z368 71),(R Z3984 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),Z5037,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2936 57),Z7569,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z625,Z4328,Z625,Z625⟩,⟨(R u63 Z1566 63),(R Z5461 u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2320 u61 61),Z7010,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3327,Z7770,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3610,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z804 96),Z4667,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1847 100),Z5777,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7244,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z292,Z3789,Z292,Z292⟩,⟨Z1088,(R Z4896 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z6773,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7428,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4031 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5220,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2186 u122 122),Z6893,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7599,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z654,Z4377,Z654,Z654⟩,⟨(R u96 Z1650 96),Z5494,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2356 62),Z7049,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3378,Z7842,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z919 20),(R Z4740 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1863 100),Z5845,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2598,Z7278,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z319 71),Z3859,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z4959,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z6799 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z7476,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4097,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1390,Z5269,Z1390,Z1390⟩,⟨(R u107 Z2234 107),Z6921,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3092 u64 64),(R Z7646 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z685,Z4403,Z685,Z685⟩,⟨(R u65 Z1694 65),(R Z5548 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),(R Z7082 u82 82),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z977 20),(R Z4802 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u117 Z1903 117),(R Z6545 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2642,Z7320,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5006,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2061 100),Z6833,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u63 Z2843 63),(R Z7513 u82 82),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z555,Z4216,Z555,Z555⟩,⟨(R Z1473 u61 61),(R Z5300 u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u107 Z2269 107),Z6967,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7712,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4547,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1738 u36 36),(R Z5584 u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2454,Z7146,Z2454,Z2454⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u32 32),Z4641,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5750 u120 120),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2500,(R Z7209 u82 82),Z2500,Z2500⟩⟩,⟨⟨Z247,Z3760,Z247,Z247⟩,⟨(R u117 Z1058 117),(R Z4863 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1957,Z6752,Z1957,Z1957⟩,⟨Z2668,(R Z7399 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),(R Z3996 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5044 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z6871,Z2147,Z2147⟩,⟨(R u57 Z2945 57),Z7582,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,Z4340,Z632,Z632⟩,⟨(R Z1574 u32 32),Z5467,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2332,Z7022,Z2332,Z2332⟩,⟨Z3337,Z7783,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z4684 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1851 100),Z5817,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2547 121),(R Z7252 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z3826,Z296,Z296⟩,⟨Z1102,Z4926,Z1102,Z1102⟩,⟨(R u7 Z1990 7),Z6782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2757 117),(R Z7445 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z444,(R Z4043 u76 76),Z444,Z444⟩,⟨Z1372,Z5228,Z1372,Z1372⟩,⟨(R u107 Z2217 107),Z6897,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z3020 57),Z7614,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z664,Z4382,Z664,Z664⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5506 u120 120),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u62 Z2364 62),Z7062,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R (R Z4748 u76 76) u120 120),Z943,Z943⟩,⟨(R u100 Z1867 100),(R Z5860 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2611 u82 82) u122 122),Z7282,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3863,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z4964,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6807,Z2030,Z2030⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7490 u82 82),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z499,(R Z4112 u120 120),Z499,Z499⟩,⟨(R u96 Z1427 96),(R Z5274 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2238 107),Z6934,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3118 u122 122),Z7667,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z696,Z4414,Z696,Z696⟩,⟨(R u65 Z1704 65),Z5561,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2404 63),(R Z7097 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3729,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z986 20),(R (R Z4810 u76 76) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1919,Z6731,Z1919,Z1919⟩,⟨Z2646,Z7332,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),Z3885,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1195 20),Z5013,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2080 u120 120),(R Z6840 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7520 u82 82),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z564,Z4228,Z564,Z564⟩,⟨Z1490,(R Z5310 u120 120),Z1490,Z1490⟩,⟨(R u107 Z2274 107),Z6980,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7735 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4564,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨Z2472,Z7162,Z2472,Z2472⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u32 32),Z4650,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z5765 u120 120),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2504,Z7218,Z2504,Z2504⟩⟩,⟨⟨Z270,Z3776,Z270,Z270⟩,⟨(R u117 Z1067 117),(R Z4881 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,Z6758,Z1969,Z1969⟩,⟨(R u20 Z2675 20),(R Z7409 u82 82),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4012 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5208,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2160,Z6885,Z2160,Z2160⟩,⟨(R u121 Z2955 121),(R Z7589 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,Z4347,Z644,Z644⟩,⟨(R Z1605 u127 127),Z5481,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2342 u125 125),Z7026,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,Z7819,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4699 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1855 100),Z5826,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2560,(R Z7256 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3830,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1123 u82 82) u94 94),Z4931,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),Z6789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7449 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z458,Z4062,Z458,Z458⟩,⟨Z1379,Z5233,Z1379,Z1379⟩,⟨(R u107 Z2222 107),Z6901,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3033 57),Z7620,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z675,Z4393,Z675,Z675⟩,⟨Z1659,Z5536,Z1659,Z1659⟩,⟨(R u126 Z2377 126),(R Z7072 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z4773 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z6057,Z1871,Z1871⟩,⟨Z2623,(R Z7297 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z3873,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z4972,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,⟨(R u126 Z2816 126),(R Z7495 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4194,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1450,Z5287,Z1450,Z1450⟩,⟨Z2242,(R Z6946 u82 82),Z2242,Z2242⟩,⟨(R u62 Z3188 62),Z7676,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4516,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1718,Z5567,Z1718,Z1718⟩,⟨(R Z2423 u43 43),Z7112,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3454⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3737,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4818 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1930,Z6737,Z1930,Z1930⟩,⟨Z2655,Z7347,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z344 7),Z3919,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1222 96),(R Z5018 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2100 57),(R Z6844 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2888,(R Z7531 u82 82),Z2888,Z2888⟩⟩,⟨⟨Z599,Z4235,Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),Z5424,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z6990,Z2295,Z2295⟩,⟨Z3317,(R Z7748 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z740 71),(R Z4578 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1751 100),Z5726,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2480 u64 64),Z7182,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z794 96),Z4655,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z5771 u120 120),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u57 Z2509 57),Z7232,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,Z3783,Z288,Z288⟩,⟨Z1079,(R Z4887 u76 76),Z1079,Z1079⟩,⟨Z1974,Z6762,Z1974,Z1974⟩,⟨(R u20 Z2684 20),Z7417,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4024 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5215,Z1358,Z1358⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,⟨(R u121 Z2962 121),(R Z7593 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z650,(R Z4358 u120 120),Z650,Z650⟩,⟨(R u96 Z1640 96),Z5488,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2347 u125 125),(R Z7043 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3372,Z7834,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z876 20),Z4704,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u100 Z1859 100),Z5838,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2581,Z7264,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z4952,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u71 Z2012 71),(R Z6794 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7455,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u90 Z476 90),Z4080,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1386,Z5262,Z1386,Z1386⟩,⟨(R u107 Z2226 107),Z6911,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7630,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z679,Z4397,Z679,Z679⟩,⟨(R u1 Z1672 1),Z5543,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z7077,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3428⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨(R u20 Z971 20),(R Z4778 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1897 u53 53),Z6305,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2635,(R Z7309 u82 82),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z3877,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z4977,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u36 36),Z6823,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2832,(R Z7503 u82 82),Z2832,Z2832⟩⟩,⟨⟨Z548,Z4211,Z548,Z548⟩,⟨(R Z1469 u61 61),Z5293,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2261,(R Z6953 u82 82),Z2261,Z2261⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7695 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4535,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,(R Z5574 u120 120),Z1732,Z1732⟩,⟨(R u107 Z2434 107),(R Z7131 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3750,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z4823 u76 76) u120 120),Z1044,Z1044⟩,⟨Z1942,Z6743,Z1942,Z1942⟩,⟨Z2660,(R Z7359 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z364 71),Z3967,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5031,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2119 121),Z6848,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2902 u64 64),(R Z7555 u82 82),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z620,Z4248,Z620,Z620⟩,⟨(R u62 Z1520 62),Z5456,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2313,(R Z6996 u28 28),Z2313,Z2313⟩,⟨Z3322,(R Z7754 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z748 71),Z4624,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨Z2485,Z7196,Z2485,Z2485⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z765,Z4631,Z765,Z765⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨Z2495,(R Z7203 u82 82),Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4857 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,Z6749,Z1951,Z1951⟩,⟨Z2665,Z7383,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z369 71),(R Z3990 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),(R Z5039 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z7572,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z628,Z4330,Z628,Z628⟩,⟨(R u63 Z1569 63),Z5462,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2323,Z7012,Z2323,Z2323⟩,⟨Z3328,Z7771,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u76 76),Z4668,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1848 100),(R Z5780 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2541 121),(R Z7249 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,Z3792,Z293,Z293⟩,⟨Z1098,(R (R Z4901 u76 76) u120 120),Z1098,Z1098⟩,⟨(R u7 Z1984 7),Z6775,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2746 117),Z7430,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4037 u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),Z5224,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2187 u122 122),Z6894,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7601,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z655,Z4378,Z655,Z655⟩,⟨(R u96 Z1651 96),(R Z5496 u120 120),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2358 62),Z7050,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z922 20),(R Z4741 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u100 Z1864 100),(R Z5850 u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2607 u122 122),Z7279,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3860,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z4960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R Z6800 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),Z7478,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4099,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1391,Z5270,Z1391,Z1391⟩,⟨(R u107 Z2235 107),(R Z6922 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7654,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z689,Z4404,Z689,Z689⟩,⟨(R u65 Z1695 65),Z5549,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),(R Z7084 u82 82),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z980 20),(R Z4803 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u117 Z1905 117),Z6577,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2643,(R Z7322 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z337 7),Z3882,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5007,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2067 100),Z6835,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R Z2848 u53 53),(R Z7515 u82 82),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z557,Z4222,Z557,Z557⟩,⟨Z1484,Z5301,Z1484,Z1484⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6974,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R u63 Z3231 63),Z7719,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4548,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1739 100),Z5709,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2459,Z7158,Z2459,Z2459⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z780,Z4642,Z780,Z780⟩,⟨(R (R Z1790 u36 36) u43 43),Z5761,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2501,(R Z7211 u82 82),Z2501,Z2501⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨Z1060,(R (R Z4865 u76 76) u120 120),Z1060,Z1060⟩,⟨Z1963,Z6753,Z1963,Z1963⟩,⟨(R u20 Z2670 20),(R Z7400 u82 82),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4006 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1317 90),Z5045,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2151,Z6873,Z2151,Z2151⟩,⟨(R u57 Z2946 57),Z7584,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z635,Z4342,Z635,Z635⟩,⟨(R u96 Z1580 96),Z5468,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2334,Z7023,Z2334,Z2334⟩,⟨Z3339,Z7784,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1852 100),Z5821,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u121 Z2548 121),(R Z7253 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z3827,Z297,Z297⟩,⟨Z1105,Z4927,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z6783 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2758 117),(R Z7446 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z447,(R Z4044 u76 76),Z447,Z447⟩,⟨Z1373,Z5229,Z1373,Z1373⟩,⟨(R u107 Z2219 107),Z6898,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3022 57),Z7615,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z666,Z4384,Z666,Z666⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5532,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u62 Z2365 62),Z7069,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,(R Z4749 u76 76),Z956,Z956⟩,⟨(R u100 Z1868 100),(R Z5866 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2613,Z7288,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z3864,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z4968,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2032,(R Z6808 u28 28),Z2032,Z2032⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7491 u28 28) u82 82),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5275,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u107 Z2239 107),(R Z6936 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3119 u122 122),Z7673,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z699 u94 94),Z4415,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R Z5563 u120 120),Z1706,Z1706⟩,⟨(R u63 Z2409 63),Z7098,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3449⟩⟩,⟨⟨⟨Z141,Z3732,Z141,Z141⟩,⟨(R u20 Z989 20),(R Z4811 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1924,Z6733,Z1924,Z1924⟩,⟨Z2647,(R Z7333 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z341 7),Z3886,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u20 Z1201 20),Z5014,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2083,(R Z6841 u28 28),Z2083,Z2083⟩,⟨Z2881,(R (R Z7522 u28 28) u82 82),Z2881,Z2881⟩⟩,⟨⟨(R Z569 u28 28),Z4231,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5420,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6982 u28 28),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨(R u126 Z3302 126),(R Z7742 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4568,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1746,(R Z5714 u120 120),Z1746,Z1746⟩,⟨(R Z2475 u64 64),(R Z7174 u82 82),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z784 u32 32),Z4651,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1794 100),Z5766,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2505,Z7221,Z2505,Z2505⟩⟩,⟨⟨Z285,Z3778,Z285,Z285⟩,⟨Z1070,(R Z4883 u76 76),Z1070,Z1070⟩,⟨Z1971,Z6759,Z1971,Z1971⟩,⟨Z2677,Z7412,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),(R Z4018 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5211,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2161,Z6886,Z2161,Z2161⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,Z4348,Z646,Z646⟩,⟨(R u96 Z1637 96),Z5482,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2344 u125 125),Z7038,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z7820,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4700 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1856 100),(R Z5829 u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2566,Z7258,Z2566,Z2566⟩⟩,⟨⟨(R u7 Z306 7),Z3831,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u82 82) u94 94),Z4932,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),Z6790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7450 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z461 u26 26),Z4064,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨(R u107 Z2223 107),Z6904,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3046 121),Z7621,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z676,Z4394,Z676,Z676⟩,⟨(R u1 Z1663 1),Z5537,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),Z7074,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z967 u84 84),(R Z4774 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1876,(R Z6061 u28 28),Z1876,Z1876⟩,⟨Z2632,Z7298,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z3874,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z4973,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2045,Z6814,Z2045,Z2045⟩,⟨(R u126 Z2818 126),(R Z7497 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4196,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1455,(R Z5289 u120 120),Z1455,Z1455⟩,⟨Z2254,(R Z6947 u82 82),Z2254,Z2254⟩,⟨(R u62 Z3191 62),Z7677,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z704 u94 94),Z4524,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1720,(R Z5569 u120 120),Z1720,Z1720⟩,⟨(R u107 Z2428 107),Z7122,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3738,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1023,(R Z4819 u76 76),Z1023,Z1023⟩,⟨Z1931,(R Z6738 u28 28),Z1931,Z1931⟩,⟨Z2657,(R Z7356 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z3935,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5019,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2897,(R Z7533 u82 82),Z2897,Z2897⟩⟩,⟨⟨Z602,(R Z4244 u120 120),Z602,Z602⟩,⟨(R Z1499 u125 125),Z5425,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2299,(R Z6992 u28 28),Z2299,Z2299⟩,⟨Z3319,(R Z7750 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),Z4582,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1752 100),Z5727,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2481,Z7184,Z2481,Z2481⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z798 96),(R Z4662 u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u107 Z1805 107),Z5772,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2515 57),Z7234,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z289,Z3784,Z289,Z289⟩,⟨Z1082,(R Z4889 u76 76),Z1082,Z1082⟩,⟨Z1975,(R Z6765 u82 82),Z1975,Z1975⟩,⟨(R u100 Z2695 100),Z7418,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4025 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),Z5216,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2180,Z6890,Z2180,Z2180⟩,⟨(R u121 Z2963 121),(R Z7594 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z651,Z4362,Z651,Z651⟩,⟨(R u96 Z1641 96),Z5489,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2348,Z7044,Z2348,Z2348⟩,⟨Z3373,Z7837,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z877 20),(R Z4722 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1860 100),(R Z5840 u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2582,Z7266,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z316 7),Z3840,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z4955,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z6795 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,Z7468,Z2772,Z2772⟩⟩,⟨⟨(R u90 Z483 90),Z4084,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1387,Z5263,Z1387,Z1387⟩,⟨(R u107 Z2230 107),Z6913,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 Z3059 121),(R Z7633 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,Z4399,Z680,Z680⟩,⟨(R u1 Z1674 1),Z5544,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2388 126),Z7078,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z973 20),(R Z4779 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1899,Z6313,Z1899,Z1899⟩,⟨Z2637,(R Z7311 u82 82),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z333 71),Z3878,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u36 36),Z6825,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 Z2833 63),(R Z7506 u82 82),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z550,Z4212,Z550,Z550⟩,⟨(R Z1470 u61 61),(R Z5295 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6957 u82 82),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u126 Z3201 126),Z7697,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4544 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u36 36),Z5575,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u107 Z2438 107),(R Z7133 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3752,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R Z4824 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1945,Z6744,Z1945,Z1945⟩,⟨Z2661,Z7364,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z365 71),(R Z3974 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5033 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6849,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z2904 u64 64),(R Z7557 u82 82),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z621,Z4314,Z621,Z621⟩,⟨(R (R Z1521 u26 26) u32 32),Z5457,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R Z2316 u61 61),Z7001,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,(R Z7755 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z749 71),Z4625,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,(R Z5735 u120 120),Z1756,Z1756⟩,⟨Z2487,Z7197,Z2487,Z2487⟩,Z3525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37502 ok37502)
