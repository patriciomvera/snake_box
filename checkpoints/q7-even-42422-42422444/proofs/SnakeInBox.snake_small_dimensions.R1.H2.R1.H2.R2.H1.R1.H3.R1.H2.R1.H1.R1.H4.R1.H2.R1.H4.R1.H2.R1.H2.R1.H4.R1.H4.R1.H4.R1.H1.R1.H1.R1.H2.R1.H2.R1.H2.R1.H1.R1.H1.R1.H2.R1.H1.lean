import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s34960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 6494019600652427411464) (lf 57349)) (node (lf 1026915284114751620) (lf 136348502523990) (lf 1071971072872398928) (lf 1026915284114751620)) (node (lf 954875284410613892) (lf 1026920777309929512) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847527) (lf 8412724206189379584058) (lf 16577847527) (lf 16577847527))) (node (node (lf 79174032212100) (lf 3482023) (lf 8191048004439824875540) (lf 79174032212100)) (node (lf 97318390243469) (lf 1080958476085461016) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1117021358502264872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090831) (lf 136353133035592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 10470121544) (lf 7674593214670058078230) (lf 14027202705)) (node (lf 1466531) (lf 100066027552808) (lf 1466531) (lf 1466531)) (node (lf 121510330785941) (lf 1053936877918928940) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 1080980466318360660) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 102263641784378) (lf 855785095276511268) (lf 8043492070650799079562)) (node (lf 35738356211759) (lf 119857237147720) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 9150539923744552026166) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 114361558327376) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3424597) (lf 936849886690279432) (lf 1335431)) (node (lf 1035927981531652230) (lf 1117019160485757030) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126457193447558) (lf 105557948629032) (lf 126457193447558) (lf 126457193447558)) (node (lf 16644964582) (lf 1026926274868215872) (lf 16644964582) (lf 16644964582))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 7231871355800711905300) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 1008908577555300376) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 918836590108164140) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510795824) (lf 1053962166686400584) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 100064618266664) (lf 8191237156723686408214) (lf 12013756563)) (node (lf 1499191) (lf 112161730035756) (lf 1499191) (lf 1499191)) (node (lf 16644833492) (lf 9150620983040286703660) (lf 16644833492) (lf 16644833492)) (node (lf 14020074998952721350716) (lf 9150639019429028773972) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 4228112411) (lf 1053947874981527616) (lf 8781415882289246978086) (lf 4228112411)) (node (lf 1581121) (lf 116558702231636) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 8634103147273783115830) (lf 15101321425) (lf 15101321425)) (node (lf 3260709) (lf 6124985639985762959368) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 666609712812425228) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 10469687320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416455883) (lf 128649974579240) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071986469458493610) (lf 8634031095177303195712) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723245044590002182) (lf 10470121496) (lf 7674728321559367811092) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 119852807815192) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353743) (lf 8412580083304722071596) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 116561923457108) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 954857688062918700) (lf 101166210138144) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 981884784794615862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 918839889314185270) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 8855491117547673960538) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884619280) (lf 131950455947336) (lf 8191246172719034187814) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 1035947771532460122) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 8633941019886220738618) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 828744803935240200) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3457383) (lf 828753600296828940) (lf 319495)) (node (lf 59926672416811) (lf 123151745089560) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 1117009263874179112) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177901) (lf 9150593972437638709312) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 125353386082328) (lf 765694402843901974) (lf 1187857)) (node (lf 132503030849709) (lf 1053958868151468056) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 981896880496263212) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 1080983771027472474) (lf 991349) (lf 991349))) (node (node (lf 18143619751945) (lf 954863185889493046) (lf 891820483057057824) (lf 18143619751945)) (node (lf 105015911276715) (lf 1080966175620202554) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853149) (lf 1080963973643829302) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 82471626735638) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 136353133191288) (lf 7674728336952530599984) (lf 12013887651)) (node (lf 1613893) (lf 819749693805658152) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1053954475473846330) (lf 15369543845) (lf 15369543845)) (node (lf 3506491) (lf 999873890375434248) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548871) (lf 3195211) (lf 7305676339897124077576) (lf 548871)) (node (lf 30239724216359) (lf 1117012563415990362) (lf 7674737355146901635140) (lf 30239724216359)) (node (lf 47833655337027) (lf 1116992771199516712) (lf 47833655337027) (lf 47833655337027)) (node (lf 15503777959) (lf 9150593969139103825978) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3424627) (lf 101165002129428) (lf 1138699)) (node (lf 792728653582860428) (lf 112162400288792) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 819749695013699628) (lf 7449747535) (lf 7449747535)) (node (lf 16175194287) (lf 1026937269984591944) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 116558702665812) (lf 7305703369191469744150) (lf 3422724115)) (node (lf 12282388627) (lf 13691486248) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 8412697176895033917484) (lf 14295802005) (lf 14295802005)) (node (lf 25233924212) (lf 8634058127770183745620) (lf 25233924212) (lf 25233924212))) (node (node (lf 86322065875085) (lf 1026922978950807610) (lf 936849888569327652) (lf 86322065875085)) (node (lf 106115691405471) (lf 128653330301000) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070879) (lf 1080963973643943990) (lf 14967070879) (lf 14967070879)) (node (lf 3162395) (lf 5460866824533992112136) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3359063) (lf 7305793433487435923464) (lf 1597579)) (node (lf 26940786647049) (lf 1117021359509012586) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 981890277923356712) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 1116998268757803072) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112710479126669) (lf 3441021) (lf 7231889370199221420052) (lf 112710479126669)) (node (lf 11879702699) (lf 1080966172666970136) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 8264979109117012951084) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107217) (lf 1035951066443415624) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243006692703223812) (lf 13691314216) (lf 8191291199919214952470) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 1008900885000749100) (lf 34638307581975) (lf 34638307581975)) (node (lf 2031840) (lf 7084387493895012302902) (lf 2031840) (lf 2031840)) (node (lf 16577847487) (lf 1117012562409111638) (lf 16577847487) (lf 16577847487))) (node (node (lf 10671579287) (lf 13691314248) (lf 8781442903887011250214) (lf 10671579287)) (node (lf 1441187619047702560) (lf 1035944472997576788) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913040483) (lf 9150620988537844842550) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 7231790284410349322248) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 7305577262904345001996) (lf 10000343173)) (node (lf 129204227498147) (lf 128653330300952) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314784459) (lf 13690912808) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194667) (lf 1008911876090413120) (lf 7584194667) (lf 7584194667))) (node (node (lf 1433745) (lf 100064618266648) (lf 7674737328758622568468) (lf 1433745)) (node (lf 26941055115281) (lf 128649974579224) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353681) (lf 9150449846254446313516) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007699) (lf 1035944476218802260) (lf 1007699) (lf 1007699))) (node (node (lf 47832447000599) (lf 981879286095626284) (lf 999890383049900064) (lf 47832447000599)) (node (lf 12953526455) (lf 1053942378832674870) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 8265006136212335362102) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 8855491120846208843872) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 116561923858516) (lf 891813892698193962) (lf 1335331)) (node (lf 5570617411) (lf 1026943870812586080) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426180) (lf 102260353335354) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178801) (lf 7674521149379438624776) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3441003) (lf 891813890684928012) (lf 1368199)) (node (lf 33538393350181) (lf 131948911853592) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 128649974693928) (lf 121510062301381) (lf 121510062301381)) (node (lf 8855504637150434525356) (lf 9150620994035402981440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435957261) (lf 131950455947288) (lf 891795194289324054) (lf 5435957261)) (node (lf 132503030833297) (lf 1053962166686400536) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 1053954474534322220) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 1053965471798083680) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738707987) (lf 1008906381149601846) (lf 999907975236206624) (lf 50031738707987)) (node (lf 104466155454634) (lf 954868684588482624) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832804045) (lf 981896881167351862) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 101165405528090) (lf 3211535) (lf 3211535))) (node (node (lf 55528357404707) (lf 1035944469373550603) (lf 936853188446388286) (lf 55528357404707)) (node (lf 55531042021381) (lf 954857684640038952) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365639) (lf 8265096210403906191418) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408193) (lf 828752500516749320) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 7231916385199915925512) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 1117015862219309152) (lf 8191264204709729747014) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 102260353220648) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128805) (lf 8855473085556978401338) (lf 16175128805) (lf 16175128805))) (node (node (lf 614411) (lf 3375481) (lf 999880487445200916) (lf 614411)) (node (lf 1062946280693858444) (lf 1080963973643681816) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 8043600165833586163756) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 125351037157448) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 123155772399712) (lf 891813891356016662) (lf 5570224147)) (node (lf 12416606357) (lf 123155772080168) (lf 12416606357) (lf 12416606357)) (node (lf 47834326425623) (lf 8412724198492798189612) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007707) (lf 8486511196778003169364) (lf 1007707) (lf 1007707))) (node (node (lf 120956816408716) (lf 1080966174479351866) (lf 7674737337554715590692) (lf 120956816408716)) (node (lf 12953575599) (lf 13691486294) (lf 12953575599) (lf 12953575599)) (node (lf 53332555735073) (lf 8634058111277509328950) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326235) (lf 828739306377019400) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7453376393276635529224) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 10469310488) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1477220814650114056) (lf 1080969471201902632) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407546245323) (lf 1026932878112227392) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552966797) (lf 3383707) (lf 7674638249566820237332) (lf 112711552966797)) (node (lf 11745452199) (lf 105558888153112) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 8855274919476792344620) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 1080989262411497544) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1243039678253408260) (lf 126450682626059) (lf 828755800259641370) (lf 1243039678253408260)) (node (lf 11437512780695877238806) (lf 1080958479038808108) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 837769592020877366) (lf 51133398212635) (lf 51133398212635)) (node (lf 16510730430) (lf 1117019159478976598) (lf 16510730430) (lf 16510730430))) (node (node (lf 14966579351) (lf 9060401224) (lf 909828290939273254) (lf 14966579351)) (node (lf 106115691389105) (lf 119857237147734) (lf 106115691389105) (lf 106115691389105)) (node (lf 106993846205060452603936802) (lf 864793387868880954) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3424553) (lf 8191020976244990836744) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 828744804203675660) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 100059182333976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 128656551526440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194605) (lf 8412697187890150195264) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695883) (lf 9060286488) (lf 8191264177221939052564) (lf 1695883)) (node (lf 62126769446953) (lf 119860458373144) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670224) (lf 981879282807144492) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111830139851395718072385586) (lf 119860458373206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 819742003734659206) (lf 1116987274648551468) (lf 999895880608120864) (lf 819742003734659206)) (node (lf 136352328261814) (lf 102265050955834) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 112162400436278) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 9150666053121420951658) (lf 3211529) (lf 3211529))) (node (node (lf 6644097059) (lf 123158993657952) (lf 7674737340853250474026) (lf 6644097059)) (node (lf 14161584323) (lf 1117015863360159840) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418382180388) (lf 1035930175722291258) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359031) (lf 7305604282303086018568) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134925950981) (lf 3162479) (lf 6272568606372032331796) (lf 40134925950981)) (node (lf 90673421238057828838834188) (lf 864785690750451736) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 1053962166686400552) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929839) (lf 116561923440712) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288604689) (lf 94568470110252) (lf 828752501456273430) (lf 3288604689)) (node (lf 1080961229026328720) (lf 1053965465221333016) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12544308438262509879364) (lf 8043735273822407524396) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986798647) (lf 1117018065604640868) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008792731) (lf 1035927976698888203) (lf 7305658340891777351716) (lf 102815008792731)) (node (lf 855786745484361882) (lf 1026926278626541632) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 1080976072969682998) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 101166210834470) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 119855827861590) (lf 999906881764573252) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 1116987273641295912) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 9150539925943575281722) (lf 65427854647335) (lf 65427854647335)) (node (lf 3547567) (lf 6494001586253917896712) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 855785093397463048) (lf 1335429)) (node (lf 127005875364007) (lf 1117018061242564708) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848774) (lf 1035930175722176552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355549855972) (lf 954868679756546112) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1663115) (lf 3473785) (lf 7674584206371291693076) (lf 1663115)) (node (lf 4228259887) (lf 112162668757016) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 8855256905078282829868) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 136347495612488) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 128653330571370) (lf 1071957876451164182) (lf 14161191059)) (node (lf 12349489300) (lf 819749700650844204) (lf 12349489300) (lf 12349489300)) (node (lf 12618104422856248672326) (lf 8634103141776224976940) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007677) (lf 8634103163766457532500) (lf 1007677) (lf 1007677))) (node (node (lf 2214846487) (lf 954868683179196480) (lf 828755801064947750) (lf 2214846487)) (node (lf 12819325087) (lf 126457528680550) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457250336) (lf 8486511180285328752694) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 5534689829625983565832) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7674755336560062316552) (lf 4630585349)) (node (lf 58827831877675) (lf 105563585773592) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 5771952168) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411765419) (lf 8043735284817523802176) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046286980775231620) (lf 102263909990407) (lf 7305766418486741418004) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 1080969471201902616) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540187664) (lf 7822284272944942678060) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16174948529) (lf 1117019159478976584) (lf 16174948529) (lf 16174948529))) (node (node (lf 10537312389) (lf 819749699509993516) (lf 101166075904032) (lf 10537312389)) (node (lf 105015642841239) (lf 100066027700278) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584816600607743361050) (lf 8633913996089433210934) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 8634085152666482901082) (lf 3162371) (lf 3162371))) (node (node (lf 35736342700049) (lf 123154362794056) (lf 7305793449980110340134) (lf 35736342700049)) (node (lf 12953567408) (lf 131951865233494) (lf 12953567408) (lf 12953567408)) (node (lf 15369789603) (lf 8043645209526441345082) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 6051207670890045292552) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 936825693675978764) (lf 13221798021)) (node (lf 1417261) (lf 13690535960) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 1008922871206674472) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726093) (lf 8412724209487914467392) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433759) (lf 9060401176) (lf 7231817313704694988822) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 131955086458904) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 1053936877918814252) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 1008926176989413466) (lf 1859795) (lf 1859795))) (node (node (lf 819742003734659206) (lf 100060390408199) (lf 114361557975072) (lf 819742003734659206)) (node (lf 94905178124558541550665754) (lf 981886983817871418) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 1008906378532159542) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 891787500862357512) (lf 3326217) (lf 3326217))) (node (node (lf 15235063971) (lf 128656551796842) (lf 909828291610361904) (lf 15235063971)) (node (lf 15235342531) (lf 1117019161895043174) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681061) (lf 954875283671515194) (lf 130307497681061) (lf 130307497681061)) (node (lf 3359035) (lf 101164196823048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79790579942186610048679940) (lf 3375473) (lf 7305586274501646270484) (lf 79790579942186610048679940)) (node (lf 130304007577771) (lf 1008900880973791256) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 1053965465221333032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503521126143398363182) (lf 125358016593992) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456909) (lf 102265051504698) (lf 6272640665065582018582) (lf 11879456909)) (node (lf 1466419) (lf 1080992560946429976) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 8634031084182186917932) (lf 14832804051) (lf 14832804051)) (node (lf 16712130743) (lf 1117024662674407536) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073885339) (lf 102263641669690) (lf 7231889378995314442276) (lf 120409073885339)) (node (lf 1564735) (lf 1116998271174115392) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 8412670160794827784246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277077) (lf 101166881923120) (lf 3277077) (lf 3277077))) (node (node (lf 15369281699) (lf 126452897726550) (lf 999907981276201030) (lf 15369281699)) (node (lf 117111747289221) (lf 112162400288808) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012120989734) (lf 8265123232001670463546) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342661) (lf 7453232278088559411208) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 828755799051681800) (lf 90117)) (node (lf 1368103) (lf 1035947767908483083) (lf 7305793463174249873470) (lf 1368103)) (node (lf 1026932878448541828) (lf 1035927976698888232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 8486511182484352008250) (lf 16040911047) (lf 16040911047))) (node (node (lf 79174032212100) (lf 3539313) (lf 738671705165398036) (lf 79174032212100)) (node (lf 130304007577765) (lf 1116987273641295896) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 1117024657037197352) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 116554004594760) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 936845489248239752) (lf 13691486343) (lf 828755799991205910) (lf 936845489248239752)) (node (lf 1466515) (lf 102265050841128) (lf 1466515) (lf 1466515)) (node (lf 117112149942421) (lf 1080958476085805100) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161204) (lf 1117009263874195540) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539944263818) (lf 102263910219834) (lf 882806693040783396) (lf 8043618172539944263818)) (node (lf 34638576148527) (lf 123155772080200) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321423) (lf 981884780365398070) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 936856482887630916) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3473749) (lf 999900281473581064) (lf 1597575)) (node (lf 26940786663461) (lf 1117019159478976523) (lf 26940786663461) (lf 26940786663461)) (node (lf 126457663250566) (lf 112163071459368) (lf 126457663250566) (lf 126457663250566)) (node (lf 16644964580) (lf 1035933474257174592) (lf 16644964580) (lf 16644964580))) (node (node (lf 1206988890464952330) (lf 3375485) (lf 7305658332095684329492) (lf 1206988890464952330)) (node (lf 4228243495) (lf 1026922976333217816) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 7822257251347178405932) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792661942320) (lf 1080983764853276744) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 102263909990440) (lf 7674737329858134196246) (lf 14161240211)) (node (lf 34638307680295) (lf 954857689472204844) (lf 34638307680295) (lf 34638307680295)) (node (lf 1835220) (lf 8855491092258906521644) (lf 1835220) (lf 1835220)) (node (lf 1941725) (lf 9150666041026793046100) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 1053947875249963072) (lf 828759099599880230) (lf 6375596059)) (node (lf 35738356162593) (lf 981901277469032532) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305041) (lf 8855464076158700388406) (lf 15101305041) (lf 15101305041)) (node (lf 3309861) (lf 6493920521460625080328) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 6124985642184786214924) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 123155772080152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509478091) (lf 131948912115752) (lf 129206509478091) (lf 129206509478091)) (node (lf 1062978719843958954) (lf 8855392024062220468288) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187979) (lf 9060024344) (lf 8191237155624174780436) (lf 1187979)) (node (lf 35737416622121) (lf 123151745351704) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353741) (lf 8486367059599694495788) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 981901280690258004) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 954857688331354156) (lf 882796790993436704) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1008906382558887990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 7822284278442500816950) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 9150639022727563657306) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 131950724382792) (lf 8191291208715307974694) (lf 10625756967207516225552)) (node (lf 5570601027) (lf 1053962170041974874) (lf 5570601027) (lf 5570601027)) (node (lf 15772442787) (lf 9150449853951027707962) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 7231799291609604079624) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3539303) (lf 7305658327697637818380) (lf 581639)) (node (lf 33538124898341) (lf 125351036780568) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 123151745466408) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 8634103152771341254720) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140957193) (lf 126452897726488) (lf 792716001010778134) (lf 1140957193)) (node (lf 132504104607919) (lf 1080980466318344216) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 1008918478260535340) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 1117012568046501978) (lf 958565) (lf 958565))) (node (node (lf 1261021641035644936) (lf 100064618528822) (lf 936856480001851424) (lf 1261021641035644936)) (node (lf 105015911276699) (lf 1116994972639232058) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305045) (lf 1116992771199664182) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 101165137092630) (lf 3293453) (lf 3293453))) (node (node (lf 15235113123) (lf 116557561380948) (lf 8191237171017337569328) (lf 15235113123)) (node (lf 46734143692867) (lf 837764092583575592) (lf 46734143692867) (lf 46734143692867)) (node (lf 130307497435301) (lf 1117004870257147962) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 6125057697579801018376) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 7674611221371986198536) (lf 286731)) (node (lf 56628540153895) (lf 1117012563684425818) (lf 8191291225207982391364) (lf 56628540153895)) (node (lf 56629748359235) (lf 102259413696552) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 8634103149472806371386) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 3506547) (lf 882786895388737556) (lf 106507)) (node (lf 1062946280693907620) (lf 1008906378532012056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 918834391084875820) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 1053958868151468104) (lf 16040943847) (lf 16040943847))) (node (node (lf 5570207763) (lf 10470121558) (lf 7674638250666331865110) (lf 5570207763)) (node (lf 12550824099) (lf 116558702215208) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 8634058105779951190060) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040055) (lf 8855419056655101018196) (lf 2040055) (lf 2040055))) (node (node (lf 121506572181645) (lf 1035930175722176523) (lf 1071957877390688292) (lf 121506572181645)) (node (lf 12953575611) (lf 131951865233480) (lf 12953575611) (lf 12953575611)) (node (lf 1008928926708908190) (lf 1116992771199778870) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 5534653800828964536328) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3408215) (lf 7453367386077380771848) (lf 1335443)) (node (lf 1333091880732508196) (lf 1117021359777448042) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535120453641) (lf 1008911876090232872) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 954875284074168384) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552868493) (lf 3473789) (lf 7231916391796985692180) (lf 112711552868493)) (node (lf 11879702695) (lf 1116994970222805016) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8412553061706957799468) (lf 1712209) (lf 1712209)) (node (lf 132507192107185) (lf 1053965465221333064) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981044251920580612) (lf 9060401192) (lf 828752501724708890) (lf 10182981044251920580612)) (node (lf 65424633159703) (lf 1026915283510263852) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644833492) (lf 837769591081353270) (lf 16644833492) (lf 16644833492)) (node (lf 16577716415) (lf 1080987063388209238) (lf 16577716415) (lf 16577716415))) (node (node (lf 12819095707) (lf 13690798091) (lf 855785095410728998) (lf 12819095707)) (node (lf 11806208975238779502624) (lf 1053958871507091540) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7181475939) (lf 8855491097756464660534) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 7305577260705321746440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 7453151215494289850380) (lf 11074084997)) (node (lf 129205167038635) (lf 131951865233432) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314800843) (lf 119860458373160) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742821) (lf 1080969471202082880) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 100059182202891) (lf 8191246162823429537812) (lf 1695889)) (node (lf 62125695672361) (lf 131948912115736) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670284) (lf 112161729347628) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007667) (lf 1053958874728317012) (lf 1007667) (lf 1007667))) (node (node (lf 84022336846697872777953286) (lf 1008900883859898412) (lf 101166881308704) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 1080963976596946998) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253867162) (lf 8412580088802280210486) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 8855491123045232099428) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 116561923891284) (lf 909828291207708714) (lf 2617548835)) (node (lf 6644359235) (lf 1035951070067343456) (lf 6644359235) (lf 6644359235)) (node (lf 13134604257418382426148) (lf 981886979388538938) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211569) (lf 8191029983444245594120) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3457387) (lf 936849886958714892) (lf 1630343)) (node (lf 26941055082509) (lf 136347495235608) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 131948912230440) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8855491103254022799424) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 136348502523928) (lf 936831191234117654) (lf 2214731785)) (node (lf 132504104607889) (lf 1117012562409111576) (lf 132504104607889) (lf 132504104607889)) (node (lf 981901281160872082) (lf 1080976072298594348) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147479) (lf 1080987069562355808) (lf 8121147479) (lf 8121147479))) (node (node (lf 10404224882845061103626) (lf 1008906381418037302) (lf 6272640672762163413028) (lf 10404224882845061103626)) (node (lf 104466155454618) (lf 105563585953856) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832803997) (lf 1008918478931623990) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 792724801734443046) (lf 3244303) (lf 3244303))) (node (node (lf 24741763391493) (lf 1053958870097805396) (lf 891820490707484740) (lf 24741763391493)) (node (lf 11953868501719538221060) (lf 94563771711528) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808365607) (lf 8412670162993851039802) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440961) (lf 7231862342004387381256) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 7305703361494888349704) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1035953265466703883) (lf 8191291226307494019142) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 981886979388424232) (lf 56630687948871) (lf 56630687948871)) (node (lf 16711999717) (lf 8855491099955487916090) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155211) (lf 3408249) (lf 6125057704176870785044) (lf 1155211)) (node (lf 1433647) (lf 1116992771199516696) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8264961094718503436332) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 126450683002952) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 123155772432480) (lf 909828289865531414) (lf 10134659219)) (node (lf 12013838485) (lf 128653330300968) (lf 12013838485) (lf 12013838485)) (node (lf 65427317907527) (lf 8486511174787770613804) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007675) (lf 8634085149367948017748) (lf 1007675) (lf 1007675))) (node (node (lf 990878240020267148) (lf 1116994971498381370) (lf 8191246171619522560036) (lf 990878240020267148)) (node (lf 12953575583) (lf 119860458913882) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 8855419040162426601526) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178785) (lf 7231754255613330292744) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3391835) (lf 7674737322161552801800) (lf 872488965)) (node (lf 1400875) (lf 94568469331992) (lf 1400875) (lf 1400875)) (node (lf 1477224663142154248) (lf 1116998268757737512) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407546245291) (lf 1053954475876499520) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 6346382602072256233604) (lf 9059893259) (lf 882806691967041556) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 1008911876090232856) (lf 12819226795) (lf 12819226795)) (node (lf 62127843385361) (lf 9150422824656682041388) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177937) (lf 1117018059967332424) (lf 16175177937) (lf 16175177937))) (node (node (lf 10537312403) (lf 131950455947304) (lf 882806692369694746) (lf 10537312403)) (node (lf 105015777091751) (lf 1116987276057837612) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 8264979114614571089974) (lf 52232909840411) (lf 52232909840411)) (node (lf 16510599358) (lf 1080992560946430038) (lf 16510599358) (lf 16510599358))) (node (node (lf 14966841503) (lf 119852807815175) (lf 936849888703545382) (lf 14966841503)) (node (lf 106115624272048) (lf 125354795368534) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504023779) (lf 918839889582620730) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 8781316786604770230280) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 7231799293808627335180) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 102258474024984) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478226456714) (lf 131955086458920) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315693613) (lf 8634058116775067467840) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302663) (lf 13691314200) (lf 8191291198819703324692) (lf 1302663)) (node (lf 62125695639569) (lf 123158993305624) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898653840) (lf 1008900880974020652) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023651) (lf 126457528238166) (lf 2023651) (lf 2023651))) (node (node (lf 86871553228934) (lf 1116987274916986924) (lf 104465953177632) (lf 86871553228934)) (node (lf 1531963) (lf 112162669559866) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 954863182198407222) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 666607519493423112) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 125358016880740) (lf 855785096081817648) (lf 11208532131)) (node (lf 15235326147) (lf 1080989265364385892) (lf 15235326147) (lf 15235326147)) (node (lf 15906676963) (lf 1053944574500208698) (lf 15906676963) (lf 15906676963)) (node (lf 3408183) (lf 738665108095631368) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 6493929535256949604372) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 94562832187416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1080983764853276712) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897071) (lf 13690912840) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088337) (lf 100066027552775) (lf 7231862349700968775702) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 1080987063388209176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308438262509879316) (lf 8265096202707324796972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 1117019165116268646) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 1053942377423388726) (lf 6494019616045590200356) (lf 120407194837147)) (node (lf 4362575931) (lf 1035933477881299008) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034775) (lf 1117004869988712502) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 882796794684669990) (lf 3178773) (lf 3178773))) (node (node (lf 10773348921001831055364) (lf 119856096297046) (lf 1071964475802632260) (lf 10773348921001831055364)) (node (lf 125907840311491) (lf 837769590141796392) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219142) (lf 981886979388653626) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3178821) (lf 828753600028393480) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 882806691161735176) (lf 1597573)) (node (lf 819750800901554310) (lf 1053968763756265483) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 1053944574500093992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549855972) (lf 105558888218688) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1155085) (lf 3506553) (lf 8191093040436098662420) (lf 1155085)) (node (lf 7449485359) (lf 954865381221548056) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 9150404810258172526636) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792662171728) (lf 1008926169741606984) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403111059) (lf 131951865454704) (lf 7305793441184017317910) (lf 10403111059)) (node (lf 101167016476820) (lf 837764099160358956) (lf 101167016476820) (lf 101167016476820)) (node (lf 12618104422856248672278) (lf 8855464070661142249516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 893021) (lf 9150611997831264501844) (lf 893021) (lf 893021))) (node (node (lf 4228128799) (lf 981890280943468608) (lf 7010528451209908797478) (lf 4228128799)) (node (lf 12819292335) (lf 128656551936106) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323032608) (lf 8634085132875273601078) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326241) (lf 5682263782215928414216) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 8191264170624869285896) (lf 1409392645)) (node (lf 58827831894059) (lf 10469572632) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175256455500754599946) (lf 119852807815208) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129207851638955) (lf 8265096213702441074752) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 385041) (lf 9060401163) (lf 7674701299961603538964) (lf 385041)) (node (lf 16040583343) (lf 1116998268757737496) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078771728) (lf 864785692227010604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1085498367919390896) (lf 1080992560946430024) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670533) (lf 837764098019508268) (lf 891802890870751264) (lf 117108525670533)) (node (lf 135802505322647) (lf 112162401124406) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 8855274924974350483510) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 8634103167064992415834) (lf 3195139) (lf 3195139))) (node (node (lf 53330676293657) (lf 125353386082376) (lf 7674728331454972461094) (lf 53330676293657)) (node (lf 12953518256) (lf 136349911810134) (lf 12953518256) (lf 12953518256)) (node (lf 15772475619) (lf 8265006138411358617658) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 6124994647185017716744) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3359079) (lf 999876089398689804) (lf 1105927)) (node (lf 26941055131685) (lf 116553870016536) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 1026937269984591912) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726061) (lf 8486511185782886891584) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695903) (lf 119855827861528) (lf 7305604289999667413014) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 136353133035544) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6107619411) (lf 1080958476085690412) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1026940575498928218) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 100064618414134) (lf 122058139484192) (lf 18143619768341)) (node (lf 94905178124558541550600218) (lf 1008908581582143546) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 1026920777310076982) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 891787501265010696) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 131955086647408) (lf 936849889374634032) (lf 11476983971)) (node (lf 14161633475) (lf 1080992563899269226) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 112162668986426) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 882780298318970888) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 7674521155976508391444) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 1026915279751708696) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 1080987063388209192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 126457528238152) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 10469572615) (lf 828753600967917590) (lf 14026940557)) (node (lf 3959873587) (lf 1117021358502264856) (lf 3959873587) (lf 3959873587)) (node (lf 14295916741) (lf 8855392013067104190508) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 1008922871206690900) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 102263910105146) (lf 828759099465662500) (lf 120409073901723)) (node (lf 35738356244535) (lf 13691486280) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393488019486) (lf 8486457137089800208438) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293461) (lf 882802292242808880) (lf 3293461) (lf 3293461))) (node (node (lf 11611185285) (lf 126450683002891) (lf 1071965575314260038) (lf 11611185285)) (node (lf 125907840311429) (lf 954863182198259752) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911075) (lf 8634058113476532584506) (lf 16040911075) (lf 16040911075)) (node (lf 3162439) (lf 7674593206973476683784) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 7010528434717234380808) (lf 155653)) (node (lf 30239321546787) (lf 1053962168632688730) (lf 8191237178713918963774) (lf 30239321546787)) (node (lf 1026937276495052932) (lf 1053942375476805672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 8634085135074296856634) (lf 16040911015) (lf 16040911015))) (node (node (lf 9195012228) (lf 3359091) (lf 747678904554356756) (lf 9195012228)) (node (lf 130304007577741) (lf 864791188308672536) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 6863008545114027376684) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 981901273039798344) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 13691486347) (lf 828759098526138390) (lf 1543675923)) (node (lf 12550856883) (lf 105563585773608) (lf 12550856883) (lf 12550856883)) (node (lf 14832804037) (lf 1116987273641639980) (lf 14832804037) (lf 14832804037)) (node (lf 206716307161204) (lf 8265123246295321624660) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618171440365453450) (lf 981886982677020730) (lf 891813892295540772) (lf 8043618171440365453450)) (node (lf 106115691405495) (lf 125354795368520) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321375) (lf 1035927976699150390) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 999906877268279364) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1071957875511640072) (lf 1204363)) (node (lf 22542605918217) (lf 1117019160754192486) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 954868679756480552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 1053947873035092032) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3391869) (lf 7674593213570546450452) (lf 95117487743109)) (node (lf 7449468967) (lf 1035930175722176536) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 837764094462738476) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792527724592) (lf 1117012562409111624) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1220629) (lf 105562444922920) (lf 8191246163922941165590) (lf 1220629)) (node (lf 34638307680279) (lf 94568469676076) (lf 34638307680279) (lf 34638307680279)) (node (lf 16644833492) (lf 9150638997438796218412) (lf 16644833492) (lf 16644833492)) (node (lf 1933532) (lf 1053962166686400598) (lf 1933532) (lf 1933532))) (node (node (lf 4228112407) (lf 1116998269764829248) (lf 7305703377987562766374) (lf 4228112407)) (node (lf 35738221944865) (lf 1008922875233304660) (lf 35738221944865) (lf 35738221944865)) (node (lf 123709958095056) (lf 8634112154473037873206) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162407) (lf 828743704423596040) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 6493920523659648335884) (lf 4630814725)) (node (lf 129204361732267) (lf 125354795368472) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410282221763) (lf 136347495497768) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071985919098699946) (lf 9150539929242110165056) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187975) (lf 9328459800) (lf 8781532965983954173972) (lf 1187975)) (node (lf 62126769446959) (lf 125351037042712) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556881) (lf 8633941012189639344172) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 1008922878454530132) (lf 974899) (lf 974899))) (node (node (lf 30238247673875) (lf 94567328825388) (lf 891803990382395424) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 1026920781068402742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 864791189785149494) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 9150666044325327929434) (lf 3449251) (lf 3449251))) (node (node (lf 87046201075363972919787536) (lf 136348502523976) (lf 828759099868315690) (lf 87046201075363972919787536)) (node (lf 6644342851) (lf 1080983767806247002) (lf 6644342851) (lf 6644342851)) (node (lf 8634112179769926238370) (lf 112162668871738) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457325) (lf 7305586267904576503816) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3359083) (lf 828759097855049740) (lf 1122439)) (node (lf 24741897609229) (lf 126450682626072) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 125351037157416) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676909) (lf 8855464081656258527296) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 128651921014808) (lf 101165136347158) (lf 2214731789)) (node (lf 106114751766673) (lf 128649974693912) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 1026932876770050092) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 1026943874033811552) (lf 958549) (lf 958549))) (node (node (lf 1269787) (lf 100064886964278) (lf 999906875724562464) (lf 1269787)) (node (lf 105015911211163) (lf 105563585839168) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 954875283403079734) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 882787998188994582) (lf 3326221) (lf 3326221))) (node (node (lf 8338730055520019054755) (lf 1008922871206674439) (lf 7674737344151785357360) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 864785690750451752) (lf 55531042021443) (lf 55531042021443)) (node (lf 1062975421309026468) (lf 954865381355978810) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3260747) (lf 8191120055436793167880) (lf 286739)) (node (lf 30239724199971) (lf 1035951068658057312) (lf 8781587035567761784900) (lf 30239724199971)) (node (lf 47834058006599) (lf 112162668757032) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 8855464078357723643962) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 3539315) (lf 891794094777696276) (lf 221195)) (node (lf 1062946280693907596) (lf 1026920777309929496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 7822239236948668891180) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 1080980466318344264) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812127763) (lf 119857237516378) (lf 855785094336987158) (lf 1812127763)) (node (lf 12550824083) (lf 10469687336) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 8855419034664868462636) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039993) (lf 9150566961834990714964) (lf 2039993) (lf 2039993))) (node (node (lf 86321998758028) (lf 1035930178205564986) (lf 7305793448880598712356) (lf 86321998758028)) (node (lf 106115691372703) (lf 136349911810120) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843297) (lf 8265123229802647207990) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 630578716770140168) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3424599) (lf 8191237149027105013768) (lf 1597587)) (node (lf 1333088032240467976) (lf 1117024658043895920) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120437257) (lf 1026926274868150312) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 981896881838440512) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093893) (lf 3506557) (lf 7305703368091958116372) (lf 112710479093893)) (node (lf 12819243183) (lf 105557948629016) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 8486340038001930223660) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194321) (lf 1035953265466703944) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182981044251920580612) (lf 123154362794024) (lf 6272640667264605274138) (lf 10182981044251920580612)) (node (lf 11437512784544503578662) (lf 1035922482765021228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 918836590779252790) (lf 1794139) (lf 1794139)) (node (lf 16040845503) (lf 1053968763756265558) (lf 16040845503) (lf 16040845503))) (node (node (lf 14966579355) (lf 13691347016) (lf 882806693175001126) (lf 14966579355)) (node (lf 1441187619047604256) (lf 1080980469271363668) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806339) (lf 9150639002936354357302) (lf 6778806339) (lf 6778806339)) (node (lf 3326247) (lf 7453151213295266594824) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 7674512144379207122956) (lf 13221568645)) (node (lf 129205167022243) (lf 136349911810072) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 123158993305640) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 1116998268757917760) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 102258473893895) (lf 8781541973183208931348) (lf 1302667)) (node (lf 62126769446957) (lf 136347495497752) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322190992) (lf 954857684640268332) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811091) (lf 1080980472492589140) (lf 811091) (lf 811091))) (node (node (lf 84023517438318590189256710) (lf 1035922479140667403) (lf 882802288551657504) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 1116992773615976502) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253801626) (lf 8633941017687197483062) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 9150639028225121796196) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 119860458741850) (lf 936849888971980842) (lf 2886000675)) (node (lf 13356277955) (lf 1053965468576858208) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 1008908577555415098) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260721) (lf 6272586614173472079880) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1122313) (lf 3506539) (lf 7305793435686459179020) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 819749693805658136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 136347495612456) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 9150639008433912496192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 10470088744) (lf 6125057705276382412822) (lf 3288473609)) (node (lf 864788446912544912) (lf 1026943867054456856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1117004869317623852) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 1053967670821339236) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368998033136959498) (lf 1026920779927552054) (lf 6494001601647080685604) (lf 10404368998033136959498)) (node (lf 104466155389082) (lf 981890282352754752) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832738461) (lf 1026932877441138742) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 792724802137096230) (lf 3260687) (lf 3260687))) (node (node (lf 55528357437477) (lf 1117009264881107028) (lf 909834889216999492) (lf 55528357437477)) (node (lf 11953940559313576148996) (lf 1008900880973791272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 56631493189671) (lf 8634031091878768312378) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473729) (lf 7305649318299359805448) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 7674638242969750470664) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1080989263955099748) (lf 8781587036667273412678) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 1008908577555300392) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712081639) (lf 9150639005135377612858) (lf 16712081639) (lf 16712081639))) (node (node (lf 1269899) (lf 3424633) (lf 6493992585651732906004) (lf 1269899)) (node (lf 3288719403) (lf 864793387331960856) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 8412535047308448284716) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 128649974693960) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 125354795688036) (lf 936849887629803542) (lf 10403094675)) (node (lf 12416491669) (lf 131951865233448) (lf 12416491669) (lf 12416491669)) (node (lf 52232641372183) (lf 8634085127377715462188) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007725) (lf 8855446078252865290324) (lf 1007725) (lf 1007725))) (node (node (lf 120956816359564) (lf 105562176553024) (lf 8191291207615796346916) (lf 120956816359564)) (node (lf 12819325111) (lf 123158993797216) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457348640) (lf 9150566945342316298294) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211553) (lf 7305541231908302716936) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 8191246156226359771144) (lf 1409359877)) (node (lf 32438747504683) (lf 100066027552792) (lf 32438747504683) (lf 32438747504683)) (node (lf 1477224663142137864) (lf 13690798120) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407411962059) (lf 1117004870659801152) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7526974222789667537028) (lf 10470088715) (lf 891813891221798932) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 1026926274868150296) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192721) (lf 864785691287486508) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177905) (lf 1053968763756265544) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108525670547) (lf 131950724382760) (lf 936849887898239002) (lf 117108525670547)) (node (lf 105015777091735) (lf 837769596718497846) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961290) (lf 8412553067204515938358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 15973728446) (lf 1117024657037197398) (lf 15973728446) (lf 15973728446))) (node (node (lf 35736342749209) (lf 119855827861576) (lf 999900283486847014) (lf 35736342749209)) (node (lf 106115624272048) (lf 126454307012694) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772459235) (lf 7822284280641524072506) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 5682272789415183171592) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 7674521151578461880332) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 105557411561496) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 136353133035560) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 8855419045659984740416) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433735) (lf 13691346968) (lf 8781587009179482718228) (lf 1433735)) (node (lf 62126769446929) (lf 125358016593944) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 1026915279751938092) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 131955086458966) (lf 2023635) (lf 2023635))) (node (node (lf 100065692762246) (lf 837769595577647158) (lf 107764488110112) (lf 100065692762246)) (node (lf 34638576050203) (lf 954865386053599290) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321755) (lf 100061330079798) (lf 6510321755) (lf 6510321755)) (node (lf 3260681) (lf 666607519896076296) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 125358016913508) (lf 882806693846089776) (lf 11476967587)) (node (lf 13624729795) (lf 1117018062383415396) (lf 13624729795) (lf 13624729795)) (node (lf 15369789637) (lf 1080966172667084858) (lf 15369789637) (lf 15369789637)) (node (lf 3424567) (lf 747672307484590088) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 828744804740546580) (lf 40134926016521)) (node (lf 97318390292645) (lf 954857684640038936) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1026943867054456872) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076833871) (lf 119860458373192) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436219409) (lf 100066027552779) (lf 7305649325995941199894) (lf 5436219409)) (node (lf 1080969475564880016) (lf 1035953265466703896) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12544308434414017740820) (lf 8412670155297269645356) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040055) (lf 1080992567120494698) (lf 2040055) (lf 2040055))) (node (node (lf 102814874558611) (lf 1053942377691824182) (lf 828755800930730020) (lf 102814874558611)) (node (lf 4094124077) (lf 1053947876390813760) (lf 4094124077) (lf 4094124077)) (node (lf 53332690001999) (lf 8043735279319965663286) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 101166479269930) (lf 3195157) (lf 3195157))) (node (node (lf 11611185315) (lf 123154362794070) (lf 909835988728627270) (lf 11611185315)) (node (lf 125908377182403) (lf 864791188308672552) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 1008908577555529786) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3195205) (lf 7231871349203642138632) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 891813890416492552) (lf 1138823)) (node (lf 1035923583015338118) (lf 1080990363466727526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113263053914246) (lf 1080966172666970152) (lf 113263053914246) (lf 113263053914246)) (node (lf 16108011748) (lf 981890277923422272) (lf 16108011748) (lf 16108011748))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 6494001592850987663380) (lf 9887652990688889487364)) (node (lf 3154468903) (lf 102260353220632) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 7084387488397454164012) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662171696) (lf 1026940568519524424) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013723795) (lf 136349911933048) (lf 7453367393773962166294) (lf 12013723795)) (node (lf 11946721428) (lf 864785696924631084) (lf 11946721428) (lf 11946721428)) (node (lf 12618104419007622332438) (lf 9150611975841031946284) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 892989) (lf 9150621005030519259220) (lf 892989) (lf 892989))) (node (node (lf 6375612447) (lf 1008911878976176192) (lf 7453250308979743342630) (lf 6375612447)) (node (lf 12819292319) (lf 131955086819440) (lf 12819292319) (lf 12819292319)) (node (lf 15101321437) (lf 8855446061760190873654) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 666607513789169672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3244383) (lf 8191291192222633558024) (lf 2483134469)) (node (lf 58827831861283) (lf 13691486232) (lf 58827831861283) (lf 58827831861283)) (node (lf 12175328513094792527882) (lf 123151745351720) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071986469458690250) (lf 8412670166292385923136) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385055) (lf 136348502523915) (lf 7305793440084505690132) (lf 385055)) (node (lf 1450033) (lf 13690798104) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 8043645201829859950636) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007733) (lf 1117021358502264904) (lf 1007733) (lf 1007733))) (node (node (lf 14295474325) (lf 94567060275244) (lf 936838887815544864) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 954863187030343734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 9150422830154240180278) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227907) (lf 8634112174264247173210) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293649) (lf 126452897726536) (lf 8191237165519779430438) (lf 53330676293649)) (node (lf 1597507) (lf 1008926173768187994) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 8412580091001303466042) (lf 15504007363) (lf 15504007363)) (node (lf 3326251) (lf 6272568599774962565128) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3408231) (lf 828752500785184780) (lf 73735)) (node (lf 33538393350187) (lf 5771690008) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 1053958868151468072) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 8634085138372831739968) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 123154362794008) (lf 7674539171474529533974) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 1008922871206674456) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5839151171) (lf 1116987273641525292) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 1035947774753685594) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 112162400985142) (lf 130854232637472) (lf 13745439023113)) (node (lf 94905178115550791936065562) (lf 1026922980091658298) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14832853205) (lf 1035927976699035702) (lf 14832853205) (lf 14832853205)) (node (lf 3195149) (lf 936830094205911060) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 131955086680176) (lf 1071957878195994672) (lf 12013854883)) (node (lf 15235375299) (lf 1117021360918298730) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 1008918479200059450) (lf 15906676933) (lf 15906676933)) (node (lf 3440955) (lf 891787497707929608) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605864921497911300) (lf 3441009) (lf 8191029990041315360788) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 1035922479140667416) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 1053967664244621352) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090855) (lf 128656551526472) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 10470088776) (lf 7231871356900223533078) (lf 11879456905)) (node (lf 1499315) (lf 1117024657037197336) (lf 1499315) (lf 1499315)) (node (lf 14295916693) (lf 9150539918246993887276) (lf 14295916693) (lf 14295916693)) (node (lf 2023607) (lf 1035944469373567060) (lf 2023607) (lf 2023607))) (node (node (lf 120409073868947) (lf 112162669420602) (lf 7305703376888051138596) (lf 120409073868947)) (node (lf 35738356244527) (lf 116558702215240) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195727) (lf 8634031089679745056822) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 107764488560708) (lf 3162391) (lf 3162391))) (node (node (lf 15369347237) (lf 131950455947350) (lf 936859785516154954) (lf 15369347237)) (node (lf 125908377182341) (lf 981884780365135912) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 8855419042361449857082) (lf 15504007367) (lf 15504007367)) (node (lf 3211591) (lf 8191102041038283653128) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 7231889363602151653384) (lf 286725)) (node (lf 56627600613411) (lf 1080983766396960858) (lf 7674737351848366751806) (lf 56627600613411)) (node (lf 1026937276964839556) (lf 1080963973643681832) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577781959) (lf 8855446063959214129210) (lf 16577781959) (lf 16577781959))) (node (node (lf 9664798854) (lf 3391859) (lf 792714901499150356) (lf 9664798854)) (node (lf 130303739076749) (lf 100060390408216) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 7084369473998944649260) (lf 6376005711) (lf 6376005711)) (node (lf 16175194319) (lf 1008922871206674504) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812111379) (lf 116558702633044) (lf 7231916392896497319958) (lf 1812111379)) (node (lf 12282388643) (lf 10469572648) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 8265123224305089069100) (lf 14832803989) (lf 14832803989)) (node (lf 206716307161204) (lf 8486484175180238897236) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539877081226) (lf 1008908580441292858) (lf 909828290805055524) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 126454307012680) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070927) (lf 1053942375477067830) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 999906877670932548) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3539285) (lf 7305766411889671651336) (lf 1335435)) (node (lf 26940786663433) (lf 1080992562489983082) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 105558888153128) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1080969471201968192) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 3416479) (lf 8191102047635353419796) (lf 95118293082253)) (node (lf 7449600047) (lf 1053944574500093976) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8043618180232095678508) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 1026943867054456904) (lf 16175194349) (lf 16175194349))) (node (node (lf 46730922074131) (lf 9060286504) (lf 7674755344256643710998) (lf 46730922074131)) (node (lf 30239992635415) (lf 981879287236476972) (lf 30239992635415) (lf 30239992635415)) (node (lf 2031828) (lf 9150666019036560490540) (lf 2031828) (lf 2031828)) (node (lf 16577847519) (lf 1080983764853276758) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596055) (lf 13690798087) (lf 7453277330577507614758) (lf 6375596055)) (node (lf 1441187619047702576) (lf 1026937273742819412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 8855473083357955145782) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 7010429355525432049672) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 7231790286609372577804) (lf 9463472261)) (node (lf 102815948431523) (lf 126454307012632) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 116561923440680) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941613) (lf 981890277923536960) (lf 1941613) (lf 1941613))) (node (node (lf 1302673) (lf 100059182202887) (lf 7453376399873705295892) (lf 1302673)) (node (lf 35737416605737) (lf 126450682888216) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 8855301941074556616748) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007715) (lf 1026937276964044884) (lf 1007715) (lf 1007715))) (node (node (lf 30238650343447) (lf 981879285827190828) (lf 936839987327189024) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 1035927980323160118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 8043645207327418089526) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 8634103170363527299168) (lf 3482023) (lf 3482023))) (node (node (lf 10625756967207516176400) (lf 136348770959432) (lf 882806693443436586) (lf 10625756967207516176400)) (node (lf 5033746499) (lf 1117012564825276506) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 954865381221662778) (lf 1876069) (lf 1876069)) (node (lf 3522861) (lf 7453160220494521352200) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3391851) (lf 7305703363693911605260) (lf 1237127)) (node (lf 33538124898317) (lf 128649974317080) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871693) (lf 126450683002920) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 9150611986836148224064) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473613) (lf 128652189450264) (lf 882787994900365334) (lf 3288473613)) (node (lf 132504104607917) (lf 1035947767908483096) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 1035940076024807468) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 1035951073288568928) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 981884783653765174) (lf 936857579513495584) (lf 50031738740763)) (node (lf 102816351084699) (lf 112163072213056) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 112162400550966) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 882787998591647766) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1008922871206674443) (lf 882809992917844030) (lf 1351717)) (node (lf 55531042054213) (lf 112161729118248) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 8043735281518988918842) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 6493992579054663139336) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3293515) (lf 828759097586614280) (lf 548883)) (node (lf 56628540137507) (lf 1035951066443415563) (lf 7674755370644922777670) (lf 56628540137507)) (node (lf 56630151028807) (lf 954865381221548072) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 8634112156672061128762) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 3252619) (lf 936830091722489876) (lf 352267)) (node (lf 1062944631225090188) (lf 1053942375476805656) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 819749695953223724) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 123151745466440) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422740499) (lf 119857237549146) (lf 882806692101259286) (lf 3422740499)) (node (lf 12416606373) (lf 119857237147688) (lf 12416606373) (lf 12416606373)) (node (lf 52232641470535) (lf 9150566939844758159404) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007723) (lf 8412724220483030745172) (lf 1007723) (lf 1007723))) (node (node (lf 120956816408724) (lf 1053944576715079738) (lf 7674728330355460833316) (lf 120956816408724)) (node (lf 12953575607) (lf 116561924030548) (lf 12953575607) (lf 12953575607)) (node (lf 53332689952801) (lf 8412697182392592056374) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 6124949611188743929864) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3490135) (lf 8781532959386884407304) (lf 1597603)) (node (lf 1333091880732508168) (lf 1117024658312331376) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1477224663142154308) (lf 1053947873035026472) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 109412288167125515646877738) (lf 1008918479602712640) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552835717) (lf 3539325) (lf 7453277320681902964756) (lf 112711552835717)) (node (lf 16040468655) (lf 954868679756480536) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192783) (lf 8633913990591875072044) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194289) (lf 1053967664244621384) (lf 16175194289) (lf 16175194289))) (node (node (lf 1243039678052057092) (lf 123154631229480) (lf 828753601236353050) (lf 1243039678052057092)) (node (lf 11437512784544503578646) (lf 1053936881274535980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189259) (lf 7822257256844736544822) (lf 52233044189259) (lf 52233044189259)) (node (lf 16510730462) (lf 1080990361923141718) (lf 16510730462) (lf 16510730462))) (node (node (lf 12819095703) (lf 116557292929096) (lf 891813892429758502) (lf 12819095703)) (node (lf 1441187618913386528) (lf 1117009266290393172) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181492323) (lf 9150666024534118629430) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 7674512142180183867400) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 8191020978444014092300) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 94560953106456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 125358016593960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 8265123235300205346880) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433739) (lf 102258473893899) (lf 7674755343157132083220) (lf 1433739)) (node (lf 62125695672337) (lf 116561923440664) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360118928) (lf 94563771940908) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811059) (lf 1117009269511618644) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 1053936879865249836) (lf 891809487940616224) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 864793393506025530) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 9150449851752004452406) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 9150666049822886068324) (lf 3178761) (lf 3178761))) (node (node (lf 3422871587) (lf 119860458774618) (lf 1071957877793341482) (lf 3422871587)) (node (lf 13624713411) (lf 1080987066341130336) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1026922976333332538) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309873) (lf 828747002958528520) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852209157) (lf 3539307) (lf 7674737324360576057356) (lf 40133852209157)) (node (lf 90673421238059478307651596) (lf 837764092583575576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1008926169741606952) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856929871) (lf 9150666030031676768320) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957257) (lf 10470121512) (lf 6272631657866327261206) (lf 5435957257)) (node (lf 1080969475564880044) (lf 1035951066443415576) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 51132995625029) (lf 954857684774584364) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 1080989268585611364) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590957989897410068490) (lf 1035927978913873974) (lf 828753601907441700) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 1008911880117026880) (lf 102816283967642) (lf 102816283967642)) (node (lf 8265136760400524181660) (lf 1053954475205410870) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293455) (lf 101166210785318) (lf 3293455) (lf 3293455))) (node (node (lf 55528357404677) (lf 1117009265149542484) (lf 936856486981271620) (lf 55528357404677)) (node (lf 11953940565910847266820) (lf 1053936877918584872) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 61029808136231) (lf 8855392020763685584954) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 6272640657369000624136) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 8191147077034557440008) (lf 1204357)) (node (lf 127005875298467) (lf 1117018060974129252) (lf 8191291228506517274698) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 1026922976333217832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081637) (lf 112163071524928) (lf 16712081637) (lf 16712081637))) (node (node (lf 1400971) (lf 3449251) (lf 7305649324896429572116) (lf 1400971)) (node (lf 3288719399) (lf 102259413696536) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 8633895976193365557292) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 131948912230472) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 126454307012619) (lf 999900282413105174) (lf 12013707411)) (node (lf 12349489316) (lf 136349911810088) (lf 12349489316) (lf 12349489316)) (node (lf 65426780905495) (lf 8855446056262632734764) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007709) (lf 9150593983432754987092) (lf 1007709) (lf 1007709))) (node (node (lf 2214846491) (lf 105557948629003) (lf 6494019617145101828134) (lf 2214846491)) (node (lf 12819325103) (lf 125358017052772) (lf 12819325103) (lf 12819325103)) (node (lf 12986944728738600452128) (lf 8412724203990356328502) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244321) (lf 8190984947447971807240) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 8781541966586139164680) (lf 2483101701)) (node (lf 32438613270563) (lf 102265050841112) (lf 32438613270563) (lf 32438613270563)) (node (lf 1663051) (lf 116553870278696) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 954868679890862144) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7527046280383705464964) (lf 9060024331) (lf 936849887495585812) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1053947873035026456) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 918839888643096620) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507057660081) (lf 1080990361923141704) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295408787) (lf 136348770959400) (lf 7305793443383040573466) (lf 14295408787)) (node (lf 105015642841255) (lf 864791194482769974) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 8486340043499488362550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 135255903944894) (lf 8486511200076538052698) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 53330676293663) (lf 119852807815179) (lf 1071957877524906022) (lf 53330676293663)) (node (lf 12953567416) (lf 128653330301014) (lf 12953567416) (lf 12953567416)) (node (lf 15369789635) (lf 864793388808405050) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 675614713043927048) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 891789696731185164) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 4832165912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 981901273039798312) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726117) (lf 9150566950839874437184) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 116557292929048) (lf 828747003898052630) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 128656551526424) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 1035922479140896812) (lf 5839167571) (lf 5839167571)) (node (lf 2023603) (lf 136353133035606) (lf 2023603) (lf 2023603))) (node (node (lf 100066162565254) (lf 864791193341919286) (lf 108863999754272) (lf 100066162565254)) (node (lf 94905178124558541550665770) (lf 102265051070522) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869909) (lf 981884780365283382) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 738665113934135304) (lf 3293449) (lf 3293449))) (node (node (lf 12013838499) (lf 126457528238091) (lf 891813893100847152) (lf 12013838499)) (node (lf 14161600707) (lf 1080990364876013670) (lf 14161600707) (lf 14161600707)) (node (lf 15369789605) (lf 1116994970222919738) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 792708304429383688) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40134926082057) (lf 3342703) (lf 7231799298206673846292) (lf 40134926082057)) (node (lf 97318390292621) (lf 981879282806915096) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 1035951066443415592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 123158993305672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 100066028249142) (lf 7674584207470803320854) (lf 9731940489)) (node (lf 1080969475564863632) (lf 1080989262411497496) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544308438262509764628) (lf 8486457131592242069548) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130791) (lf 1117021364139524202) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 1080963975187660854) (lf 7010528450110397169700) (lf 120407060603027)) (node (lf 4362575917) (lf 1080969474155085888) (lf 4362575917) (lf 4362575917)) (node (lf 105784551419033653416149022) (lf 8265096208204882935862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227925) (lf 101166881873968) (lf 3227925) (lf 3227925))) (node (node (lf 125905692565667) (lf 123154631229526) (lf 936857586492899398) (lf 125905692565667)) (node (lf 125908377247941) (lf 100060390408232) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 1080966172667199546) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227973) (lf 7305658325498614562824) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 909828288926007304) (lf 1204359)) (node (lf 1035927981061849222) (lf 1080990361923141643) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177349128326) (lf 1116994970222805032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644882660) (lf 1008911876090298432) (lf 16644882660) (lf 16644882660))) (node (node (lf 1206973497100812292) (lf 3187075) (lf 828753600833699860) (lf 1206973497100812292)) (node (lf 4228243499) (lf 981886979388424216) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 837764093523214380) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510795824) (lf 1035947767908483144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 136349911965816) (lf 7674728322658879438870) (lf 14161207443)) (node (lf 12349374612) (lf 94568469561388) (lf 12349374612) (lf 12349374612)) (node (lf 16711950549) (lf 8855473077860397006892) (lf 16711950549) (lf 16711950549)) (node (lf 761917) (lf 8855491114249139077204) (lf 761917) (lf 761917))) (node (node (lf 2080595991) (lf 1035933474257109003) (lf 7674611237864660615206) (lf 2080595991)) (node (lf 7084410014100092207262) (lf 136353133330552) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 8486529194683838267446) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227941) (lf 6051198663690790535176) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8781587002582412951560) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 116558702215192) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813212455107) (lf 125351037042728) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071986469458690218) (lf 8486457142587358347328) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647199) (lf 10470088728) (lf 7453367392674450538516) (lf 647199)) (node (lf 26941189365801) (lf 5771952152) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573325) (lf 8265006130714777223212) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007735) (lf 1117024657037197384) (lf 1007735) (lf 1007735))) (node (node (lf 14295408773) (lf 112161729896492) (lf 765703198936973344) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 100066027814966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 864791188845625398) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293443) (lf 9150621008329054142554) (lf 3293443) (lf 3293443))) (node (node (lf 10625612834976808763408) (lf 128651921014856) (lf 7674737338654227218470) (lf 10625612834976808763408)) (node (lf 4765294659) (lf 1026940572277702746) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 8486367067296275890234) (lf 15504007331) (lf 15504007331)) (node (lf 3375405) (lf 6493929528659879837704) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3424615) (lf 6272640659568023879692) (lf 188423)) (node (lf 26941055131661) (lf 119852807553048) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1080980466318344232) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177933) (lf 8855446067257749012544) (lf 16175177933) (lf 16175177933))) (node (node (lf 7600842271574581133446) (lf 123154631229464) (lf 738672804677025814) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 1035944469373550616) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 954875282731991084) (lf 5839151123) (lf 5839151123)) (node (lf 135255098540210) (lf 1053962173263200346) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768329) (lf 954863185621057590) (lf 891817184522125344) (lf 18143619768329)) (node (lf 94905178124557991190806554) (lf 1053944577855930426) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14832853197) (lf 1053942375476953142) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 936830094608564244) (lf 3244301) (lf 3244301))) (node (node (lf 15235080355) (lf 136353133158520) (lf 7305793455477668479024) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1117024659453182064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 1026932877709574202) (lf 15906676901) (lf 15906676901)) (node (lf 3473723) (lf 936823494652723208) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014209030) (lf 3457393) (lf 7231817312605183361044) (lf 79791760605869320014209030)) (node (lf 130303739125901) (lf 1053936877918584856) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 1080992560946429992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 131955086458952) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026940553) (lf 10469572619) (lf 7305658333195195957270) (lf 14026940553)) (node (lf 1532083) (lf 94568469332008) (lf 1532083) (lf 1532083)) (node (lf 121510330785989) (lf 981879282807259180) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 1053958868151484500) (lf 16577781943) (lf 16577781943))) (node (node (lf 6862900449933387776138) (lf 954865384912748602) (lf 7674638258362913259556) (lf 6862900449933387776138)) (node (lf 35738356244511) (lf 10469687368) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321435) (lf 8855392018564662329398) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 114361558278224) (lf 3211543) (lf 3211543))) (node (node (lf 15369281669) (lf 131950724382806) (lf 999913478834339920) (lf 15369281669)) (node (lf 1026937276964839618) (lf 1008906378532012072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007335) (lf 9150566947541339553850) (lf 15504007335) (lf 15504007335)) (node (lf 3227975) (lf 8781397851398063046664) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p34960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fa9aec0ed25e1055e0338156a617198c392478d8cce0a2a3b3c04701ee4942060c0c1090e163c3b3889f0f26204c0e282cd097505be046816e884b01ac21242438066097c985824082df05bc3c68242a6b71c3429453598cb60a323dcc67f0e691e363dc878ca4a71b5439948118fca2042025c04b24a51e2644f8788a6af022c073826b007a02729aac10502b6052a9a9c1d3040148ee04b923a818303d424380c08edb1db4060535181d24baa3bcc8730ef14d3e34c84b8a69b1fec3a7534b80ba0244972933ca693220c3f887ef075d1da606087691013228440444538132114a9a3c2e901bd4b6e06092db0299115604c8454a68b10b425b5341834202349a0534387462d929a0c10d0652053a99fc0cb05e9028601980a0a67b120c02e83c70856105a99dd2e701391dc63b880c0a6731424295533780ba057c0a6533586f606fa98fc58f263d4cce3a98816a623057c98853318ece030295fd2bf0425221e45388870da14cbe35c82f4a65b0174112803700f14cae2c784bca6531ae417852cb81824b2c0e252cf80220304967873aa64f044c18c47bb907e1eea992c0670362054a3fbc88f0fed20063f28800a6470ec435782f4a5cf4b9c06053218ed20302968c35501824b440b5524f8182493c25b531f818212f4927d24f0ecd4c7601a805d01d601ec3bac77502514c6e97a81bea5b3074c96c53198ea61d7a11fc355047d4c5e2aa84db0ae614da95bc069256d4c56047823ea6270ddc16383aea54b4a943d847db914e1f6a988c05d01d606640df814b0f021e5a3dcc8730f714c3e1a48340a61b206c3f28764a6170274984c7bb107e1d8a983c0f905020bb2971c09301f20a049715305912a1faa3a1c74310354c0e0f3831ca6030aac10d47058e0a4bfe3908893114e22923d9c8810f651c1e37084d90aae1c1a3a4c74910494ade15592b69067229c41947e785a20e9a3ecc7d911621f9a44ac89711291dbe3b780c0a5fb0d241db52fb824a0c6240fc8a7103d1d361d3874d0fb11dd63ba88a10ea14be624e80de8f6f090406092cf0f6d4bde02580848f53223c3d452f58f2e1d4e4478752a5e3018411392f0829f017c06092db029d4bce45887d88f971edc3e582d8a5e300d403c475d91421d723e4c7c905b148fe3688721247e2212960c6d12582213a971c05101651e9e0478061039a4b8c12087a725df22843db52ed80c24b8a975c19725d3030404f92e78ece227c3ad52e590021d0e06087430ee11dae3b580c08fff223c3ff52e3839a084a708c2391c214b861e3851508354b7e02592508f9f1f3c06047cb91421f2a96ec099092e037a3c0c88f0f014b6e3c0888f0ed51f3e3b782db0e831d043e7477d913e1df295dc07901824aec3a752d9856e01a4199821aa5af21cc3c652d586660c5a969c19f02951e9644f87a48f1722843c547fb913e1fea968c78b259f22843b452cd8f260702965d2bb0f25060e04a8182a593031c176415182260542963c1bf258b04a43ca92c391421dd2960c8b111094af604b92bca4c7026493147ab8e821eaa433c8a710cd4afe3d580c10e821dba95ec2b304a5061e04a811b030d1f2606087c92577227c3b352b980d20adc95bc1d304354ad603482b703a6087243fc69d0e8f1d1c43f4081809a0202959c095030d1f5e34287308e971d2c3eb41df83ba077c36f470789e6209438387498e92226a3f3c7e707514ac60548480a55f1ba43815297a52e1f623a2c8950e8a1fac1d352ad8dde104428c52a785fa0c622cbc7210b2e4a9c45252aba4ce00c23a6c74d0fcd4aa63f387d191621f42953c8a710894a963a287eaa547157c39252a182920cba94fc20b0659222644486d0898f131c35d4821912e208294ec6f50e614a6e2c1928c8f0f1d243c352999072212c3f04831916220c294bc8b111214a563688835112e2222949c519103a20a64588828a5230dac1b6830b04a14a3e94586dea51b0bac17180dea51700ac01685c4a50f15b4943528983c60ad4128528781520642942c6f32507052428d52818566093a16ac2d503720eba93fc2b104a149f62b4866307ee11da423c7030b26134e44a8897108d132e26580cb09a549ee37284d709e149e600b802d0801075e0eb81d506dd49de1b5836f24eb025c0ea82b304a149ce1c5836a810b0194042524d87aa4932938c099093e0f5422a441d80d610723c1c8730f0549be2fe86070dbd49b617f8316a4d7034406b8030a4d31c8442988971151499e0eb81d90dbd4996035849f0839498e2508454a4c31c34295525f8952037a92ec11909d5496e2b2847c9077227c41d52598226050292bc565090149563338724a4a7019407e8082a4a30194041524f913e204a926c099093e113a2cfc59f0e49492e04c83cf2495107e03583cd083d020603280ff0101492e22b8497089d492639083a7114a229c3f4524783fe07e401852458cce490e2b68724a48314d43908831247f22c4451523d8c6648ee15a8252a473076c12752378dc21c142e59235912621464538850a46709b4918c7210f8a2204455522f8cce48b62b28724a4571b843758706a453048c0c047098dc21c22913c6e1244b1bb4383522389c6139401852218ca20b34352521f8e260bec1bd837306ad48762aa87110ae6136c29a521b859a19441365219841608aa381c6e10e05) (ReplayFast.packedGroup 6 0x4c5c4b88834a87f1c942b08916a87b1f744b8c8950e050d7e0468091011e1cbc39885710afe0de41c7838b140627ec4b8898b09b60bec1af92990a7550ee24d84c901bd50e6048808f0cba19545098a1b286f16ac317543589461a52a19c4d90a71002e3b5800b042550c6048848f109550be2b6928701be024c0c8542d8abe153aa15c3cd083950a602980b4a84f114c22a83cf24ad50962dd863ca80f039ca03542381ce00fc45554218ace0652a0fc0390852105c9a6807aa83b011c05a541b893a1a52a0cc0950b0615fc06f801f0301505e0d4811b02fd5056333847ea827150c91453af813a4ebc0e0541181fa503e0269250a6370e8c0cd931aa81b0694194814aa8171784201540984020c0418c5407807e02729d4c6572751060e0bf818302461522a02c2f101ba133a95fc053257d500e0d78152a803141c291536182024ca290bc5c326c1484690884870922483a908d217090a48429ffc5c50dbd4ff60498192a7f715ac39253f982264c921ecc3d907ae1b7a968c08f053e4b429fbc56508ed4e169c28356a7eb0ab41d8932ea7e74bac2005377850a4dda9f8c871106a14d29f7c6870e5d4fb617e8316a7d703f4043532f82024cba9f4c48710954f9e019809ea7cb00cc21693caa7c706c40ac53e18cb2190a9efd2a9074d4f7653393db8cb2490a9ecc68d0e5d4f5e3218918a7ab005492853d38caa4f4633f8640a79f0abc35782f0a79b11bc39253cb915a01ea9e4c6b70e494f1e1418724a78b037426653c383660e7a9e0c5690e494efe32f8724a77b0bc405b93bb8cbe490a92fc1b324bd4ee60a08117062d4ede2dd8642a6cb06bc0339364a76b054c016841ca76707049d8c09f275f1d743ca53ada5d6101292fc2bb24bd4eae2528422a75316d432153a78eee1d7a9d2d2c302554e8e99984b6a743044c0a9539fa5ea07029cec3cd2737129420e539980920212421c8311086164a9cbc49908394e5624c84cca7271acc3925391850e1c929c7c0fb031611bc05a538d805e100a9c5c66308ed4e269338200a70f1c3429352cd90964b329c2c7e30da14b1696281c0a7071e4c0e15379a6f20e7a9c0c2ff06dd4dfe12c80b6848703b414a808f04854df61dd839ea6f71d4c03e537985761cba9bbc471016d4dd60d78150a6e700ec04e47cb852a1f2c1205371902612da9b7c6590e494db63319242a6d717842025369905e21329b3c33526ab06bc0ab534b8b1a14aa9a2c10d032e1d7c3ad87610f021e243cc814b02d606fc190835307420e7a9a0c75f0eee04a299bc0fb08da02da998c3cd08094cae39087ef07514c763bf92c302514bae1e983d10dbd4b860288287257f11d405b521b8346212a458c70d06a122be0249250915b1d443ae809e868b1c34310433d867a1b5c1a240c181ea0302455c08b267522a603092be914f039497548a389164d2a11fc08f047d22860779344913f121c995489785464d02447c48d25c12226083931c910306649aa408380d6020a43bc199266d028604580a08f4f0a743d3407d80ba01f203cc05d00f101ee02e807a80ff017403f462d8e1e18b2317c70f0c5d18ae387862a8c531c3c314453b8e2214ea29ac7110a69173637185cc8b9f1b8c2e7416b811a05aa108c06104210906047824082db02340b6441780c6105a04ec08b013910f6048843c882b018c20a441b80c6106a20cc06308310856030821484270184109414d80be05320a5c05f029510ee048843a813f022c04f40a38116028a27ac6e509e913de37284f689e71b9427943578e260d5a29cc7110a7114de388853686bf1c4c1af435d8e260d721adc71306b50d66389835889e31b94278487586ee486a2e8c6e30ba1172637185c88b971b8c2e54871912e222242fc89710bd20b644b882c8fab225c3ea47b1912e1ec2429c89710a521ae45388a28f83229c3e0473d911e1cf23cfc88f0f3d1dde44787769097227c9984739913e1ce2403c89f10e11fc644f88068fdf1fc43f747e38fe21f8a3e3c7f10f8d1ed63f887b49093212c4244839909620e2417c84b105d20964258824900b212c4024865910221aa430c88110c1200e440880290ab220442a473f91621cfa42dc8b110c92106458885a8fcb1f9443b483f8fca210240dc7e510351fe63f287f88b6320fc2d84873907e21d23d1c83f0f451e6643987988e77228439d47f591421fd23cec8a10f391c864578720914b22b439048a3914a1c82446c8a30e41222e4558720910b22a439046d1911a1b42426c88b0da11cfe44286d08b6321342d840118e7e004239ec73d00211cee39d80108e731ce4008531b81d6017498d52d3821a017c9695363832e4d8a980c06926014c5e3889316a513025c944527f812e49fa940c0972501113e04c844e8173024c05c40b7812602da10dc0690435114604c8450843f01a410f421d80d20872110c0690441095e04b8256849f025c1274251812e0942129c09704a548e604b923884ab025c12a523d812e48f20acc06702b1021e0328086816b024c05a40b3812602ca0a9c06702a548a604a9228830302540c0417f812a05fa0c2c095030910860358420884701ac211526587aa49929b2c2bb25f14c6e98d807882a3019c0a85363811a041c0b553618b8200c2978c11302ab019c0aa4775806a03b43ba92f08f8b22043e2535f8f2e)) (q (ReplayFast.packedGroup 6 0x3f9611392511fc950f6a1e834f2a02545411c8723123224142b482592a1e53b2a90c22504464002877d0ef11ed547e04c8093098611f2a1ec34f2a025454a1e8724aa3b1bb4a8dc6e10e0950f647b943d12321964482543d85f61bb41ba82392a360de4a1e551b84b2033c06183b905e2197c4825519921e545e04c80950afe1532a1ed43d06ad5456049809522ee544e2b38190a2ef033c06880cd003a0254a179176a9db026400a8097004e53b297fd2ff244945de1ba87130dc2024c04a895d13a2489444a89d5110a154c2ac8193027a272a4eac099012e193432989d4a1df45dc877832922d5544627984d912cd541e04c80950aba541a950c6f325415406a80891eaa1f009400a8140aa035404a85550d89b213caa85c093012a0642a84c13d0a49541e270854eaa0b024c04b8095051e540e3918190aa0315b44f054ff806601e2a7ec5710a6d53ee2fd86dea9f312aca7bc88b0e8e1a6aa7ac65b0e4953ce330828ca9e3193411c835d0c561f7e43287de90ff21fc44554ef83fa0a3aa64c71306ea53224ecc88b0d431d1c35049d593b24ea44ea53d18132025c9e854eda752190c10086db063953ae2d585caa9d31c4ca6454e7874e1fac44a8708a9c71bb4a7154e58fb61f4aa71c32f0e0653863a5889c92db026404b864d0ca625b44ba54df89a211f24b6d3a912d953763a484f2a9b700940668158a9b31d1c44554d789b2262e4c58884a9ab518c27854d38cfe1aeaa68c85110d61b1c2e554cf8562076c10e54cd80a602daa65c6c10d9a1462a64c64d047222349798356a98f07840f186dea98b1b7c0f1836ea987074c10e54c180c2072c39c54bf891e0f1c2f7841aa97b0244246884aa97703e413b80b6a97306ac1b2817ea96f189412854b5894e108aa59c2a904ea52c60ea824ea95f00b4a429223028152b63279476a95716ac91b54a98ba2529e91a8702a94b01649d654a3a91e037c04a836e93a726a41f389d2a9431b84a4fd22706ee4bfaa4ec377059a4922a4dc69d29331d1c44c54978c8a196422753158a6610ea984c25f013a4c2498a5495855a0e7aa49c2ad05d9524642488a4a91f025c15980dea91b0adc10d548b82424acaa44c73b0ea14b6e02f92daa90f016401854858b7a520e37f86dea9031794331866501710b7634c82dca8ff06a408d8158a8fb06ac1b282b3073d51ee14282f781f202da177c2f701920bbaa3cc56d01620652a3bc5a90b9551d626b84f2a8e7158c3925471822a05faa37c34b068151b61a783baa8d71954392440790a621a21ffc3ff0036101aa34c88b0e8e1a92a33c0fb016d519636d85e4a8c7209445254618aaa1652a2fc1792701517640f88510b921b34278545789c21432a2ac1fd0639514e17f831ca88f222c432862ea87f0bf418d4a1f87ee179250dc24b06dd284e2da863c941f15844f4c1790a95275e2698702933f209444d870293172084279494d91261c0a498c3e10b9104ee09d850c922f16e42db803090df13cc09281948c5b13842a445398daa15221afc55b0e4909c648b872510de1c7429c883710ca20d444a8271142650fc50d9455131509c6437871d0c5a14e441b8865106a22541388a0f0122023c32b86651436253431783770d82267c4f4835e90df245c4378a1f0a7220dc43289d714361924a1f8a130e4a1994498894c8c5b21bc50f8539106e2194335862d1436275e4eb8271141e50e62b2936e926314e441b87c50116023c13782cb126118b6048808f0c9218b2437c271141e14e441b886510de48b44eb534785c24d1aa19c55728654c16344868701be13242d24a238d12037a501d305075114e629c8271141e514ca23872493f704f418e486f8c8e50e229cc271141e27eca29853910de4dbc4eb49fb811a02442b8857f140627ec26d853a90df286c4eb871b10de1b9c37a9457144521be1388a0f0e661cbc15d8695093a169229cc271141e514c29c8a0310de275aa2cc6570e49515637389e98dea1c0c511486f84e2283c2bf945b10de1524a2a89e90e5d51561388a0f0afe21bc2a484490882516c34a82bb0e6627a637386f528b2288a437c271141e15fc36a87330e5e0aec437844908821a52437c271141e15fc36a87330e5e0aec33584d528b651544f48091011e4dbc50d86950c5a12744348865104213c41f0886f08ed516e3238724a8ab09c4507857f143e13842a494550dce1bd451189d7089251643248a1aa8b3112450d9457a88650fc9858a12a8ab09c4507857f09c21524399872f0576128c34a86310e4914e604680910a72136c4fd5453811a02442a9855b0ac6280ca1989e8a8a3092c31f544f8aa61c92a26c7210d7e1c0a138c271122e1c92a25c2ff06d1245e48b856d13ad512617386ba84e309c450f94478cbe275aa22c1d504a109c6323827113ae19643318a1b287e284a4c5c65b129a0dd41bb898b133e0bfc1c587310c660da2a1fc091011e50da138c69704e250fc43289d710df191c33386590cc6253450d8a130e1e1b8c445837506ee262c4cf82ff07161ccc3988369056a12a434a42718c8e0244045808f0e3e275c33386590cc6253450d8a130b5618bc43787c704e207b4498543f8122023c37386f5144650fc32389d70cb2198c50d8a130b5618bca21c703112a21a2a20c72b06d550fe4fd86f514461b9c046943f1406) (q (ReplayFast.packedGroup 6 0x417c04b8095112622443e8826710d61c44365870f1eea3d8c7b4832d053a07340cf810d02dd099e4c8893b019e030c049809712460bc4165906504ce471246ac8c10112264447789551276536c06780c3004e246449148b9917223544c349198596086c1788915a20a468c19491d2917315642aa897f2a0e2612044c8ef118224ec4aa94db019e030c0498015004e086c49189150412082c4c692510c22262410081ed1fd2417407190f1012a44ac04c9187131a1a5c45c8089033e1a147e6918a922b24ec04c8093002a025c013919920c2097c13291a322de1ad435c82010bc211ec4be48f9918224ec4aa88ef002a009c4b388d511f2263448a88f9131a24ec06880cf0186026404b899112460bc448c82cb0416469c9d49197131e1a5431391a8923326244c8893b019e030c00a802712460bc410082cb03da082c8b649158c2e2624100892303da082c8b748f9930e24ec06880cf0186005401386150c26248c4bd899105e213444c48201059607b4258917e91e32074414851a91ab41c447c48c192722354838891f11e223bc83894db1216245448c8239012e23040a49102922b242c04c8029002a025c9d489150a3e24244608901080a05241f3910e923f23544a19071123d23564a188d5126e27842b48093012a438448f4937928623544a98375142224e417d871311de27bc372855913c627dc49b8a2f0ca2282c5158a2f1422034406184d1012e274425889c6944b1bc42d7923e9417026404b86590c86169c2dd923f0de2289249bc94311aa278c49c88ef0132024c32f893708fa15b448f49378cbe24da3ebc6fb0fad246e373891a93ef026404a84d509b250b4505493792a6033c04c8097004e1ab43208a2b0472086c04b893713ee18445128a19841646624fbc937138e27bc4a98029002a025c0138a19080a43ba4f9c6db062d278e4a188d513c1274611c91cc92c33dfc435494583da174246ac8d512c243e4389894513ee278c1ba9179012602544e884d913e615840c851798c8e490c4ea49d18ab21b940498095114a20940c689cb824a13ca4b0c8d51215252e2af896091ab252c46a8571139e43e48bc89ca939f026404a85610a99272e4e88573139d23564a588ef1272536c06880cd1396162c87c88d492db4f3c1dd48d592da23548bcc56d12c1272ea83852292970344066894b0b1624e447794db1396244c2b9890ea2ef0f1c96749cb918225b60a4911692d71ab42684967819e009c10d494b91de026404a95072342153c36e8961127e25844e5896113aa0dd438989130ab2252a4b0c0d1018602640498029002a2584202847908fe259635984d092c3034406180990126198c30b94de92bb0bc41dd494b8dca518c97d9474927324e44a5896b12ba259ca83896112da2592898c6dd063125b6389896d06ea156437288a5104a024c04a84d709e604940c688f6a1df08041f381ed22f12576049809511ee43bc4ae4fe5a92216524aec8f7127225844b5895d0dca15544b683750e26024c04a8193024a535a4a5d07111ed250e9a8894311ed25262b289489287250c8bb93511296541c489890f28e61bb4477890523360dd437087130132025c04a8659123208e438191312396224c298886a9297250c8bb93511fca244c484894b0aae54624a5d19b0dda0dd44a553d78cd61cd29e8c65527a13f968bb93511fca244a9a8d0f926a14f5641284f0a6a341c4912484d904a2132912c7010a49467e32e8724a2ef250c8cf922522ed466e04c809723354896a8383750dc21c4c04c809721f2243c2aa9225112621ac8cdc64d0ca624649d48914a2ef45dc8cd52ff8ada11f28bbc58d22ed466e477919f1212156417d83750dc21c4c04c8097076e0de4a6489192752466c48a51a18abe24128cfc3750dc21c4c4b688f721f225842ac88a5104a15640498095032206342b0919e92bb15b44ae519f824a54428cec5a90be5466e32992fea2e721ac4498708a2d716ec3458644a25b19ac48dc3790e6123be1a7950111de246c4a1c94311e1252e389951a9293197ca8f494392721bb483890f91296250c2ac87031126207c0498095032206342b081252a1a252248dc91b225a23da48dc91b227e44b48b58667120945ae37680990126025c14781e70e06224c42889150c9e172ca7585a727ad44fe049809713bb1994a77491ba27e246c0498097062a2774147491b812602540c6891a93bb44fc33389dca27f024c04b82e729e544b6a828315012602540c649838e460a32477c34f2a0223bc4aa88f920e2261c91390f91126260c4bf50f981260254877c56b21c304f40c9507181260254a894983903e1bb40498095130626143838125032615b44be49838ab2024c04a856103260494a3a8982a0bf026404b864d0ca6263c9d48988a00b156ca8b4fcd891e19e47dec8730edd23be1a7950129b65454a1e88ef1f9a0c548968fbc9fcb15944824fbd812e23dc460890b029241c47de816121c13f367e680cf004e086c0618015012e45ac8028fe522e5401604b80cf004e086c1d890ee9f9b033c013821b04b2030c04c80930112025c0f58fcd225a401487c8fef233a417c02f8229232e4f3c1d882f10d7246848cd913f233e123c1539350a00b025c11295211f7a0ec4802832911ed44b606193d49f9b030c00a8097012a44b411292511f99) (ReplayFast.packedGroup 6 0x5406224863ca9e701a403580651fee0a9415190370e5a409aa77c66701621202a76c9330a55537e39294d78046004c32f865d08051da63b4843aa92324cc294546381ae008c4bb53a7878e10ea9bdc0d3003e490c0c053098aba1c927b4c09f274e04aa4bbc65f0caa11424b4c2a5052e4094357900e9267019449089690e1a25dc984893326f610ac213901b0a1227d47b4861511c54dee386806500d64074799935126f63ef6282872492670354062806b00d2019401180131f7a40748d79351080a185c49982f51b113ef606a80c500d2019401180130856109c7f9901b080a185c49985e105ea3ef2984c70d00ca008c00988dd13ea3ccc2158427203614242009309122150f69a8901ca83f2144415497791a228744bb4a278292082c87d48f18ab2165227ac6f309ae23c427a4a0d8cbe19645134969869e25a44908a0d11a24dec9e088d2a76f00e403d83ed0fea1d424a2c6531289472e17383ba941b28344b4892100d6008c00988d1085610b47b48617080a47aa506c96911a2248403480650046004c8e58ff3203610146818a0ca3972484035806523954dee7b4865f11a525a650e8968a397109c80e51a780d6469c215842d2179469e03580651f533eac2138fa893eb019c03291a692d31c34490852312d225dc215842d00d6019c88891eb02ba142485a497792d2148c38688fd027a019c83a496f8472440a4b4c70d00d201947f9896912b627d44d849698e1a2484035806512d212c48e589f512ee18544b78411203927d60a489f4a39727f430a91ca93eb1c3403380651f8125a64b489f500ce01940a3c1491f8105160a38145259d4d46215842d23d52836506893312594c2692192fd8046004c2ee8404a5f7193c7f252ef8cca1c927b4c8dd096223a2499c617124e12c44994a1d8df20d2c7934a0d8c26185c7b48a0d096225dc1058a1ca34b0efca0f517180d601a40328ff722e208a48d24f698c263da2506c969041628328f9c6590d29474e2b4936ea39727e44b1820b1255469e83a91a71f4a019c03291a982b63f028d3c06720ea42260328fd8a0eb42240af816120e94226844815d21c9468606b80c5099a2594951519b8cae11428cbc5070e4946160af915a92cb035c0628964a2ff05740af9090a2f315848b6c179031d44ae4dc88d103762652877c15f02c241ea490c70d124143862348724a0cb15ac2b68400a0bf0de494e505d87160ee27e6c5610e49392e0348067072a0c141a349218a46035c06289210c2a392c26686b327813cce035806700ca444480e815f22ad392e03591f71c96238e47188d108222362490c0d701aa034c062806900ce019426891ff222a46cc8108f330b16340c2ae8921044e08948ed9189278e0bc2490c8c3125605244904fbd9fd2088c8074f7f80d201947f991a3045245ba7bac227044a45ea7b4c95b041626f2799c065204201a48d980d5018a0bd472591db044e230a797c66503fa519418b4f2780d2019c780c2fd0685392e0338065222a40840af91589bef01ac032901d044a46126c4c06b00ca407411391d692d7035c062896a9a0701a4033838f067928be14b88a894574aa41d44a118db21b740f24a0b84ae27fe182836a93ef06a40a949ef8ac206524f1c4b726f6205a026c04d0109129e3fb880a884b129c21247bd88c61eee1e7844e8f5b1bf439847a78536039c3b5478f8a864aca169c1df043508fe21e867710e6203a003c35504be001c0b58005001a0b4a003c78f25ae1eec3b0823f000e0272169c29526110b3e1ee86de85931514926424180c617bc0488627039a090445482130f4e1eb416787e50ced090616482410f7a4bbc3f2932105a619da164c2cb05923ef433b49d18376264e5018708932313142d2498d8322508408a92b28fc3128c31a83dd08a11b0e37486eb0dda1b9c6c489fd13fe3cbc3618f270afe1ccc397839b073a264a361c6e90dd63cbc3768d890d8a1b0c35f86e1131a392c4c8837907360e741ca8df706e627442b885830e5a1f842dd89e313de191c390888d0fc620c41ab8535046610dc32249ef8b761b1436194250c7e10dc119853525320d5a4f1c55326de3b523f0c9ff13fa037c6fb852d1e661f8476a86671a0653242ab8f01177202a49438135256527464ff89fd0dce1cbc4c9c69101be3b545dc84c512a5263e44588650c511f8676a84c5131e0d643f088390a7610dc5dc80a924b5264637586c10dce1b1437686e9131a392c79789ff13fa362439987310b0a160c33586930d16037c4c98df7060a14b44ff89fd06d2264476a483790ca20da4c8c0df098a274412880ab0cce26424e8c02b042e271e0a9834693273ccc1b98ed51326199c681898f29e1264e2628f330a5a263ca788d0301562646a13925a931f05949438bb8931b36244c4c38f25f9261e0338153004a037a4c2c89310a217224bfc68512fb1bec397496787ce25562d585c892a7159c2d2494387ce517249dc7230322063c02780b69273112423f4937860604dc18e4135826a5082491c66d0b5e18a248fc66701620a3248cc65306ee07b4163827291f3026404b93b691ab171c30e48c1a3e6409421491fa91733fcc8d68429235d08ae42c87b50455099e8cc91b10c4e46da0b7c85310f9022646088f91326022447789550dda536c46a83790e0622e437686e11276)))) (q (q (ReplayFast.packedGroup 6 0x1dac3d5814909120854a6585f2828b1a7c032806b203a1c3450088d70d3e0194035901d206a3f74079810f00d23fdc7ad80671f8a3d6402d835506560c9c1948703204e224c44c8803086222ec46c94f30e5a1cac81b84890bd6221c1e183151fda01140e581448bd701ac03485a70bd6183c4fc48978aae54321aac06500d63f7407980671f8a06641aa902700ca01ac0338fc501a6007ca79872d0e5622ec4b190371c961224959814f021a3f421aac06500d63f7407980691fee019c7e280d501a6007c010837912c61eb437e8e4b13024acc7e8889706aa120c80490310c72095a46bc69f00ca01aca48857f20691a7ea48810f2a8201ac033869f085a10a446b851f0ac613f47c292132246459c0af88eb11b21bac38188911052146426d857f11b53e6e18a91909f0b01ac03385a1224a45a40af88eb11b21bac38188911052146426d88db0a921c947c1c0d7018a1acc22d84ce91af10a421683e101ae031403580671f0616842d1912522d2057c46b872527260f9c267866311c13e0e035806900ce54848df912322ce0c54075815f03323e7c8c8469fa92255040878f850b4201ac01180130d3e3e9c9a891ee8d3f043ca4895411f0a1684848859d1f36429c28f850911b21c9447586e10dd622cc075806b00d2019c02d86472136482488f91bb1f06104420685110e0622644488747039e0f241528297241a1a7c35388e8a137191c375842b0e06224c44888511052532c2e4909b11c1429e075806b00d2019c18a872525fa42ec215911b2372429c8c650bb81d601a4033911f2376463c853c1991f3d426e33188d2a12301ac01180131f4e42068b0842b22c53e1601180131f0a45947d3c5091f0f101420086632a753e167cd806b00d2019c0758f8523f247048928199062a3e7c8c94f8581d63e6c034806700b610ac7d385a32102147c28488d9116623ac8908f851f0e47c48de8411081a1bac28887031122073c1e482a3052e423e90293f523c5420606b80c51f6247c438693930e4a41f6267904f8cc6188a7d8c0230026101498584009f4f03ac0348067241644a48e1850903324dac8ca8f9fa73e4cb27cdc023003e004c7cd8509080a10049b681409f3701ac0338f9b0856545488d4f9b9f36447c0af91629f371684890815f22c93d568f785a123e13d4e330872487970ca4903410f821e01ac0328fab0796432421680ef234e019c83c908d02be285c032806b1f56019c83c908d02be42d43868069214623ac29388b300b60fdc46c88e10dd61c0c449889110a220a4a6585190b9a137426f8037039652249964a1780d601947d591a700d2428c011801308061784a829096879701ac08790cb0b420f2a2f8d393099d0f2eaa0810f00ca01ac7d580692146035c06284d10d72285c856410f821e10a4aa083cb047e17c250bc227125917c6214842b2182008c00980210be242649b585e10edf08042829255080517c603490a5044a24b21e5c10f085210acaa080670796168485b870d211e03ac8778f5d1ebe01a485290b700ce41ec02d88d9116623ac20885110a2e10343818891039e0f2415282a321aa1cb485d43cb80d2019c02d90d3214e41f486185a3212245fc07585f108d6115c1e590d12102122c1e3937b0a5a152421d84fb10164dac3a9932d213517c606b80c50046004c26784030c22238a1e5c10d033203ac22b846d21a2413c2459518821f01947d89541292201940348fa100ce3e647d280d700b63e740cc85a11f5e469c242842701e61c3408784110a22145c1e585ed0792022c048808d1f123eb47cd85450f7917b603280691f42035406282a505460a5c7d98fa726463e8a1e4c1990eda1dbc3cc87ab07910f2e0328fa50e1a3d540348fa11ea6072c0e881cf1f3e213c44885e10b9a1c0c50b43c983320854190814906a20e840e241cf83a2073c39f410f80ca3d540348fa100ce3e647a9805b117628041e483cb05460ca43b5814f0ffe003c0878111083617c42f6954687970194aa18fb2879317bc152876b0ffe106c00783cb0792053c19583272a8f1c0caa2c73f1121550e3968fa6aa831634a48553f8b56192c2e5553d8e1223aaa9dc01f002654e69218140aa6f201444d5535aa621c92a99c6230c4216cc2f2553181aa031435a86230cca0bc2a97c29700b64c843b78a2f0e761eac2f885ed021e0444108873f028a224438188eaaa5b035c06290beaa57023445350c58a56141c9c950bfa7261342854c5a90b9141fe9e0852a925313344b290e088bb117482447c9844a24a211fc0d7018a133426886b912d601a4a9490a1218a42ac0768227047e54ac85f423f80d242842f782a50926019c83b80d7018a1334268869712ca0354069805b003e008404883c7047e189431390a904a209643e487252342067c2b6818120fd54ae22c9392aa5311a49c95527a21e54960af9154aa4701ac034806700b610a401c91af2222455c15280eb033201e43a7875128621d748fa845d013e41a2a90d1f72a3f10a48f7536b8046004c9b54f7f9eea3dfa6c4c06b00d246bc35c8d88aa33022c019809f0ebe1d6c3a98781109601e4104814aaa2f11d4392551582be45824edc7250cc619744ed55138bba1c9250ac06b00ce43a40ae908c941b1c9420186470cbe28345168a150b56261438455118abe4deaa82c2251185) (ReplayFast.packedGroup 6 0x12ce03781f300d6019c88d916102be12ac8f5842f0e1a085640188eb041f226438441f380de019c214820f2a4e083c03b842b0852043c037806703e6240c88f41f3842a07cc26185650e1a413c392440f852e229a10ac20f085610a40378067081e0854259815f047e447a259d163047f035c062823f09a1103e0339526841f043c0378429085607cc10782418a2a236211fc70d2189085611f90c0841f124406b80c500d2019c887911f1eca3d9c83b90fd0e1a22cc475820f09a223a4384856511322244873874701d6067447185e711b2144c28781cf062a1c948798647044a28bc352420f8e1a130c29585072a5907ce215842900de043c06b80c500ce07cc107870d0a4e141c10a88d90a2a090210ac10f00de10a421581f3041e1c34293850701ae03140338215048317c488f421580ee240c087420f885201bc033910f2a4a083a0f9c06720ee14540f9420f885610a4037810f01ae0314035806900ce548488791ad099e22ec35c91d483e7124406b80c500d2019c02d90c120ee428411f84cf034e168c35c84dd211642ac823815f01160012037c013004601bc060c4030bba3ef4200406f842a043c06087a903e6083c25985150b1a1244032806f1f5e1e7c2368f891f3a0394120406f8f521c3408780c103e6083c2598515034e159424880692a6a103c2f6846d08c642947af8f5d2162433c04883c700dd17b6034805b209a410c822845720964104048815f0009103e24885650966069c38695350bda115c26180e30066022c28a81a7092201a402d86230c4217842f387bd111e01dc0af9085081e420a447c06900b60014849822911851ef6034805b213a421c857909502be223c9a6932c8bdb17b485844b38aca019c495907a841f07cc03280c107c2043c033820f0a2a3e6411f907a841f07cc08780c109221ea41f08067096608fc83d81a70f7a41340a7c4732a2d01be14b822701da016c002876b00de1ffca97841b001a083c0a747bd87c208fc38685ed216254c4392850524c117b6071803300d2429402d80130042089c14b840f1156426412c85e1040112ce032849100ce3ebc7cc879f08ae11b40d38fad1f12035c06284d100ca01a47d0805b12d61ae47d98fa3297e1ffc3d341f3821e030424887a900ce01942158f990a2a07cc1fb84b30b1a4982259c0650f3e17b40338f99034e016c259874301d23e2423989da8e871d0c25d44b3896609023cfc08b01223e242318fac848301942f680671f32069c02d857b0ee107ce060842b0f520194386810f00ce3e6428a802300261014120850529be27f2060c7a907c2043c0358023002624744b190c90e1a03042c684b124c214144ed8a0c818301ac0328fab054a1c340339079034e121c07780692146016c06087bd0ed61dc43cf881b03e612ec120c6970c4507ce2e385e1212e00dc11281cb03e5030603580651f56019c83c908d02be285c035806720f201947d5815f054a069c0778069214615c402d855f0182412423190c70a9252f4270874f26d64cb484b40c180d6019c83c80651f56057c15281a7090e03bc02d808b00661dc43b688ab10361e6406084bb038a42b434b83a104810a96034806b21460a5c15182a5215a42e486683b10d5e09023dec0d700d6022c04890490f7a431a4b1c02300263e9a494c239243d247648e85a31255247606b80c512511ea648e87a91257236c392491d80d6019448e85091f4a42d421590b6923b1ea47d8457b907e15ea3d4c06b0a0a24ac48e87a9216924ae03285050f523e9248ec7230046004c28284010abe4dec22f8469021e019c215911523fa44d428a853313e122ee248805b034e145445d800581da089c14b884b25b61d3c00280789207145449548a9839a22a246dc0d7018a11aca6b84ce91af28b416689a48f570af411391708f53008c0098f868d3f159420044dd80263d4ca33440f852e072c13588ab013a103c3af87a9042505161118a2e821f524408780650d3e05142d085a320463f84032870d09ba54d480b44dd80ce01947e5819901e2035c06285f100ca0854816872500ca01a47fe829700d640d406a805b00423e0c333865908e240ec1288f970916403401f825f1155085628484dc828b1a7c08780650046004c0a28215207a109c7d3902c8483035406282f4842b043ca48869f028a167410a842700ca008c00987ab04823e9c80d47ab80d2019401180131f4e3fd226ec4dd2a75090646b8725090a03140338065002613747e18fdb0e1a06643d590070482188c33186650bbe02dc7f5803d1f25090614e80650481235e03380650e4a13747e18fdb033203cc386848500ca016c3d59007011e0a74425875b11ae188c120c6a728c61ad4817902b0482404246bc0c500ca004c33186650bbe02dc7f58f9304ca02723d5c0d500421eac12886550cae188a3d5c6650cc2188a26ec50925f90856a48859d0e4a1a7c03290210e1a137433182148bd705e44ff44dd8d3e01940879021270e04f448143c393a6272210ac65f0c45051634f806b00ca40cc0a288d70d3e0194035901d0e1a52447ee810f0a4e142410a902886ab1bf4725421580ca01ac81a80d329e603cc0338fc5033201a47fb901d01aa031402d813d062a50647f68fd1008a072c046810d123a1bac381889911222184414851909ba136c39e801111b6)) (q (ReplayFast.packedGroup 6 0x19c874810500d245140928a15006a1d4c3bb8781265a04aca06913b09da457c9b593f503a345842169166838f01bc05f810f00d6019c8748105024a28540348775228902fe037810f006a01ac034806701d605840e882050aea02f405f81990336444487f9123221210b434f935d044e446c3a787510eaa1d6438687a525861e743cc881b038e1d0c276812b001a042410894e311d51d0e033806b00d243fc011801326d6101487a85c7039612ec16681f08aeb043c037816100d601a40338743237e448c8f2935d044e0a5c45b85748e87043c037816101d600d4035806900ce10b434f81c10f2e1d4c3bb80790e86223c9ae90ff0f3e46e2447c06b00ce477c884879fa6d604141e5c4ed0255081608780eb00de00d40358125018a01a4033888f07961a7c45d91af222208149a881990f3e159ca108df7117b4b8439248bb87961a7c087842d111e01bc0b080eb006a22ec082819925891a7e2c6869e917701ac03380230026446c38690652a690f2e44781d1021e01bc035806900ce47dc8df9123020a22ec1d083b107964c4245dc0d5018a0bb417a86610e1a1c942b388b58ad614aa447c10f00de058445f4575833204140b080eb006a016c3a787510eaa1df442592c30f3221dc09581c109da16342ba94ec905f141420047a98abe11f21f1c69f122108160e8810f00de058403591f70d3e23720e8c1d10332019c035819d224a065c86d85a101ae0314266896509a254449c941d1821e01bc0b080eb006a035c06980c500d6007c0e884cd09a21ea43d593930ad215b42af8469030222d4483882f07c608143af84330d72419c11388ec840b0584075803500d6019c02d875300f24d7410286b9221108163c081051102081439e482f81aa034c035806720da446c89b8433020a4d143af92030f025032400d31926b91eae06b80c512ca4f3426647a981ae031426884cd021e01ac03780690f52418c23793928f53019c035806921fe041406b80c5099a25940b080eb006a10cc7b4875f0ec213b43c0879910ee070429089330ae61c948d0856d12191d0e3d5806b22e208948be41d183a213762d184dc83a3043c0378161024a508445f410f80d6019403780671f8a04140e88fdd02b606640a687810f2e043c3a190330b46200407287a890031634032806b00ce3f140cc815b03811ea626e8f948e871634032806b00ce3f140cc810502b605343c0879701e6070234fc58f292110ce072809e8657008c00985630d3d0746032806b00de019c7e281d102b63f720f9c65d0c3d0746032806b021e40749c385630a3e0194035810f1fba10cc2d2857111d61bac0f9806f008601940358433206603cc0338fc50332043c2c6810500d23fdc7ad8f5900b607043cb87770f0204ac44084d707c60c9c1958519105620bc443889b03a21c2445e873c89670a5c3a1443380ca01ac7ee806f00ca01ac0338fc502b612ac80e870d042a10ca218c6d90a19043e087806e83e71c0ca9b8430821f019403580671f8a14a4499810f20663f740ad858f11b9043e29180d7018a13344b293c080df12cc9ad80d70966031444784d103e601bc087806b00d2019c032805b00263e9480e8ff31f82406c24881a70a2a0efc4b586b91182403c2f7841b10021ea47c8938f2725223e0f9806f00d60194447901d2036109c810488f89664d6a401c06b00ca1ef67ed8fdf084e3f72359c4271ff512ce0f9806f021e1acc38684b308bb1c942b8845c8f53022c14b80e70ee11ace35981f321111ace2c681f300de043c0358065033a1acc80e901b084e40842d1857b0f5213747c847a98eca039401f809e8af70194035901d00ce3f0428a84910af5137639280d7018a11c426e84ce8d674e1c28f810f0ae201bc0f984b308ba1c92121c297048512ce00f80130b46158c2b38141096517b603380651f86143e2138fc8896701948d38fae88bb1c8c2f685a484870a74800423f80ce01947e184271f92168c386824283e701ac03481f3096610b411f91af214646fc38686b3048717b4392423f8486143c11f82a58b461c9211fc50f03e60a9422e806b047e423222ec1f300d6455a152c0d70a1e031426884cd048612cc01c81f3021e01ac1528d891e6625aca9191fa854b067407580d7018a1344266806b00ce016c3d4907902be0a944b586b9219a42b424a822700f21d3ca5e884b218e022c22e47a981ae031426691972a75143e259842d03e601ac8fb90c9062a4644112850e8f3f057c9cf80788d67007c0098507028217c62b3852a8a1f019c03591231186057c8b34243896610b40f9806b0a1e1acc12181cb0be23e6a359c06b219217c638685ec8a1f12cc01c842d03e601bc08780d701aa0314035806700b60084a9091110d663e0c0d384cf23ea455c333865908e21234075825120d2472414e88ab04be0bc48eb4243896610b40f9810f0ae2035c035806700461c34a9885ed224647940d380ed044e090c28788b70c46179c51786630cae123422892108bdb035c06286b320f9144e135809c84870354062806b0026008435986550cbe198435394630485143e06b80d5018a01ac01180130042186433186570cca133c22886950487094405b920f242a4744121906e896707cc037810f00d647ac259850f26b5090e31382428a1f01ac8f5870d217a15c429385070b49) (q (ReplayFast.packedGroup 6 0x10600280bf00de01040978429006a168c2d0858d00ce1c9426e88db21ce448482980eb02c2069e0ce93b2825f01040028209017e0a9446d823e8083001410480bf00161c343d180bf000a19dc005c0670bda10a4215911e800b02fc0358041039e10a40029081025e082405f81cf085210ac02080050e1a01a48dd806f02ba016c00581a723c2482ca98859d0e4904be05f81cf00de0574097400580de073c0ae80bf000a04ba0e8c5690a19001603781cf02ba22cc05f842900820824034805b0b1a168400280eb034e46f400581d0834f01bc0e7815d048202fa002c06900b645948a181a70922145410980052299073e03781cf02b60104104935b0e1a149c2b188030e1a01942d0845d1fc1073e05f81cf025f04bc29441cf8412073c38688ea839f16344598041017e01bc092806b00d2019438088d911c6149c28b85630a1a1c0c36a86d91132183c3a3866b0d0a1a2c47488e50c921a6c34e84ab084e102c0e78fda8143198c916404184121c34294804100de08240ad80a106561c3410294df0c4508161fb88d281434e1c104404184121c3429382090e1a01bc020821107c2028410a84348143141403780bf041201041088069006a02843a18213052e23642d085152292454482d80ed04090a5e03780bf04120104108870d052e134ca9e43c98aae13642784297820a2374295859909da15ec1d842118e1a035c062806502ba3f7c46d82a50a5613442829392825f0904499404180de04bc0ad88d300de04bc0ad869f01e606640a28040839f056c14b840c828b00ec9d9404184121c3402083f70a4d0106037812f02b6082438688eb0dc21a7c46e832b116603cc0cc80bf090a10ac1f081050046004c20288e109da236420884090a2e144438188931132224442887b30422073c0208145079253043b9812a879301a40328782828b0cac0cc806900ca0514a8b8f8e828b072c0a241cf80d2019402d8fe31eae54d40e78fe7052e0f22108c8b300b6079c2e888c30c9e08c4259822c825f02fc215806f020a082403282110f3e3e3438683cb2a6a14ac7eb84ed2a2e01940348fd5018a008c0098403016e171c2f082591fa601040e5822303e21e843bc812e8f3f0824195879e8f47535c2ee86228423082410885050f3f1c94a6b85dd0e1a188a230c0d70046004c230919b0805084697e802301361e7c009821108011e7e97e802300261004255925b24c11e163ad83c729811e0ea9a8ff0881b03cc0cc810500b610340e046b38a8a06022bac19901e24b6a206c7970f261e04425840d0299102e03480650d663fd2109c0d7018a1c3435c95310ae908169ae87510eba00d404f41d1833204140e887810ee907461d8940d211d002e0cc80eb020a4d7411382970e9e1d4c3be87a510ee1044206800a814310a42158035020a01ac034805b2102451c10290590116038c050913d0396084c9968409291102860718035002600842f081d104021ddc12c875f014108160628205117a44f2102c069228e00d411281cb2a2e0812109c1cb044a022c071932d0e9e1df43d294c1029a102c05e82128ef713ac36f457ba74a1dfa104c06f024a27d4104420d8a3e188a104c20d00ca15ec81080bf090a01bc0338fc100b63f64459819901e61a7c3bd878111024b3403280691fe60824461477b80ca019c7e081990eeb1e5c0e0457b80ca019c1068fc10ef61dd43c287831fb222cc0cc879f0b1a16842bd90228f3f01940338fc1033202fc0348ff301ae0314035805b09a225ac4b486b91182403c24980f10ed91dd6032820d017e01bc0338fc1020a3f640cc814d0a2a1dd4a48477b81ae03143bd84690eea42fa3bdc0d7018a13343bac06500ce08347e080bf11b214542d090228e87236c06b80c508da133433bc32b0e49083610680751185081606280230026100c05b82050b8e09643bd87a303e10f2e011801308e620ba106c0bf085601bc03580690026008410683cb2a4246cc996935d2312476c9b585e10a0a4f1c10043cb80de083405f842901ae03540628069079646b4996935d2306475499486b9050615d615284d0879701bc01a820d00f2008c00988db07963dfc2f090e108050f2e46d80d7018a1ae487084ce8423117c392420d841a084216cc4cd2a521342106c2d900de019c459874f0efa1d4405f842b006a01a402d9159222a46cc4408199020a0534204840d041a1cea16cc06f00ce1d443ae80bf085600d406b80c511b60a94266846d07960b642b889210a510f2e872843320a10b6603788b30e9e1df405f810505b2456c1d8c1a70a2a053216cc06f020a1d3c3be8751006a02fc034805b10ee22040cc84090a2a103439d91b5041b083442542118e9e1df405f842b085201bc033910f020a08447aa91550a2a21da108c0bf085201a48d6842b23de1d5c3a0874f100e1e9406b80d5018a01ac032802109a225ac34b86b91182475424985ef0536089c16c92ed0cee0964a5b91c6840b008c00983cb080107461e5936a838f069c0a5410f859a0ddc1d740bf821e01bc0358069017e455c8a281c7229e081410881d105021f2489d41d184220a14035872508de11cc0e8421181aa031400993bd016508160358125142a00d482b80e3040a1d7c04e825900d6019c8748069228a035406282ed06920ec4464832922bd0816035905701c6) (ReplayFast.packedGroup 6 0x3fc61c587329deb3bd4326864919d53fb67f68f410c9a34327f6c6490ca2342a7f5c64d0c9232624e3c6f9060a0da41b5820502e205d44e347c38f861fac1d3837906d20654119809b04dd3f9e182839506d53f8e182839506d13f86335869c9fbb15642aa8f08847f1bec11f4ef59fba3bd27efc835105a4a127eec65119d13e0e416883491c7238c7c14f4b9e9619443278d189e973d2c3298d229fb7013c0594fd58aaa2f0a7e9c2c722953f4626d85349f971bfc7e4c5bf0dbd3f1e5e88555178d3eee10283689f730dbc1b582b304a13ede32f93c09f6b15545874fb387c214327d8c55d09c2016402a850c9f5b0b1c9244fab9e1e33cc2bd8c589aeb35d42aa8d769f4f33c42aa8cf29f43136c6774f9f8cc251227cecba30aaa2e923a2c7450e053e6e32594a712a93e661f38f9792aa4f5442b4f958ace06041b74f9389b2135c7944f8f8de24a527c6c56d25613e2e2ab8eda9f13086c3074f8787ce39f2506ca0d08a53ce62ab85591e712ef62ab855917793e1602c84049db307b491b470586ee1c123d0c37711491e7e2ab85591db11e3e391878f0f42128c3cf4f8387161e0a509ca1310ad3dfe0bd839924a6152a7b4c893255d3d9637f83429ebf1fbc9894f5d8a8e1b7a7adc6e529a93d6626185a49eaf0de41b44f558dea1cba3c2c5610f090b3e1ed82ce9bef192c6fb4a0d81ba032c5064f33860a0e141b54e4b9dda194c6744df78c9a33926c4c4d509e528361768a0c945f2e3c2ac8b94942f014405a4a15857a0a2a509c82509ed283624b84a30d75280e274817d0a95280636b927293ff125c22849fd872a1bf4399449f87aa127c22847838f061cca4dcc005137127e638785ab0c9627de93485ca931f1c3c2d5864b131d27c637b860e93af0524a71448188aa125c240459593ae165209dc56907f204ea4f4c005138926560028994937f00144df49e38dd61c124edc64f22e521be4378708935f05940c8499f8c9650da4c6c4ab10ed26161ee845492cf0e544b3486f8ada224c40f886e93034d1c35d496b89561a6a4b4c70f0b5e1ba4aa349678dfa1cda4b2c6fb0b66183a4b1c82510ad24e625182b51271252e37d860e8bdb19ac2f6493984ae00bc22a48078dd2510c403492d8352046c0c048e38716238a495c10105e9248e92e86de9243267c27b491d9c0e52b470144d38b36134c3844911882217ca486c3e724f5241e20e860e9207280c9134407880e172a47ec6491e9d23b600288fc91d700144d748dd8dc62372474c6eb12e123960ed82b104ad238e39a87330df610d2470c6f50e652376387864b0b56511a46dcf510c9e3d3246cc0ef13c5234e2b3898c800f0a6400348c980b2502a461c0e5275d23060d092d0828b03940a248bbaa0e252a3d3c08b0f4d22de1ba94f085bb03d416e48a381de228a05fc65b017d22ce3258966914f157c49c489f81d2027a447c0e927c92226079889e91030584444479d8ac21e72108c48304211ace0d686b2886700ec21948778ada53ba417c11b13ed201e324892290071564a3a480181f64dda3e4c657142510260d684088f5706b4a0947a58c6e4a223d1c2b124711e862298451005e0f6c4f482548f3f1c8c39787350daa0d942a5479d82f215323c7c7230f0b05e42a586dd06dd1e0e36b83688e930af41dc47438e9248aa34fd23104dd19de1c787ac8bdb0de43d6459990f61a722bdc1ed0ca651da28bc1d3043d144ea4b863e89bb1a94a4c870889671b741a1445d85fe0daa21ac4a3056a18e434a442596aa0dcc5b4440f8aae2e4a206c40d081e193c776440f9dea1036324864b1ddd102e1f38c3482df05bc34e440982461e3a1f1c0f728390f2e3918249051d0cae2f0829783aa0802121c4e10a9509060d69470847f1b7c97582158b7e00c2109c3cd272d08461e0843a8413180c212420583b649fa0f8c5e100b2080413e82a50e4a11a4265419f8cb21704223863c825f159c7a940c1806a03b403c40bf84960a2a037c08d021a067c967405b8dd216a44c28702808316a4381889310a2221c38a85c88017035c06a865f23e500160338065000a02fc020805b1f6e035c0628023002601bc26680c1001501be214842b00de019c875806708d2439a037c0d7018a42fc215806721d5016e0208067000a082405f806f00d204bc01a8429085605840f8820500b654b488090550e1a54d421988012215016e033806900b61c8c2af937b042211a422c90fd20a6436488e82130116122c2079106842315a403480670016440482a90dd08be4dac0458433020e449c3c290f6840b07c410283cb08de002a102c0d7018a42fca8b800a83e30584075842b006a019c06b80c500d2008c00984cd0016440420084030e1a14142e385e12a6a43dc885822503964cb43a8875d0f3a144c0f8937f20a904be0208005017e01bc09280d7018a019c0328023002604bc10284cd00163f2420083e30a0a0652102c06f000a019c032812f1f1600ec04580691f76010410480bf024a035c06a80c500b60084219875b0f121fc40e783e31f922594268939308d2157c22c8fc326f63f1c1df8fb5091610f40838197114e05ac312821304860d4c12b41cf8ada0652097c065000a019c0208209017e1eac0058fc907961a7c38695351f7e545c032806700d23eec0118013080617847dc82231259))))) (q (q (q (ReplayFast.packedGroup 6 0x222c29b88650ae24f5c88049f98e221b8c4fc8377111a20c429b85710e6a254c15a941a940b136426d8f02934b0e5c39588d6928f42bc821836b1f720e5c1cc872b0042235e8a8895283b342bc921864727761c443c7902b20861b8c8618ffb128e45c41bc81d9134a254446b8377231d0766857904320561e3c8618ffb22e20e5c7dd899b0dbe05c40b292430c8e4eec3889151140e40b40ec831d024a254c2b88583130a47446d783e1140a33f464d8d0509ea2a0a6d7cf231b5e2bf48a78f34940f4bac1ee91d0940b1b7c37194c70b7e0da41bc949d13f339b486a8e68933704e48ad4947a486191c9dd90cd23c60084128836906f20014852893d293a2652203c78f215e40ac82191932186101c7fd838b22e1101e3c7919327763fb437189f90042035450289471336281c128870f080d464e37a86fb20123d0c8b98d0f1e7e4356336825a93f342bc821902b0f1e1b8c7f693bb21aa3fec8f18e5723263d0c7868d0f1e521e8426b882509e6049418e81e713f1478e36f81710f1e410c85790cd23c60c749338201003601648e8903d08a9478e8a8813912a6160c4c293ad23a13fee0b886d509d6008c97583db23a20e5c7fd8368a3a3159c8a884790152254c2c180dea2a3131425f80dea1ab0dac86183790dea395c80491508f1f42bc821856702f215fc1b58fb91efe1e74392839700421e3c94390d501bd470e37089e2a15f0bfc8574d8d8aae36328e0d28d077508562de82149f973f2c01851bf82f20daa8dec6ed1db146ee1f8850ca37301642019149805e080276cc5ab0c963b6282bd17f0b95315e2ac8c569fdb3fb49dd9056a0db15c483650c580b21432857d149027a0c7493b817102f242bc86251a79f760d428d0c64b2955360e37586ed1b0543167dd813d063243141a850afa15e466e1c581d506d1465602c9388a327395c1bb8d0ea1ff1f043f448dd8ca6192c692469f86ee237432985ab0dc6223442d862b091e221442988b310d621ec16690ff0d3e1a940f780e9113e464698684b68e8b1bb43a2518f8dc6492287fd0ff10e946361f08478a3131fc43ad518383ce458a8bfc855041d45f69dd8e329b27364c9dd8d6884bb20e4a7e425b8ca61b8c12e886b111a27e443d885b0d3a096c88051739e8a4eec77142639cde4eec71a425d84ba21ec428886729d6098c8805163a2c61c228b8cff50e6145a6119866b0c55459e113931aa2cb08cc1365163a46a53aa8b0c70322bf224c833c851103e53ac83384f2a2b70d4418c51519a1e52747a2514f89b245363799142a2934314292514586a249b28a1c1491f0544f61f38e7e9f073e0c29b513b87ce39da88ec34b223905be32582d102de53aa89bc85910a21fbc43d83a72253417c34e502b805640aa86cc8e121b2162a893c0ad039d13d60a484f4a24b05940c751218b52221a88ec13d0631419e0929302880f0da41bc949c84d3079c18b425d8b561a7412e8269080e440282dc2cd06ee416a7a5c86b0fd2419a68dcf4b0c9219343258d1aa2170494a3a51098ab23e9a880c5ab0c5543fe87a94eaa1fb53147dc50f78e1e49a44aa50f58f8e216234fc377059a1a7a879c5590aaa3a12877d3490d4943ae1bb90bb859a488485d83a6a18b0bfc291813d218943a6388870f1e81439e166949d10d60de443d8fe1253943861688d22a1bb16bc378866d21b7082c2fa50d9a53a12a447050d58b0e11042a650d3827a06527c1cf830a354346250858a906f50cc41b8628a19f00bc27550cd872e4a7415a944aa19713b429150c98dc60ddc4fc81ed188d392e97584029bef37dc7254fdf89b615cc7ef9316a18f1b8c4fc496392c61742862c70d0631430e7dc927706de00bca63925d063943062b8851a8f431c3c32687a0a17b1b848b950bb8e8e1fb285cc379289542be1c5944b215e094285ac66b0ae23d52857c0dd056a42ba858c2d109b942be2c58734a1570b341bb90aaa15b1bec39850ab93b2492482fc66b20bd429e1bc82332895429600289c0a14725c443e869a93b30b341bb89d89ebf0ddc0dd8f5f0e4142862508452a13b0b2c34e509b83ce08c284cc2cb09b9425e1bb951aa12b0b3443f509386964a9a848c8310a6d423e09c81ff06394226723837719fd42162b8908386f22382840c4db0ae64a1283ec5710c5219ac7aa49c7859a1a7243cc395138d21064208878a0f70b341658c2a9ffb0e2c7fe506f89421142836c66b0e5d41a639c87f307d9416e0dd83ae8f3f1e7c82d5067859a0eba832c019005e1002831c86b0e221c3c76f505b9d8a155476150598b66520a82bcedf0c9a338282ac0051369414e388870f1e11413e37686e91af54136165826ca0970b1c1d350498ab2155c7275047800a2342822c30d06d1410e04a80271f71210e2aa93170ae6210a820c453207b12842518f54a07716bc336862aa06f0da41dc9035855240ce07c82f0a0630dac1b68097061940be04a809706d940b61868031205705d47dc4fbb9fce05d47f38fbb02e2054a814c0cb0b150c36185830d0061409e04a93fca02f16e40f24d458dda1bac6a24ffd86da0dac04b86d71ff928065008ff0a01b0e2c1db50098e221c3c7a150078e221c3c6c85001913a5132240c48108fd3ff61c5929106da3fee15a87309f770c141ca86fd1f760d1a7fbc0dd0b153fd61b487a50dbd) (ReplayFast.packedGroup 6 0x348a34fcfbb02e2410c85785670e0a342c4a7869f192d1c1637182cd06ee1c1480389da8e0b0ddca4f92270d92224c44a88790f851b0e0f78fbb02e2097482190af1ca635344d0869f89b21bb44b88703106a224c40f84f3024a0c7493b816529fa1e820f7cfbb215e097434f85570e0a07bc3618d0d1db231ca0f7c5570e0207bc64886ed2956079c192c351062d07be2ab85670b1a07bc6c18ed917f907be16685570e3e16ac38786e30dda489c76c94ab1126226444d889d112a1f0c7cd84dd03de1d1c3c387ef024a0f9c277869d074e221c335866f0cda0de419288d90e62058c37d8ae68e0b155c65e8d470dda3b64614469f9f76097434f8705192213648b086eb191d1c1638786ed22c2546c26c84d721111a7e3878fbb04ba1b8c857869f0d861c1485786c304ba395426c91608d3f1c3c2c6894106ee1a7c16682331eae463a4a0c7451a8a45823a2c4d909ae391a12ec25d1e1227ac82190af02e23eec6be86ed244e22444148eff0f421d1457044078dc6276a12ecfbb080e2614857825d0d863b6462f425d9f7642bc12e86e70df61c0c76c889911221d1c4148c25059a488434e84ab0cda254c6bd8efd1e0e2b7c3a2c57109b64a0a12ecfbb02e242bc815904321863fec36f917106f20e5c4a082cd0e8a257c3d08a070b06115412e91d11af60f8402d47458e3e1d124a0cffb0dbe05c471b89990dd61e845038f9b0b0611541f091d0880f3eec857904319e23234376922714ea22444148c8d128205c42038cef0292146c2b887a0930b414c371899b21aa261437386fb2a360ddc71f499b9c86527c6bf4985a15e410c81590c31ff645c41cb83790dbe05c482986e304b619ac3978583130a266c50391d104ba0f848278f9a933752744cc41d985fe0762355c38b07721aac39849518afe283a488c66d122124c6334872489774c3425d416f83da05ba475d0911119235e2ab84d70de605248a6851b02ca20ac0c78879903e272a41cd0f504e513d685784418ace1c921c4c34f076d0e1e0bc836b070e0e24191d043215e05e47dc92870042037c220857d0f3907663c781d9064613d42facee30aae3b3a27ac1710f1e42bc81590430ace1c9443c866902b213d41c583b90d564a7227ad0af0dea159c392866910f21c6c27a85571d96337c6b289c91d821bcc43684db0ae22b3c623814903da146ca0f94ea89eb42bc2b387250cd20ffc43c8ec3128e38b46b48ed119c22b446258149058e1ad4883432383b205c43c790af208620e4191838b07720da4154825100320084017915112a6160c22a840523a10c8e38b871b0e3e1b8c27a8557140a33f47908e450b5617d437386fd0df64eec6c08f1d06463c8a2facf210b5639144f68cfd02e21e3c857902b2086430c7fd93bb22e21b7c3d08f2306f20e5c2c182cd074e26143f491d110a224c227ac78f0dc6395c7a18f0d1a1e3ca42d584d709ea1b9c37e86fb22e6365479f8323859a19b434e887b10fa220c443885f0fde17d419183a689eb1e3c5048171215e40ac8218fbb1336430c7fd91710dbe1e841cb8a070ae2160c816898524ce474418e83e1024a13d241cc78f215e40ac82186f521863fec41c90550aae23aa41cc6f523c513d67868f291b2a13d45754837a58252b20b8c39902e20daa3d0c83711ad13c6386910e84c70e5c344873083b342bc821856703b2098c7fe838b077205c41b482a904a2008439286690d564a342c1873484c707646fb90af0ace13c437a87250cd233b434b878f0dea402437d86e304c63bcc1bb888b10aa15ec62a44f183b225442788ced12a207642788ef712a207642788a050f1e42bc82186e30ace38d44ef87a10e4a430c41c866902ca05c44fc44f1a15e159c392866910f21e3c861817102ca410c2788407134a253c64b8d0110da1bcc53f8571228526962038df719be3e6466544f18f1e430c0b881652086269427884d909b63bfa278d0af0ace1c9433488790e2237dc4e68f871eb613c41bb8823185e21544a249cd9dfe27ac6be886d0de615c48a18ae0934b269426c84db1d81269685785670e4a19a43c790c302e2059443c87111bee410c37189a5139a0ddc3d08f5b1072274c4fcc5370ae221b24e6cdf71f32385a4d2c9a50ae2272443649a58a6e20e43d08d431c6e1bcc7c18149155d25460ec878f1dc61e3c670878f139a1e3c8618171215e159c3928669208621b42b8878f12a2269479284d71e1126963c78e2d2192135c768495190f237dc3c786e312a21c6435f870f200e418c7928ae910564a0a4a8cdf70f1e25447298f091f0e0ddc7ad49518f1e38b41bb8df70f1e43247ad894787ce39d2436c567260a1cba41bc39706d20ad439a440789b23e820ecc1d9080d0976857817122a216fc81680ad12a6160c4c281cf00ae47420ecc7110f1e42bc81590430ace3eec9dd81d91ffa0e2c1db83b902ca3fec1b4834f22e20aa41789037140a1bec4c881cf0ae204946d78537106a20842798cfd1e42435478e41d9a7761c440ec86f50df6281412e8a2912a228b486a8a2084bb251c0b881650df61bd485792430c8e4eec82189a519fa34946938d210b5619b47cb883707c210dc8e8839706d208cc15a91010e6a097443649a5928e05c40b290af20861bec37a92430c8e4eec38886e3134a0da411989f91ea239bc3d083771072)) (q (ReplayFast.packedGroup 6 0x1c0c4488829255a369437d8f75285e037c95980a902693efe25f85631abe16942c28f571b22361c26d843f1b5a1bac2b8922b112220a428c87250cbe198c09e8fed1b42063c21394a92566079c49b4fa18e261b847d046a3897e3d5c6c886a31b0d3d5e2ad8f569f43516c44246a39a721a8c2b8855709ae10fc6d687130dc23e8427981251692159c0c7872502ca191c3734fa1887e1d0c6d646a3897e1a8a21fc4bf087e1a8e7dd85a4887f10fc6a684bf0d46357c28f8d7d1b0e135c7df882b0f5e2a3c4ba89730ae216142c192ad01be36946028077180a0d3c1dd8613057a0b946d0823103da325a511c97512e634e41ba8b4910f2325a21fcfbb087e0ddc511443f96921a8c28f8d7d097e3eec2d2857f12ea16144b9858301be35bc8038d910ae21b94054843f0c8e4a1c0b286e69f2f015c93c81408d471a8c3498da5205a361c2bf8d9109b615c425f851f1abe35f47df882b25591a8e8168d870afe364426d857101ba032425f897512e64a741bc8f831a9a3e5c28f8d5f1afa3efc3f4882b255a369430a8dab0fce301225fcd6f0986357c6d58d87202a12fc6a686a310fa220c41687ef1f423e5c81685710afe364426d92ad1b4a1a4c94e8c0506f21f9a816c6f50e5e0aec4704fa19ade130c6d5901512e625d48a88585097e353447083991a720dcc1bc84ab2176325c5a4866708811a8e25f8d4d202a1bd46b784c31b5612ac2d0872f0cd63e8435144bfa02a35bc26284bf12ea25cc7c185a111c140566b78d87098636ac26284bf0aca12ac4ba89731b5a48ac44c8747202a1a9415e8fed20573e0c1dc4fed9b5a361c91588990e8e3fb46a650159ade1594a2d50098c8e11023f2c5a11ea919ee3f2867a9ffb1bec34987309ff70b449244fed9b56488492a8c969fd3015c2004fc386060c627dfc81f10663eec2d285710afe36442ab83c90a6a0f841f384371ade4e2c6d04fbb8aca35ba7d2c5850b493e861688c049f33079c2e84f9786e6433469c4a23992e1c943338d6e87570ddc16683aa8d0f1a1c5114f8387260e4406f4f7587221cc415783b89eaf15fc2d24f519dee192477c4f418c7e1e8c3074f3f8126026423f4f3d812a02642a74e2d86f60e9a715c0f7016d039e7158e2c800f039c0034f2982c2056c7df4f1d8db61b4c1a04f0d8f161d42306c60d0dbd3c2673885591ced274e1fe89d29e0f138427292b29e070c249594efda356089480c4edf806205d48184ed1851e0a44170825695a307fc5684e3f832a06440998e3e9b270bf4a4246838d06364c35d4ec3847209b2715c5571c553b0683a8fd923523e9272ac3f509c61432723c67d0c7d38fe04a80309a4702646914e379972156465f4daf8ab238aa3e1c1770f850bb606e82ec9b270aa4157863e9b070aa41274d6981b24b22176c0cb05d9227e01f889e9a8f0bfc18c4d2583564aca691c3cf0061343662c820b1e210536082814c9a0b0acc12b4d0187b6113a678c34328060cfa670c377209532464c28c44991f0adc10e4c29888a11da5fec42d276d2bae80a91e108524792573c56109d205dc573906f0a9d2b9e2b089310a9611440bb926a95bf05cc2a54ad1a48e27e456843078dfe0c1c36f4ad182660c62516c03500f528a642d862a944306ec9894985930a3fa47ba916e941313844984a078686047e08f86de940b04cc01849f986020c0c01849d387ea274a183c30713f12696029933692d31b844b44985934a26124fcc309006127b624d84cc93d7001449349df857208724e9c13d1391273618f831d05fa0d424e4c937063a0c0401849a58452088c7f949a186f60dcc481499b827a0c7a4ccc0b125fd26168d18f75201d257e08b81190dbd253e882832923452506184833e927b15b4a0a49318ac21522475c0a7032121e606f80a711a51f0e274854a8f4312c473a478f89ce114221fc47d284e10fc931470588b61c92373c4d90aae23aa361d11f1f8610ac88d46ab9c3634fc0a48aac8d3f001449e4629846618a2317c1790a9d18a621b862e870f45d48c58627230d0b8e1e6842084bb130426494a283b316ac314405b80b642bc2b382ff027a0c740ec819500a2466c10041ef87160da20ecc05b05fe04f418c90af0a3e469a02dc1ef05c6346c12e90af03de07642b387250cd242bc1c582ff20e240ac1c38ffd1ff645c437383b906d20aa40b882f1018a159c4c88251005e498c8e883e10d3e1bec384805b11263cf42ab945c8d3f33e462e81ed29510b8e857856705c61b5c355872484bb0bfc0f7825d05c742bc838856702e20e2c1b483b905c64f24128895300424a6a12ec78f03de42bc2b3872503b219a481590af20e2159c7fe838b1ff60da41dc917105520bc481b86e704a2032c2628f9b005e11548c641ef85fe07bc0ec878f215e159c7dd87252776191c12e869f0d863b7c67485570e221b8c38246c38ace1c9432393bb0dc61c3c361855709b21c14645915f244d1c161bb949f110a25c43758d668d874eec34b8ce11b261bb476c8c4a8d3f4eec7dd8ecb2776337c6b286ed1db2311a12ed3bb1c664eec65b93bb1f7635043768ed9184507be68d81d9215e159c3c7893104ba42bc7dd81ef0d3e155c7a08d911a16394c3769227059a224426e882909562ba44a98f250ae2135c941469f83de3eec12e86e30d861a7c8748dab293e) (q (ReplayFast.packedGroup 6 0x14fc7a9825095db128457648a9811e22a22f7c5ef077e124c20d537b85022692300c60129f54dde3329532a6e7029c0ca468781be1a1c9f7849b0d7537ee3878dfaa6d70c5c953935b80aa050256fc56115bd37ee38887131bf54d3ea93901aa69b183c30f53498b064fba99cc17b08b9003e0078414a66f0dbc0d58368a66b03ec23789eca6534ca4518532d8ab22c2a994cb1103762c12991c12102fd4b4e07f88aea52f0dcc5a84f3f86ee2c7a0b5c10d0ebe1d6c3b087810f121e64969933502d528a6370924892270dcc17d837b29d1243e1ba8239059a1d32484c6631e7d24169139297243d007632e9472802b00740498029002a009c2a989091c7e243c2aa89049213024c04a9507145206344848559120b24144a489129e7f15a41fb8f3ea6370d241c783409453541c00e80930052009400a80270282158471f48f98cb623e24c7c6e3131d1efe761823914521efa98cc65129394c5e11c874ca2a74bcc90f510da2a6057c886531181a20334a83851f0b1545de24591769fff033c0668089073d3fbe7f786271ffd4c162848404a607202421d52ff812e02549c044318ad20fdc21888a69f931bec7e452fd8e1a439297dcb5b0ab22d52811c02d09ce50b48118548a5eb2ebc2ac8bd0a5db15645d352d196b215545ad52cb812e02649d440bf849602fc964c28f01f202d20fbc5b903ee229a7eacfd5179921fe370887ea58b49b46a3805525314b0632794a890c71d2c431443f81de10fa87bc64b21ed4ac637f8346a537196c2dd863ea533092c1268200a1b71bc486d5295869e40327fac3670f563fd2949c5bb25231a2c31f4a1586e60dec90f83a704662852930c37b04371c4c1b9924883bb0adc95c821b03ba0c5a83fc1ed2a7d2bce15b82d295e318142fd8a4295db0f6c2a0845494870cfc1a181af140e054a46fc8df1486490c5694a7983ce49b2120d42d0482152246fcad30cce29e432c8af124c22bcc46f907f15da29840f682cb2a7e21643e38ec3154242bc5214ec386ea3b0a896d12d074d4a2619c8158a5071b7c307833783be0cda93fc24706dd49e600c938c866f0adc19b821aa4c31854294525ba4ca183a8bfc1ed22fe54fa46fd07f15da237c4dc86470ca6192c3278a7915a62bc457985bb0d1619f4803897f0fae110c0d9948f268e131a929d301256e48e61808316a0ff184c91c907f15a548e63318ad2a46b1a2c7aa479d88921e72918c4a9094250926d6c20b1b59485602e805f00c63f12909c58f038548463869338a41f017407682950ed948362ad85670301129e1e0843d094e0fb2715c0471c55482e028946684f309e41775209a4f6135c9494f5d9eba0dba1b6c65b04960db41b486db02421acc32149738b7625ca2a5c1150232152a903c56b0a19481626193f68cfb19f4a125203833603cc3b851f98d2a12a439951f5856a095a8f9c6f10416340a8f2c49908451d3690f837b0e99478e7c18732a3c34e5c00d9250a31b00dc8c651d1806e01ea3e6c7990f9946a6a63824e8f7712843dd51a78c0a08728cdd4c72501464e3808622a31f0a64965518d845201e28c5c101099d461e019807aa30b19443278cd4a2eb546c8b9c6ed0dd635528b8c0c701b6133a8b0c01722bd0d6617d8358a04706b40bf4fa38362055a794d0231e523e8a45fc9f5117d457e0168402a29f00f404f47f98ff21d928a6c0ff010d450e32d84408563076c158821aa23f4d4c88ec2fd0692015418c511b96d606ec52050158cae4052883c66105154406224942ca1eb156c2bf854aa1d30ae411050c98ae65182861c483097142ee09e92a6a1231284227508985fa4472340c6810c7d11362268548a1070d24953507586924fb2839d2990a6d3f964358fe50fd215c484183a8a0c714cc897505581ea4d3a827c1df043d412e01a810701d605b4786807aa087122c1e38414a06f041c0cb816c83c7094c12781e30c7940c607f85a113d9408e0b0815f20e540562da863ea00f19fc31f42438aba090a7f6c20b0bf13efe2dd8a1e9f771b5c36a81792882283a26fc10509be146a7d0d117230a408a7cec63908a1391e7a990ae8223044408284f29b5b0bec1964da581d606fc97a807a8b2b15642ca4d919fe617bc80e4d8785f21cfa69cd4dd0e05340e17d837b06592ef62b080b4944b1b7c27e831c9447205c25b4a1f8cb651424bac3491a050b7614d82dc897f056c25f49738caa391a49ec0b11279076632581d88c5f158431749718c9644024aacbbd1f3924e631c893891d3192c4aa48a78cc6287a41ac659114d1f0e07293728e8715843e146a3805e52ba29dc70f14490106371804088f71b8c97d447988f61c8c23c44bf8332053221fc42d007201ea172c6e329a10b7e17282df01bd04d625f8f57026a10fc69c837306ea2d246a68c970ace254c39285850b06234c511828507220ee221fc1350e3e12fc7ab8d91087e36b45a4856712a615c46c386eb09b614ec6be8971106a14dc0b286a28a7712fc7ab8d911692254c6c384db0ace15c421f8dad0e4a23a441a853b02ca04f40c741359f7604d45a446a3831e04943a184f2826b04d43928d6f26da1a8a29dc53b086e35bc93e86a38cce016c6d04135897e3d5c6c8843f1b5a25d44b98d390d4635f42b185a51b0e15c42c285830dd6136c6af88e91f421c6c6b78b491f7e) (ReplayFast.packedGroup 6 0x1d54006906b01c60272006c259010a408413d8281239a476c060800500e201dc11391b32572540410f91e9240218248fb8429092647bc69191fd0c4e00340d081a501db44d4a3f9114801b03b402e8295241e1edc3bc800d0259559604782950ed5522608084d09e9b0ddc32982c703da20e246ec8dd1a3a19347a653df8dfa15fc39952a9a9f6183a839d2a907511f661bd93df23e51f3637190f689670dec3ec955e85571a2ca124289843a533c155828886b341cc1ac42b7a9120adc25942d781e20b5c3e681c4a9ff038ca7f556381ca0272ab0c2f50511557e1bd8358a51f4c8c947817e96df2da42ac8b6eaabb06ec5ad4dab9b46192c6d542a383564de214fc2a3053e4662aadc4d3179944ae002912aaab328ec5b281bb17051f863f08548a75f1b5c36e93aeaaaf04749c655558d16144aaa8d4fd0a9d06160908184aa6b065caa849c78ca2271a9d3c5bb2a6941b69ed906ca097065c825441989221062811c44520454c6e37e931a9d871934761520f811e483a82ac48920a92b9e0158ae680b7171c02d40078342001a902c48b274d40d633392a284ef09dc81a51bb8ad246ea8c3c65f2409441e0719186a00f0b9c8834a078caa401a4c8c565132118b62ae862c8cfb195433e41878352061a351c0290d4507c60ea81f093c71b944f143098612281a768c6611da1096e387825aa0031b8480049d98ca22762483c6f7120d01be02f806e80831ba40204ae7802e2b9a86ac70f21a9426632890989f2b156c7ca4c298abe30a2341c6550d0544262c691089eff16247bf5553879a0f5c286447da4ca084c23e50d18a8a4342955c0552555554607281c0aa9f014c1e784630805553615a8639288912ce36a84b2a87b50f48fb554b856e0882aa4c3cd0805134e52481bb16e90e961d284d2aa8f15a492a4e478ac2391aaa1c66127f555061bd950ca0db4914857459390d612c442294f720da164a9f7c6532a354d7e2c393ee8b2b135c37585590e06165444988911136207c414884928ea49ec28d84df0b26010c0cc815b025203cc3bb935ea2bb1a648ae5335a66a3e7a478c1bb11e13fb637984111fd9543617d92a093171b944c5549ba9361c0a892c4d92a1a14dc0929124aa7b1ba469c4f598aca3d627d8c4e11f624e22886c57f1ea94136328904ca033443480c553ba2ba44640af9024aa6f1624a9b854d0a9206ac36a873692cf037c2c3868d12ce54de39193b692cf15342a481830daa1b647f889670e6e51f432255358d165094322865b0f4554c637e8cf0a66b167c3929335052154be37186e51d1154b62dd85bf04ad20d60fe89cc8483112412084e90282015c02788348f6f023c3db530580ae4c12a94d32511c14ff61a08343056e4ff2a92c553277d548e8a090fb02be3fcaa90c34b27d954662808724a7eb195c36e84e309ca491c9fa85030639545e33193c0a5534aa419655158cae4fd2a88c71305f6221a3fcc03f07d61fe404f541fa83e1b64880513da27a3b32a82c1990381412e0b0904a8da316a437786d0aa0318148744b4f8df6160c348872e96372d3c58e837316352d3e1bb8375169d53f60bf8185035a1522205c40b189d53ee1ec841ca9e700640158140a9e30adc9e154ef827204cc10a54ed80ae4eb2205c40b188d53ae33f8676a9d31bec3995379a6f21ccaa71cdcd037636c2a6fc497089d4c562469314a9bb0644027818ea9af01540288192a2ef02448bb54d5847240eaa68c8850d8e1722431cdad10c6436a3efc62b0fbe0d5a7e5c2fd1b263f2aa65c6612611531648b81fd2885530608a8180a97f013c05a5465863244541818154a89307f4391944928ca0c723d0c7a11dc12b7e2c08adea96f1964a8054af805e093c12a82b5033d52ae37d86f50c3d52a622493d2a94f403c8ed842d23a9527e0158017040120e641c85caa93b06cc3eb54998cb6092c147520da41a1c92a4bc65f2459524609c949087f319fc39841d187f2074288ed11d20e952460fd9452a1a306b48684f03860a3c0aa44c6d50dba0d02a43c9df0c7d17e620885f8a39308e420891c8a907036410e546385ce0ed2a30c5bb0c3316d430c545b8df251464178340a89b198433384cea82701a4a0948a9853a22a2a24c3f507fa142c4e4503b8c9240eaa23c66d0d35510e33285e4a88319ac80a4f9987c23e62a1bc133031d50ce01885c3049a507aa13c13f1f62514aa0fc44927c150760fd813f06393b7ea0e8030815b02b476f941da4460fc4903541b88ee11fc07d80b28dcf1b9437349998cce26623dfc6510cda16bc3df53f781f2014405b924325c5020e07893f68093012404153e981e64fa2a0cc0531a453b7e04980ad1dbd505632c9424a827074c9bf407d807210b403e540b8c0652d2a01c42b00f94ff60ef821ca7ef0a6c3b553f58b6a1792104c3cd04114f96356849d02020abc9c7d38f099d4f5e0ce94bca5f3040497c53d589364f1e2d0858a8ed30f1c3b4460d8c1618329dec7290c6e1b7a9dbc72f0da618f298fc19d263d4be615792f8a7670dcc3a653afa98e095a8c6c0ed23194e962b1850c8833145420c538f85e248bc268538d835e05629c5c483078210f208fc11d023d4c7e243931ea70f066c14c884aa703023c14f876aa6ff4baca43453f82364c9203ec0ef00f910d615a84a30c7210d42288453005e)))) (q (q (ReplayFast.packedGroup 6 0x3d544da93cf00ca40d44bc81a50e4a2ef4147401f80820f0c1a78005003d002e005872e803f26c4020900d00420f0c28f89b9126615cc2b880d3018a007c09e856b00ce0c6439292e108c2064c504948a803f0f0c499857101a6007c0bf8005048626d2010c01f0026148c00288d113ea05042b38020922316bc48843bf877e0faa476c6bf0d9234e234fc4d7131510061dd8040878727ac4f480050802256c37689a9138226e447685670e4a1a7c32d86670cca26fc1e18f9b137527069a589a9800a270434f89a8938300144e089a9a78226a24e0c0050cce26a234fc647000a10044ad86ed00d601a434f90a51382489c16588992936218433586230cae26fc86e896513794296002865d0caa26ec8de89be932b135ca884993a14a0c72498c13d13f61b7490340d59ea60802010c04101aa031400980210e4a0eec141893105e125e606b80230cb6199c2284975a8d642ba498d19f040115462b888d6880325d4020435585fe07ba032c04101a6007c2a889311fe205fa020c0410e1a27a4020870d00ca4ac41bc8351000a2654200899306e60d544bc440193d62654020870d00ca4ac41bc8709113a1fbc670869f23e2035406282f500ca0104386835105fa008c009862311da16cc0fe89fb1efa1004a2149c58aba515a032c0410e1a187c8f5804113d61c3400289950cba2714384889d0fde019434f931322561104476406580821c3432e88350e4a141c03251f1a25604bc47651eb868a01028f3c5df0e4914ae33689c680cb0014032852aa14b1b7428650478dd21924336949a9efb02c433382909e4f19942204a1d86f219ac85648bf86e6557a288c55722490ca617f91be864f0ca480c4041917e01041f0852711da019e09e9131240d0196a4b89a880833c9c45f8527208e001402089bb12b6019c4d88149221e0fdc4d4404180ce019401185c700824c147609046808300144d888bf13d200144ad86ed00d246b4033910f0652479c3818891064e01ac8f58f7d0dc2145428891f10e7e0104396872b0b4e183c4de48bf943a035406288bf0c2a0bd44ca8067208e00144f590a512b626c41688149220922fe45f93e3126615c47aa86a727194f8e823851f27c61a9c9eb89f4a7c7185c37a80d501a6004c010872f253a16741cf8f53040249b245fc6f501aa034c03380650c3a22fc397929d0ae20e7c499851f208e3b049eb85df24d922fe30e80d501ae1a5432b938d0cae147c9eb8441117d4f5e00f8013088205029c6c6f501a624cc291857126f2465c6a3537d824a225a793c6fd1e4d4d7603480651309419e3259066a6b31924a2352b180d2019c1a882fd2561093636e89e3049a0dba1b3c6df06ce46a2991c58704854c367c183b6a5bf0164a0452c786ea2c7a90dceaf299233528ffc63d0c860ad48d451e985664eba8edc70d22f547667d1935511c145a693287c8a2cf048c0c7515d90821a7289ac0cb016d36b61bd8dad29c24aba85bc39507f141ae0d9897c9f3b189c8ec4f958f8e3b0a78dc6df0a8315042508d008263163c0984f0d8dc61b9478d4d93890612dc986809c9ad30b441668afe8e0b488c286445988b21c124f7c6df13c713a42738030901b45748a543db87b6364a3e7c3a30f9d103e5c78b9f1722103c4f147b789121a6425e45038a0649723bcc647072a3f8c8b487308ee711cca14473d81b6113a2e1d0371e1a01e2124c65b0b86092431f457d84964d62225cf950b490b4e3d192bd067d06962518f9c8287023490d4131890603cc9eb937081db06ac1b193228183112c4b3400d8ab615f42a64007a16e03046a380ed282e44d4083808d254e0c7c18c94db0606001c8ed92e329664adc83591cd23660734030800d02b204b60d783b71ad1003601d806704b207ec4fc83bd0e7a1d7c3e19158800f0c6418180ed254e001c9c691e8800f0c64181831f254e03046a380ed282e44d4006812d20d6001c8e694b101b20562006c31906060c7c95380c11a8e03b4a0b9135216e07ec0068159018e49448ac8881204104b60608051028602ca076d0b7222a45640ad80c1254e0c7c076906b25c6476c0788131204200d451882d3044e04b48f440ed82b6041401d80e502521ddc3af809e8183351c85b92a7063e0c648ac830301da44540ad80c120d6069401d80e505a647a2060c0c102620c7a076c0c11a8e1d9c042c0850319030618f9159254e42dc810803502c203ac07691e905a6030488a42d38336041409492c70ee60e8c3be91db281a4adc8d940ed86320c0c6a380ed034b06340ca85611a4903b6953831f257246cc8ac90b72042058401a8143034a476c9ae8751258604a4082810701d906960288281281202dc33193f68287351c85b80c9018e03e407b91db22b2408401a8161254e0c6436e86d705a646cc8b3937d23d104c607b92de80f300d4075816100f104b695c91b281834a9c0a19464810b27bc0c3400d863e07ec0068085204100360028319063e07ec9538d4729b627e41de8303018207d400684ed03fa42dc01a813123ee10a48f78d2307fe47f44cc9417226a42dc08393e3025904c601a800513f20ef4181947f07aa056489a91fd0362041c096d1ff262a04a43bc880c818342dc97b80c12041003685b808520420034060c16122b100360429021006a04c412c8085204200d43bb87790ebe) (ReplayFast.packedGroup 6 0xbfca35853d06de1c34962436d8b9e10d437a806b08020bfc19691bf06d60da494e836d1fe9173e21a832d11c110d621a870f1d7a0f0c745806b08021c5c476812522f22e2221ac3c3086a1482226c00513c6113401844d38ab615fc36c86d30a9218d4315443580d6156c2bf840128d61c94196944b0c661cd21e1c06b1266001403584e10aba211c286950708021c3c3c183c31caa0c3421a8ebd0dea175436f44358e1e01ac42384010d7e1c0c35e8fbb17110f0e3878eaf0e1e2b2403584e10aba211c28683e1086a100435f87150d8e514c0f385cf10aa22643818ebd0a3e424c7bf917909a63a546af815707851e0e035855d28b2100403584e12a0e1574423850d12b60f3c316857f0a521bd43c1495b800a100c880817d286524cea1384008d7b1574a8384e1000a224c42888950a1a0f8420087170e1e1c5435e871929a23abc72a83fd0baa0c3436f484780d61004a13806b108e147c09e84010aba3dfc37a950709c20bfc36f8137086a1004387815311a22b2474a84d31ec205246af839506963c72423c06b09c21004423852912a224cc3878b88926701ac2ae87250afe51ac318832d0e69211e03588470c592346002921689a7134c75548478afe14a23c1c2ff25d50cb621a8847065a38a43868847086a10041ca8d3f05fe0e6418c8151155a3d8c0a48e1a865b1c0421a884708020e5469f878306f21b2c35f8c210e0622443e8832d0406082c4688e22908f1e0c20082ff00d6211c380893312b61a2c2dd862b0dbe1384290495b908e1c043104933908e1c0437d8620908f1e0c2008397072a10d442386d30df61bd439482211d72358c75f8c45143e082c16882ef1ed9211e3c18401072a0de436586bf0e32211c6b18ebf188a0b441d387eb0faa0cb4101820b1d72234634585bb129645a431148478f06100417f806b086a11844238c4311a21a2c2dd86131f7e1b7c75882ef19b6138489e82c707fe3dea468cc4308020e546b0878305fe0e641bc86cb0d7e1c6475b820b065a41cc3ea8acb0fd606ec67088d119b5211e035878308c22af40358461108e1c641bc82d1074e1fac3ea8401072a1b2c6a892a11ce5234603584010cb6286c0bc817d241a2e0a423c06b08c230d23d0c68b1f7d1e0e200839506f210d438786cb0e3238946af8ebb1d2a310416883a70fd61f549508ac88c5715fc397457da9220312035c7110e1e3a842be8ea30caa23443c18b8127f601ac94e852080d7001438884010e1e3a842be8ea30caa4fec74288d10f421fac31582bd0d7612ac3c18e9b0e2e1afc1cb839912663a944768847024a15c439793b70da64b7431f80fb00d524ce3888401072a355c1cb870f1d4215f4751865527f63a1430b861527763a7461d82211d3e0ffc4a3820b1ee51e86388857d1d46234420086cb0d7e22543ea87031d4a4a7430a8379072a30ec74f929f1aad18ae388870f1d4215f4751865511a21e0c21a8e1d08021c641d3837907f21ee436b86d306d6434431e457d8e2210d470e88d10c563d543d087110e1e3a8420082bd059a334432d824b143e1c942be86410b82119484847a18e221004468862b253a0de434b87831d3610d470e87150e320e9c3f687470d4a1e848368b808c571a5c46887110f063a6c21a8e1d0e1e3a844db89b308021afc38a87191d4a18ac3818893113222743e087470fde518450f8cd1059a488408783a70f4212bc25a819b054e1964990863f0eba08cc43a914f04dd234638884351c3a1c3c75084010cd61a2c33f8e9f1d4624cc752895b072a2342499c7110e1e24cc750495b8e221c3c750867f1d461a2c74f866b086a3874200897912b605c45c049798f0643624adc71108020c1446849338cd619fc3158ea2924f0e5c471c68f0e611e0e3c187110e1e3a8432c8e7491a3355c61d87858e2a1b1c168915d21b51e0e388844117011b3e2e090908c571afc38884351c3a1c54a4d82d1187510d6200870f0d7e1c54388838b086a18ac2bf8ea10d9e3a943c1873107f219ac3a48ea28f07001421a862b0d9e160c2c28401071640bc37d83b9251a18823a4c74929351b3e94a84008c57100494a8528886b10043888435095618ac0bd8953170118ae200838b11c214a221ac40107162384294840107161cd433588e10e1e1afc38a871102f63a8475287b921463a8a0bdcff10daa0e2ca7487350f0628040be817b0ab6152490688e30cbe10d2200c7130e1e374c3888dcb0802118632c92a288031c4c6e243c382923d8208fc7ef2001035e16683a70fda1d1c4e340d3a48a327a062c0050f0a283c12389e280d70d940c640698df653a439783790cd60d5c367862a80cb1a2c4be40418cbe495a011c57f1c3d00863889240803f001409c8a048027047c0a9400b8b76196c32287a313e10016009806900d601041e1801f00420d3c18f83170a3e1b6c9dc84010ace0edc00289f10e5a4f942d24005801600144de400b803e01041e1834f24da034c18f80210a3e100400993b90ace4f5c18b80c50bce002c7ab948b0322008c14280a1016d008e2f38022801701041e1834f003e0c7c010851f08020c5c36b93d70d6a035c06285a10016133a011c04107860d3c00f831f0042147c20093d70d6a1872010c005078601041a7801f062e1b5c49985710dba26e406280230026249c4d8935d0ae6)) (q (ReplayFast.packedGroup 6 0x2c6e388471d0a54bc3678ccd059a1b9c66688470aaa3a1c5be84410cb23a2c11c874d1aa60bf41a592a727da04cc09c93532a611b9e3738e188043149c005952f004221a2373c06b21cd12d632c82aa804301a447580211d3a3a8c70e8cd1059a12d46ab93170b9f3a8432c9243170112d616682fd06962e0492183170cb2079c75084018e2a54fa010c0690aae246c0108e2719b6194c2008d6112263aec32c9243171510061a5855709b201ac200898a87570bec03585ab04720d743ee88710de6386a010c3ab0aae136425a806900d6193c44692f305f62c7c5b2909500421af490f866b086e2e2411986590c8112d61d582fb0aae1364034806b2486196425a8cb50d7a389225ac5570c9e01ac17d84d906f64c640358cd90b5648fc3798cce875701ac2ab80690c9e229441284d910b2155c034864f00d621ac3f4888b0f8a136469f85cf12b22ce484a82cd0042490c335848f0cb24a747aa8d5f06f215c411c90f70ce20eac25a86e69237155c034806b1d62388466a918521cd23ae12c8635248a2e145c586670e4a154c92280690c9e23ac0358b65160e0dec7fd48eb89b2199c392855304b201a403588a5104a21642e748699b9e372c6ea8db10c9e155c03580d310d2439c64f4869a48a2d4242cc9cb2125034e94b837701a5211e1ba8ccd0d9f49145be4359800a0e441c99151000a0e441c9837912a615c42c1835902ca50ba35ec5ab0c9e096ca64923f0cd6246a31accd1248a2e022e7cc89248a2ce229ed1bd181514ee33380b1051d01a61e1866700d112d613783e92a550b9e1688c3e847701ac85e406986e6490c5b2400baa5e002c034853b047639f473a8dc51ce239e417386351aa10b9e2ab84d90d9e14f432585ab00d6173c37884b50cd64a747aa837905cd18d61a6838f076d173e2d785ce84771bd433f865527a20fe47aa8169066e3e7c24d834f047514ee034800b2a5e39d46e28e711cf2385c26c85570c6a39f4325853b0d9e192c2ab86bc8f0715ec0f682c70e2b3e5442c453b9c2e37146a8853b0d9f185473d46c7894a53ea29dc37305f614ea31ac6f50cfe0fe47aa81b302d20acc1cf80050dea26b433f86551eaa0fe40d9816905660cdc31a858b01961a1ca5995208d7b0dcc035888510a651dc33ec1e72a4118d600293492876260219bc2b303c60cdc8cd45cf85f61bc443893f110d241f221cc1ed1875100609292a682d34f4c3678a0680d3002ca97806b1cea3a046e28e711cf2155c26c84011c2e14f40b4868512fe1f5c03486770ae20de473e8d510b561bb49f882e78b5601ac39f884f10e21f7425a953f0c4e079c1ab837519961984173933482d314f426c8e791d0239ec2d486e9087239f425a866b0cee05a46a8453d85f626246a844b580d621c439f8869109e25c4a9f82330472079c8038cca88733a0473d86e91cf216a426c94eb1aa254447b444019cea155c73c8dc51d020dcc30f80691cfa192c20086eb1ce501a63eb86850df616ec034867c847b19542dd867d24624934227802f1f1101a692683372505002e005840d0b9e39d46e28e7d00d2385c4d68b7b0c3a14f4291423b800a0edc1c982df077501a67388e791cfe54bc31a806b06e639c42ab88a5109243dc35e913b00d215c40b3c8f1157901a673883730aae43dc35e913b07ca431c022806b111a4bcc44588651356269c7aa80690cd608f411d898f29ee10e425a81670dce04c47f246bd80d6155c445874716f60cb42b8856700d6155c4468831110a2084892463580d60dcc2ab8e7f11161d1c73d866d0c6718cc34e453d800a2d3c37a84410a7a19a22e7c00b081a54bc73a8e811b8a39f473885cf1cf118ce1688c348b9f01ac2ab84d9217a16ac1b98e17131235443769511129905a617d896882cf059c0b492ce8a7b14f47ba8879018e06b48f1453d800a2d3c2b3872511d65374a818f8328f60ee2196c97d0cd625ac4a9400b865a1b5436c86dd0c460cdc30e92350d160aac9d3800b07b2129448344358056433a19bc6d51a0215049ec432d865a1c8c21a861d0b760aac9268336886b0cb439184350df616ec34582ab0e6214d69269282886b0cb42a9952f00d639d47408dc51cfe39c473c8e7b09b21ba432785a92a361ba42a983731c2e4abc69c8893024a54448418d50865b54bc035832d086e493431186f5207a113c1ee86df05f20cdc73a8dc51cfe39c473c8e7b09b2155c32785a929ea332c1ba80211c2e1c943188f550cee15c46a88f8f0a69008684a90b500410cde37a86df0d1627c419b929c880301aca8d432daa5e0cb48b594f51cea371473f8e71199639e473d86510aae0dd42008e790ca254bc035888b10aa15ec205440180d60f24411882110aa42a46e88cd706ea22121e1c37506e632d2196c32d07864a74319872487870cb41b6806b29ea39d47408dc51ce2332c73c8e7b0dd2155c1ba93ee86db1bec3458730865b0acc392865b23521bd4293424d8ac200140bc916d141e04e4126406b880201ac21a86f506da0cb41e1929d11c215fc723944b08ba14f47a98ff487871c3c1b683c3080201ac1968e4717110f0e387836d08020e546af8399065a0f0c745806b0afe156c50181531d2a2b248cf93bf02923abc1ff8f871ecd0cb61e1843500d60cb4470857f0a450db6200843500d60db433f8f550c2e) (q (ReplayFast.packedGroup 6 0xbfc0b881570ace0b9c0628d51000a002c17f8171219a4bfc38f8567018a0c8c2b8857f0b0639cc06f84d70de64dcc0538125032213cc0b2881d106220a429b851b02922b02191c00b05fe450c2b380c50882191c7aa866b1ce62af438f83ff09ae05242788f870816419c168859885cf3ac43e28e9100161bd417f82e7109a356a173c00b158a0bfc0b890cd0882191ca97883711c20de417385571d3a39e43ce903506450b9e03582e724911f161bb87c519a921361ca834b28a23f9a41bc5670ae215fc46b8e9c8f8b11043338e788f1f1c348894749a4aa131a274c3511a8d134e3278e7e898f3cfc5b241e38ca6193c66d40c5a4aa4f6c02d40c18aae39d2034c6eb212d00362bf80c48017002c26981e3001601a429380c10a464014886867f0dea4d7c2bf800d0e6625fc26380d2818303040f18b7c8183002c06084d38ab6148a060c00b00d2149c0f180c10a461bd49af857f0e6625fc2638f5901a5131e0d5817f09d24a3a069c57f21ea1e3c2a640c1898e034c0f180690016149c0b380c10c2a134c7a9874889a7116c3dc952f00d63d4c43444c7970a078e034800b0a4e034ca9781e31d12134c2b08f53199a194c41b806b1c32131c9dd8f090e421f1ca358e8b186e07b41638ec283c701a400581e309a7130429141e380d2149c005856101a654bc263884d03c64eec26387c50ac23d4c2a883c3199615640358885111a20849798e730ab2135c42c84d283c754bc00580d300d2149c2638561109a1f142ac8f53078601ac0f186150e9221a6665888510a639ec2bd840b21511f162b08f531c3e334c3e28eab187a1e0c30a8ea8909b3d4c0358e211d4e33542ac946b1d5e193461f8f5f1589131e00285610dea15fc80281670e6621b40d58adf12a63d642a684e713fd0306002865f0cfe4f4422494a90182078ca9b8245268e131c4b341e38cbe19fc22494a9296e078c369884785660fe241bc3750e4a198466647df855616ec92d47c58ac251aa260c0050ac215fc80289530e4a1adc26484c120551ee61b98b648183001406e80cb01b603023a4c653199514e629c862a8e2b001437e8733073a21b2269ce171cfa08e490f8d5082cf19fc2bf862b09a61ee436a86fd140e51f487a40698016149c0b380690a461b9e802800c88b715645c1406980d2148a06bc5a90dde20da034c06908b62e2a034c5270016034c0b3845b206a01a45b286f50afe1ccc1bc910d0cd6035c58f445b8016149c0b386f50afe40b42bf87330abe490c22d80050afe1ccc80286e68cef08e43ef445ba6f206ac4a9845b0a99059e29181670a4e19dc00546a18306153233bc6f50afe1ccc1c99005221a0d3c5bd8633800a254c97c83ba82cf39fc293800b02ce3c242bf86f516f6166c9bc857f0e8640b4802844106960bf4319866927da54c491a94c28c67001438692a727da04e40fa861d13c63f2a2cdd17112a5059e7388e1701a639e4005859b0afe15c4a97806b0c9e0e94435884502ce39da2cdce1701a6149c73c8f550cd654bc1d2806b0c9e21ac43d86328a7b16aca8843a586e6385a15dc0050df62d3c8f140d380160e9415d800b01a625ec6e28523001b00142af86f50afe40b447089910726478c8a8903d001a254c0c140d39b9e375415d800b1b8a148c6d880d30c9e15fc88688e10cd60de45a89245193e0b346d883a712a61fb425586a08577002c15d83a59b8a197c951438f85fa53ea15dcdd71b9e002c6ea864f057637141d28d2b071e19dc3358dc90dd61d221d2d03508c2327c29e8dd2857736c46e78dd51bae371c005952f00d637141d28d2b057637342ac859b252e276a2cdcdcd0ab236c4327806b152e538c38489db1126226c1bb945d1092327c1f0898d0b350aee00286fd12f615fc315873305761b9e1ce91511ead0e963278dc700d61bb4381889311321d1c3738dcd0ab2546ca2e94a1252e0f8464f887709560e9426e46e78afe40d464f922116a212ac4a9400b8016148a367c6d70db60c041fc9281140d1af62d7884c8043095c8fa82b30e61002e01094970015173e00d92628aa3194c3258cd8833f1594261865f0cfe067c2d28583083a187ca5583598b763d021abc55717010086005952f0a4e00841ab8dc71d12211c742834f13120edc6a9837905f61b3c66683591d0e43cca648e8b27b62df21acc2fb00d615949b78e831d16136c43843578042149c00583571baa3a8c2a88cdb06ea155c26c89c313120d645c54551a48a2e2a21cc65925210d5ea97800b0a4e00843738715230a1f141a78989076e0de42a886bd19a2355c17d85cf04720d5c3ee8853087254fa35ec551069e26241db837900d613642ab886916720bec445888d13161af442a92f3024a19641ab8319063e08cc36d81e70c7e52b43458b8690e31bcc2d5823927091af617d806b163e1af45c448698aae13642a8898901120d662918005069e0edc1c8839306b245441dd8a8702ae254c9f585831d8250bc0998d248aa30d3c4c48089076e0e441c98375258e33446448a730a4600142b691510aa2333a3e2c34f076e262474e8d5b0aae2e1417d83790ada4dbc90d47159b9e2d446e5856d26de1c546e945518aa2254a38ac557193e096c3358f550ae2302c0f6953f109e215c418882522491b9e0058667245a148a010c52700423a3470c8e890c9e) (ReplayFast.packedGroup 6 0x14a4204800d16ca002c2b1800d03de2e145a8837f03c64954269437f8b1a1bf45c68b8b11fe23ec51d8b7f0e121bac44c8891113a1d1c41487ef05aa1ee41bc837f06fa1ccc39885710afe19ac5c0869b09b61464242924e8f731c2444e87ef074e0b445834409801a002c204851f16ca07bc5a8873796722e0c51d89b316fd1026204800b001a2d940f7856924aa2c7c5a88b3905f60dec39b82cd26de1d3411c8b888e6f3afc74b89d7159510260068b7a85cf06cc7fb839e850b14344c984e509c607ec0fa803083df4a5c3dc8db082771bec3458736815b134c73c400d801a04ec1c5902f001602b4006813b001615ac39282850cd2434c0f7905c850b04ec006800b0ad61c94869828520b904ee005813d0275099682890f104ca440a09dc00b001a0b9c37a8409069e44c409d4409801604f4173800d001615ac2cd84e109ca063c2048d2511c1166e2b58725240e0654029947b28d90b9e00582e7027a166a4ddcd25256626e62c287328b3715ac39285290ad650840c7847508e21434204895285cf14a4006800b05ce166a4bdd421240e2694a668f57018e25ea2cdc56b0e4a19a409e94210b361b5436b920713f649e402982008b3741c47ba859b109b15fc426459b8e5e166c4c6c68d131921362c2897a85cf002c00690710ad61c9409e9421031e4dcc1438285126e24c41dc954f109a34942c1862c801b0034311800b027a0b9a0e7c51f001502b617f813d289627ec0e781d5015921a609e8d46874b0e6c7fe400d801a1bd4005856b027a422428f8193031e102409d83a51c2e05944db84b310d104ee87c813d248a04ec8dd93890b2d12ce6a88abd037612ca434c13d02ca43e46e48a971a563f7c6e28dcb027646ec0bb886924ce165a4dbcdcd1586356474789b586f6557ca72950c874b0f0c92283a51b89064e37a88e103264de24d9c37b037628aca8649b18cb60aaa3d4c4ab0f5112d622484b4935b08e49d949ab81f20bd24d4c82f031d0f0e1e18db106ee327a006c00d0a51269e0098346931f1b6436e92a892f715ac392897b1e0e063a4c6c95301be03eca1049818356166c4a984712a05064e0d5818e801b002c2b5813d0e4a00340c9857f0b0a25ec36a86d90dba3c1c4fd831906a2004c1a394d713024d4a4bdc56b0a1a50840c7847500a6457c9594193801604f439986d70dfa456a006c00b001a43e409e856b0b0615fc2c28193073613cc4e6818f293e34920c9c56b0e4a04f41cf80c9032625ec36e915a92f715ac28692bf2841064e09e856b06a2273418c93912916064a006c00b0ad61c9487c813d001a1bf41ce839b05fa27344bd89810cd216644a94981a1f204f42b5924503f607d4725800492f7196c32c895324165082006c00b027a0d4418c86dd0dae25ec006872e92f704f42b5850d0e4a11d4a10400d8e52166c9bc400b8016003494a852692f353cc18e492783025304a4f945283df09dc07c81ef05e21b5c493417b8afe05ea4b5c59d1ea925a65c3857b163d1c162c580cb05da1a1a006c00d0a450016002870492cf0014986495b800a27ba4acc00513c5253600292aa928f00149fa4933800a512248dc005298908560028214922f0014a774913800a3f2a056c005015923ae00292dc90f30014a0c4871800a4dfa436c00525f121a60028ede8d0f00143434307800a0c1a42cc005122d214e002904485bf001416f484d800a3e0a41bc0051a45209e0028e3e8f8b0014568479d800a21b2351c00513f118d600289d28b3300148a8425d800a09722cbc005139113ce002887889e300148e0430d800a0c3211fc005047d116e00286a287d30014a4743e5800a528a1d6c00524bd0d5e002924681bf001406f4031800a00c2191c00524450316a4b8b7a801b00340059497018a2dec126c567025e51ac02d40c5970a00349dd8e78801b00340628b7d001641b473840c5801a03145be41e985fe1bd41ca946e818b003474485670016031473841279a8e514c13e8fe306a100360068b65001a049c005906d1c2d049e0068b65001638842b380c51c2d03062cb90b529ed00360068b8b001a049c12681e90c9e116c293800b2a5e01acaac80c1098e3d2c58f40c18c9e096481a8b070c6a0b440608897024a0b9e3868d468183208c41387470fde03020f4c00d170905be0a492fc824f00345c58527001a2e1437a952f049a159492a922d0cb21d240938357163e2e24315866b02de2c1a093c64f00d6221442988a5104a13cc1f283e91476193c035886b0fd2229441288ff11f62c7c5c48b7f2156043c84a90c728ea12240da81b90ce207a409392ce849b2dec006c00d0a45030689483ac801b002c29382e7001a159c0628e7e801b149c191800b0ace0b9c06284410c8e1bd4a9782ff001a19a412680c109e216641ca834b1fce14fc1a0424da5fe15fc12645998016159c06284410c8e54bc03588a5110a209442984f10ae215fc27989471ce6354446b8abc89e749ec6678945187113c60358f550cd653e44a9400d80164bfc2b380c5292213c400680c089e3001400582ff02e2433497f8567018a1104323952f00d6229441284f10b0639cc06f910b26e513c6a97806b001611043238567018a23841bc8e7309ae3d6c7fd840a8647002c2b382e7018a39fc00586f505fe213400583770ace0b9c0628ccb0016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb23dcc65119cd15462a88ee68ef33b342ac8eea8e9b0de467046ab8b6e1aaa3a4cc7b0ab2317a2c0c55b0b02169239bd4cf290d1c5627d86de8e0b285c14646ab8b720b9a16ac6fd1fc6081416a469b8dfa0e744dc45eb86ee2caa2cdccc106ea36f22a8c5591d9114c666183751b7d14be017851b8036080228cc243094212ca269c02f049d131e83a911d0401130617e930e896713842ae847baaa204542a74335866a0d0a22dc3230dbd10262ac8c4c8787546436f43ab89fa1b7a1c5c04f1da10dc600d845a86d720bc22e433585fa0cd4993815285cf04fc173435b8aae15646fc43378366037a173c13700610b56182839513fa0d1c2c2882f02a60dc40158a0a849b0c141b5882f068d08ee1ca85ea83df1a4c34880de83d3156476341cf92b2244a0c9c113068502b69768bc8804704540a0400da4b65092005c00d00163edc5bd800d001602b401193bb02df0d3c09e806709f6166a0b4c9fd072a07a429f845c815b002c00680ad0046147c0b78fb716f502b6005800d00461bd4056819309c208ec0b48fb106960bf4a1f8615026e054c9fe41938046002c00680ad039e09340b490890c2a064c5b28b51160e2c7c5c48783170d064e37a867f0caa4f441fc8f55073a0e6c38240ad849a05a401186f5001a002c0c984e104763ec40ab8615209e02b47118c211a7e1aac65a820b03da43b2056c00b001a008c37a819302d209340e7823b1f620b5405682e70cbe490c0f742e7801a008c37a81cf0016064c11d8169049a3ec416a80ad03de0b542ae813d031e059425989b685ab055c6d88dcd1a56302c64f8a971b9207b40dd814921bd064e0058023039e09340b4800d015a0b540f7856b027a064c173818f035a436216ac6e300d636c46e68d2b1816327c6e5865303da0b1c2aa872124921ed41bc92190fae3742126c1690016003405680231c42373c66a8c3f049a356c8448b84849b0b1c1bd83a70e9a1fac11982390faa3abc8f989731d59073e0e7802282d3002c0b4800c8477162447081ab048507be39b8b64833f162c9bc4169aa863d4c2b48b7a818b15742a74023801a008c062838b0fae187a062c52902d2031400641698016003401185631ea6525c260813d12f6063c36a84e51375008e0b48023159905beaa1816e82d305a4294416f8ad625d20b4c169001a002c011856328d62b2455f86eb1ea629cc76c8a5682d3008c56240ad8786550c0f74023804614a2034c531133d008e0348553001a3d4c0118b8d170a2dfc58f922b11261f6c43380ad167251ac5c491bd160d02b600685531ea61bf405683951fc63f9c4fe8ff50f5902b637e8b1f170a1c7c0068b5102d22e2411c8971133e19ac3d6862b06f22e04298835a804700342a98f5300161c7c09e946b292e39e402d816f015a063c0b2819f19ba375c0118e98833f1c7c91388930fb6371417d955f06ba32d411c8e2482df43e409e823a815b525c6a840698a5205bc190800b0ac600340358f5300d22e345c284c7163e45cc9f74069801a002c2b18f53027a51ac0348551031e0594126832107860b54056819f00d10b5603591751d31067e0cf8023936a1b8c17d858d1c4a16ac1d58239116e136c1ae866b1c3a1f7401187d50e6a0de4a86419f80d6470c66e41698cfe19540b3819f07f21cbc19b816880d30034097900900d105be006800b0ac63d4c035816f171a2e145bf84c7163e1bac9f7416f801a002c2b18f53027a43e4a3594971bee01a412683c302de08ee426871482df01ac8ba8d62815b01ac6eb91c31b9101a60358e211d663a440348cd4801b00340b7823b08f602b42a98321252a0d3c8ec8b7b16a249549b783b7257a28ec5bf8b1f17120aee0a4896e815b134c371823b02de0d3c23d800b0a3e4a54056800d170628ec5bf8b51076e0bec1bc82bb17020b5458f94c916f611845c442d5a06a2dea15dc6f30dc601ac2b984db250a20ac419886b2a22487496385ab0b5210dc5c489b1170d08ee0068b8b0a5208ec0b7840908f60c848b985530e4a003451d8b7f2456052444887d110520aec5c0817b0afe2d44a86837929d20b5215dc90109b62dec28d86590ae214bc5c48991100e0aec5c3447b82de00344c48b38881300345c6423b847600345c54331a3f21cc211dc0ad001a2e34198823a86ab213c42d8970866300342698b8d02de262459c86ed0e06224c428886706620e2c1aa823308121bec398866b0d1625c45c4440984662e1c81d8b89049625a45834331801a002c5a892c72a8e2dea16ac2fb001a2e343768b87160e082c198814916fd02b60058647278202b20f1d13720fd05be0068b6500160b5428f800d0dea134c0f18b8b16fe28ec5c195590812154c5bd855524aa2e0458f84e1021e1fa417f88670e4a118436f8b8921fa169c3bc882f02de2ce2204c06b08f62dec2b4874885ab003426981e3001614a451d8b8d0e1222743f788990e8e224c3e08b8b0c9e13b42b18b7f0dd6146416a840906a21a6c58f926d059a079c960923704e616b43fc469b8ac62e2c32787250cb62e242f6ca7922c510262048b1f24aa2dea28cc5630e922dea1bfc6fb042a1b7a0f1c00d16ca002c0f1837f001a147caac8b7b0ad22e2c92a8b1f059a0bbc8a5447b8c9e1b8c23d90852655134e0068b8488130b344e385ed074d0dfe204834b03c7) (ReplayFast.packedGroup 6 0x1aec07c94930166173c39a4cdd961207b45904c2399ce4bea50bc70106a21bb47cd83e119ba002c61184ef05d21c041a886ed14ea46840f3926d244e22443e88a1716a53376387864b14ea13bc174870106a21bb48d081e724da2c6ca8e801519ce4b4466e8cd103a20c92673d227113a1fbc44887d10dda0dec4d08d03074e088c9944cdd981a07b46504a7585d213bc37687031126214453a953e8b9f3d5c2e74c238082130c8c3876724ca50f42138429204129d658e81ed16090ba627786ed0e020d44381889310a254fc0f389cd062e49b41808ed1009e4ee417480b5132b15a47a942e98cc2032417493af051513be376870106a2308c7cd91a107c2079c0338325228a0be466e922711221f4444987db0dda4684325870f132a54742778a75125207b46074c238dda1c0c66e889310a254fc9dd8c2303da32da66ec7010dda1c0c44988512a7e079c19289cd228a0c04768818b1ea52b4659d903515a12be63148d40957f1bb4381889d0fde42bc5c48ce715f2337455f837b0ca229fc4e88d1495f32be47098f4919df06ec4d04ce795c233e478f905b1e252afe5c486ed19ba1c4c1bd8cb9157e0e9a66eccaf154e416c7024cdb89624d6266cd3bb1c6133561b983771941310665b83751b652f3e489837b13a2344253dca7b12522a8a490c31f1e5e04941f08920914f0dcc59a467586ee2c62209c5af0cea104c2f946ab914e24243558430939f310459b49b396ee06ec5e747b7926e246ca2186db2839074636e81d08dcf0dcc4d9457d939e15f20bdc17b0dcd03d607a87b699a71ba46d64c9f81e6327a31ac6351361267e36b899e936343e44d845038c9e42a2020c4c300810f461e8850299a3157c8114ccf85fa4c6a573c02d15cd33363708f0c99970d848f443398672555a661c4e3237521be2ac886e869b0d34a2d48638de2218a65ec05d257509062af82409977018c8bb48398ca620e265cc5592a3532d617e936a834318449bb416b834205aa368c6e30da132b60789386994b06749f440bf8cb602fa64fc19d2425251e9658946926744fc499491ba27e246a429d02f10a5244637789108f8b1f144e14c9d9b56193c3248da099130de485646298a7618a449e4c4596e229140dd8bc898832d0c0dd8a34987f015c9dc4c3da5e23f0c0aa4c3b965e0dd45af4c3786ee0dcc5374c0b981632e41ba8db498170ddc1b98ca2977b28e41b98a36970716ac5de4635a1f218d24cacb830e0622443e88893137e2c6c38f87190dc23e6c8d085ab07c2079c4988c0b132a0dd46da8bbd1b6d26563708a751976265464e4c0b96362e0c7cd83e12342079c49885ab0e0622443e88893137e1c7c38c86e106ee0dcc53a8ca5177b135c6c39066971b2e2466283751b812e261bb8373195d2e165ba8377165d2e0e37586ed1a8a0dcc6984b7f96fe2d9a5c0c37316bd2dfe1b98b5288ef499423b48eda17a23b482945198966114406d94710a3129e653c90bc933f1b744cf90f4959f0f9c567445b8df6116a5becf9900cd2d462cc85a489df1b842d58f9b09de1cfa56fcd9d0ab235fa22dc21508b517460f383151f661742568cb3d0aae2d02566c6dd23760742560c4db2a2129de44e87ef11321d1c166912d138d275e6bc85591b2d1d16688855919e90cb679c8ac083a30c0417381d10d4501a67ab86e10dda1c0c449889911221d1c3e8882900d2155c19689d70e8a32f467f954114ed275e7928ae92a82394a196cdf3153e135c19647458fb624a43a2853d1ca101a63768703112220a43e888990e8e224c43387db14ea2b344eb80691c822b84aa08efe80d30bec494823906ba01a471c4acd9bca379c54d84db065b0524860832c94eb32e46518cef2a8229d2562cde70aaa37a2561cd750ab23632560cfdd1e252afe1668d1487cb0e641cb83e494f31c4c3878b5e94571c4c3878de0942f244c1bd8b252a1a28ca4b7c96f1605283e39186df12be459a490c71f1241282e6c486de8b3742bc2cd4a0983f225e2204c409188d281e2ab8ee0936304f4498920703fe26c2502c57f12a528063fc82f785020bda4fcc647278210324facb4b17b62cc45bb892916c127be24d849d12f91c5e3d586de881f1c5c38f840e93d72eb42ac8bce8a6314c41bb8373195927a6389870f183525a67c58ec68b3725a42cd49e39cb2156471e49db8fc2546a4ebcd791e3233d44948e3c8fc31ba43f041e983d23b922f5c5eb16e1274e07681ab28e20c624e4c9c91ad5272e6cd85591af927262ac8d6493870c5c18f81390d45270600f86a3063126fe4df837706e632124dfcd2906ea321a4dec9bd192a192c64b49bd8c9a194c6d049b985fe49b4a228368936f015401849b5862e0c64a4f935a92f30c044bc497592ea4cb462c47e18dd61bb46c246d38ab61b4a382c70505151b4e36987e0936307e4191499f8afe03b4399497b87ea0c041734173937605cc2bf937892eb1564588496f86ea2bfa4b4c37306ee32aa489c239120923fe00287158ac614a22edc5db0e2915262bf862b0ab62564a1a854891f720bc78183468fc31b642bf87e10c5522de8848fa70aae341a42dd4672a05213e147828b01f252fa426d015275220ae346844e849b1bf41ca8fe3299e0932403c95f02811fe602880550329079619981e48fbb1bf4198873105720d1a344c39b0d12)) (q (ReplayFast.packedGroup 6 0x351c93b812502f21c1c79d44ef8e020d4402086ed0e06224c44e87ef037207ac9dd83af0f8237dc2778c7d1a320b1c670837906f6212470544ef80b631446748de106f63382209cf1918ba33e402d8ce106f637b21d7cb8906ee016c68c41eb83721bb4381889d0fde224c3ed80410e020d440f58665227e07f479787c524da28541f98de083d713bc8c941b98dda01043808351185e268c0dc8cc503d60764720917d05de39ac84c82cb0ca212ac7bc90bd0aae394c71991930f8a198c1f98c2885d3197422041d996e207620f5cb8d05fe49b46a39277024a04f40bc8e410e0e394a0dcc04113461c041a881b903d60ba479787c507e638ca174ce6b0dda1c0c44988511cc6193c0da8e411c66199c05882e908823972174ccb90d9221ba0f5c6ed00821c041a881eb1cc62dc40fe89211c8107ae38f871d00821bb4381889310a21c041a881b51c82250c71241b9808245f20dacb7d1335010602081b5146a01040da8a8514a21c2444e87ef037229b46709313033619343878377217a22643a388cb118e07ac54890b1138e03cc2c88b1e83d701040da8a51150a06e4380835109e906e602081b5150a29440f58a91146a192485881b9151a19942208a8b09622a1a0f5c041036a28d402081b503722a341748a8883731c24449886710a2192c2d5905711d2079c1f08629151106d602083af0bda17ac33a81b51fd623c42be41b58bd61c2444e87ef1132218444987c100820ebc2f686750e020d4441a8b0112261934163931319c2273c0dc81b511e623d453a8b3504723b0c1be861104de07ac5a38b3f0fc2104c974491380820ebc2f68b18906b2c0458c917f168917ae2f585ed875e010438083510bda308c41a4849a4da512c0f39164906b20d48c984f589ea19344de82e9191513d638784f50e1e0764424837722fe42f44eb94971ad921269dd8c8a906b1c3c5f083770c9a42f42be8553233e1c24449885103b230045fd88b317ed17b61d780410e020d445fa8c8722fe308c6a544f58cba13d44df8b5d217915f6384889d0fde22643a38c0717c20b344e3852b074e19ac6448c02875f1c041a8857d075e07f441a8f2f227e33621d7c8490afa01043808351075e327458085ed11e10ebe3808351008215f442485ed0e1e0ebc56890bd0c962d122f6c71d114e17b45a243af8cc22124384889d0fde15f4020870106a251cc4e78a17114e0ebc489864b132a35b2489cb01168a460c51048f18e1222743f788990e8e2d2c16890470d3a0e9c50e8b46909315f42f5c041166d15f63808351189e17ac02091930e020d4433084412a8615f432593bb1ad915f6384889b1092224c40f870f1226275c6bc8d97217a23c41b985711a6a15f46a3937d1b1d244e384889310ce214438785ab20ae23a40f383e124da18a44e490bd06e634b22f5c0410e020d444ab85eb1a963cbc3e283f31a8117ae2d5864b0e12415c44981e710a2219c47483e115f101060208c170bd6339c51c8a4b0c921bb4381889d0fde22643a38d69146228cc823869d19c2287452345eb982e17ac020870113ea2d94673852705de19243768703113a1fbc44c87470e020d44481856312260b4434e866b0c422f3c6448ce0979f2c944be8149179d244e48991e724d92d9660b85eb120602845b349f592062d9460b804119ce17ac376870311321ecc44987db0e020d4467a8b8b166227d403b82c7213649b267ac0a118a52d9660b8b6499cf305c2f5870106a233d43808ce699eb07f441a8c3f1e5d339e89f81fd106a3376797897b92f60c5a66cc31700ae1a8c1fa93b8989f19942208b710a49308e5b88526982f305c3808526982f17ac380835116e12f3e7d1910496ef32b49c14b7180ce43e41fa87c492272c0c4898afe96cb01045bb4b1f8ce219bc96645eb8e020104311438b8ece4e640ca40418e020d4402085eb07162d9253ac65d28e6008a1c5c70f16e21bb4381870107162f3c44c8861163e184453a4bcf8e1e2dc457f4b65808217ac3768703113221845b28b05179e18445b94bcf8b5e082c2fb841116d5008e50482ff24da351c0118fb896e30ddc326951d16bb154c8cf402383fe008a1c5d13f03fa20d4797926d062e25ec1c54a7b87ea1a8a53acb2d164a16bc10584110bed288689c82bd04460a2c158914092071c0429445eb80821974380919f088222d2174c56d233d0106380835100820ba451085eb12062dc45ae89131655240e3768703113a1fbc9368d47292e015414b944b06f238c45958ce1189d17ae02082e9144217ac3768703113a1fbc622890316e226841d78cab058e305a481cc450bd61c041a8926d1a8e2dc402a8903052e42e2510c2e9008228847a98565172d0e2e4e6897907164ee2510c04105d22dc43808351188a26845ae8a178cc2351c8cb85248b9f4ae4158944a8b37156c7a942e98e020104387835105d213bc2cd85cf292e377c4898ce48b9f076437687010e06224c40f914505fe351c27a949724ee0494323817912d2528467a88971a11166e3768703113a1fbc44987db215e166c53d8bcf1956305c5108e0089df04bcaa19224898721dc41b899885d3010466c41d9933604f496f806680831bb4387870106a2192c27782e914ea489c7cd91a111260f840f3886724da2c6ca8e8a171846337432f80410986461c21b81d90cd6) (q (ReplayFast.packedGroup 6 0x250e1a788f5131230f494a8fc1222a01dc215893522220edc49986030c120e4c4e980c491530d3c4c48c3d252a247c30e83b710de4af445440c58dea3d544a59265094a263c062858a92671b6c2de85bf12430b9c18c48a9924205248819111082222a2490cd3b1b4e472464c491fa75652d47aa48a99c22347a134c52304d2149a431c14918d919de9aa8fa30e6501ce2f38fc12206435c88a911700e601dc256842b034622a4888860921f51156165843183da1002134c269069e10c461e929508aa002c5048613043e0edc1bc85af0cee1b3661c8dc91aaa218c74946779672052487d8b8704162c1a2d7cac7150e295c4318a9688ab0d3c94a8269086230f44898677148216bc22a8b908b5f18741db8a090d9a02841bc821f1ace247c608896f05f616ba48fc0771fe6082c76945af8c92319c2d78bea8cef0d3c48992950862247c490861308aa19dc0a48b3a9243187450486cd04aa24845808b1900ee400c11c8b34924305248818fc100ee2c0c11c8afe923f0d3c94a8431123e2484309845515a9248630e83b714121b340508379043e095454c8a89124208e45188a19148d2486527886314f9247e2e3861d08aa28f248ac55b01a519de1ff910f1f8201dc20545af8b5e19b433b48b387ce284c4594913a7324bdc18f4269975a2ee4372834f08624a5426b8a4b16962d840a486f3076e0bec1bc832f0fa609a45e980a11739242611c8cfc9207155c5e348f593de52241dd48f3a6a2109c80d46bd9006135c37286f305f61af2431c5af0cda218a478c42d22a923a60fa831691cf0c5c18c805524b12356157869491970f9c4b1890c918f17844bd48bb96ea04d45ee48a780ae4c140168140910f177c2ee85d3062e49b418f830104aa04fca408264909321bc311413597b604d44248e7d2782198c00541359312212409a834f0e16403444388a717363f5445d8cd109c2074418b8319026e2532443c9f910de221a453c8a7026a0d3c61e8bcd109204d41a784b11626292403b83bb27d63b04810850724aa132a453c34f026a40341db839118762f3425883bb057a0bc4352810110f63e044b048878c8e4f0477a486f9e5e14241744849826a148a366cf2f03fa18ae61f831e8b931b94445885507ce17243668f5a8983446488a8699220904d628f84c10c560d3c2188c3d11aa3bb4504821f026a0eec9f5884918d22b94796820b2a45212656b8b132a4605241058fc100ee3ad2315c0a10c3913065cd851f08621152240c077028d11562b2834f0c261bdc28f9255169e4a544da80890dba1b6c1db83bb12ce131407c89910e5a4a0c932942b08f110c61a7908305fa1be465a94f30232044c26083430dbe17fc64743f7940e3b320fbd18724c63d62002c005086102ce76e85551dcd001648483f70ad2198c72a848100a200140fb80b3019603ec22a927c89471a6c37e855b109215fc31586a109461144069817f805a05fa434cb0f0aae2c2a424c39527bd20d637e862a860f521410a83068e9b32342ac8c928e3b0b1c2004707914e2cda364c70f217919d65d58559179917b676585591dd117ae3b38ff28b231c6c207457d8dae0c0c0b9457b8dae47d466587308a9f2b9c4ac862f1f76256c1ee803089eb39544c983fd0b2d13be3a6944a89cf407c812862720050a463b394110521104e2ab8b6c84d316ac3878851110e54fc17c8268875f15fc4be430b87ee2712174c933227e07f43db94551caa0ff435141eb8616091c0dcc36f266e5302034c3f30d45016e0e88318808342bc6f440238082008c6028d4d151e1c2444e87ef00b6325c98981bb026a366a02dc04100462d240208023248a35ba011c0410e020d443768703113a1fbc0118ab714ce016c53f82c719c20de41bd8aa724da173c4dc944b08ba0aa4a3f891480b701040118ab70e020d4452486ed0e0622743f7805b154e0dcc1bd8905074e08cc15e891f15ad016e47386ed0e06224c40f886915c249b46a3949103ea04944e0889715d22b5c2b0817909ce11142a740238dda1c0c44e87ef00821c041a8805b00d22e140dc81eb06f20dec5af82e9004601043768703113a1fbc02d8069170a06e40f583790e020d44174890324da351c4dc845d026e03642ef920c85d31c041a8926d1a8e512c172c055052d07ae1d38b13058e2cba034c05b0dda1c0c44e87ef11221f4402081b900d22c4c17281eb244a0ba4aa08bb685d3525c6f042e597022d7c1bd83a705a22f6a0f5c04100b606e4034866128e6556c4d08b5e80d3016c37680410e020d446a3812500d22eac5cd8707206a2f0a034c70106a2351c93681fd00d2464a0dcc05b00822dd2034c661232d016e3768703113a1fbc02081b903d6016c0348b8905ca0ebc174857d06f602846f043af8dda1c0c44e87ef075e4c4c67081bb06f638121d7ccaf19de3452172cb890dda1c0c44e87ef183613d41bd82e913a231e2034c70106a207ac0ec805b03721bb4381889d0fde010485782ff24da173c6a3927705d20494a3f817905de01a41bb82e50afa0b1c4a742e598ba1c1c638406999f21c1c685405b83d606e43768703113a1fbc44980410e020d440ec83af082613bc68d8abf00b613d42be837b1c2642c42558e0b195e21440f6857b05ca01a4707457d99c243841d344f597de31fc60d82cd1c59016e02d82ff24da) (ReplayFast.packedGroup 6 0x22a409ac68b0019011608a801d008a0bf43118621128e4162022c2fd21061be428384fd0dbe499ca7a85b5098d007600e831f022a142402240738d4e4d32022c3bb022a0ee42b187250d6a04d400e907501120c5c1db839105e203841dc81150ac649b436e8335076a16942c1872d133e147c18f813f0602182412a86db187a188c31085c70d56114c0228c351cfa090c1c38267044a35440a38e72808b0ee408a801d20ea0c5c28f86230d560edc1bc82f9008a3be438488910fa235c456c92a11da901161dc81150ac604d400e907524da0c5c36e8335076a02242d28583133e147c31186ab08a6171c31083b707220bc4070872d06f2061415e87250c8e0c7c09f83010c12049412a86db05f201cc26e8709095a2264448889b0e8e1f443c3869d02c62e6c1c382670ce201120b1cbf918924a8452c404583960ef4121822502c6406c7e7804500dd0ed635b8420866b007418b86dd0dae41d4175d25315e60ed2106c8ef1fe5007609a820d022a0ee42b1801d233e18aa00ec20d077204d408a856305d60c4c09b83350112143c00e800a8a1f23cc27e851f0ac6467c485861f0c0e0aea240c6c30902143a19ac115041a0ee42b1919f022a0ee428f8135223e0cd430f48f38d6e0eea044d2ff011110861db8101055a0bc2106c1150772158c8f3820c87730454210831f0a1210841dc8115063e14a428386150c2e4e4c48f88bb8576002a287c50f1f891086210852890931ae41dd44218772185409a86170a5e10841dc81350c2e212408a800b0c2e18ac15d48498d7251b2315c0590a12502209ac115026a250c315851f109118ae09a8943077118263518920826b472c09a43b98a521c04039438d89622b62175d1310a1909a6a398528826b07f48c98073874201cc45d411591e604d41c6811512f209a432a91cb07760c5c93686af1b060baa08ac135071a09a432a91cb07761abc08a8d47063252cc175c6db0c7d045617594f300aa0c4c10081410772045493994b2871b149c1c68135069e18aca8a861d063e4ee400d8523062e1b6c36e870b20ea0e24345860891df46bc21591b2871b09a41c646cda4ca180c3e4436ba6ce0daa1c6c8ef0bae07fc1c68d4712c61b343104963a52a0e32477c38d252a188a15ac2b5049d146e31f8641013223421dcc1fd279e40521c6c135071a51b43118621141207f41dc928112c50e3609a94b312ce0e24156834f071a04d4291870b12d60bc49b088ef019622a428d81ff0bc2175c309880708463b0415d8a3a8a371874345851a92d750e4385834f2966196c0fe81fb054a18741ff85bb2536201c3018ec105762af24b3c6230c42258e345901492c34c04a4683b892bb015c403495785762dea4a1d00728c6332c18b49338c2252d209ac269026a148c1dd86b50e4a1abc4b585268d6f1adc152490b80aa499c36f894d0b6e0802478c8f122b123de2f088e889cf23dc11384e691ef47147ce91dc91eb475c8ea8429201d23ce4898269869e149a09ac269026a149a477c34f2106447417e8343068253cc1008613191d23a68a4840491534adc95c83b4910f00b400d814090df04941888a0a8f1f181ca7d46cd8df6201a121c3bd07be180c2738243070e08945fe91ac8c4f4bfc17f895a871b30f417e88e6866b0bf437f833f071a0bf437f833487b30f6493594fa87270e4c1dd460995e62d3c483451b85e226d406586db0602146c483447388e6260a2fed011084e404a2d7cfef1ff1165e07581c4890310b4214912287e3015c02c831e875740fc81c862720150d261a492ff11dd0e4e08094048173158c8f3407384d201cc05c42df969e107205cc0b90c42188c29482650b66158c39285df13260c4437d8a2484cb158ca8940b98a52158c392862301424bbc2ef831727da49b418f8301187a095409f80b91dae2b6c6768d730292099215dd43d11e6547c810405b8a120fc402d425b8692165ca2988ee848748048fe86272399088606e82ba80e7147c039834f252a26240058389187a21bc30983790722088412182bb0d2a096c36642bb8196257212dc98907120de494a834f0016184c61e83910442090c2d7891310de3b04a9d85070cda1c946ae8cd70292221a121ceb71596358474b8a271885077617f80c59a8e24cc1d54073869e4a544c488a90576184c1c4839313a6077403980c50486242c16f424396ae2ecc5928455161901ce1a782bb0c2623d42fe89131152262461e92950726274c0ee80c50cd61cb4121825b00e647d466588e880e70d3c47a898900e6052447b82df8d220d3c16f83ba84b74af4039814904b62d1458c84551601096e69a8c8525a2096a062cf55018a4c4449942bb8bfa0d3c48988a9131230f494a891f0c3a0edc437839113a64af415d8bb50cda258c4ab42bba57a0aec336891108221e3c42e901d0292219c03b8be129aa2fca15dc481168e0aec59644819a6e120460c45fd869e244c4549295128623d446f84b12042001c27e81370a0e14248f7842923ee49942fe86030c1253f494e83930189250e454834f123e18741db886f072229044a1896112c71a54065896c92c347ec2088a4692af473c592823916ad1e3e88890d72232104434a872d207a4c8c24e91170f1e445429984b11e6d253e36d83de928719b452348a997720d3c4898989149622a44a181491695)))) (q (q (ReplayFast.packedGroup 6 0x16de4688031059e18f4321868f049d15260dd8b2889cf1c2437084e68a1f3b242ab8edc8a0f40142a4438d871a1c22207c6e923410e3658d84e7071a141c53b8bad0aae2f1215ec70916361c0437082bd081e139e44a88850e221c4c1788db914ee329a26ed3df0d3615fc41a855b073650d435044218d161bec03294f10e6109864aa850f163616e427387032a36224c44e84dd0fb610843f782610b6d16e658d90bd084216e2130c37b243e0e9c1308b2a898f22fc263921e8b7332ac3288e0c8b6f32543288da28a1f1c443898b588a1b0bec2d495448a0f2c8c2ab8b2689ff156470044f59c0e15646f744f19b7615646da44e78dd21bb46cf86bf0dd21bb42038da6889b15fc2ad83870899137626e86510ca6399226eccc70c9e3302263c23302ca507a256c1bb17a1120606c8251266d11ee1bb90948437086c5b144798a12229a202c2cd27650a061408d270c9e34721efc40507bd111e2a5906f08f510ae28f88a687fb0ff453d406987f601a2210c64f0ca62cc2209c41303290d3e7ec834f22a9104e05b80c7256510161ba83771b85100e791869f1e690fd679185571e890f7e659837319910f4e79089091be10eee36e894e87731704a5782ea83170a3c0c58724876b33546204393a5920a2a1c8c903175d0e362098b688713275449f42b58cb24f8415a863c870f156c501434f8852455a17bc2ff0d4652bc17b43498dc627da19ac8f11fb10bce06c80c705e50c467c9898a85f31c443898dfe85ef1b6c17586a285e31c443898dfc85d7111c9f042bd857a19443278ce4857b3bbc3298cea850319443298f4e84d3270c0fa81fb1381099e6bb8d971166366a132c4e704cd096e1ff88ba848704cc09c831110b21b7a0bdcaf707ce2b8a0adc5091f2d051e9928732811301644744073890201cc3de815b028d01ce0ae8073011105be216842b23bd051e7d48fae8113422c214908c80e705840af9077085241e202dc02d0809007600c8073069e02242b6805b0a460edc00e8d470632051c0c7401d803202249b68019003a01cc044834f00b6148c0b783b707760ab40bd8281206508fe0d9898082f7006400e807301120d3c02d8523027205bc1dd856d26de0edc1568313026641c40c881ab0b3248bc2d2870b275a242c576847882df0d3c1db83bb055a41c42b6936f138649b418b802f1a0a14ec0a3928705e1051e0d5817b2915016e87c805b00cd022600c8073069e02242b3823f02de479c1a7823f0272051a11fc3bb0ace0c7c500942082df006409c813300e602241a783bb0ace41c400e814706260bdc39282830cd2234428f870b0776159c0c887250dbe0a0c1c9852f0b4a150c2754147869e0edc1dd907124da0c5c220947b2a0606aca45910d0afe18ca044c01900e605bc2914073803201cc29490710ace0eec293813d00ce06541f8844100b651ea039c0190a4e04f4294856b069201cc4d884f50bc61102039c623003b00640448073069e007432e8b710882148a00ec089003201cc00e93bb07fd007608a834f21f2266c02d801c80e7006429385290ad604f4a10919f00a63edc20183cd0ad6467c039812f237101ce2b5919f027a5084029840307a6420c93c896113f61b5c0399472822b15ac2b683fe811300640448115028e0d3c30a8067275647944a98522828f499400c85270a5243e409e89312aa6461c14294210ff244d420e41158112006408a834f00ce148c83883bb076e1adc2d281b30b0613c208ac0190a4e467c87c813d1262481c14286d50db21fe4392935300e5022600c856b0ace148a00ecf532371006600e8349069e045400c8315028e02220b1cfb70805051e0fc85e103fe23fa044c01d00320c3c0448349069e04540a381631ea604540448019028e3edc8dc416380b2187c2b484ff22c208fa0a3c115003a006418a834f0c3e02240a3850d0daa14a439286a70fae4d2496c898e828f007408a834f0e29006600c8115003a02241a785290a1213ec132831d0dae1b6c1348147269250aa0a3c6a70c3e4a0c3eb40198112051c0178115003a006412d834f0602058c121861e844329ac4318c0882c719742dc85e4828f00741a78529003a0d3c08a83490112051c30f893702c5051e32e85e50db616dc1104089803a022400e834f022a051c00c8621005e096c180824389fa3f220a3c115003a090c0a342699f7a0452121c349069e188c1fe85e107ea0b9c12d41638ac6058c4c9422185ce0c720a3c115028e24dc00e8349069e188c31095330e4613d40b1c13f0622116a0a3c01d01130d3c08a8623017214a200ec913003901161c68ad2803b007408a8045063e0224283946a8113011400e831f022a022431192cb118e5452044c115063e04fc18b83010db61b5c36e926d20ea0bac28485072a2a53d4392861d011218240a392650c0619148cd8388828f1b6c36e83df0c6227c2022c045022a007432a94730a52045400e80451092185c0a3852f0caa4c247db946b0e1613e42838d4706321b6c34191ff23521a0422741478cfe3e7a022c045003a04540a385e10c4618740b181cb8a0a53d20a3c115003a051c311865704d1061615895012029051e00e8115008a051c0b1861d0cae1c942b182210846474c265895682c722a42dd86130a5e08843458906828f011400e865b03fa188c30e85bb0dee) (ReplayFast.packedGroup 6 0xbc3918972805f001434586fb0c46195c3e4926506b1001600e8005005e0744174852085f348bc5cf42e9a45e1a820e8c01d000a0ba47a9855d05f206f40e88bd4843f087c28b923885f300bc17bc01d00450ba6002861b037b44fc17481fd00320d4466e402f800a00bc32d8849037a1882178c4d909ae2ec215acba7177e2f241308bb2837b06f401780051ea619fc2b7861f03fa1f2422f951485032d545ac8b5b16ae09862b98594837b50e45cf81bd287200bc3f0826105022cec17d87130e06224c15a870311261b845c98b9909b2448215ac2fb0e261b845d18ba105ee2ea2140d439172d0986a1c8b52837b0014a1c81fd0b6a18cc122801d037a1b5c1fc8620837b07f4192402f800a196c984802e81af507418b81f50c1100be00280d70cb651cc0de82f9005e2f54aa38de317a22d343718ee305f62eec5ec8a4d09b616a49b4908083a32d8c5a682f905f62f1c58b8b7917762f6426d86d123e506f600281d1003a196ca398259037a2d0c3838b410e2215544ed864f16963edc59d41bd8fc218940de87e104c21c0c44986e105021c4c17d82b50aaa0bc45b58b7305ef136c89042f18e260dcc669840717ae3edc5cc42b596da334c5e0428184c22d643f08703112220a45ab9081146d09863f086e10e06224c44887d116b609841408e5b1c9216a45604281a3e62f2a130ce4f23e63cda0dec26116062c3c2aa87130e06224444e87d10fde2c141b9837b120a268468183a7080e07340de87ca84c31b846378c1518c631dc957871109b614320e8c00501ae196ca399547168a1c2444888291dca3b6c5d990811489035e0fe801906a21cd418b402f805e362c3778da8805f1bc43798f30800b00742078005005e035c13080230dba2de4140855f19a23cf40e8863c8503008c5ea86e311ba2c6c7e38b330f7a07b458b4261805e525c002861a81af00bc002840f06021b6c36b86cf07720ad404c84490886074435f8513199a19ac178895504c20be414080d717be11ec59942f1a87200be00282f100463bc471a8c55166610dc16381ed0802378a002c01d081e00bc1dd831303fe028417b85210616001217bd2cb05ed0eee331830306021b6c36b86dd0bca0fec1f988370d4649ac3108095019a2524a16819e805f103c017851905e2008c22785210cba0c0c36b930913c228341ab83fd077624cc9d5872e85e30bc42074519805e103c17885190ef6008c3418125112a1af2341c351063d146601186db089e19742f289e107f9113e0118c550d0610da178c6cf0c4100be2078303089e0c4c017802313c20d5c29385631ca900be227840f061e079c4cf86db0d9e195c28c94730e4a154c17885530d861c543f082ef163600ba361c7e105de2c6c01786c2889f103c35086db0cae113ca8a4735a5960ff4a8a46838d06229a35ec0230e1639846a78e691c9a370c72286bd1cd918f644a877a84434ca411090e4886f008c5ee440f8a52187c00e840e85e32ccc62a868310c638d2017c02f0e0622443e882f10f72546c44d863c85e3331c6588d1f23e63262017cb1b005e405433584372a36216c17844378f722e72017c703112620cc3e08437046624e4017904d0e6a15c47708fd11da9103e050840f0d43008c5cf440f8cae0d7c32b85b51056211c18b80550a3251cc4438807109a103c49c86a091674c2429248a99f6e1492453cef91de633b4165866d0d3a21ec43e886710be535486e8d3c91370b447bc47b98f7219446458ca119a632da361c6c318a5225644a8b328ef7008c4f48c8118662fc497a864d0ef5218e1638862912b0b1c5b18b4d135a2f723bdcc8118c2302460f82390dca1dea06bc2f91cae399c6198cc91a9e39a47268dc31cde136c37181ed01ad218e5d78b63169a1b94930485b8596526a424c35f0a491a0e3418cec908f0c64415c01d06a11c564b789db0e221c4c60946c38ca22f9a0aec2cd02b90e661cc9338880b1b0c5bc43f58d164a6c03290ad048a1c52069cb4f0df6034a151c3d307ea155c6ca8dff080a395a069c57f0ab6034c15194e88bfb194423d416f95d605bc2fe48038e221c4c54f474b91b6192c47e44059a1e243c7a143d39be236047228cfd1e460f4c20246d18e961b422dcc88729e616e23dec2f9111621543de462b8c5617923fccbaf1776200c5e847bd97b251dc5ea47238dee211c1fc46d58daa1c8c5bc47bba05a1a522bec567063215f40c747a590b60aea318d375022654a21fcc67f0c620fe206bc2fb01ad18f638887131b711466321863d0d1e52c2259c519059e12ca3c3c6fd028e0d023bdc6c322a6223239ec6d3200a256a393cfa326f1112e1b4825d08951c8e5a68bbb16c61b9c5e847158b0a0e7a385c7130e1e385237bd23b257a1cc2198c39f06611b565558afd15062a4c55d890f15f51b0e1b98b628d7f093c94088e28d6f4a043d287308d6b349495981ad0e691a8639a802fa5020acc1cf802f0e791a0e3288ef88d03257c018464585fe514c50d8189293102fe05f804f293118ce32d83930c8618fc00d882a8c634f0c397415d9e52421c7eb815d21c501160228abc806f00dca01462ba5d61dea227c6dd0dae47fc1e7899f089e1eec06d9378881f1c9c848863c816742f45cb8b9b081e02ca223c1190ab6111a1dac3b52179178e37e95312516290a2dcc5c51245)) (q (ReplayFast.packedGroup 6 0x37ec00ac015217a278215ec39b068d0ad66fd840d0b223334155840513ee2f52155cb7f21790a8e37e8df71bf6164466682bd17aa2f7458b926920fe2c82102c2050a4d0a5e0639028848b1bf40a38346840b14a410280050dfa0bf49d292eb04da499c02c876e840b001417e86fd0dbe420c2eb89cc83af00140eb8fe7072a1bf410287ab0e65081600282fd03ae0e5437e92a706d60d1c126860d0e61075e00282fd063a075437e8021000a0bf40eb9455063a07540fd8097040a0c8c29282ab0c3d08160eb800505fa1bf436f82452a5a515430f41d7800a1bf417e81d7049a0e547f3882f068e0814140c5bb0e2e04ea0ebc7a3000a1bf417e81d70db209b40ea94b1250203644d3426d800a420c4e641d78dfa1b7ca6386b6800b007400241bd903e225c76641718e12224c09ac81f10660a02002c00505fe4bfc0b88135064a05e42b08fbb06de075ca6b895b12b22544317863b20da153a09ac26d0a4a04d40b8855d1ea60ad40fa81bd000a0d446a382f90c3509b600292ff026a0ad40fd817103ea25640de82ff0b3615fc1c3837f0c3508863c6828f01560bd209ac1bd000a0bfc1518135037a00140b891451f621bec7db861a82fb33349248e34826b001417f81bd054600140b88399037a0ad4a4f81590a5e173c09a802305fe509c7d88351052e1bec1b483970e564c24316866912ee032c17692510896088456d95231c6a12b47e982e0826b06f40b8800505fe04d450d865b02fa118417881fb04d90bc605f9452826b001417f81bd026a0a8e1a889b4826b04d432a800502e206f415a85cf05fe138412e861a826b00140de82b50b9e04d430f867f0df61f7a09ac1bd000a0ad42e7861b0df616ec09a426d800a0bfc97f929911a20da4321851b0e523d720dec171000a0bfc97f82b503fa07fc0de927702fa0d5c136855f0cc611141f9941a84db1a840dec005056a07fc0fc817125fe113432b88b282e305c40de950905ed098e9ed90ae84bb16ec345926f129505c6131800505fe06f4192817125fe159c136812f0a5e0bdc09e8139003e497414b926706d21cac1cb825d0b4909b63118263837a0bdc09e8525000a0bfc0de83250bbe11020e8cbf118c2320c0e88c32847b1ca416741eb86ee09b487f8ce0837b08f40de9497115106f600282f7047a06f4131866703d648b417c8524837b06f430d4263837a001417f82f70372098c17881d52289098e0028351258906f617b800505fe188437d81bd04c508f600282ff05ee06e411e82b504fa015415186fb03d60be440385fb0a4a1c942ce897c85f30bfc97f941d026e116a0dec66503fa16cc0de895f0c550bde274800485cb0d54a9f423d8546001417f823d0372098c17282b5a28a0012131c0050c220bdc8a2423d85461bec002945305f218443eb897f0d0a098c15a823d24e90be617b862285e30bfc1788fb885ef001437d82ff0b6607e436f830b1f72120491442f18902249a170cd210416326a15ac2ff06de4cdc49342a3800a0d4431082a324da07f430f42a3800a0bfc1a8926d1a8e06e402a82970cba14a4017d4730a4d0016002802f206a0a8a0d0d26727fd05de2b08177286d034e347868d01bd001600e80d3000a00bc15185611ea6068429240d385460b8401782b5003a034a15ac2b5000a00bc2b082a31ea6186a170c005005e196c7e642b5800a0a8c33281fd088218d429242b38ab2337a158c6571f990a8e00e800506a20764293428da776186a017c01d005d0a0662385111895098631a8b7113620c3c2ed41d18dca4c62017c00506a200bc2938067aa860762017c00503421494002802f00ce07440d0922f00460a8c1e9874b1bf60f7c1a88311024a2734893940883a300140d080a10a49019e311800503421494002802f004606847a88dfb0ace4bbc1e98067024a0f7c0e5c5f5062106861a88b710c45019e1a8857d000900be0028067005e17c4a35402f83a20014033802f0a49019e1a881d90396019a017c0050882195c30d40198caa534a006d4c700410016002802f001a25fc3eb86851ea606cc00c801d073d006633080c905c20acc382828d08de1aea006c0190a4200340179547173d029637d866503fa4bbc0d0906500420a3c1c980a50ee5006600682f9005d0036002802f003200341309035081a0bdc158828116761bb45cb82b506922e3c26b8b90856b28bc6ed8dd90e06224444987190dc22e0c6f04281945e0a043648d6e85031bb4515951a84c3001400c82f70562003401183a1056a008c1d0828116862d0459f826116790a066fd86e10dda1c0c448882905020bec178873f0b562f345248bb721022f0a006c0050df6003401740198032008c185c68b061606144b242f7805e001400e82f686931b843768703173614f444942f185e22e8426d8ba2855748bc37d85bb0cb61a2c03282ab06be42b42a0853485ef0fd401142b1805e0bdc294400d8b76196c345863f0562003217bd4730cb60bda185c6cd0c4500be017852686031c2c98c8b7883a31bec2dd868b0842188c366860e805f0074294802f000a1bec4bf85630fae06cc1cf82ad01ba0324a788fff0c221a140e88351131e021c58b89850a5e527c933894d218a00c2017c01d005d0ba60f68348805f0ba401781d10da90ba600e8623005e028435041d185ee00be00e80050df6) (q (ReplayFast.packedGroup 6 0x196c22080b2827f00a400a800505fa0c7409c8133062e246c3328441242104ee68b855919f503565f6855917d100a601480b3800a005417e89fb0a4900a600a800505fa27ec37e856701660354a35813b200a00a410286de827702cc00a800505fa0c7437e89fb01aa4eec2b3946b0d12094c22086470d3604cc18b90750f3a15c42bf90a12566064404d87670d4e1eb41bc8333027e051c09d82ec828f143c2d48968827f0bb40b8813b0e3e039c4b494e720ae3d3411182290b5e33a209dcdfb07690356059861a81731bf441a93df12b648f40f240b3800a1bf400a84410cae1bdc32e936d0d360bf418e813902660c5c4fd81530fba0e6c19990170a0e4acc05c80b3019624ea05cc2050ba61b7a059c0050dfa0054220865d0cae0bf434d831d0266054c3ee839b0d2a1cbc2b881390dee0c5c19990170a0e37ec1bc936d0ace04944fd90750486135405980b90e3e0f7c605953d0a6102e600a84410cae001417e831d02721bf432e869b0266054c3ee839b0dee0c5c19990170a0e37ec1bc936d0c8e04944fd90750172072c76740b98e1222743f784e701ce1f9c1fb40b3802a001417e89fb20ea04d444987090bea0742039c5bb087201ca017c657005d029642c895a805f4b2c2db4015800a1bf417e802f002a4bfc12683951fce3f8c1b8882f068e086410b82e705020944052922f02f9029600286fd005e005497f82fd049a0dc41ca8fe7105e0d1c10b82e70a49005601780050dfa0bf4052801500aa0c540598141100e239c08c83430bfe4ff2059c31500aa1a2437e82fd026e3edc67887870276530c0e9839d096625fc1b8926b0b16158c30880d4802b149c0528fb7000a029417e80b30fae4b5400280a501661f5c30882fd005e1bf409d84b31bf604fc09b907503ee08540eb8b1b1bee0052059c02f000a1bf405286890166087427e81de8167001437e802f014a0bf409d8137048a075c0a384b320ea02e405941d7827e3d4c33083930a02531c68240b9800a0bf437e813b096604fc09b9075233e140428586df0f6e216458d80b8828f02940f99472827704fc09b93d10caa23441e140a5805e001437e82fd03ae0a240528055062a050440388e70232169c2dd85b3199e4e2417c81e70a4a128c15a40a58512075c01780050dfa0bf483a80a50276086412088e5028e199c110414783ae149409d8289000a051c3028834828f00bc00280a505fa1bf40eb82890482086c68d813b20ea221c92e860d215a0de40a3421b8cc6086a120c8870b760904491413b814a001483a8289005e075ca7986fd05fa04ec12b825d0cce1e3414780af0156050417a8113057909760eb85250512001417e802f0d364e8437e834706f2029491686630c8e15941d281d7027641d40a390050afe2d420a3cccd071a0e44180413b910e090492e825c814b001483a8289005e075c44381250dfa0bf4052814705564fb46668333027610340be8a2f16fe29e438588a5104a1fe20bec4a3215a4974306413b8b764e9c78d813a828f075c292800505fa1bf414480a50f4601cc01781d7110e128c92e860d25aa42b2039c5bb00e61b7a052c00520ea0a2401781d7024a1bf417e82a30516029451782ab081a051c1bc8b7f14f231543858e3508060b440be41478dfa0d1c08981468557199410dc5b312ba1792052c00505fa1bf401781d705160a8c83a8289024a1a6c25180a527420d1c1bc821b081a16446fd82ab080a2f7c71a8ed705a21a7c630421b881a33342c88dfb0556086c71a428b800a0a8c83a82f7005e075c14542a3800a41d4144802f03ae53cc37e82fd05c20c2c2928b1b110e128c92e905905450c2e039825c85c3093c94082e08513075c01780050dfa0bf41448055062a0504473811927f90be633382f885130014144802f03ae0c2c29286fd05fa137491686630b710c2e14481d70cb20be69168524851300bc0eb94f305f20c2c10e8289019252fa185c00505f200bc0eb82fd06160c3c29242579a0a095c170c2e1068d0c3ea7986fd094600842dc8665109d0c2e002907505ee00bc145c88705fa196c37e85250d361c941af93a10b3a49741a3872f277a034c14580f9051d0be6017800520ea075c185830f1dea2c6c44381250a4a111c17c430f800a1bf4017830b0c32257a185c30b0c35095635f8254861700bc0eb88870282015c1368ef5000a41d458d81250a4a128c17c430197be0c0459942f99bf6164447683111d9d0bde04b80930186033cab042e181b24e82136d2cb06ae5452014c027005217120ebc00505fa00bc27e862120b2188a017c00503ae3f8c0174205804a00a427541f78d0a25fc363894a81730e24170402f805e14a2039c0650a8245aa017c527000a00bc17e9455040a13e47a98622805f02e41368205005e01cc293852f169e1b640eb84e109f655540fb862280e709b4017949f0a5e02e4102800500e613ac251857f00c901ce13680050d3600bc29786fd040a1b6400980b9169e079c0eb908305fa138427d955525ee53ec005862312fe4f1c0398a31146e28cc5248a450e3a28e2017c26d0bbe00ba059cb1b016502e6294826d0172149a178d2cb01a50ade36c82fd14860adc10e40b98172187a151c4a3054502ce05982ed9de233b47798ef718aa38d43c18de281672c846fd8df701662c240f68b9685c3) (ReplayFast.packedGroup 6 0xbae30b800485d3018c048848b0ed50b8661681bb18e90ace37a8fa30566238216bc3771f590b56002870d063d0af61a5943e856f192c37187cd218e222c1f081e710ca18a2143d20b050e167a028c0512722080215ac0c9018e0e7a159c1af0e4d0aae06d80c701b21ae49c742a989062282151c3632915003e3be87fb0a2a124400783b0851f00e403d843f01d6451a146c43524cd0a2e145828d14e10a0606c8280851b0b441638a8085170b2c1638ab8851305246ce4283a92a0ab4140c0c705e909fe14182ee83d70b1c0f54279aa02097694e94f11ea9037606e933e84af532c7d8405b97da2fac5f08be50dce2f8a00bc01700b5086610c8c2c84a71b8c3728c5a84a32ffc0a48c62849b03249e242438dea090c198424baa9643a494e4247803a22c2122cbf50292309a121c0db0b0a075a120d3ab296a1cba117d52702be10a48884223a35e12448da41f594d2293c1668a5483271be417e92a7032607e49f6413785fa1be40fa92a7026e08549f641d78f763d520b7cc8f13be4a72068c47702dd033e25589d8819b1944a6c909c80571be401587370611009e37f81d6804b147ca83802705fa034406780cd004a1be4678858b234e3d52102c21703f507d617e8205254e064c0fa93ec8443088462c855718dd08862aa8c56843b397c2ac8e42843730942ac8c2a83b7076c5944219984a0f9c610420585fa00bc102831b293e085667892b529860d0406c8152805f0bf49f692a7027200ba102d4f303270814647819319e108161a0833f29064e82101c305070a0d3479941d187ce07420fdc6f90db21b7452141f78c9e17220e8c4110dde49ec90488230ae221840e8872e83cb079466d41f3a4ca11f423f41e5908224420efc2b319c5076e2ac8b2283af3d940898cf0832b41240ca41d18cd646720e5ce410ab239720dec65b07b650920d0c1330985065671c85551c75062e2c3869112f904fe32982e8815f19641259499015e02ac09f8093061a214c99b83e501a6110c320417f9f6a2c420bec6fd216d05d63d083f482e32b3c55e416983c215ea0a3c169000904fe2e082ea826b4a5400241278dfe2bc2091c0f3263d040e2dd9554817305fc4ff40b381d2364a058c941264a0cf2052cdf9079237a2039c29907460b5a014c701000900565338a4f14ca29a4a6a8a52801b3bf48c04005800a0bf400a800d005201cc97f8fe71fc605d40529491048e116c29240a5872a0db48574073802a01cc2b6950b002a01cc9dd800d000a1bf417e8989014a02cc099813906fe02c409982fd03ea007c43883db127902c6058856d1efa14ec0c882a9125621dc4cc854707a102ce039801528f20296002801505fa1bf405281030171029601480152a1200144c4801500e615b437e82fd139a26a4052949f032a05c4028839d26a60d1a039c029002a01cc87c852480e700a429280b300e607ec0fe8005002a1bf417e813d0ad6392c14240b38052001400a86fd05fa02cc292810393f609847d840b3800a0bf437e8015016602e60148524816704f42b589fb04c2527c0914029801a001400a86fd05fa159c220869b074a2d3c01492ff072a3f9c11d8fe313fa262406f87d7215a23ec0b28175046609e43c385710cd61a2c101860d0c16076c16a84d52922049c91792ef04fe116c059806d017217d4767886f1046207443288311de214dc4b88f428173049438488931132207c09a87b3045e02e416883f7037a21bc78540b99066207c073886f0a6e38e2059c5a1020500a600286fd05fa00a4917807303f607d439e8029002a01cc2b39391000a1a6c4694073802a001417e89fb0a4d00a6052800d169e00141d2869b002a00a4039949f016602549598599140902ce2b394d7250e080401380de80e7001400a8441001a0bf418b831d026604e40399005042a02e2039c005002a1a6c17e831d02661bf4220800d014a00a45a783a513764a1c06f80932a0500a622085670dfa01cc059852f293e00a4334897f0afe13ac4dd94d7271101ce22085670dfa0bf418b89fb063a04e403986690fae0ccc0fb85bf122e16f4049882680e70e9437e85bb0d1601cc36f8835086a093a052c015000a1bf41308526801b001400a82fd001a0e547f38fe302ea533c122402f826604fa006c02f001a0a3400a402f801a4db400a400d801a001400a86fd05fa05f434494c3005e04cc18a8cf0805f001400a800d005e05f40c580a5028e527caa18524828f001400a800d005e05f40c588b5014a001400a800d005e05f40c586fd1ea6051a0c5c68929861bf417e85670d3604bc8cf852f293e06840c583150bc5062e2b39027031e048c2a1879c82fb029430d4171a566063a0a3c1470245029600286fd002a02941308524814b00340fc81fd002a001437e82fd211e159c220869b0bb21b7c50780a5062a4e8415b40a58246409c052402f800a09340068015000a00bc30f41479f621492091c18f032a0144209402f8dfa0bf484781fd03f216d4965802f12b61b7c016813302461afc0c7856d109902ce37e82fd0882196c32b949f016604e418a813fa6a633c2059c69b0ace1bf4813818f137615fc41a868f131900a6a4f8567027a3ec44dd818e801b00141268015000a0bf418e89fb0dfa00a4059813f1ea619840c58561004210d4006413f827e186a059c0150052))))) (q (q (q (ReplayFast.packedGroup 6 0x5960b2940b02ca032c8db81db03d646b420f86070e5d07ae0ed91b501fe46cc24480e1085a3fcc07e80f7234641848a086990202163c25d41db81fe46cc244816501c2032c063939d24ca46b48d8841d085a02440168ff301fa03dc0a991412346418487d81010536017c0cc92e682cb03fc09dd1b3041a46bc213804d235904069ab92f722dd03fe070810101f603fc8d1906122823fcc045803300ba05948db81eb03b6463403d916f043a1ab411b91af117204ec2f081f10eba188c8cc8315052a46c42459320846f0594a0591b68443171c005421d833a066c8da821b8e5a46aa0f5c0ff02ef3fcc8a080c703bd059607f8ff301f64184019914101c205940bb91b503d622e40ed807b040b548c0b093f9213d07ae0bb91b502ca46b408091a3053603fc7f980fb20c2032c06393ab040a10749ea92650bce0ef429691b1091e10ec407881103b621cc3b294ff0cf20b2ca03417782ca04048d1829b01fe3fcc02e80fb20c200cc045914101c2031c24a819d0f4e4c8442587530eba1e4c0f588b9040a32f40bb909f0f860b1c0df4177a282067407d906101fe3fcc24a80e10202468c14d816500ba1e9c3a980c703d622e40bb939723ca0f5c189926e840b03fc06580c7276a548a0f5cff32282078e88381dfaa46062e0b0818a83b71d443ae80ff1fe603ec83080330397038404f41bd86ca46620b2c213235e124c08091a3053603fc7f9805d01f64184045914101c20594990875d027605da0cad52303174e8484f413b8066178409d852f04b202720bbc08b1fe60174990875d23464d5c8b74165a28206740cb8199236a0546897853f21f504ee9828433213d03568a08ff32a4605840a8909e815b1bd47aa93c30e6101be00286f50cb648d4949868b0f4248c439881bd20d60ad41f4402381aa008c00e8177015a0654037821c81ab04ec06a81650472008c01793b3058e1d240bb865f01aa04ec017816504724ecc16380ad1f9a08820b2c023031605dc056832d00de076a09dc023015a035412c818b215e05dc1a484f500df197c7e64023815a035412c818b215e00bc190801d004605dc38d871f00de13c40ef813b059a09749b681e302c901be00e818b02ee0354056806f03964db410d845513c501be017818b05f605dc06a80ad0e361c7c166837b27660e9c11c8237046a1fa43f587ed10a21f043ed87b10faa1d1c9b688bf04ca0c1c0f68919128a08c487585cb138e00fc07784890d8216b4037832e831705dc9ed80ac805f05dc06a8259015a00bc5618263031608141398adf059a0be416989d703da10c415889cb096a07aa169c0ad26da05da158c0d5040a00bc1398adf059a02b40bb82591586098c0c5871b0e3e52b42d487bf10a220e44e5887b0136196422487a90d4909ce05693bb02ed0816017801d06b107ae0178d7b0ab236620f4c6f905fa0d2c16991c4839700740e5402f82ee02b49b686fd01aa09640568005069600ba0bbc00501aa00741aa8409058e1e7c056871f02ee079c0f681e92a42272419483a70fd21f6c158833282ef035400e835508120b1c3cf80ad0aa61c6c38f81772a1608144e48329074e07ac3f482330f821f6c139809b28be0d444d788be840b1be41a582fd27da4a9c02a8204866700741aa80d504b202b485785ed12520d42183cf470ab23c62132cc790ab2317212ecc150ab2303a0efc0ad01aa09648578ded0ab238120edcf1f0ab23d220c5cd2f0ab234ca0b2c4ff1bd5035600e80d4827737c42ac8e0881ab00141328e37060e1d341a3813b01aa1c7c056834d03be098c0ed837b0fce1fa43ed84c706820b443ec8343031622fc0b285530fda1d1c42893b304661c6ca85936d0e8a54fc34e81e70cd60b5412e8139122e0ccc2228906860f0d3405685530df2542ca90909305fa0d2c09c8133040b08541a582fd060e08140e74265869a0d1c056924504c90d666a185591a910be65fd855917fd09962a9871b0e3e1de420494f525de17b40f485ab06aa0b4413289c9226e0be2132c77908120d541688553015a4bbc0f494f50bda16ac37a871b0e3e0c84a8591370b96079c19487e70fd61fb442f874721ba1a742a8866b03160b547aa929d0272245c2c4835904ba0ad414189f107d24944386849f04c90d660bc82ff24fe189a194c0ad06f20dec194835086ab36bc71743519bba15646ec434d815a1e7c92288b6868f154c7a9834686930d6c5624347815a4eec0ef43439a26156467b43419a2a156467c41db9946156465440ad945e154c0ed930b0159076e4ba8955145e001481a81db03da0d044f582cb0e361c7ca2786590cea1004a9f92fb226e04d45b74341aa4a28ba19ec9b314950ccea168a1112b10bc61788694864b194498c90a724650a162b5813d05090c5622b84cb0a3e0ffa188c0eb25990c3e2f083fe8573181415c94c2861b1514848430b87824c548c4809e8613126c19b43058ca24272180c13d21122b34123831885eb2e2c005936d1cfd0036002800d05230d2c123400d8016001400e8e1b18720bd474986171d2e0b441808d550496082c8d182ef0cca07f4797926d05223724141837b00190c0600582f50326001217cc67d0b950bde309800485eb0014124c613001506f61a585bb0dfe4a9c12481bd2a42015434042ed9e560b4463141c7820a071a03fc0eb00fd) (ReplayFast.packedGroup 6 0x1e243cc80f90382468c2c683a3052e46ac296833902da043487d409d801246b40019141032a1b6c36b86dd02ca03fc8d980e1019202747f9817700ba0a3c447875320c203e409880a70152468c1b382c9233246c42419564813b00248d680032282065436d86d702ca03fc8d980e1018e03f407b91a320c200fc44f81b70ec21d8c3b287990e82206c82a91b70e5a46ac1d1829903860b6c257801303b622aa004c003228206540b280ff236603840048ff301fa03dc8d1906101164e748d78063090a02ac9cc909f031a00ec0db809d0eb6062c42580bd235502ae8a080091fe603dc83080fd2346000c0b280e1018e03240f1833901da43ec89780ab268a04020f1d1a3228246ac1d99342832b066c0cc91ab01870ce487d4083805229aa01bd04b225d00268a081e321f60664036817700ba000c07f91b301c24e748d78485018603e48d180090ea655948cc81e1006e024404691b1225e048443c403780da45049ce91af018603e48d1805d03c643ec0cc80ff236612140bb80090ea60654041400980da000c0b280ff2366038403d8037006a00220cac06d22824e748d780c301f2468c07f91b3090a01740b28cad0e9e065401b41e38006031c0acc11d05fa05620eac52d03a906de00186db0dae1b74064825904be06da0eac211236106de1b39198817b0a6c05e40ab809a01f2004c313213d000e0018009235e02ac83081b701fe46cc07e91a302ca07548db9055102a1d7408041d580c603fc8d984850436450407e91a3011632b43ad8100839708841f641b78156030c8a041958bc2002a061d0611fe600cc061875f039502ae00491af0006059407f91b301c203dc07c8ff300fa04c48d68053032a00dc03d8035213e142418780ab11ed065607f91b3000600248d780f700fa04c48d6848502ca03843a787570eb21d0440d8195097a450407c91a301ee03fc8d9848500c6059407082f5031646ac39691b7036e46c4aa785e10052185c64841b78536018ca1881b705ba002c0d2c5e1130906560018009228203e48d180ff236646bc242806302ca1a648db821b03170de41d18cad0766265a098d14101f2468c07b8ff301fe46cc8d7848500c6059407080cb019200e48d2807b0bce1d3c3ac87530fe2206c09886970d3246dc3968695235618940cd93812716466431c91b0826303fc8d9914101f2468c242806302ca038486184bd23621634868912f011a065c6568083810646ac05ec72d236d01f68a082051fe5002600180cb0f1e4eaa001c003236a03fc8d9858f2281000e8da8009235e000c83091410116018c07f91b3090e059407080bd00fa03fc8d9848702ca04c47f980fd23460a6414a91ab2332087440b88150ffe20243ae818b23620f1c821931508761454897852d21f60d940c3418b81c2032431c935722de511412c80a2826303fc8d9848702ca038451180c380da0594063818a80fb46dc03e91a301fa3fcc8a0806302ca03fc8d980c7018604c4444881703171d4c0f1413180fa468c8a080fd1fe603fc8d9848702ca03843398a2302ca031c3ff87530832441c0c590fa8187450404580ff2366121c0b280e1017b32949b8407d8116018c07f91b302ca0a6c34c81232281000e00491af00c646d40b280ff236603e48d19141000646c4048807d236e0a6c34c812280fb46c41e3914101f2468c07b8ff300c603fc8d991b502ca19ac05e807d235902f624380390552236440b8815026208a43fb8809052a0fb4172938a80fb46c40489141033a03e48d180f71fe6018c07f91b302ca032c064807d23320a5445181230bce1a5c34a93a9001501f602991b1228203e48d180f71fe603fc8d9807d006e09ec19540379fe6261401b916e80fb0f1c048806301fe46cc243816501c2032c06380c90e9e1d643fd8cad10364cf420a91ab097a179c28a86970d2a43ec39486370025000e0018759103601f2001c0ff2366121c0b280e1000612da03ec16501fe46cc24381f08007450407b8ff300c603fc8d9848702ca0384409800301f2468c065829905360a548d591b7233218e403e823d08a101f607c91a3052a466414d91b701ee3fcc07f807d2365002607f91b3236a121c004819523620f5405e906101ee03e47f991a305360a5410e91b72332205c0d2875300fb02ac231954d235a261403e40bda36a03fc8d98487017a1d9440d821c817b46d4004819523620f5406180bd1fe603f48d1914105360a548db9199034a18e493893570866157c8b7909f0a9607544db40bd817a05940709141046e427c0b0939f220d08de07f91b3090e059407093a300da0594063825d220d065607f91b3090e0594063821d102e20543a987f710121d7411b91a301f203f483091411fe610cc0ca910684bb4e84a91423781fe46cc14d8295236e08dc830889f041246b211bc0f71fe646dc0b280ff236608248d6803900fa0f049c583ed04520b92004c0ff236646d4243800920c203dc10e8ff300ba450407f91b3090e059407088130007000c0a180b32a4508760b280ff236607c607084b68007017440b88130ea63294001807a801300248a041eb828602ce417912e8013022c07f91b3236a121c0b280c903d61fc4652805d000200247f980fd234649948d880b3087a0964135825f0c4a45bca22919883d7059407f91b301c24dc20edc05f21f5)) (q (ReplayFast.packedGroup 6 0xaa201cc14100aa49b2019c049007201fc01991ad00ae14241e693311fd2159433181f28067026c0008049115e3fcc03f90610066038c045805d00721634001804f2366168c2d08499228246d40ce80a9236212341e0830b225e02540768597007e202c40887530eca030c3b8403f874246c401f843b0a5a53040d591ab0746468c9e482f281db038c019830b225e02540ce805d000600043cb87950f261d4c3ae94bd018753fcab18293057e037c15591a28163502c2d0897d23c9013e01c8001115e3fcc027848301c1026e04d91b10153499401c409b813646cc000803f115e3fcc01c8483009e46b428480a90161026e000804900721264a2682a480ff0124000803f297e159492a8fda8073000402488af1fe6163400191af007246cc106848501de013c8d6807f096e205c3a9910720c211d4916407f809e46b4077803f009216340018001285241849d19106807303dc02491410b4246d400088af1fe603ac8d78003085200e403d874f001e43ec08992f10d36054a027c0490b1a000c21f9333114100fe024858d000600fc830804f031245048978197013646b406191b301e607043cb8753087e01fc7f940c3813646b401f90612282062489781970092159c2c6800300024b4c7f9803901d607043cb875300f622e49c98499099e11c4152409b807e41848a08189225e065c02780490002026c23680f5018602047f940c38b1a000c07581c10f2e1e643a980c322de46348d188010549030e4d2846d26f609ec14391a32332088c907409b8002026ca078ff2813700fc8309141031244bc0cb80490b1a000c8d980f303821e5c3a985670002026c8e888bd22dd026e03680ed009100fe01f91ad27323fcc8a0809b225e025407c91b3018608341e687c5260903e601f80f7a35a012428482a508d617741ff40f58ace1264aa4919f099d026e04d80490ace26ba076c953273a0832070d2652361036e8db829b234500fe01f80e5228100fe02480db21f600fc2c6800322824ec4a8240db807e01242c6800302264c948da81a72281036688380e31159030e079800300664f2a024c0490a4502f602b95388167188430f86b9034902a608c8117015102c6a87805726620f343518357062d012605891b30a1246b402484ed000600044578ff3007210fc3a887f504420fba024c001084e10b48d780491fe502c600080b1099a27b424e8f550a5102c62b484ed0a1246b49698ff30002450405888b9093242fa058c0eb0072000c03d87510fea0efc1f591af077a4e5a001c003228102ae2328724815349bc17140a38002503a04ec0871fe5023e05990fa80ff00049284003800601f60258ff280e71d9c830404b8002021a001c06d02c2548c84f81130006012c0aa8153004e036c211404b800601b403e91b502c2427ca9191af0446012c039807f11ce13b428491ad117200e40d791ab225e02340ce80eb00ba117418b808f25c604b4a59906104b20a7c99d408f8072023402e91a3195a1fcc1df407f835e036411191b5033a044c075805d062e04f403f81550a4a1be419f407fa35644bc046858d0ace0edc0c8930723460e8c5bb407380da077a025c06d105e548a004c6db0dae14244ae400380da058484f952305fa4bc2000c0c70006000483080f70162000483080f71fe6017407c91a3001246d48a0819d01fe46cc2c7809d090e000c0b280e1018e023c8cc804b04b209ec4c2807f00e61d3c3aa875923561e6440d82a3038a222489782c50285023e02e819d0b1e121c0478295241e559409187990ea60714168807e8097000483080f71fe6017407c91a3001246d48a0819d01fe46cc2c7848700061b6c36b86dd01c203240f0824f06ce0d8489791ab011a0e8c8c74001801246d48a080ff2366163c243816501c2022c25b8815102620643ae8799193e027c000803d006632948b78ff30096468c16080a2813b14b48a0809d20c203fc8d98009236a121c001816501c2031c2c7819d015646ac05490fb017a46b40618577107a20fc3c0879b097e070484f93992a45030e00491b501961454a1591ae817b464444f40ab801246d40ce80ff2366163c00180e1018e02ac0e08c9f0746468c07e80b182b2548a055c009236a067407f91b30b1e121c3c9883b0af1027607f91b3001246d4243800301c2031c07b80f91fe6468c8a0805d013a02a48d583a30532327c0f5879281530474944409d81fe46cc00491b52282163c07c91a301ee3fcc0b280e1019643eca9195050f2e1e4c3cd8753001e206c14791af01ea46b420f8603236d0026001816501fe46cc0709141032a00248d680a91fe605dc14780390e9e1d443aa87890eba1e6404e912f113e36940e090610b1a03e414b91a30a5a0e8c0b691ab021a030a04ec009235a059407f80a902ee3fcc147874f0fe2027400191b3018e04840c086b303a902a600491ad01fe46cc07b906101fa468c0b2889f0eca206c82a91b70e5a03fc8d980f720c200248d6889f0ec21e6407e91a3013a000c8a081950db61b5c07080c723560ecc1d18b6b037e004c05890fb014f052459b409d801246b48a0816501fe46cc04e80a701fa03dc8d190612a06227c7c68765103641548db872d23560ecc1d18e16814f02748978009235a000c8a0819502ca03fc8d980e11fe605dc1478039111e1d3c3aa8da520c2) (q (ReplayFast.packedGroup 6 0x46bc24c9397016213346618522801f000c019909f008602ec03d874f052600b48d8848d0002469400785e721f6011c8d180370092127435882f1001501268db8673006a0bd201bc02d236206a48318036808f000414c8295053646ac8cc91b7012e4d9201ac6b90d5a036a018c00d0066427c001804721f6041401884bf0efe1e049618797009202eca82858d01023fcc01a90cb02550126006804721f600c4019909f020a00b48d8848d033a024400192db0aea03ac8d194111fe500c628a8030808f00b48d8800d091a06740488033213e000c0408ff300ba00d40758047225e06a41098049235e14b41e3892d030e015c65e831105d216342b987ff0836179c059906d09964e4c30b811480af0254000829301be12748db82a7054206f48d5404981023fcc023912f01d6017401691b1001a12340ce8091042646bc3b4811b0352025401980010526037c24e91b705360a9c15091a32356466435c8365297209dc04240479fe603ac019909f00ba00b48d8800d091a067404880030a66170c81b92d70f121db43c98293037e0e84161932f234500c610991ae801b46d4023800d027600348da802d2362011c8d7848b00c60244019909f0002126c2d084d1006222e404586b90d5a468c8db80f10536015c9904031a36a126c2d0800105b100368da8033213e000c000804900be3fcc01a80eb00f61d443ae800d09361684266846d013500360018033213e46d402f8ff3006a03ac03d875910361d3c3c4877d005a46c402391af0916018c04891b30076418400690fb020a06640a5884b00e606b40d9912f23560e0c9b1400da36a012401d906100a6024c8d9800d008e46bc01691b109160f1c0018033213e017c7f9803501d601ec3a787fb082e1bbc3ac881b00c602440008f6f1ee206c40398197032a066c89791ab023651fc1d6833b236e4bac2f4803103921ce4084810b26d2137a039c093005a46c424583c70ff6105c03180910002212c14980df095246dc33984b880bf028c024c049009f039407585eb20c10126027849b005a46c402391af09160f1c8d680490f2a1dfc019909f00c60244001800101164c84149807f21f604140a5805f01260c248d58381037d017e000804f0936000c019909f235a010c01691b1008e46bc24583c700e601243a8807b1fe6018c048808b26420a4c03f90fb099a134432f906108fe01e42b6890100bd01fe0d88986809f00b48d88047235e122c1e391ad00922054027841700c602448d980f3218601fc990808b832e06640a8407f8d2e179c019909f008600b48d882930ce646dc25486950c4a002c2e384a680e746b401691b1008e46bc2458033213e000c2c685a1236603cc01f84b71fe6205402bc75d086601ca027c02d2362011c8d783c70ffa01263fa8033213e010c0e54047800200cc0238049094a107400d93ab000200cc02391b3273a46b4294861324a23fcc216800a808f12942d084cd09a210749d5809d0abe554c30a8520805b00b40459060805b00b423380aa805b45040018057236603cc01684a1018500b604f80d9006600b47f983e31c56011c2ce818f29ea15148504047805a3fcc715825907c6011c02b91b3090a018c06c914101e600cc84f90d1225e063c0468107032e15842c58453036646ac46091990c7252ec8db91a3054e1a643e7402d80ae46cc05480d9228200cc84f802d0b1a4344440912e805b000c02b91b300fe46b421f87550f32121403180d9228203cc04c8001009e037c14980e1225e15141868453005a006c1ee80d30d6a287c05b40e1811a065c18840d9a282015c8d980f30006030e8da819d0b1e0704001807f235a1e5c3a9843f00f902a603f91ad084e027a02bd141092e015c1ea841c813f49948d7408b80fe00ec8a6808b24ca22e2045c03300fe427c01d914d1fe646b4021809e80ff022c830803b24ca01fa01bc033213e06a401b9140811f11a4266856307fd00ee019909f011e00ea04fc00301b100ee8d980e90066427c01d8003013e3fcc9a093e6813f0134054405f80be00cc84f803b0006000404f952b02d60a4c19b91aa815346cc8d6889f0ebe1ddc0018033213e00ec0948033213e023e0828107011d02769d584a5293a162a045c00108c650a404c83cf04d2533203fc45700ae450203cc033213e12ac001800121f6066403c8433028a1d6c3f88843240a47848d740798066427c082803b00064c7425f4057a35e125c000805700f23fcc81884cf099a46d403f9061008e02dc09783e280f303ac03c87550f32125c00084cd000616342d081c1033a46d203cc0eb0066427c01a806d092e000c000807900f622e426783cf11921ae44c24057a35e00cc84f8003225e041c0cb80571fe600d4075809d0f2e1e543a9878b00f605b404588b8813b46bc02b8ff301d644bc0cb8497000600040e0858d0999015e89784970066000481884cd236a168c02b9061008e063c05a409b88664182045c52d249501fe2c69141011612440318033213e000c000819d01ca4b340e082930f2e23ac3c081a921f614540a640578066427c01d808b0922018c2c68003020e068c8a080e52a6a230c966879504b20a4c3c5816d26c614b41a9823529be134c8cc404980920f3416f82e2809f000c0d890fb2a0a4502024d1ad0b1a46cc000809d0006038401fc43f2666) (ReplayFast.packedGroup 6 0x1be51893bb14b101b600a8a630dc601740098a5f0e222294412890d14b9017602e8a4f06ee0dd4036405d80ba28c2036ca53026a295202ed24514b1005652c80a114b228c49ee8a5914624914527805d00de1a5c0368a5b0dca008c04186250e1e42bc529837511162194309801480bb0174041406f8ca229649228a4e80db545c52c40658a120d3a031c61500bf0d2c09b405d8c2e013e58a804f003a30c463d8a6900ba301c63586e7183a41b4629405d803a30c46358b15009e31ec0148c830df20d2c17e893521124fb49538c5f004629a40928139026606eca3a8cf1042a207c0e98845039e4324639405991f201ba02bc013137500be017826680a7016447b404f962a0014024801318e6011c2b3801d126a1bd428f8c6b18be29a42208913009e032406380cb00a6301c0ab814911ae3b048728fc10ae204e47aa85a526f2502c26282ff27e608ba029c013254e4fb40a38139051a177c2798200809f29a428f8c5f126a31ac37a801318e6159c220804f0e623d5411f85710b06235c06f839b180d013e2208047010e29a428f8c5f126a31ac024801318e6159ca05804f0ae2168446b82bb180e177401e404f8ace238481685a5047e127406f40498092002a025d543048e0762024cb0726da30d2023c2910009010e30b800a8083008c0fb800c80730a2c0fa403781ba462a01ac21f005900ce01a8043007200cc6e68e07182a00dc65482cb008e380c550807704621ebc3da87c11106010443a852b138e08cca208e04808f184c019403983ce00cc00e8029182a382430b95210071010e30b8032808300746dd403f8e1a403a019ce01182a0074002803f006600e201fc01d1b7630546e6834b008242ec550955d00ee00fc7ec40418696373460a8e01001a0f9c5508077007a406c01fd2f727320af201ec34b0df20bf41f893ac8067305469980291c12185470186f1041616a4019885d0bee37342088df4806700a47048615006500e60028e071b760b441238aa11a6637d46e6814900ee0acc7e093eb220900de6ee924516b500d60148e088067373401981ed1952380c4288ddd006a381c28183e72a8e003201acddd103e40d47db800d07ce0292019cd331c0616a40198851123a17346ee83e71f6e0032019c20b0f5e08b403b8aa0802700148028035169e0ebc34980390ab6147c2bf80651eae166448a870d0026267c2518033140600dc18c4013806a0ebc302870d0072401437d86931eae16643698013169e15fc0328915003a1d0c0bc8f0102e500ee5ce8b67147a05745904039806a15fca74855b035615342c0897f08b245c201ad0050afe3d5c01d8035000a1bd4470902d007a1aa435884c90d0e06ac01c403d800a15fc7ab855b0076075ca2c861c807715fc2ad8497093a14e201cc01d0afe059c7ac8914806f091c01c40358afe3d5400240338172060a018c19129ba03ec023402d84160002008c043078a1cec00890690b621dfc20881c70a39006e0b18f84801f3644812400d801a33cc5d292451d890036006801d1c750036002800f1e2a3164163800d1aee096430b86151e1e3c4468681ed04563eaa007c00f18b21b2c0068d7706ee006c94e83791df61f9c3f587d525422b7200dc70f1e2619ac34587851e21003e16686510d2e00341bb83a104b2008c62c82ef001e492482f80cc801f35dc3718f0f0c2634341258f6a801b006c6f4800d0e223c1411d8ba4801b006c6f48005001a3c54011834b001d003600d8de9001a05f4789401b801a0ddc4f289e700461c4c00d8f150ca20b340168f170dc2546c08f8a290bfa51a4374810f06fa122433d9202805b006c78a82cd0ca21c4c1bb83a104b2008c1a582ef1eee4c64435837910f63f843d6401b8e26001462c83770046185c30a8f0f1e2216a409f400d800a003400d8c590c2e185478787831e21003600d89e500463c54016800d1e2d00b616682390c9a1c3c1bb86e110fe223439092332a36047c337867125e61f1c362810f04de0d7401e952a8037189412c80411749003e16683770742096493682ef03ce3ddc192400d9e2a0b3411c83530c4a0e8412c82ef03d1000ea2980af0c8a02fa000d141000200ec830800300ba17aa001c00d000246cc2c780f3005a46c4246819d0122000c966800f235a00c40198209236e0a6c00d91a28067000401d906100661d9c10640338ea600048d980f30066427c001804b145a3fca018c001001a46cc2c780f3033a000c3ba401b800200ec830800f235a014c1509199029e52ea007c0010076418400691b30b1e00b48d88003007e17aa000c00d033a00cc84f8003006a01240009061086605143af875d0ae61e0401b84bf235e43ec24c81a9276900060188001235e003c3b388b8801f003c019909f006246b4021800d033a00b48d88003009e0ba43a9801a809300b48d88031235a0f04019909f001a12340249061000246bc9818036803701ec03e40018002006a024c3c10866462421d401ba72e006c24c8047279a12640239395088202d2023c471289a519a01bc00f005a46c4006848d033a0244031804f264100d601691b1006246b41e0800d0066427c8978533206e1e444089314801f01f40368031005a000400788b90932108c01a8603099e181c8db941529f60a9c15091ab19964662007c031006646b40068001001e)))) (q (q (ReplayFast.packedGroup 6 0x1406e828104fe4c240164067800a0e8400782fd024e422494e83791fb20cf416887e7254a08c2031c00f0c39010e0078043008e351c936861d0bbe5004392404b85a20b1c68b4043800a1bd40a3852300834bfc17f8247018900f6291804117fe00f463b800f009e24bc00286f518c6091c3098c750c9e010c0ee8032808700541d0837306f655043e987d510a21fac0da93290751010601e8c770742003c027800506960bf40a380330c261c4c1b98c7500921b8c32780412112049c994929d06f24cac1d48b0902fe1fb481a874705de2fb44069220807b00142f3803d17fe0d2c0c9805e807b00f4019804320da3132021c3a12652005419080050dea19dc12892fc807b00541d0837306f600f49948043075100f61bd83730742003c0278043074e00f49228c4c80871fac3ea954118c500f683d8bec801f0014386800e805300a4519402d8dea067a014c5491639008e6248c0d189a1b9c5fc400f9226003a00dc005056618c46a3401987fe0054205934e801f003c03393bb000a185c1ff8615123e00b2007c0050c2e185437a801d0086006c031824b0096003c28f8677085601bc7608028801f001437a86170086006c00e804b001e141427d850905663d4c7608015232a2612007c00f0956006400286f50c2e010c00d83e1007a0074212802300de261462d87cd18b9010e00784ab000a010c15d80050c2a247a01ec0050c2a1bd412084ed000a185c30a86f5003a00b400d8065009601bc1258985007901be00784ab000a1bd400e861700360194025801907fe0224a528f5302d211ca032c2fd29da529415e403d800a13b437a801d0c2e00b400d83ff0cbe005c1ff8005017a00f41598ec10029012e357929d055a02b2016c005001e12ac15d8042801f01bc00286ad1eaa126c2d0929d0d72185c30a86f5003a453402f824b1f46003c00d80ad056a093404793bb1ea611e47608015130a01cc044400f800a01bc8a686ad1eaa4a740d985a10c2a4eac35c804304963e8c032802d2a764d3c007834f000a185c021801d05c24ca41f3804b2776311a007d21500ee3f648078fc1203a03540078199053603c40a484930bde09c4972402d800a45343568f550c2a4eac35c8617008600544c2807300f200b40b883e7277628fa016c02d15e901e647a8001044e406a032c0050c2a092c037914d0d5a3d542d086b900ca00544c2852300e700143568f55253a06cc30b86f504ae4f52032c0050d5a3d547d186150496453437a801d253a06cc2d093ab0d72185c0218ec100e64d3c1f3807900964f5412b89852652019203ccbfb1af601dc00740739a96365c0dd834e80df00140378615008601cc48982ba80e7247c002401b85fe49b41f892eb003501be00286170dea001c28483ff29da4eec004406b808e476ca5388f5272e4794309852e80230014035803300de0044372807280df01ac019801d152a30dc9178a98802301ac019800500222aa403780738a3e2a6a037c06b0066001437a800305d62a8c0098a9f0aae185455281d11539004603580330022194454c922f14dd0046001806b0066004c54f880300de2a6c2ab8885104220b442f806b0066004c54f84d90aae200c00286f5119e233454e890d24f61a7c5518613154a244420892ad0dde14742b881110e5e19ac00a85f90be63fb4103801080df01ac019851f000901ae51b806b154e4f6c54c406b80d601bc552406b80d60bdc551406b8c9601cc5548a99248a29bc035885110f6000c25886a505960052039c615000901be54e806f00e62a8a037ca990b1a01e401180031f6e01ba03cd24514de43549dd8aa880e74db454c406f83ca2aa2035d07f00290176545861315de0054105824b00730a44000402b9562039c4658aae80070014001804305e9000e002801d005629cc0018a8700da002a001c05d159200e454b800b03fa000a01ccaad002a0b4402e8ac906e61f6402c8ac680572ab400a82d106ee01ac54b802b150e1f6401c402b8d2e0174564834b049218742da865700560bf41a586f9042a5482035c06b028e2a1a035c69704b20bbc556805d159201ac2a99459001501ae037866b04920c84328801505a201ac563820b253a092c1bc8f6b05ad01be1908377002a0b4402e8ac900d6002c3098657158e0614392820b0aa63dac066405d80f22a1c039801500ba0bd40378a73000a0c1443e885f21ba00e601c800a80f301e4039c073001501e6002800b007201bc539801500ba0bd418288830fde21ec433800529aa40ec54b8233040613bc556406f803a01ba039c05d05ea0014336803880df002c02e82f5002a2ab41688649000a184c563866d0d3a21f442f90dd150e01b60fe952080bb0bac00540398c262b1a014c985002b0074518802914d601cca908a5100da01bc027803914b20054531864f00ba1b8c52a807914ce1c3c2d582b70e42293c85787e31252294a03cca3127b62962039c06d14b200545318a3100ba079c86393dc80db00e45308a3114b215b400a8a6300de013c32788c50046155409e8a5f159a0c7418c84e10ba20a4442a820f14d500e6037804f002a298c01c8a5b0c9e004c52f855700da012201cca3114b215b4037804f002a298c462813d159a0c7452e8049003a0e2c18c81e7052229ac37592c123420f8453382850cb200e417782a501a1) (ReplayFast.packedGroup 5 0x8941139139005a452a003d0f9027a0c042658045000d006e0118025000a002401386130016007400d800d00ee3f042918fd903763b0409e80a72235008e291800d000a0024309800b001e013c2588015004a007400d86f5008200d40dd92fd007205246328023182100e600286f5004a0024020861318022fcc011c00f009e193c371800d002a00140128009003a184c00d800b09621bd4020803503761c4c1b980c121de154c166805b24aa008a01ac245124a44542658301160900ce01c8004804f4bdc9cc82d48013018c00286f50012098429140098012545c2914009803a003c00280250496009c489801b001200cc0fe831305de00ea019c98505de44fc797831f00d2056a004c6db122600547608313001217943318b08804f001400e80250496003c37a802705de148c120803306361aac9cc85090996261415d80488067003c00286f50bc207e40ff85d70dbe138c272832324d609b498881d6804f07f418b4025800a0d2c0258523000a017c17e834b21120094013800505fa0d2c37a805f024e4a741ce8025211200f47aa802f001614bca4f8fb1273654c4a0993d5057500be97b9399287d003600780050dea00bc0198035003a0d2c72f899d1cb22acc615805f001601dc0069089007a0bbc65f907b03da403c97b917a807b0bf4953837101ad00361a5800d00ca4fb41f392f7203500d600e8005007a092c0178034807b0014386802f0066237c01e801d18563524007801b0002002c03b804305aa49b49cc89851f820a0c1934043805e007461588df0066002c03b8d4900364bdc7e081491c9100f6002801d008e00e613c85cf24d900d66158d491cb6082c01c4033800a184c02680050e1a00bc00e8c2b1a9200d472d402f801e001437a83a1008600cc017803d05de0374140913f00da07f497782830c26154c94e82af10da23544d585b52a2a0f2c4ee83e1068a0fc42828233063e00344038125034213dc40e92f3243e35aa01ec02f000a00f4026c34b00974fb401fc0050696184c17e86f503f2175c0b78a42807b001402c824b0742010c159802f007a003c37a803f009a021c97b80c9018e5454198403f8e1a26140fe805d009600fc882815f229501660028613005f00143868043006600f41d0800f000a018c46f800b00ce01bc9f682b304f20b540929399130a0bbc141805920320dec017406f80ce018c002899b00de0bf40128027a87e0dc4013821705cd01be033899b007a001402183a1001e09e416a9399130a0bbcaa38b9480cf00f403188df000a002c03b804300660dcc1d0800f03ce4bdc291806705663f04016900f05a20a24176402d801e)) (q (ReplayFast.packedGroup 4 0x261400d89f3000e003c002861d169e147c1298049002a013c00e86f500064e6401986770026257c02b802129e6221c434895d04aa00240818907269e0aec6fd8aff0cd6033c10c4021800e001400193990a3e1bd433b801d00321594007861d169e012400a804f05de11040c89287287200c4049847508ce1bdc7d2934f03de0864a9d94a7066a1304166869902be0eac5f7401b800a001c0019399003a00cc00782ef130a012437a926d0c26090400d895f00ae02840088441027217743d240118006001437a801b12be001c3098241003a4e6428f800f110e257413680108037001400386f50c26090400e80032732003c2ea85b500230aec12185a12059000e18f8005000e007437a86770a3e003c0f392f71d820054001801105de0a2c029806a8023001400386f50cee00746a392f71d82000c00980150a3e0a340f380330b1a003c91781fd06320c3c30e830302ea015c010904115ae000456a80611d822b3ca9f9155221e406c8e391ed216644cc42b8199020a01d403881cd053a03844028cbb090610ba006c02b15690026301939b1ea9001e002870d0a46006c0118025000a0024013861300160074006800f0dea01040088713000e2ef4016833d188a12c432786e30b26154c51e8a39146a49541bd90eb005100b601980011fb2) (q (ReplayFast.packedGroup 3 0x48bc13e82bb0b42006403c88f500020034168817a800301dc7d08fd9203e400c0ce848d00023e4414e9422802f000c00880050dea001c28f8013051a00242b384410266177c02b805103210026001801100aa001c00293990dea147c0078887100e05042eb80170c3a002c00485fb0fca0aea00ac00300220c4c0028007003a004c00786f505de0a0413f827508821c940dc859d26f10046003800500064e6400e851f001e1bd49368015245e004401b828105064de494e859d28164bbc12d4011800e001400a922f003a1bd49368003273200cc33b851f130a012400c8f270021005600e926d00064e64019800f05de) (ReplayFast.packedGroup 2 0x5052200049f68007000a000401782fd0a3e1bd401f805f001601945a7838f057616847aa82b903f61802000c009002e4bfc00a800300220c4c02a80050dea001c28f8013051a079c9cc801d006619dc0078567088204cc00f86470bbe0f64438852f059e002c028921504b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34960 : (runProg 6 (evenMask 217) (s34960,get4 s34960 0) p34960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h80 h84 h90 h94 h100 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z6818,(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R Z4614 u107 107),(R Z7762 u28 28),(R Z913 u84 84)⟩,⟨(R Z1760 u100 100),(R Z5096 u84 84),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2644 116),Z5566,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3830,Z7065,(R (R Z189 u76 76) u100 100)⟩,⟨Z1114,(R Z4781 u76 76),Z1114,Z1114⟩,⟨Z1976,(R Z5188 u84 84),Z1976,Z1976⟩,⟨Z2854,(R (R Z5661 u38 38) u100 100),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4076 u14 14) u100 100),Z7222,(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4906 u14 14) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2169,(R Z5281 u107 107),Z2169,Z2169⟩,⟨Z3071,(R Z5758 u107 107),Z3071,Z3071⟩⟩,⟨⟨Z647,(R Z4386 u107 107),(R Z7522 u28 28),Z647⟩,⟨Z1558,(R (R Z4994 u14 14) u100 100),Z1558,Z1558⟩,⟨Z2431,Z5471,Z2431,Z2431⟩,⟨Z3425,(R Z6551 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R Z6843 u28 28),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),Z4702,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5115 u84 84) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z5592 u100 100),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3868,Z7099,(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),(R Z4819 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z5224 u38 38),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2902 u64 64),(R Z5683 u100 100),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u84 84),Z7269,(R u65 Z430 65)⟩,⟨Z1341,(R (R Z4926 u14 14) u38 38),Z1341,Z1341⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),Z5305,(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z5784,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4454,Z7577,(R u7 Z719 7)⟩,⟨Z1606,(R (R Z5012 u14 14) u107 107),Z1606,Z1606⟩,⟨(R u108 Z2485 108),Z5495,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3493,Z6735,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R Z6886 u80 80),(R u1 Z43 1)⟩,⟨Z1046,(R (R (R Z4742 u14 14) u76 76) u107 107),Z1046,Z1046⟩,⟨Z1899,(R (R Z5134 u84 84) u100 100),Z1899,Z1899⟩,⟨(R Z2769 u125 125),Z5613,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3976 u14 14) u76 76),Z7147,(R u7 Z317 7)⟩,⟨Z1184,(R (R Z4841 u76 76) u100 100),Z1184,Z1184⟩,⟨Z2064,Z5241,Z2064,Z2064⟩,⟨(R u57 Z2939 57),(R (R Z5708 u38 38) u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4214,(R (R Z7413 u28 28) u80 80),(R Z488 u76 76)⟩,⟨Z1390,(R Z4958 u14 14),Z1390,Z1390⟩,⟨Z2332,(R Z5432 u38 38),Z2332,Z2332⟩,⟨Z3326,Z5832,Z3326,Z3326⟩⟩,⟨⟨(R Z780 u14 14),(R Z4502 u100 100),Z7615,(R Z780 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5031 u14 14),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z5517,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,(R Z6754 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R Z6961 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,(R (R Z4761 u76 76) u84 84),Z1080,Z1080⟩,⟨Z1956,(R Z5155 u84 84),Z1956,Z1956⟩,⟨(R u126 Z2813 126),Z5636,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z334,(R Z4026 u76 76),(R Z7190 u80 80),Z334⟩,⟨Z1212,(R Z4864 u76 76),Z1212,Z1212⟩,⟨(R u121 Z2115 121),(R Z5260 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5729 u38 38),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z557,Z4332,(R Z7461 u80 80),Z557⟩,⟨Z1484,(R Z4976 u14 14),Z1484,Z1484⟩,⟨(R u126 Z2384 126),(R Z5451 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3376,(R Z6175 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),(R Z4548 u38 38),Z7707,(R u65 Z854 65)⟩,⟨Z1712,(R Z5058 u84 84),Z1712,Z1712⟩,⟨(R u116 Z2602 116),(R Z5538 u38 38),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3595,(R Z6790 u80 80),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3663,Z6822,(R u1 Z11 1)⟩,⟨Z922,Z4642,Z7798,Z922⟩,⟨Z1767,(R Z5100 u84 84),Z1767,Z1767⟩,⟨(R u116 Z2649 116),Z5570,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z194,Z3837,(R (R Z7072 u28 28) u80 80),Z194⟩,⟨(R Z1123 u94 94),(R (R Z4802 u38 38) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5210 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2860 127),(R Z5666 u100 100),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4084 u14 14),Z7241,(R u1 Z395 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),Z5286,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z5764,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z683,Z4400,(R Z7526 u28 28),Z683⟩,⟨Z1582,(R (R Z4998 u14 14) u100 100),Z1582,Z1582⟩,⟨(R u127 Z2443 127),(R Z5478 u107 107),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3441,Z6713,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,Z6856,(R u65 Z30 65)⟩,⟨Z982,Z4714,Z982,Z982⟩,⟨Z1822,(R Z5119 u84 84),Z1822,Z1822⟩,⟨Z2740,(R Z5596 u100 100),Z2740,Z2740⟩⟩,⟨⟨Z288,Z3876,Z7110,Z288⟩,⟨(R u71 Z1158 71),(R Z4823 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5228,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2907,(R Z5688 u100 100),Z2907,Z2907⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4146 u38 38) u84 84),Z7284,(R (R Z461 u14 14) u26 26)⟩,⟨Z1358,(R Z4930 u14 14),Z1358,Z1358⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z5418,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R u127 Z3255 127),(R Z5794 u107 107),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4470 u38 38) u100 100),Z7587,(R u71 Z742 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5016 u14 14),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z5501,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z6740,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,Z6894,(R u65 Z63 65)⟩,⟨Z1056,(R (R Z4747 u14 14) u76 76),Z1056,Z1056⟩,⟨Z1905,(R (R (R Z5139 u38 38) u84 84) u107 107),Z1905,Z1905⟩,⟨(R u62 Z2774 62),(R Z5618 u107 107),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3990 u76 76),Z7153,(R u71 Z321 71)⟩,⟨Z1194,(R (R Z4845 u76 76) u100 100),Z1194,Z1194⟩,⟨Z2076,Z5245,Z2076,Z2076⟩,⟨(R u57 Z2943 57),(R Z5712 u38 38),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z503,Z4224,(R Z7420 u80 80),Z503⟩,⟨(R u90 Z1421 90),(R Z4962 u14 14),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2342 u125 125),Z5436,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,Z5847,Z3337,Z3337⟩⟩,⟨⟨Z811,(R Z4514 u38 38),(R Z7645 u28 28),Z811⟩,⟨(R u1 Z1674 1),(R Z5036 u14 14),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2581 u52 52),(R (R Z5523 u100 100) u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3545,Z6759,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R Z6994 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1087,(R (R Z4765 u76 76) u84 84),Z1087,Z1087⟩,⟨Z1961,(R (R Z5161 u84 84) u107 107),Z1961,Z1961⟩,⟨Z2821,Z5645,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z338 7),(R Z4038 u76 76),(R Z7195 u80 80),(R u7 Z338 7)⟩,⟨Z1224,(R Z4879 u76 76),Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z5264 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),(R Z5734 u38 38),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z618,Z4342,(R Z7471 u80 80),Z618⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z4981 u14 14),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R Z5456 u38 38),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,(R Z6255 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z871,Z4571,(R Z7736 u28 28),Z871⟩,⟨Z1732,(R Z5063 u84 84),Z1732,Z1732⟩,⟨Z2625,Z5544,Z2625,Z2625⟩,⟨Z3615,(R Z6796 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z6831,(R u1 Z18 1)⟩,⟨Z938,Z4668,Z7820,Z938⟩,⟨Z1773,(R (R Z5106 u84 84) u107 107),Z1773,Z1773⟩,⟨(R u116 Z2693 116),Z5578,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R Z7079 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z4810 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),Z5214,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2868 127),(R (R Z5674 u100 100) u107 107),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4094 u14 14),(R Z7250 u28 28),(R u1 Z402 1)⟩,⟨(R u90 Z1317 90),(R (R Z4914 u14 14) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2204,Z5292,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5769,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4412,Z7547,(R (R Z702 u80 80) u94 94)⟩,⟨(R u127 Z1588 127),(R (R (R Z5003 u14 14) u38 38) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2469,Z5484,Z2469,Z2469⟩,⟨Z3449,(R Z6721 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,Z6863,(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z4733 u14 14) u76 76) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5124 u84 84),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2748,(R Z5602 u38 38),Z2748,Z2748⟩⟩,⟨⟨Z293,Z3881,Z7123,Z293⟩,⟨(R u71 Z1167 71),(R (R Z4829 u76 76) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z5232,Z2047,Z2047⟩,⟨Z2914,(R Z5695 u100 100),Z2914,Z2914⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4171 u84 84),(R Z7333 u28 28),(R (R Z466 u14 14) u26 26)⟩,⟨(R Z1365 u28 28),(R Z4934 u14 14),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,(R Z5422 u107 107),Z2304,Z2304⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5809 u107 107),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4478 u100 100) u107 107),(R Z7591 u28 28),(R u71 Z749 71)⟩,⟨Z1637,(R (R Z5021 u14 14) u107 107),Z1637,Z1637⟩,⟨Z2530,(R Z5509 u100 100),Z2530,Z2530⟩,⟨Z3510,Z6745,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R Z6907 u28 28),(R u65 Z67 65)⟩,⟨Z1072,(R (R Z4753 u76 76) u84 84),Z1072,Z1072⟩,⟨Z1920,(R (R Z5144 u38 38) u84 84),Z1920,Z1920⟩,⟨(R u62 Z2787 62),Z5626,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4002 u76 76) u100 100),Z7160,(R u71 Z326 71)⟩,⟨Z1200,(R (R Z4851 u38 38) u76 76),Z1200,Z1200⟩,⟨(R Z2081 u100 100),(R Z5250 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2948 57),(R (R Z5717 u38 38) u107 107),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4246,(R Z7441 u80 80),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4967 u14 14) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2347 u125 125),(R (R Z5443 u38 38) u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,Z5869,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z827 1),(R Z4528 u38 38),Z7668,(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5040 u14 14),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u52 52),(R Z5527 u100 100),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3572,Z6772,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z157,Z3818,Z7041,Z157⟩,⟨Z1101,(R Z4771 u76 76),Z1101,Z1101⟩,⟨Z1966,(R Z5168 u84 84),Z1966,Z1966⟩,⟨Z2829,(R (R Z5653 u38 38) u100 100),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z342 7),(R Z4056 u14 14),(R Z7205 u28 28),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R Z4885 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2157 u44 44),Z5269,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3033 57),(R Z5741 u38 38),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z628,Z4351,Z7494,Z628⟩,⟨(R Z1499 u125 125),(R Z4985 u14 14),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,(R Z5461 u38 38),Z2401,Z2401⟩,⟨Z3390,(R Z6411 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z887,(R Z4590 u107 107),(R Z7745 u28 28),Z887⟩,⟨Z1743,(R Z5071 u84 84),Z1743,Z1743⟩,⟨Z2633,Z5549,Z2633,Z2633⟩,⟨Z3620,Z6807,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R Z6839 u28 28),(R u65 Z22 65)⟩,⟨Z961,Z4688,Z961,Z961⟩,⟨Z1790,(R Z5110 u84 84),Z1790,Z1790⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5588 u100 100),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,Z7090,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4815 u38 38) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z5219,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,(R (R Z5678 u100 100) u107 107),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4108 u14 14),(R Z7256 u28 28),(R u65 Z422 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z4922 u14 14),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2210 u44 44),Z5299,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 Z3183 62),Z5775,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4430,(R Z7568 u28 28),(R u7 Z710 7)⟩,⟨(R u127 Z1595 127),(R (R Z5007 u14 14) u38 38),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5489,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3472,Z6731,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z6869,(R u1 Z39 1)⟩,⟨Z1032,(R (R Z4738 u14 14) u76 76),Z1032,Z1032⟩,⟨Z1885,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1885,Z1885⟩,⟨Z2761,Z5609,Z2761,Z2761⟩⟩,⟨⟨Z298,Z3918,Z7138,Z298⟩,⟨(R u71 Z1174 71),(R Z4835 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u38 38),Z5237,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2923 116),(R Z5700 u100 100),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u90 Z483 90),Z4196,(R (R Z7401 u28 28) u80 80),(R u90 Z483 90)⟩,⟨Z1379,(R (R Z4954 u14 14) u100 100),Z1379,Z1379⟩,⟨Z2320,Z5427,Z2320,Z2320⟩,⟨Z3317,Z5819,Z3317,Z3317⟩⟩,⟨⟨Z775,(R Z4486 u100 100),Z7605,Z775⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5026 u14 14) u107 107),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z5513,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,Z6750,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R Z6941 u80 80),(R u65 Z71 65)⟩,⟨Z1076,(R (R (R Z4757 u38 38) u76 76) u84 84),Z1076,Z1076⟩,⟨Z1952,(R Z5150 u84 84),Z1952,Z1952⟩,⟨(R u126 Z2806 126),Z5632,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4014 u76 76) u107 107),Z7180,(R u71 Z330 71)⟩,⟨Z1205,(R (R Z4856 u38 38) u76 76),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R Z5254 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2961 121),(R Z5725 u38 38),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4321 u100 100),(R (R Z7448 u28 28) u80 80),(R Z545 u107 107)⟩,⟨Z1470,(R Z4971 u14 14),Z1470,Z1470⟩,⟨(R u62 Z2360 62),(R Z5447 u100 100),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z6001,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z847 65),(R Z4540 u38 38),(R Z7691 u28 28),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5049 u14 14),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2593,(R Z5532 u38 38),Z2593,Z2593⟩,⟨Z3589,(R (R Z6783 u28 28) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z162,Z3826,Z7046,Z162⟩,⟨Z1106,(R Z4777 u76 76),Z1106,Z1106⟩,⟨Z1972,(R Z5174 u84 84),Z1972,Z1972⟩,⟨(R Z2850 u63 63),(R (R Z5657 u38 38) u100 100),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4068 u14 14),Z7215,(R u71 Z363 71)⟩,⟨Z1235,(R Z4898 u76 76),Z1235,Z1235⟩,⟨(R u108 Z2163 108),Z5273,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u121 Z3048 121),(R Z5750 u38 38),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z635,(R Z4374 u100 100),Z7504,Z635⟩,⟨Z1553,(R Z4989 u14 14),Z1553,Z1553⟩,⟨(R Z2425 u63 63),Z5467,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3417,(R Z6495 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z899 90),(R Z4602 u107 107),(R Z7751 u28 28),(R u90 Z899 90)⟩,⟨Z1756,(R (R Z5091 u38 38) u84 84),Z1756,Z1756⟩,⟨(R Z2638 u52 52),Z5559,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3641,Z6812,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R Z6819 u28 28),(R u1 Z4 1)⟩,⟨Z917,Z4631,Z7769,Z917⟩,⟨(R Z1761 u100 100),(R Z5097 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2645 116),Z5567,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3832,(R Z7068 u80 80),(R (R Z190 u84 84) u100 100)⟩,⟨Z1115,(R Z4782 u76 76),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z5190 u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,(R (R Z5663 u100 100) u107 107),Z2855,Z2855⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4078 u14 14) u38 38),(R Z7228 u28 28),(R Z386 u80 80)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4907 u14 14) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2171,(R Z5282 u107 107),Z2171,Z2171⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z5759 u107 107),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z649,(R Z4388 u107 107),(R Z7523 u28 28),Z649⟩,⟨Z1564,(R (R Z4995 u14 14) u100 100),Z1564,Z1564⟩,⟨(R u127 Z2435 127),(R Z5473 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3427,Z6611,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,(R Z6845 u28 28),(R u65 Z27 65)⟩,⟨Z971,Z4703,Z971,Z971⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5116 u38 38) u84 84),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z5593 u100 100),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3873,Z7100,(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1146 7),(R Z4820 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z5225,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z5684 u100 100),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4136 u84 84),Z7273,(R u65 Z431 65)⟩,⟨Z1352,(R Z4927 u14 14),Z1352,Z1352⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z5307,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨(R u126 Z3207 126),Z5786,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4456,(R Z7578 u28 28),(R u7 Z720 7)⟩,⟨Z1614,(R Z5013 u14 14),Z1614,Z1614⟩,⟨(R u108 Z2491 108),Z5496,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3495,Z6737,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,Z6888,(R u1 Z44 1)⟩,⟨Z1049,(R (R Z4744 u14 14) u76 76),Z1049,Z1049⟩,⟨Z1900,(R (R Z5135 u84 84) u100 100),Z1900,Z1900⟩,⟨(R Z2770 u125 125),Z5614,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z3978 u76 76) u84 84),Z7149,(R u71 Z318 71)⟩,⟨Z1187,(R (R Z4842 u76 76) u100 100),Z1187,Z1187⟩,⟨Z2070,Z5242,Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R Z5709 u38 38),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4216,(R Z7415 u80 80),Z493⟩,⟨Z1391,(R Z4959 u14 14),Z1391,Z1391⟩,⟨Z2334,Z5433,Z2334,Z2334⟩,⟨Z3328,Z5833,Z3328,Z3328⟩⟩,⟨⟨(R Z782 u14 14),(R Z4504 u100 100),Z7624,(R Z782 u14 14)⟩,⟨(R u1 Z1668 1),(R Z5032 u14 14),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2551 121),Z5519,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,Z6756,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,Z6964,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1081,(R (R Z4762 u76 76) u84 84),Z1081,Z1081⟩,⟨Z1957,(R (R Z5158 u84 84) u107 107),Z1957,Z1957⟩,⟨(R u126 Z2815 126),Z5639,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4030 u76 76),(R Z7191 u80 80),(R u7 Z335 7)⟩,⟨Z1217,(R Z4865 u76 76),Z1217,Z1217⟩,⟨(R u121 Z2117 121),(R Z5261 u38 38),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5730 u38 38),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4334 u107 107),(R Z7463 u80 80),(R (R Z570 u28 28) u44 44)⟩,⟨Z1485,(R Z4977 u14 14),Z1485,Z1485⟩,⟨(R u126 Z2386 126),(R Z5452 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,(R Z6195 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z856 65),(R Z4556 u107 107),Z7709,(R u65 Z856 65)⟩,⟨Z1714,(R Z5059 u84 84),Z1714,Z1714⟩,⟨Z2605,(R Z5540 u38 38),Z2605,Z2605⟩,⟨Z3596,Z6793,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z6824,(R u1 Z13 1)⟩,⟨Z926,Z4644,Z7809,Z926⟩,⟨Z1768,(R (R Z5103 u84 84) u100 100),Z1768,Z1768⟩,⟨Z2652,Z5573,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R Z7074 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4806 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5211 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2862 127),(R Z5668 u100 100),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4088 u14 14) u107 107),Z7243,(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R Z4911 u14 14) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z5288,Z2180,Z2180⟩,⟨(R u116 (R u108 Z3105 108) 116),Z5765,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z696,Z4403,(R Z7530 u28 28),Z696⟩,⟨(R u127 Z1583 127),(R (R Z4999 u14 14) u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2449 u107 107),(R Z5479 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3443,Z6714,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z6857,(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4716,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1825,(R Z5120 u84 84),Z1825,Z1825⟩,⟨Z2741,(R Z5598 u38 38),Z2741,Z2741⟩⟩,⟨⟨Z289,Z3877,Z7120,Z289⟩,⟨(R u71 Z1161 71),(R Z4824 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5229,Z2030,Z2030⟩,⟨Z2908,(R Z5689 u100 100),Z2908,Z2908⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4154 u84 84) u107 107),(R Z7310 u28 28),(R Z462 u14 14)⟩,⟨Z1361,(R Z4931 u14 14),Z1361,Z1361⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z5419 u100 100),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3256 127),(R Z5799 u107 107),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4471 u38 38) u100 100),(R Z7588 u28 28),(R u71 Z745 71)⟩,⟨(R Z1630 u64 64),(R Z5017 u14 14),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u57 Z2512 57),Z5503,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z6741,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z6895,(R u65 Z64 65)⟩,⟨Z1058,(R (R Z4748 u14 14) u76 76),Z1058,Z1058⟩,⟨Z1911,(R (R Z5140 u38 38) u84 84),Z1911,Z1911⟩,⟨(R u62 Z2777 62),(R Z5622 u107 107),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3991 u76 76),Z7155,(R u71 Z322 71)⟩,⟨Z1195,(R (R Z4846 u76 76) u100 100),Z1195,Z1195⟩,⟨(R Z2077 u100 100),(R (R Z5247 u38 38) u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2944 57),(R Z5713 u38 38),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z514,Z4228,(R (R Z7434 u28 28) u80 80),Z514⟩,⟨(R u90 Z1424 90),(R Z4963 u14 14),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2344 u125 125),Z5437,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,Z5857,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4516 u38 38),(R Z7646 u28 28),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),(R Z5037 u14 14),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2582 u52 52),(R Z5524 u100 100),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3546,Z6761,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R Z6996 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z4766 u76 76) u84 84),Z1088,Z1088⟩,⟨Z1962,(R (R Z5162 u84 84) u107 107),Z1962,Z1962⟩,⟨Z2825,Z5647,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R Z4042 u76 76),(R Z7197 u80 80),(R u7 Z339 7)⟩,⟨Z1228,(R Z4881 u76 76),Z1228,Z1228⟩,⟨(R Z2131 u107 107),(R Z5265 u38 38),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3021 57),(R Z5735 u38 38),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4344,Z7489,(R Z620 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z4982 u14 14) u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z5457 u38 38),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6405,Z3385,Z3385⟩⟩,⟨⟨Z876,Z4574,(R Z7741 u28 28),Z876⟩,⟨(R Z1734 u38 38),(R (R Z5064 u84 84) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2626,Z5545,Z2626,Z2626⟩,⟨Z3616,Z6798,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z6832,(R u65 Z19 65)⟩,⟨Z940,Z4675,Z7824,Z940⟩,⟨Z1782,(R Z5107 u84 84),Z1782,Z1782⟩,⟨(R u116 Z2694 116),Z5581,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,Z7082,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z4811 u76 76),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5215,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),(R (R Z5675 u100 100) u107 107),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4096 u14 14),(R Z7251 u28 28),(R u65 Z415 65)⟩,⟨(R u90 Z1322 90),(R (R Z4917 u14 14) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2206,Z5293,Z2206,Z2206⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5770,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4416,Z7549,(R Z703 u94 94)⟩,⟨(R u127 Z1589 127),(R (R Z5004 u14 14) u38 38),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5485,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3469,Z6723,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z6864,(R u1 Z36 1)⟩,⟨Z1023,(R (R Z4734 u14 14) u76 76),Z1023,Z1023⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5125 u84 84),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2749,(R Z5604 u38 38),Z2749,Z2749⟩⟩,⟨⟨Z294,(R Z3895 u76 76),(R Z7129 u28 28),Z294⟩,⟨(R u71 Z1169 71),(R Z4831 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2049,Z5233,Z2049,Z2049⟩,⟨(R u116 Z2916 116),(R Z5696 u100 100),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4178 u84 84),(R Z7354 u28 28),(R u90 Z472 90)⟩,⟨Z1372,(R Z4935 u14 14),Z1372,Z1372⟩,⟨Z2310,Z5424,Z2310,Z2310⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z5811 u107 107),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4481 u100 100),(R Z7592 u28 28),(R u71 Z751 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5023 u14 14) u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2535 121),(R Z5510 u38 38),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,Z6747,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,Z6909,(R u65 Z68 65)⟩,⟨Z1073,(R (R Z4754 u76 76) u84 84),Z1073,Z1073⟩,⟨Z1921,(R (R Z5145 u38 38) u84 84),Z1921,Z1921⟩,⟨(R u62 Z2790 62),Z5628,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4006 u38 38) u76 76),Z7164,(R u71 Z327 71)⟩,⟨Z1201,(R (R Z4852 u38 38) u76 76),Z1201,Z1201⟩,⟨(R Z2082 u100 100),(R Z5251 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2955 121),(R (R Z5720 u38 38) u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4248,(R (R Z7444 u28 28) u80 80),(R (R Z541 u76 76) u107 107)⟩,⟨Z1447,(R (R Z4968 u14 14) u38 38),Z1447,Z1447⟩,⟨Z2348,(R Z5444 u100 100),Z2348,Z2348⟩,⟨Z3353,Z5957,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z4530 u38 38),(R Z7688 u28 28),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5044 u14 14),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2587 116),(R Z5528 u100 100),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3574,(R Z6779 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z159,Z3823,Z7042,Z159⟩,⟨Z1102,(R (R Z4772 u76 76) u100 100),Z1102,Z1102⟩,⟨Z1968,(R Z5169 u84 84),Z1968,Z1968⟩,⟨Z2832,(R (R (R Z5654 u38 38) u100 100) u107 107),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z343 7),(R Z4061 u14 14),Z7207,(R u7 Z343 7)⟩,⟨Z1232,(R Z4886 u76 76),Z1232,Z1232⟩,⟨(R Z2159 u44 44),Z5270,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z3034 57),(R Z5745 u38 38),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,Z4354,Z7501,Z629⟩,⟨(R u62 Z1504 62),(R Z4986 u14 14),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2402,(R Z5462 u38 38),Z2402,Z2402⟩,⟨Z3412,Z6419,Z3412,Z3412⟩⟩,⟨⟨(R Z888 u26 26),(R Z4592 u107 107),(R Z7747 u28 28),(R Z888 u26 26)⟩,⟨Z1744,(R Z5088 u84 84),Z1744,Z1744⟩,⟨(R Z2634 u52 52),(R Z5551 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3632,(R Z6808 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R Z6840 u28 28),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4695,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,(R Z5111 u84 84),Z1791,Z1791⟩,⟨(R u116 (R Z2714 u84 84) 116),(R (R Z5589 u100 100) u107 107),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z247,Z3863,Z7092,Z247⟩,⟨(R u7 Z1139 7),(R Z4816 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z5220,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z5680 u100 100),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4112 u14 14),Z7265,(R u65 Z424 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4923 u14 14),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2212 u44 44),Z5300,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3191 62),Z5777,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4438,Z7569,(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),(R (R Z5008 u14 14) u38 38),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5490,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3475,Z6732,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,Z6871,(R u1 Z40 1)⟩,⟨Z1038,(R (R (R Z4739 u14 14) u76 76) u100 100),Z1038,Z1038⟩,⟨(R Z1893 u38 38),(R (R Z5130 u84 84) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z5610,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z305 7),(R Z3939 u107 107),Z7140,(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z4836 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u38 38),(R Z5238 u107 107),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2928 u128 128),(R Z5702 u100 100),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z484,Z4200,(R Z7404 u80 80),Z484⟩,⟨Z1386,(R (R Z4955 u14 14) u38 38),Z1386,Z1386⟩,⟨Z2321,Z5428,Z2321,Z2321⟩,⟨Z3319,Z5824,Z3319,Z3319⟩⟩,⟨⟨Z777,(R Z4490 u100 100),Z7607,Z777⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5027 u14 14) u107 107),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z5514,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,Z6751,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3784,(R Z6943 u80 80),Z88⟩,⟨Z1077,(R (R Z4758 u76 76) u84 84),Z1077,Z1077⟩,⟨Z1953,(R Z5151 u84 84),Z1953,Z1953⟩,⟨(R u126 Z2807 126),Z5633,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4018 u76 76),Z7181,(R u71 Z331 71)⟩,⟨Z1206,(R (R Z4857 u38 38) u76 76),Z1206,Z1206⟩,⟨(R u57 Z2095 57),(R Z5255 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),(R Z5726 u38 38),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,(R Z4322 u100 100),(R (R Z7450 u28 28) u80 80),Z547⟩,⟨Z1471,(R Z4972 u14 14),Z1471,Z1471⟩,⟨(R u126 Z2377 126),(R Z5448 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3372,Z6003,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),(R Z4542 u38 38),(R Z7692 u28 28),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5051 u14 14),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R (R Z5533 u38 38) u107 107),Z2596,Z2596⟩,⟨Z3591,(R Z6785 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z163,Z3827,Z7048,Z163⟩,⟨Z1108,(R Z4778 u76 76),Z1108,Z1108⟩,⟨Z1973,(R Z5175 u84 84),Z1973,Z1973⟩,⟨(R Z2851 u63 63),(R (R Z5658 u38 38) u100 100),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4073 u14 14) u100 100),(R Z7217 u28 28),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z4899 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2164 108),Z5274,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z5754 u107 107),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z641,(R Z4376 u100 100),(R Z7512 u28 28),Z641⟩,⟨Z1554,(R (R (R Z4991 u14 14) u38 38) u100 100),Z1554,Z1554⟩,⟨(R Z2426 u63 63),Z5468,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3418,Z6503,Z3418,Z3418⟩⟩,⟨⟨(R u90 Z907 90),(R Z4603 u107 107),(R Z7753 u28 28),(R u90 Z907 90)⟩,⟨Z1757,(R Z5092 u84 84),Z1757,Z1757⟩,⟨(R u116 Z2640 116),Z5562,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3642,Z6813,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,Z6820,(R u1 Z5 1)⟩,⟨Z919,Z4634,Z7773,Z919⟩,⟨(R Z1762 u100 100),(R Z5098 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2646 116),Z5568,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3833,(R Z7069 u80 80),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1118,(R Z4800 u76 76),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2856 127),(R Z5664 u100 100),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4080 u14 14) u38 38),(R Z7238 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R (R Z4908 u14 14) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2173 108),(R Z5283 u107 107),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5761,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z650,Z4392,(R Z7524 u28 28),Z650⟩,⟨Z1580,(R (R Z4996 u14 14) u100 100),Z1580,Z1580⟩,⟨(R u127 Z2437 127),(R Z5476 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3430,Z6617,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z6847 u28 28),(R u65 Z28 65)⟩,⟨Z973,Z4704,Z973,Z973⟩,⟨(R Z1817 u107 107),(R Z5117 u84 84),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2719,(R Z5594 u100 100),Z2719,Z2719⟩⟩,⟨⟨Z285,Z3874,Z7102,Z285⟩,⟨(R u7 Z1148 7),(R Z4821 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),(R Z5226 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z5685 u100 100),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z440,(R Z4140 u84 84),Z7275,Z440⟩,⟨Z1353,(R (R Z4928 u14 14) u107 107),Z1353,Z1353⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5308,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5792 u107 107),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),Z4462,Z7581,(R u7 Z722 7)⟩,⟨Z1620,(R Z5014 u14 14),Z1620,Z1620⟩,⟨(R (R Z2504 u80 80) u128 128),Z5499,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3498,(R Z6738 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,Z6890,(R u1 Z45 1)⟩,⟨Z1053,(R (R Z4745 u14 14) u76 76),Z1053,Z1053⟩,⟨Z1902,(R (R Z5136 u84 84) u100 100),Z1902,Z1902⟩,⟨(R Z2771 u125 125),Z5615,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3980 u76 76) u84 84),Z7151,(R u71 Z319 71)⟩,⟨Z1191,(R (R Z4843 u76 76) u100 100),Z1191,Z1191⟩,⟨Z2071,Z5243,Z2071,Z2071⟩,⟨(R u57 Z2941 57),(R Z5710 u38 38),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z496,(R Z4220 u107 107),(R Z7416 u80 80),Z496⟩,⟨Z1392,(R Z4960 u14 14),Z1392,Z1392⟩,⟨Z2336,(R Z5434 u107 107),Z2336,Z2336⟩,⟨Z3333,Z5835,Z3333,Z3333⟩⟩,⟨⟨Z783,(R Z4506 u100 100),(R Z7633 u28 28),Z783⟩,⟨(R u1 Z1669 1),(R Z5033 u14 14),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2556,(R (R Z5521 u38 38) u100 100),Z2556,Z2556⟩,⟨Z3531,Z6757,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R Z6982 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R (R Z4763 u76 76) u84 84),Z1082,Z1082⟩,⟨Z1959,(R (R Z5159 u84 84) u107 107),Z1959,Z1959⟩,⟨(R u126 Z2816 126),Z5640,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4034 u76 76),(R (R Z7192 u28 28) u80 80),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z4872 u76 76) u107 107),Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z5262 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5732 u38 38),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z599,(R Z4336 u107 107),(R Z7465 u80 80),Z599⟩,⟨Z1487,(R (R Z4979 u14 14) u100 100),Z1487,Z1487⟩,⟨(R u126 Z2388 126),(R Z5454 u38 38),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z6201,Z3380,Z3380⟩⟩,⟨⟨Z859,Z4561,Z7713,Z859⟩,⟨Z1720,(R Z5060 u84 84),Z1720,Z1720⟩,⟨(R Z2611 u122 122),(R Z5542 u107 107),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3613,Z6794,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,Z6826,(R u1 Z15 1)⟩,⟨Z928,Z4654,Z7811,Z928⟩,⟨Z1770,(R (R Z5104 u38 38) u84 84),Z1770,Z1770⟩,⟨Z2657,Z5574,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R Z7075 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R Z4807 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z5212,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2865 127),(R Z5669 u100 100),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4090 u14 14),(R Z7248 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),Z5289,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z5766,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4404,Z7539,(R (R Z699 u80 80) u94 94)⟩,⟨Z1585,(R (R Z5000 u14 14) u100 100),Z1585,Z1585⟩,⟨Z2454,Z5481,Z2454,Z2454⟩,⟨Z3446,(R Z6716 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z6860,(R u65 Z32 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4722,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1831,(R Z5121 u84 84),Z1831,Z1831⟩,⟨Z2743,(R Z5600 u38 38),Z2743,Z2743⟩⟩,⟨⟨Z291,Z3878,Z7121,Z291⟩,⟨(R u71 Z1163 71),(R (R Z4826 u76 76) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z5230,Z2036,Z2036⟩,⟨(R u116 Z2910 116),(R Z5693 u100 100),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4162 u84 84),Z7320,(R Z464 u26 26)⟩,⟨(R Z1363 u28 28),(R Z4932 u14 14),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z5420 u38 38),Z2295,Z2295⟩,⟨(R u127 Z3257 127),(R Z5807 u107 107),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4472 u38 38) u100 100),(R Z7589 u28 28),(R u71 Z746 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5018 u14 14),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2515 57),Z5504,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3506,Z6742,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,Z6896,(R u65 Z65 65)⟩,⟨Z1067,(R (R Z4749 u14 14) u76 76),Z1067,Z1067⟩,⟨Z1914,(R (R Z5141 u38 38) u84 84),Z1914,Z1914⟩,⟨(R u62 Z2781 62),(R Z5623 u107 107),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3993 u76 76),Z7157,(R u71 Z324 71)⟩,⟨Z1197,(R (R Z4847 u76 76) u100 100),Z1197,Z1197⟩,⟨(R Z2078 u100 100),(R Z5248 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2945 57),(R Z5714 u38 38),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z515,Z4235,(R Z7436 u80 80),Z515⟩,⟨Z1427,(R Z4964 u14 14),Z1427,Z1427⟩,⟨(R Z2345 u125 125),Z5439,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,Z5858,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),(R Z4522 u38 38),(R Z7647 u28 28),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5038 u14 14),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u52 52),(R Z5525 u100 100),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3548,Z6767,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7009,Z141⟩,⟨Z1098,(R Z4769 u76 76),Z1098,Z1098⟩,⟨Z1963,(R (R Z5163 u84 84) u107 107),Z1963,Z1963⟩,⟨Z2826,Z5648,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4050 u14 14) u84 84),Z7202,(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),(R Z4883 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,(R Z5266 u38 38),Z2136,Z2136⟩,⟨(R u57 Z3022 57),(R Z5739 u38 38),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4348,Z7490,(R Z621 u14 14)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4983 u14 14),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2394 126),(R Z5458 u38 38),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z6407,Z3386,Z3386⟩⟩,⟨⟨Z877,Z4582,(R Z7742 u28 28),Z877⟩,⟨(R Z1735 u38 38),(R Z5066 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2629,Z5547,Z2629,Z2629⟩,⟨Z3617,Z6799,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z6834,(R u65 Z20 65)⟩,⟨Z943,Z4682,Z7826,Z943⟩,⟨Z1787,(R Z5108 u84 84),Z1787,Z1787⟩,⟨(R u116 Z2697 116),Z5582,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,Z7084,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4813 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5216,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2874,(R (R Z5676 u100 100) u107 107),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),(R Z4100 u14 14),(R Z7252 u28 28),(R u65 Z418 65)⟩,⟨(R u90 Z1328 90),(R (R Z4918 u14 14) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2207,Z5294,Z2207,Z2207⟩,⟨(R u62 Z3181 62),Z5771,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4422 u100 100),Z7558,(R (R Z704 u80 80) u94 94)⟩,⟨(R u127 Z1592 127),(R (R Z5005 u14 14) u38 38),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5486,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3470,Z6724,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,Z6866,(R u1 Z37 1)⟩,⟨Z1025,(R (R Z4736 u14 14) u76 76),Z1025,Z1025⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z5127 u38 38) u84 84) u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2757,(R Z5606 u38 38),Z2757,Z2757⟩⟩,⟨⟨Z295,(R Z3899 u14 14),(R Z7130 u28 28),Z295⟩,⟨(R u71 Z1171 71),(R Z4832 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2050,(R Z5235 u100 100),Z2050,Z2050⟩,⟨(R u116 Z2917 116),(R Z5698 u100 100),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z473,(R Z4180 u84 84),(R Z7357 u28 28),Z473⟩,⟨Z1373,(R Z4952 u14 14),Z1373,Z1373⟩,⟨Z2316,Z5425,Z2316,Z2316⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5814 u107 107),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z764,(R Z4482 u100 100),(R Z7594 u28 28),Z764⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5024 u14 14) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2538 121),Z5511,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,Z6748,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,Z6912,(R u65 Z69 65)⟩,⟨Z1074,(R (R Z4755 u76 76) u84 84),Z1074,Z1074⟩,⟨Z1923,(R (R Z5146 u38 38) u84 84),Z1923,Z1923⟩,⟨(R u126 Z2800 126),Z5629,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4008 u38 38) u76 76),Z7166,(R u71 Z328 71)⟩,⟨Z1202,(R (R Z4853 u38 38) u76 76),Z1202,Z1202⟩,⟨Z2083,(R Z5252 u100 100),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R (R Z5722 u38 38) u107 107),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4316,(R (R Z7445 u28 28) u80 80),(R (R Z543 u76 76) u107 107)⟩,⟨Z1461,(R Z4969 u14 14),Z1461,Z1461⟩,⟨(R u62 Z2351 62),(R (R Z5445 u100 100) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3355,Z5959,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R Z4532 u38 38),(R Z7689 u28 28),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5045 u14 14),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2589 116),(R Z5529 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3575,(R Z6780 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3824,(R Z7043 u28 28),Z160⟩,⟨Z1103,(R Z4774 u76 76),Z1103,Z1103⟩,⟨Z1969,(R Z5172 u84 84),Z1969,Z1969⟩,⟨Z2837,(R (R Z5655 u38 38) u100 100),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z344 7),(R Z4063 u14 14),Z7208,(R u7 Z344 7)⟩,⟨(R Z1233 u84 84),(R Z4889 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2160 u44 44),Z5271,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z5747 u38 38),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z631,Z4356,(R Z7502 u28 28),Z631⟩,⟨(R u62 Z1509 62),(R Z4987 u14 14),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2406,Z5465,Z2406,Z2406⟩,⟨Z3413,(R Z6455 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z895 90),(R Z4594 u107 107),(R Z7748 u28 28),(R u90 Z895 90)⟩,⟨Z1746,(R Z5089 u84 84),Z1746,Z1746⟩,⟨(R Z2635 u52 52),(R Z5552 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3633,Z6810,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z6841 u28 28),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),Z4698,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5112 u84 84),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z5590 u100 100),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3864,Z7096,(R Z268 u14 14)⟩,⟨(R u7 Z1141 7),(R (R Z4817 u76 76) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5222,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z5681 u100 100),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4114 u14 14),Z7266,(R u65 Z427 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z4924 u14 14),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2213 u44 44),Z5301,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3192 62),Z5781,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4444,Z7572,(R u7 Z714 7)⟩,⟨(R u127 Z1598 127),(R (R Z5009 u14 14) u38 38),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u108 Z2481 108),Z5491,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3489,(R Z6733 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3753,Z6875,(R u1 Z41 1)⟩,⟨Z1041,(R (R (R Z4740 u14 14) u38 38) u76 76),Z1041,Z1041⟩,⟨(R Z1894 u38 38),(R (R Z5131 u84 84) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2766 u125 125),Z5611,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3967,Z7145,(R u7 Z314 7)⟩,⟨Z1182,(R (R (R Z4838 u38 38) u76 76) u100 100),Z1182,Z1182⟩,⟨Z2055,Z5239,Z2055,Z2055⟩,⟨(R u57 Z2934 57),(R Z5703 u100 100),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4206 u100 100),(R Z7406 u80 80),(R u90 Z485 90)⟩,⟨Z1388,(R Z4956 u14 14),Z1388,Z1388⟩,⟨Z2325,Z5429,Z2325,Z2325⟩,⟨Z3321,Z5828,Z3321,Z3321⟩⟩,⟨⟨Z778,(R Z4494 u100 100),Z7609,Z778⟩,⟨Z1659,(R Z5029 u14 14),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z5515,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3525,Z6752,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R Z6949 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1078,(R (R (R Z4759 u76 76) u84 84) u107 107),Z1078,Z1078⟩,⟨Z1954,(R Z5153 u84 84),Z1954,Z1954⟩,⟨(R u126 Z2809 126),Z5634,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4022 u76 76),Z7183,(R u71 Z332 71)⟩,⟨Z1207,(R Z4861 u76 76),Z1207,Z1207⟩,⟨(R u57 Z2097 57),(R Z5256 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2963 121),(R Z5727 u38 38),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,(R Z4328 u38 38),(R (R Z7452 u28 28) u80 80),Z548⟩,⟨Z1472,(R Z4973 u14 14),Z1472,Z1472⟩,⟨(R u126 Z2380 126),(R Z5449 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3373,Z6149,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R Z4544 u38 38),(R Z7696 u28 28),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5052 u14 14),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),(R Z5535 u38 38),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3593,(R Z6786 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z164,Z3828,Z7050,Z164⟩,⟨Z1109,(R Z4779 u76 76),Z1109,Z1109⟩,⟨Z1974,(R Z5179 u84 84),Z1974,Z1974⟩,⟨Z2852,(R (R Z5659 u38 38) u100 100),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4074 u14 14) u100 100),Z7219,(R u71 Z366 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4901 u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2166 108),Z5275,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z5756 u107 107),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z644,(R Z4380 u38 38),Z7515,Z644⟩,⟨Z1555,(R (R Z4992 u14 14) u100 100),Z1555,Z1555⟩,⟨Z2429,Z5469,Z2429,Z2429⟩,⟨Z3422,(R Z6539 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u90 Z908 90),(R Z4610 u107 107),(R Z7754 u28 28),(R u90 Z908 90)⟩,⟨Z1758,(R Z5094 u84 84),Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z5563,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3644,Z6815,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z6821,(R u1 Z6 1)⟩,⟨Z921,Z4638,Z7777,Z921⟩,⟨(R Z1764 u100 100),(R Z5099 u84 84),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2647 116),Z5569,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3835,(R Z7071 u80 80),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1121,(R (R Z4801 u76 76) u100 100),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z5209,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2859 127),(R Z5665 u100 100),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4082 u14 14),Z7240,(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),Z5285,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5763,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z651,Z4396,(R Z7525 u28 28),Z651⟩,⟨Z1581,(R (R Z4997 u14 14) u100 100),Z1581,Z1581⟩,⟨(R u127 Z2441 127),(R Z5477 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3437,Z6619,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,Z6849,(R u65 Z29 65)⟩,⟨Z976,Z4710,Z976,Z976⟩,⟨Z1819,(R (R Z5118 u84 84) u107 107),Z1819,Z1819⟩,⟨Z2735,(R Z5595 u100 100),Z2735,Z2735⟩⟩,⟨⟨Z287,Z3875,Z7104,Z287⟩,⟨(R u7 Z1149 7),(R Z4822 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z5227,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z2905 116),(R Z5687 u100 100),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z444,(R (R Z4142 u84 84) u100 100),Z7278,Z444⟩,⟨Z1355,(R Z4929 u14 14),Z1355,Z1355⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z5310,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R u127 Z3254 127),(R Z5793 u107 107),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4469 u38 38) u100 100),Z7582,(R u7 Z723 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5015 u14 14),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2507,Z5500,Z2507,Z2507⟩,⟨Z3500,Z6739,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,Z6893,(R u65 Z62 65)⟩,⟨Z1054,(R (R Z4746 u14 14) u76 76),Z1054,Z1054⟩,⟨Z1903,(R (R Z5138 u38 38) u84 84),Z1903,Z1903⟩,⟨Z2772,(R Z5617 u107 107),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z320 71),(R Z3989 u76 76),Z7152,(R u71 Z320 71)⟩,⟨Z1193,(R (R Z4844 u76 76) u100 100),Z1193,Z1193⟩,⟨Z2072,Z5244,Z2072,Z2072⟩,⟨(R u57 Z2942 57),(R Z5711 u38 38),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z499,Z4222,(R Z7418 u80 80),Z499⟩,⟨Z1393,(R Z4961 u14 14),Z1393,Z1393⟩,⟨Z2339,Z5435,Z2339,Z2339⟩,⟨Z3335,Z5839,Z3335,Z3335⟩⟩,⟨⟨(R Z784 u14 14),(R Z4508 u100 100),(R Z7644 u28 28),(R Z784 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5034 u14 14),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5522 u100 100),Z2560,Z2560⟩,⟨Z3534,Z6758,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,Z6985,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1084,(R (R Z4764 u76 76) u84 84),Z1084,Z1084⟩,⟨Z1960,(R (R Z5160 u84 84) u107 107),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z5641,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4036 u76 76),(R Z7194 u80 80),(R u7 Z337 7)⟩,⟨Z1223,(R Z4878 u76 76),Z1223,Z1223⟩,⟨(R u121 Z2126 121),(R Z5263 u38 38),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R Z5733 u38 38),Z3018,Z3018⟩⟩,⟨⟨Z615,Z4340,(R Z7469 u80 80),Z615⟩,⟨Z1490,(R (R Z4980 u14 14) u38 38),Z1490,Z1490⟩,⟨(R u126 Z2390 126),(R (R Z5455 u38 38) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z6203,Z3382,Z3382⟩⟩,⟨⟨Z864,Z4563,(R Z7733 u28 28),Z864⟩,⟨Z1726,(R (R Z5062 u38 38) u84 84),Z1726,Z1726⟩,⟨Z2613,Z5543,Z2613,Z2613⟩,⟨Z3614,Z6795,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R Z6829 u28 28),(R u1 Z16 1)⟩,⟨Z932,Z4655,Z7818,Z932⟩,⟨Z1771,(R Z5105 u84 84),Z1771,Z1771⟩,⟨Z2665,Z5577,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R Z7077 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z4809 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5213 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2866 127),(R (R Z5673 u100 100) u107 107),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4092 u14 14),(R Z7249 u28 28),(R u1 Z401 1)⟩,⟨(R u90 Z1316 90),(R (R Z4913 u14 14) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2200,Z5290,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5768,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4408,Z7541,(R (R Z701 u80 80) u94 94)⟩,⟨(R u127 Z1586 127),(R (R Z5002 u14 14) u38 38),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2463,Z5482,Z2463,Z2463⟩,⟨Z3447,Z6718,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,Z6862,(R u65 Z33 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4724,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5123 u84 84),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2744,(R Z5601 u38 38),Z2744,Z2744⟩⟩,⟨⟨Z292,Z3879,Z7122,Z292⟩,⟨(R u71 Z1165 71),(R Z4828 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2038,Z5231,Z2038,Z2038⟩,⟨(R u116 Z2911 116),(R Z5694 u100 100),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4164 u84 84),(R Z7322 u28 28),(R (R Z465 u14 14) u26 26)⟩,⟨(R Z1364 u28 28),(R Z4933 u14 14),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2297,Z5421,Z2297,Z2297⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z5808 u107 107),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4474 u100 100),(R Z7590 u28 28),(R u71 Z748 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5019 u14 14),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),Z5506,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,Z6743,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,Z6898,(R u65 Z66 65)⟩,⟨Z1070,(R (R Z4751 u76 76) u84 84),Z1070,Z1070⟩,⟨Z1919,(R (R Z5142 u38 38) u84 84),Z1919,Z1919⟩,⟨(R u62 Z2783 62),Z5625,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3995 u76 76),Z7158,(R u71 Z325 71)⟩,⟨Z1198,(R (R Z4849 u38 38) u76 76),Z1198,Z1198⟩,⟨(R Z2079 u100 100),(R (R Z5249 u100 100) u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2946 57),(R Z5715 u38 38),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,Z4238,(R Z7437 u80 80),Z519⟩,⟨(R u90 Z1433 90),(R Z4966 u14 14),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2346 u125 125),Z5441,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,Z5860,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z825 1),(R Z4524 u38 38),(R Z7651 u28 28),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z5039 u14 14),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z5526 u100 100),Z2585,Z2585⟩,⟨Z3550,(R Z6769 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z156,Z3809,Z7017,Z156⟩,⟨Z1100,(R Z4770 u76 76),Z1100,Z1100⟩,⟨Z1965,(R Z5165 u84 84),Z1965,Z1965⟩,⟨Z2828,Z5650,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4052 u14 14) u84 84),Z7203,(R u7 Z341 7)⟩,⟨(R Z1230 u84 84),(R Z4884 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2141,(R Z5268 u107 107),Z2141,Z2141⟩,⟨(R u57 Z3032 57),(R Z5740 u38 38),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z625,Z4350,(R Z7491 u28 28),Z625⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z4984 u14 14),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2396,(R Z5460 u38 38),Z2396,Z2396⟩,⟨Z3388,(R Z6409 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z883,Z4584,(R Z7743 u28 28),Z883⟩,⟨(R Z1738 u38 38),(R Z5069 u84 84),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2632,Z5548,Z2632,Z2632⟩,⟨Z3619,Z6806,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z6836,(R u65 Z21 65)⟩,⟨Z958,Z4686,Z7834,Z958⟩,⟨Z1788,(R Z5109 u84 84),Z1788,Z1788⟩,⟨(R u116 Z2703 116),(R (R Z5587 u38 38) u100 100),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,Z7088,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4814 u76 76) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5218,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R (R Z5677 u100 100) u107 107),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4103 u14 14),(R Z7254 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z4919 u14 14) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2209,Z5295,Z2209,Z2209⟩,⟨(R u62 Z3182 62),Z5772,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4423 u100 100),Z7567,(R u7 Z707 7)⟩,⟨(R u127 Z1594 127),(R (R Z5006 u14 14) u38 38),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2478 u64 64),Z5488,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3471,Z6728,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z6868,(R u1 Z38 1)⟩,⟨Z1028,(R (R Z4737 u14 14) u76 76),Z1028,Z1028⟩,⟨Z1871,(R (R Z5128 u84 84) u100 100),Z1871,Z1871⟩,⟨Z2758,(R Z5608 u107 107),Z2758,Z2758⟩⟩,⟨⟨Z296,(R Z3903 u84 84),(R Z7132 u28 28),Z296⟩,⟨(R u71 Z1172 71),(R Z4834 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2052 u38 38),(R Z5236 u38 38),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2920,(R Z5699 u100 100),Z2920,Z2920⟩⟩,⟨⟨(R u90 Z476 90),(R Z4184 u84 84),Z7370,(R u90 Z476 90)⟩,⟨Z1378,(R Z4953 u14 14),Z1378,Z1378⟩,⟨Z2318,Z5426,Z2318,Z2318⟩,⟨(R u127 (R Z3263 u125 125) 127),Z5818,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z768,(R Z4483 u100 100),(R Z7596 u28 28),Z768⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5025 u14 14) u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R Z5512 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,(R Z6749 u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R Z6939 u80 80),(R u65 Z70 65)⟩,⟨Z1075,(R (R (R Z4756 u76 76) u84 84) u100 100),Z1075,Z1075⟩,⟨Z1951,(R Z5149 u84 84),Z1951,Z1951⟩,⟨(R u126 Z2803 126),Z5630,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4010 u76 76),(R Z7178 u28 28),(R u71 Z329 71)⟩,⟨Z1203,(R (R Z4855 u38 38) u76 76),Z1203,Z1203⟩,⟨(R u57 Z2086 57),(R Z5253 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2957 121),(R (R Z5723 u38 38) u107 107),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4320,(R (R Z7446 u28 28) u80 80),(R (R Z544 u76 76) u107 107)⟩,⟨Z1469,(R (R Z4970 u14 14) u107 107),Z1469,Z1469⟩,⟨(R u62 Z2354 62),(R Z5446 u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3357,Z5975,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z845 65),(R Z4535 u38 38),(R Z7690 u28 28),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5048 u14 14),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2590 116),(R Z5530 u100 100),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3579,(R Z6782 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z161,Z3825,Z7045,Z161⟩,⟨Z1105,(R Z4776 u76 76),Z1105,Z1105⟩,⟨Z1971,(R Z5173 u84 84),Z1971,Z1971⟩,⟨Z2848,(R (R Z5656 u38 38) u100 100),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),(R Z4064 u14 14),Z7210,(R u71 Z361 71)⟩,⟨(R Z1234 u84 84),(R Z4891 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2162 u44 44),Z5272,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3046 121),(R Z5748 u38 38),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4358,Z7503,Z632⟩,⟨(R u62 Z1515 62),(R Z4988 u14 14),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2423,Z5466,Z2423,Z2423⟩,⟨Z3415,(R Z6493 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z897,(R Z4596 u107 107),(R Z7749 u28 28),Z897⟩,⟨Z1755,(R (R Z5090 u84 84) u100 100),Z1755,Z1755⟩,⟨(R Z2637 u52 52),(R Z5556 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3635,Z6811,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R Z6842 u28 28),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),Z4699,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1814 u100 100),(R Z5113 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z5591 u100 100),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3866,(R Z7097 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1143 7),(R Z4818 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z5223 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2901 u52 52),(R Z5682 u100 100),(R Z2901 u52 52),(R Z2901 u52 52)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4116 u14 14),Z7267,(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z4925 u14 14) u100 100),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2280 108),Z5304,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3193 62),Z5783,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4451,Z7573,(R u7 Z716 7)⟩,⟨Z1600,(R (R Z5010 u14 14) u38 38),Z1600,Z1600⟩,⟨Z2482,Z5494,Z2482,Z2482⟩,⟨Z3491,Z6734,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z6877,(R u1 Z42 1)⟩,⟨Z1044,(R (R Z4741 u14 14) u76 76),Z1044,Z1044⟩,⟨Z1898,(R (R Z5132 u84 84) u100 100),Z1898,Z1898⟩,⟨(R Z2767 u125 125),Z5612,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3974 u14 14) u76 76),Z7146,(R u7 Z315 7)⟩,⟨Z1183,(R (R (R Z4840 u76 76) u100 100) u107 107),Z1183,Z1183⟩,⟨Z2058,Z5240,Z2058,Z2058⟩,⟨(R u57 Z2938 57),(R Z5705 u100 100),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4212 u38 38),(R Z7411 u80 80),(R u90 Z486 90)⟩,⟨Z1389,(R (R Z4957 u14 14) u107 107),Z1389,Z1389⟩,⟨Z2330,(R Z5431 u100 100),Z2330,Z2330⟩,⟨Z3325,Z5830,Z3325,Z3325⟩⟩,⟨⟨(R Z779 u14 14),(R Z4498 u100 100),Z7613,(R Z779 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5030 u14 14),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z5516,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3527,Z6753,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,Z6959,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z4760 u76 76) u84 84),Z1079,Z1079⟩,⟨Z1955,(R Z5154 u84 84),Z1955,Z1955⟩,⟨(R u126 Z2812 126),Z5635,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4024 u76 76),(R Z7188 u80 80),(R u71 Z333 71)⟩,⟨Z1210,(R Z4863 u76 76),Z1210,Z1210⟩,⟨(R u57 Z2099 57),(R Z5258 u38 38),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5728 u38 38),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,Z4330,(R Z7454 u80 80),Z551⟩,⟨Z1473,(R Z4975 u14 14),Z1473,Z1473⟩,⟨(R u126 Z2382 126),(R Z5450 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,Z6151,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z853 65),(R Z4546 u38 38),Z7705,(R u65 Z853 65)⟩,⟨Z1706,(R Z5054 u14 14),Z1706,Z1706⟩,⟨(R u116 Z2599 116),(R Z5536 u38 38),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3594,(R Z6788 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z166,Z3829,Z7060,Z166⟩,⟨Z1112,(R Z4780 u76 76),Z1112,Z1112⟩,⟨Z1975,(R Z5187 u84 84),Z1975,Z1975⟩,⟨(R u127 Z2853 127),(R (R Z5660 u38 38) u100 100),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4075 u14 14) u100 100),Z7220,(R u71 Z367 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4904 u14 14) u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2167,(R Z5277 u107 107),Z2167,Z2167⟩,⟨(R u121 Z3059 121),(R Z5757 u107 107),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z646,Z4384,Z7517,Z646⟩,⟨Z1556,(R (R (R Z4993 u14 14) u100 100) u107 107),Z1556,Z1556⟩,⟨(R u127 Z2430 127),Z5470,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3424,(R Z6549 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u90 Z910 90),(R Z4612 u107 107),(R Z7760 u28 28),(R u90 Z910 90)⟩,⟨(R Z1759 u100 100),(R Z5095 u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2643 116),Z5564,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3645,Z6817,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34960 ok34960)
