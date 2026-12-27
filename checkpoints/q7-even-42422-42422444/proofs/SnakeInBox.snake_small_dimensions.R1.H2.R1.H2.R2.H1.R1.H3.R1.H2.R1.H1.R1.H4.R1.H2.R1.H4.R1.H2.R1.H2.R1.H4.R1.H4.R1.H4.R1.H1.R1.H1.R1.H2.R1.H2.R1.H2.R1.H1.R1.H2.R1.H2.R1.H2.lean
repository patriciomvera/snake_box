import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34806 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 828759099868315690) (lf 90117)) (node (lf 58827831894059) (lf 112162668757016) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560226109437932765320) (lf 8265042167208377647162) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 828753600028393480) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 106507) (lf 9060024344) (lf 106507) (lf 106507)) (node (lf 62126769446953) (lf 1116987273641295912) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 8486484164185122619456) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943791) (lf 6272586616372495335436) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812127763) (lf 1080963975456096310) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550665754) (lf 7084387488397454164012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1630359) (lf 1035953272311824484) (lf 1630359) (lf 1630359)) (node (lf 1941725) (lf 7674638249566820237332) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 1117012563684425818) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 8043618185729653817398) (lf 55530236715075) (lf 55530236715075)) (node (lf 6510321745) (lf 666609718919331852) (lf 6510321745) (lf 6510321745)) (node (lf 3457321) (lf 6494019610548032061466) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3408231) (lf 127555698294832) (lf 1204359)) (node (lf 26941055131685) (lf 1080969471201902616) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 8486457139288823463994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609034) (lf 891813890416492552) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918813498284261508) (lf 126452897726488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1080969475564863632) (lf 1080966172666970152) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 114912724066449) (lf 9150639008433912496192) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507057856689) (lf 828759097855049740) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704458261) (lf 900825487919087680) (lf 5704458261) (lf 5704458261)) (node (lf 499757) (lf 8412580083304722071596) (lf 499757) (lf 499757)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 1044949472692011028) (lf 3449251) (lf 3449251))) (node (node (lf 532505) (lf 1053968765970890854) (lf 532505) (lf 532505)) (node (lf 125907840311429) (lf 7822320307239519846454) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 5534653800828964536328) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 127554489204772) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 1071964475802632260) (lf 4630618117)) (node (lf 1062946280693907596) (lf 1035944469373550616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 9150611983537613340730) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194667) (lf 7674755336560062316552) (lf 7584194667) (lf 7584194667))) (node (node (lf 1695889) (lf 123154362794024) (lf 1695889) (lf 1695889)) (node (lf 1507506) (lf 123158993305640) (lf 1507506) (lf 1507506)) (node (lf 6107586579) (lf 9150539933640156676168) (lf 6107586579) (lf 6107586579)) (node (lf 1007667) (lf 7231799298206673846292) (lf 1007667) (lf 1007667))) (node (node (lf 13745439023113) (lf 1026930672914726919) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 1026932876770050092) (lf 12819325087) (lf 12819325087)) (node (lf 6510321755) (lf 8855464095949909688410) (lf 6510321755) (lf 6510321755)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 13690535960) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893181639) (lf 8412670160794827784246) (lf 13893181639) (lf 13893181639)) (node (lf 1062977070778040516) (lf 7305577260705321746440) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3547567) (lf 127556502716452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3539321) (lf 1044957172494745668) (lf 1237127)) (node (lf 12819243183) (lf 1117018059967332376) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 954875284074168384) (lf 6375989319) (lf 6375989319)) (node (lf 8855504637150434525356) (lf 7453151215494289850380) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 139273) (lf 1008900883859898412) (lf 139273) (lf 139273)) (node (lf 105015642841255) (lf 1117018059967332392) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262509764628) (lf 8634112164368642523208) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716307161204) (lf 891794094777729044) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221205) (lf 126457528238091) (lf 221205) (lf 221205)) (node (lf 5570601027) (lf 8855446056262632734764) (lf 5570601027) (lf 5570601027)) (node (lf 12913153249393756454942) (lf 9150666047623862812768) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 7453376400973216923670) (lf 3244315) (lf 3244315))) (node (node (lf 127005338427555) (lf 1053936877918584856) (lf 127005338427555) (lf 127005338427555)) (node (lf 128106595147973) (lf 8855491097756464660534) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777095) (lf 6125012661583527231496) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293515) (lf 882806693175001126) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 909828291207708714) (lf 155659)) (node (lf 90068884532267569981440010) (lf 1026922976333217816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175256455500754599946) (lf 8855337977568157040698) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136904835899593) (lf 1044926382142177288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155211) (lf 102258473893895) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491159056) (lf 1035927976698888232) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192721) (lf 8412724209487914467392) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 7231817308207136849932) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 954865384912748602) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 8043618180232095678508) (lf 105015911276699) (lf 105015911276699)) (node (lf 14966907031) (lf 1080990368097239142) (lf 14966907031) (lf 14966907031)) (node (lf 1949886) (lf 7674728321559367811092) (lf 1949886) (lf 1949886))) (node (node (lf 6375858207) (lf 1035951066443415563) (lf 6375858207) (lf 6375858207)) (node (lf 11953868501719538221060) (lf 9150422830154240180278) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101321425) (lf 747682208390889498) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 828759098794573850) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3359083) (lf 8191237171017337569328) (lf 1335435)) (node (lf 24741897609229) (lf 981894675969933336) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 8265123232001670463546) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407546245323) (lf 7231979435594699227144) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 253969) (lf 136348502523928) (lf 253969) (lf 253969)) (node (lf 3959840803) (lf 954868679756480552) (lf 3959840803) (lf 3959840803)) (node (lf 132505178546321) (lf 1008918480139583560) (lf 132505178546321) (lf 132505178546321)) (node (lf 1085498367919587504) (lf 891813890684928012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295408773) (lf 1026926274868150283) (lf 14295408773) (lf 14295408773)) (node (lf 96111964126363120197550110) (lf 9150449846254446313516) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350219) (lf 9150611997831264501844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3383707) (lf 6272586621870053474326) (lf 3383707) (lf 3383707))) (node (node (lf 10625756967207314849808) (lf 1117019160754192486) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 8412634141899923931268) (lf 8486403093894271664182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 6272523563778688778248) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 127554757672996) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 1071965575314260038) (lf 10000343173)) (node (lf 3288719403) (lf 1026940568519524376) (lf 3288719403) (lf 3288719403)) (node (lf 8707800064226900869260) (lf 8855491099955487916090) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194605) (lf 1044957168468213768) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302663) (lf 131950455947304) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 136353133035560) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 8634058121173113978952) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 1044917586854330388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 1035937874518523976) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1117004869317623852) (lf 1581121) (lf 1581121)) (node (lf 794717) (lf 8855491117547673960538) (lf 794717) (lf 794717)) (node (lf 3293455) (lf 828759098526138390) (lf 3293455) (lf 3293455))) (node (node (lf 10773348921001831055364) (lf 126450682626072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503777987) (lf 8412697182392592056374) (lf 15503777987) (lf 15503777987)) (node (lf 129757943210180) (lf 1044916486537379848) (lf 129757943210180) (lf 129757943210180)) (node (lf 3293509) (lf 127557308121124) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133852209157) (lf 3391869) (lf 1044949476047454278) (lf 40133852209157)) (node (lf 16040452267) (lf 1117024657037197336) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 1053954475876499520) (lf 14027448519) (lf 14027448519)) (node (lf 62129856897103) (lf 8781316788803793485836) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 663569) (lf 1116987274916986924) (lf 663569) (lf 663569)) (node (lf 855785096552530070) (lf 6863008545114027376684) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510330785941) (lf 9150639012831959007304) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712016057) (lf 6494001592850987663380) (lf 16712016057) (lf 16712016057))) (node (node (lf 1812111373) (lf 136353133035527) (lf 1812111373) (lf 1812111373)) (node (lf 6644392003) (lf 8855464070661142249516) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195727) (lf 9150639028225121796196) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 747682203089272858) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981061849222) (lf 864791188308672536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012103) (lf 918839889582620730) (lf 15638012103) (lf 15638012103)) (node (lf 131407143526567) (lf 7231817306008113594376) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 999900283486847014) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 8781505956480817807402) (lf 548883)) (node (lf 129204227498147) (lf 1116994970222805016) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 1026932877709574202) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080992019110461640) (lf 828759097586614280) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1155085) (lf 109960223064088) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 900822184887795752) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 9150593972437638709312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792661942320) (lf 101164465291276) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 1026922978950807610) (lf 10403111059) (lf 10403111059)) (node (lf 104466155454618) (lf 8633913990591875072044) (lf 104466155454618) (lf 104466155454618)) (node (lf 2040021) (lf 1117024662674407536) (lf 2040021) (lf 2040021)) (node (lf 3162371) (lf 7453376399873705295892) (lf 3162371) (lf 3162371))) (node (node (lf 12819095703) (lf 1117015861950873696) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 8043645207327418089526) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 792724801734443046) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 7674728324857902694426) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3539307) (lf 1044943977012838448) (lf 1597603)) (node (lf 26941055082509) (lf 1080973869248479256) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8855419042361449857082) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 7674728314962298044424) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 100059182333963) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 112163608395816) (lf 1466531) (lf 1466531)) (node (lf 8855378520966094717072) (lf 1080976074177642568) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974965) (lf 7674728317161321299980) (lf 974965) (lf 974965))) (node (node (lf 84022336846697872777953286) (lf 1116998270033264704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405487) (lf 8265042159511796252716) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066907) (lf 8855491114249139077204) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 1044919786011836438) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 1117021358502264843) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 954875283403079734) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 936845484885409828) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221666949) (lf 3539315) (lf 1071971072872398928) (lf 13221666949)) (node (lf 3154468903) (lf 1026943867054456856) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 7822320312737077985344) (lf 1695823) (lf 1695823)) (node (lf 15906726093) (lf 666609713080860684) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 819749699509993516) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1080980466318344232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 8486511190180933402696) (lf 14698569923) (lf 14698569923)) (node (lf 15168323762) (lf 828747003763834900) (lf 15168323762) (lf 15168323762))) (node (node (lf 85232590957989897410068490) (lf 1080973871060746312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 8634031084182186917932) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832853197) (lf 8634103170363527299168) (lf 14832853197) (lf 14832853197)) (node (lf 3211543) (lf 855785094336987158) (lf 3211543) (lf 3211543))) (node (node (lf 56628540153895) (lf 819749693805658136) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 65427854647335) (lf 6124994647185017716744) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260743) (lf 828755801064947750) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 1044957173300052048) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 112161729118248) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8265096213702441074752) (lf 14966972619) (lf 14966972619)) (node (lf 13503516619794991923246) (lf 6272568601973985820684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 112162400985142) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 7822239236948668891180) (lf 12953526455) (lf 12953526455)) (node (lf 14295802005) (lf 1080980472492589140) (lf 14295802005) (lf 14295802005)) (node (lf 1007675) (lf 7674593213570546450452) (lf 1007675) (lf 1007675))) (node (node (lf 761869) (lf 1035944469373550603) (lf 761869) (lf 761869)) (node (lf 15235326147) (lf 9150620983040286703660) (lf 15235326147) (lf 15235326147)) (node (lf 15101321375) (lf 9150666050922397696102) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 855768595756777498) (lf 3195173) (lf 3195173))) (node (node (lf 22542605918217) (lf 981884780365135896) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 8412580091001303466042) (lf 128107132035269) (lf 128107132035269)) (node (lf 1071984270166999206) (lf 765686706262540296) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391829) (lf 7674728331454972461094) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 855785096081817648) (lf 1138821)) (node (lf 8633913991695816810634) (lf 1008911876090232856) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 1117004870257147962) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1044931879700398088) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 119856096296984) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446912544912) (lf 1008908577555300392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178595529) (lf 9150611986836148224064) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 828753600296828940) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161240211) (lf 1080966174479351866) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 918839888643096620) (lf 4094124077) (lf 4094124077)) (node (lf 16711950549) (lf 9150566961834990714964) (lf 16711950549) (lf 16711950549)) (node (lf 3260675) (lf 8781541973183208931348) (lf 3260675) (lf 3260675))) (node (node (lf 253977) (lf 1080989263955099748) (lf 253977) (lf 253977)) (node (lf 125908377215173) (lf 8633941017687197483062) (lf 125908377215173) (lf 125908377215173)) (node (lf 6913024067) (lf 101166881923120) (lf 6913024067) (lf 6913024067)) (node (lf 3260721) (lf 765703198936973348) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 936853188446388286) (lf 2483101701)) (node (lf 130304007577771) (lf 131955086458904) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 8634085135074296856634) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071986469458493610) (lf 7453376393276635529224) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 109955994943499) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 1026930672914726952) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 8412670170690432434248) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 1044949472155140108) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 954873081494143048) (lf 12282159251) (lf 12282159251)) (node (lf 12953575599) (lf 8855337969871575646252) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253801626) (lf 8634085152666482901082) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195149) (lf 101165136379926) (lf 3195149) (lf 3195149))) (node (node (lf 12013887651) (lf 94560953106456) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1035940076695896118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13134604253569890156580) (lf 6493920521460625080328) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408193) (lf 15570763812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 188423) (lf 3424633) (lf 7674737355146901635140) (lf 188423)) (node (lf 7449468967) (lf 1117015860944044056) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8486403099391829803072) (lf 7449747535) (lf 7449747535)) (node (lf 16175177901) (lf 828743704692031500) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 112161729896492) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 1117012562409111592) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879364) (lf 8486529204579442917448) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147495) (lf 7674539170375017906196) (lf 8121147495) (lf 8121147495))) (node (node (lf 981871590588432522) (lf 119860458774618) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953518256) (lf 8855419034664868462636) (lf 12953518256) (lf 12953518256)) (node (lf 1008927827197329612) (lf 8855473106447699329120) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326231) (lf 1071957876451164182) (lf 3326231) (lf 3326231))) (node (node (lf 88859811084653856798556166) (lf 112161729118232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 8855464076158700388406) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13208400242012120989734) (lf 7305586267904576503816) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457353) (lf 7453277330577507614758) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900799099506311300) (lf 9060024331) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605737) (lf 1026915279751708712) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040845519) (lf 8855392024062220468288) (lf 16040845519) (lf 16040845519)) (node (lf 16175194319) (lf 7674521151578461880332) (lf 16175194319) (lf 16175194319))) (node (node (lf 936845489248239752) (lf 1008906381418037302) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 136352328261814) (lf 8486322023603420708908) (lf 136352328261814) (lf 136352328261814)) (node (lf 1728711) (lf 1026943874033811552) (lf 1728711) (lf 1728711)) (node (lf 893021) (lf 828759098391920660) (lf 893021) (lf 893021))) (node (node (lf 253975) (lf 1008926172627337306) (lf 253975) (lf 253975)) (node (lf 14161633475) (lf 7084387493895012302902) (lf 14161633475) (lf 14161633475)) (node (lf 1827023) (lf 936823497136144392) (lf 1827023) (lf 1827023)) (node (lf 3227943) (lf 6494001596149522546714) (lf 3227943) (lf 3227943))) (node (node (lf 1333091880732508168) (lf 1080963973643681816) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 15638077641) (lf 9150449853951027707962) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404901) (lf 891787497707962376) (lf 132506789404901) (lf 132506789404901)) (node (lf 3539285) (lf 1044943976341749798) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 7305703380186586021930) (lf 155653)) (node (lf 58827831861283) (lf 954865381221548056) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663051) (lf 8412616119798322495546) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 7231871349203642138632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221195) (lf 94567328481304) (lf 221195) (lf 221195)) (node (lf 62125695639569) (lf 112162400288808) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192777) (lf 8634058116775067467840) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 6493947545257412608012) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422740499) (lf 1116992772475125814) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550600218) (lf 7379535393577343860780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967005383) (lf 1053967670821339236) (lf 14967005383) (lf 14967005383)) (node (lf 1933532) (lf 7305766418486741418004) (lf 1933532) (lf 1933532))) (node (node (lf 6375596059) (lf 1026943869403299936) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 8412553067204515938358) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457348688) (lf 936830094205911060) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522857) (lf 828755800259641370) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3424615) (lf 7305766433879904206896) (lf 1335431)) (node (lf 33538393350187) (lf 1116998268757737496) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634058124478226456714) (lf 8634031091878768312378) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609002) (lf 936849886690279432) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046280383705464964) (lf 126450682494987) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1116994970222805032) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 9150666030031676768320) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 7231916387398939181068) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5704425477) (lf 954868683179196480) (lf 5704425477) (lf 5704425477)) (node (lf 1564735) (lf 8486367059599694495788) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961290) (lf 8486529211176512684116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3482023) (lf 1044957169273520148) (lf 3482023) (lf 3482023))) (node (node (lf 794649) (lf 1080990363466727526) (lf 794649) (lf 794649)) (node (lf 125908377182341) (lf 8043681236124437119030) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 5682227753418909384712) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 792726996127137828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 909835988728627270) (lf 4630683653)) (node (lf 129753983303820) (lf 1053958868151468056) (lf 129753983303820) (lf 129753983303820)) (node (lf 130305886822541) (lf 8634112156672061128762) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742821) (lf 8191291192222633558024) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302667) (lf 125353654517800) (lf 1302667) (lf 1302667)) (node (lf 12349489300) (lf 125358016593960) (lf 12349489300) (lf 12349489300)) (node (lf 1745107) (lf 8265123239698251857992) (lf 1745107) (lf 1745107)) (node (lf 811091) (lf 7305586274501646270484) (lf 811091) (lf 811091))) (node (node (lf 1677910025) (lf 1026930675263766600) (lf 1677910025) (lf 1677910025)) (node (lf 12819292335) (lf 1035940076024807468) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 8634112174264247173210) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 7674593214670058078230) (lf 3211535) (lf 3211535))) (node (node (lf 55528088969221) (lf 116553870016536) (lf 55528088969221) (lf 55528088969221)) (node (lf 127007486189767) (lf 8486457137089800208438) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757943210210) (lf 7453151213295266594824) (lf 129757943210210) (lf 129757943210210)) (node (lf 3178821) (lf 936857579513495588) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1071984267817238596) (lf 1368199)) (node (lf 16040468655) (lf 1117019159478976536) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 981896881838440512) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 7674512144379207122956) (lf 1957999) (lf 1957999))) (node (node (lf 3288473609) (lf 1053936880133685292) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 1117019159478976552) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832804051) (lf 8855473093253559795784) (lf 14832804051) (lf 14832804051)) (node (lf 206716307161204) (lf 936830091722522644) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 221197) (lf 128656551796842) (lf 221197) (lf 221197)) (node (lf 5033746499) (lf 9150593961442522431532) (lf 5033746499) (lf 5033746499)) (node (lf 1576312652513787934) (lf 8855473108646722584676) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3277083) (lf 7674737329858134196246) (lf 3277083) (lf 3277083))) (node (node (lf 127005875298467) (lf 1080958476085461016) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 9150639002936354357302) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 6272586614173472079880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342667) (lf 891813892429758502) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 936849888971980842) (lf 286731)) (node (lf 102816082665643) (lf 1035930175722176536) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094792527882) (lf 9150485882748046737466) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803273) (lf 6494019600652427411464) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1269899) (lf 102263641554968) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 1080963973643681832) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 8486511185782886891584) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129856716849) (lf 7305604284502109274124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 981886982677020730) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 8264979109117012951084) (lf 105015911211163) (lf 105015911211163)) (node (lf 122059885166742) (lf 1117019165116268646) (lf 122059885166742) (lf 122059885166742)) (node (lf 1818814) (lf 8191237155624174780436) (lf 1818814) (lf 1818814))) (node (node (lf 10671579287) (lf 1053965467167572064) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 7379562420672666271798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101305041) (lf 765696606900404250) (lf 15101305041) (lf 15101305041)) (node (lf 3260715) (lf 1044931880908357658) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1044942877501194288) (lf 1597579)) (node (lf 33538124898317) (lf 1008916274136809496) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301387) (lf 8412697184591615311930) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407546245291) (lf 7674701293364533772296) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 385041) (lf 136348770959384) (lf 385041) (lf 385041)) (node (lf 3959840787) (lf 1008911876090232872) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353681) (lf 1026932878649098312) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919390896) (lf 127555697999884) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 116558232961156) (lf 1053947875249963072) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893935505438) (lf 918844286689673260) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610379350171) (lf 8634112170965712289876) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178761) (lf 828747003898052630) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1080992562489983082) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 8633977046484216512566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 6493884492663606050824) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 101166881308708) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 127556906319946) (lf 13221568645)) (node (lf 3288719399) (lf 1053962166686400536) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 9150639005135377612858) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693613) (lf 1071984263790706696) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433735) (lf 131950724382760) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 981901273039798312) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794259) (lf 8855419050058031251528) (lf 1794259) (lf 1794259)) (node (lf 1859795) (lf 693635708891643924) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 1053952273028038728) (lf 6107389979) (lf 6107389979)) (node (lf 4362592305) (lf 8043735273822407524396) (lf 4362592305) (lf 4362592305)) (node (lf 761941) (lf 9150639022727563657306) (lf 761941) (lf 761941)) (node (lf 3326223) (lf 7305703369191469744150) (lf 3326223) (lf 3326223))) (node (node (lf 1368103) (lf 128649974317080) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 8855419040162426601526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8781316786604770230280) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 127558247759908) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 1044957172628963398) (lf 40134926016521)) (node (lf 12819226791) (lf 819749693805658152) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 1080976073640771648) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 5682272791614206427148) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5436219409) (lf 837769595577647158) (lf 5436219409) (lf 5436219409)) (node (lf 828762948696850582) (lf 7084369473998944649260) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 117112149942421) (lf 9150666034429723279432) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712007864) (lf 828753600833699860) (lf 16712007864) (lf 16712007864))) (node (node (lf 4093861909) (lf 136353133191288) (lf 4093861909) (lf 4093861909)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 9150666049822886068324) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 765696601867190298) (lf 3178785) (lf 3178785))) (node (node (lf 1035927981531652230) (lf 900819985864507416) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 7822284280641524072506) (lf 13490512009) (lf 13490512009)) (node (lf 127008828350631) (lf 7305604282303086018568) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293521) (lf 127555698212902) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 1044942877098541098) (lf 548899)) (node (lf 129205167038635) (lf 900825483422728216) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 1035940076964331578) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129425608) (lf 7231916385199915925512) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3020038157) (lf 13691314200) (lf 3020038157) (lf 3020038157)) (node (lf 132504104607917) (lf 112162668757032) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912858317001) (lf 8486529200181396406336) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792527724592) (lf 936825693676011532) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013723795) (lf 1035930178205564986) (lf 12013723795) (lf 12013723795)) (node (lf 104466155389082) (lf 8855274919476792344620) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843401) (lf 8265123246295321624660) (lf 1843401) (lf 1843401)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 1117015862219309152) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 8265006136212335362102) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 127554489901094) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 1044942876024799258) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 8781541988576371720240) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1117002666804314136) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 9150566947541339553850) (lf 121509793849485) (lf 121509793849485)) (node (lf 129207851638955) (lf 8191237149027105013768) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 100064886702120) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 954873077803057192) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966672) (lf 1117004871196672072) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958563) (lf 1044942875085275148) (lf 958563) (lf 958563))) (node (node (lf 10256524826167014998022) (lf 112163608911944) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405471) (lf 8412616112101741101100) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245001371) (lf 9150639019429028773972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 747680004066017302) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1117021359777448042) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 981896881167351862) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930162520133) (lf 5682263782215928414216) (lf 59930162520133) (lf 59930162520133)) (node (lf 3309887) (lf 127555160375332) (lf 3309887) (lf 3309887)))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 130857454469230) (lf 882786900221427845)) (node (lf 4228243499) (lf 1035951066443415576) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8043681241621995257920) (lf 5436465227) (lf 5436465227)) (node (lf 15906726061) (lf 6124985642184786214924) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 837764098019508268) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1117009263874179112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 8634085142770878251080) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 7010456383720266088468) (lf 991349) (lf 991349))) (node (node (lf 120409073901723) (lf 1117002667811340360) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115624272048) (lf 8855392013067104190508) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305045) (lf 8855464099248444571744) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 882806692101259286) (lf 3227927) (lf 3227927))) (node (node (lf 56628540137507) (lf 837764092583575576) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 9150593966940080570422) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219142) (lf 6493929528659879837704) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293511) (lf 1044928583178731558) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605864921497911300) (lf 3539325) (lf 1071984268622544976) (lf 79791760605864921497911300)) (node (lf 35737416622121) (lf 954857684640038952) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714443) (lf 8412670166292385923136) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090855) (lf 6493929530858903093260) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 954863185889493046) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 8043600165833586163756) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 1117009269511618644) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007725) (lf 8191102047635353419796) (lf 1007725) (lf 1007725))) (node (node (lf 10478164998019837231116) (lf 1053958870366240852) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 13624729795) (lf 8855491092258906521644) (lf 13624729795) (lf 13624729795)) (node (lf 14967070927) (lf 9150666053121420951658) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 882790193923653658) (lf 3227941) (lf 3227941))) (node (node (lf 26940786663433) (lf 1008906378532012056) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638012101) (lf 8486367067296275890234) (lf 15638012101) (lf 15638012101)) (node (lf 1044962122311188646) (lf 792708304429416456) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3424597) (lf 8191237165519779430438) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 882806693846089776) (lf 1204357)) (node (lf 8633913990596238000266) (lf 1026926274868150296) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314784459) (lf 8043735281518988918842) (lf 129207314784459) (lf 129207314784459)) (node (lf 59930565173323) (lf 8781442887394336833544) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112711552868493) (lf 123154362794008) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080969475564880044) (lf 1026922976333217832) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353743) (lf 8855473088855513284672) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 7305658327697637818380) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7748434236364146507923) (lf 1116994971498381370) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499771) (lf 7822284272944942678060) (lf 499771) (lf 499771)) (node (lf 16711950537) (lf 8412724220483030745172) (lf 16711950537) (lf 16711950537)) (node (lf 3318163) (lf 7674755343157132083220) (lf 3318163) (lf 3318163))) (node (node (lf 532511) (lf 1080989264223535204) (lf 532511) (lf 532511)) (node (lf 125907571875973) (lf 8855301946572114755638) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913024035) (lf 936845487368699952) (lf 6913024035) (lf 6913024035)) (node (lf 3309873) (lf 792724797103849508) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 891820490707484740) (lf 4630585349)) (node (lf 130304007577741) (lf 136353133035544) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8855446063959214129210) (lf 114912724033677) (lf 114912724033677)) (node (lf 1062978719843958954) (lf 7674737322161552801800) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 109960491499560) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 1053952271081603112) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 8486457146985404858440) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 5682272796012252938260) (lf 974899) (lf 974899))) (node (node (lf 12282224791) (lf 981894678989979720) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 9150485875051465343020) (lf 12953575583) (lf 12953575583)) (node (lf 990912328639266970) (lf 8855446081551400173658) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244301) (lf 936831191234150422) (lf 3244301) (lf 3244301))) (node (node (lf 15235113123) (lf 100059182333976) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 1080976072969682998) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13134604257418382180388) (lf 828743704423596040) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440961) (lf 130854232637476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 319495) (lf 3449251) (lf 1044943978355015748) (lf 319495)) (node (lf 7449600047) (lf 1035953265466703896) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8633977051981774651456) (lf 5302214727) (lf 5302214727)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941))) (node (node (lf 139277) (lf 954857688331354156) (lf 139277) (lf 139277)) (node (lf 105015777091751) (lf 1053965465221333032) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879316) (lf 8634103157169387765832) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 8191048004439824875540) (lf 8121147447) (lf 8121147447))) (node (node (lf 981886983952621706) (lf 123158993625184) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1597507) (lf 9150566939844758159404) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 9150621011627589025888) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 7305793441184017317910) (lf 3408153) (lf 3408153))) (node (node (lf 88859811120682653817520134) (lf 954857684640038936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477224663142137864) (lf 9150611981338590085174) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407277777123) (lf 7674521149379438624776) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490121) (lf 1044931881713664038) (lf 3490121) (lf 3490121)))) (node (node (node (lf 109960357789828) (lf 100064886702087) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695672361) (lf 1035922479140667432) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092566125297862) (lf 9150539929242110165056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194287) (lf 1044917586317459468) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 1026920779927552054) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 8633895976193365557292) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 1035951073288568928) (lf 1728663) (lf 1728663)) (node (lf 892989) (lf 7231916391796985692180) (lf 892989) (lf 892989))) (node (node (lf 516127) (lf 1026940571136852058) (lf 516127) (lf 516127)) (node (lf 15235375299) (lf 7379535399074901999670) (lf 15235375299) (lf 15235375299)) (node (lf 1826975) (lf 936823497538797576) (lf 1826975) (lf 1826975)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711))) (node (node (lf 1333091880732491784) (lf 1116992771199516696) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027399305) (lf 918844287629197370) (lf 14027399305) (lf 14027399305)) (node (lf 136904835916005) (lf 936823494652755976) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359067) (lf 1044949473899970598) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 1044931881982099498) (lf 286725)) (node (lf 90067113590792198824411146) (lf 981886979388424216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 8486403096093294919738) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803301) (lf 7305658325498614562824) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 352267) (lf 100064618266648) (lf 352267) (lf 352267)) (node (lf 91880723694654925561987088) (lf 954863182198259752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53331750363153) (lf 8855419045659984740416) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911023) (lf 828747003226963980) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570224147) (lf 900822189384204346) (lf 5570224147) (lf 5570224147)) (node (lf 94905178115550791936065562) (lf 918836590108164140) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967005335) (lf 1080989268585611364) (lf 14967005335) (lf 14967005335)) (node (lf 16040845503) (lf 7305793440084505690132) (lf 16040845503) (lf 16040845503))) (node (node (lf 4228112407) (lf 1026943869671735392) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 8486340043499488362550) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 936830094608564244) (lf 15101321437) (lf 15101321437)) (node (lf 3162411) (lf 7010528444612839030810) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3457383) (lf 7305793455477668479024) (lf 1597575)) (node (lf 26941055131661) (lf 112163608395800) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058123378647646346) (lf 8855392020763685584954) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261412394) (lf 127555697967112) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828891648401546) (lf 128651921014808) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959873587) (lf 900825483422728232) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 954875284611039304) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 7305703363693911605260) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 981890280943468608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244535) (lf 8633941012189639344172) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961242) (lf 8634103163766457532500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 693636808403271702) (lf 3514795) (lf 3514795))) (node (node (lf 794689) (lf 1080990361923141643) (lf 794689) (lf 794689)) (node (lf 8412670172896167502018) (lf 8265042165009354391606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 630578717038575624) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 855777391849848868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3506545) (lf 936857586492899398) (lf 4630814725)) (node (lf 129754184654988) (lf 1080980466318344216) (lf 129754184654988) (lf 129754184654988)) (node (lf 8707854109071898132676) (lf 8855473085556978401338) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742765) (lf 1044949471886704648) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433739) (lf 126453166161960) (lf 1433739) (lf 1433739)) (node (lf 1458324) (lf 128656551526440) (lf 1458324) (lf 1458324)) (node (lf 14698586323) (lf 8412697192288196706376) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 7674521155976508391444) (lf 811059) (lf 811059))) (node (node (lf 1677893641) (lf 1026930672914726923) (lf 1677893641) (lf 1677893641)) (node (lf 12819292319) (lf 1053954474534322220) (lf 12819292319) (lf 12819292319)) (node (lf 761947) (lf 8855473103149164445786) (lf 761947) (lf 761947)) (node (lf 3244303) (lf 1044926383081701398) (lf 3244303) (lf 3244303))) (node (node (lf 10773096719422698307588) (lf 123151745089560) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503794375) (lf 8855392018564662329398) (lf 15503794375) (lf 15503794375)) (node (lf 127558718603460) (lf 7674512142180183867400) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195205) (lf 127556636950564) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1630343) (lf 3219847) (lf 7674755370644922777670) (lf 1630343)) (node (lf 11745452199) (lf 1080992560946429976) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1008918479602712640) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929895) (lf 8191020978444014092300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957257) (lf 1080958477897957420) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 1117021358502264872) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 9150620998433449492552) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161204) (lf 999880487445233684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 499739) (lf 131955086647408) (lf 499739) (lf 499739)) (node (lf 5570617411) (lf 8486529189186280128556) (lf 5570617411) (lf 5570617411)) (node (lf 1576312102422429726) (lf 9150621013826612281444) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3293467) (lf 1044943975268007958) (lf 3293467) (lf 3293467))) (node (node (lf 819750800901554310) (lf 1116987273641295896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 9150666024534118629430) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608413863) (lf 6493947543058389352456) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 909828290939273254) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 999900283755282474) (lf 548875)) (node (lf 129204361732267) (lf 1053944574500093976) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328519692063694858) (lf 954875283671515194) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9150666052579048063176) (lf 7305676339897124077576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1400971) (lf 102258473893899) (lf 1400971) (lf 1400971)) (node (lf 132503030849709) (lf 1116992771199516712) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540187664) (lf 8634085138372831739968) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1657386792662171728) (lf 7674539165976971395084) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013707411) (lf 1008908580172857402) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 8412553061706957799468) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843413) (lf 1080992567120494698) (lf 1843413) (lf 1843413)) (node (lf 15973728446) (lf 1044942875622146068) (lf 15973728446) (lf 15973728446))) (node (node (lf 12819095707) (lf 1053965467436007520) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910847266820) (lf 918839889314185270) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123709958095056) (lf 101165405528090) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309867) (lf 936849887898239002) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3441003) (lf 8781532981377116962864) (lf 1335443)) (node (lf 59926403964941) (lf 1026930672914726936) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323595) (lf 8486484160886587736122) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962059) (lf 7305793433487435923464) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 94567328481320) (lf 647185) (lf 647185)) (node (lf 1499315) (lf 1080969471201902632) (lf 1499315) (lf 1499315)) (node (lf 8855446076609906966728) (lf 1035940077903855688) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367650955440) (lf 1044939576550342668) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 30238247673875) (lf 1080969472745799744) (lf 30238247673875) (lf 30238247673875)) (node (lf 11732417495893667069982) (lf 7822320301741961707564) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 121510733373595) (lf 8855473099850629562452) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 7010456384819777716246) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 1080992562758418538) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 8855337975369133785142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 7305541231908302716936) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 882802288551657508) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3424627) (lf 999913478834339920) (lf 10000375941)) (node (lf 4228259887) (lf 1080983764853276696) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 9150666026733141884986) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177963) (lf 5534689831825006821388) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 136348502523944) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 1008922871206674472) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 9150566955237920948296) (lf 1728707) (lf 1728707)) (node (lf 1859763) (lf 6125012668180596998164) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1053952273296474184) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047702576) (lf 8265096202707324796972) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305051) (lf 9150666044325327929434) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 7674638250666331865110) (lf 3195157) (lf 3195157))) (node (node (lf 30239724216359) (lf 131948911853592) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 8412724203990356328502) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 5682272789415183171592) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 130857453862948) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40134926082057) (lf 3441021) (lf 8191291228506517274698) (lf 40134926082057)) (node (lf 16040452263) (lf 837764092583575592) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 1117004870659801152) (lf 16040730831) (lf 16040730831)) (node (lf 13503521126143666798638) (lf 675616912335618060) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9731940489) (lf 864791193341919286) (lf 9731940489) (lf 9731940489)) (node (lf 855785096552431766) (lf 7379517379178834346028) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832804037) (lf 1008922878454530132) (lf 14832804037) (lf 14832804037)) (node (lf 1007723) (lf 7231871355800711905300) (lf 1007723) (lf 1007723))) (node (node (lf 172045) (lf 981901276328181844) (lf 172045) (lf 172045)) (node (lf 13624713411) (lf 8634112148975479734316) (lf 13624713411) (lf 13624713411)) (node (lf 1843423) (lf 8855491124144743727206) (lf 1843423) (lf 1843423)) (node (lf 3244321) (lf 792718200034066458) (lf 3244321) (lf 3244321))) (node (node (lf 8486322024707295297670) (lf 112162400288792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 8043645209526441345082) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407143297191) (lf 7674539163777948139528) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 1071957877524906022) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 7674737340853250474026) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 954868679756480536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509478091) (lf 1053954475473846330) (lf 129206509478091) (lf 129206509478091)) (node (lf 1117024664621465800) (lf 7305703361494888349704) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3020005381) (lf 116557292929048) (lf 3020005381) (lf 3020005381)) (node (lf 132503030833297) (lf 954865381221548072) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 8634103152771341254720) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107241) (lf 127552744357900) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 1053944576715079738) (lf 14161207443) (lf 14161207443)) (node (lf 102816283967642) (lf 9150422824656682041388) (lf 102816283967642) (lf 102816283967642)) (node (lf 2040033) (lf 8412697198885266473044) (lf 2040033) (lf 2040033)) (node (lf 3195139) (lf 8191246162823429537812) (lf 3195139) (lf 3195139))) (node (node (lf 14966841503) (lf 1035953265466703883) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8412580088802280210486) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 101166479269930) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 7674737332057157451802) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3285391) (lf 1044949474571059248) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 123158993305624) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 8412724206189379584058) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458690250) (lf 1044942874816839688) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 102263909990440) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 981894675969933352) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 8043735289215570313288) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1007735) (lf 7674737324360576057356) (lf 1007735) (lf 1007735))) (node (node (lf 10256632915856673923078) (lf 112163608944712) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953575611) (lf 8486403088396713525292) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867210) (lf 9150666041026793046100) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326217) (lf 765694402843934742) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1117024658043895920) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 1008918478931623990) (lf 56630151028807) (lf 56630151028807)) (node (lf 13134604257418382426180) (lf 666607514057605128) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3350935) (lf 107764488110116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3375481) (lf 8191237178713918963774) (lf 1105927)) (node (lf 7449468971) (lf 1053965465221333016) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 8265042170506912530496) (lf 5436465223) (lf 5436465223)) (node (lf 16175177957) (lf 6272559594774731063308) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 864785690750451723) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 1026940568519524392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 8855446071655795523656) (lf 1744981) (lf 1744981)) (node (lf 958565) (lf 7231817312605183361044) (lf 958565) (lf 958565))) (node (node (lf 120409073868947) (lf 1117002668079775816) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953567416) (lf 9150539918246993887276) (lf 12953567416) (lf 12953567416)) (node (lf 15101305037) (lf 9150612004428334268512) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 891813891356016662) (lf 3277079) (lf 3277079))) (node (node (lf 56628540203047) (lf 864785690750451736) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 8486529194683838267446) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 828744803935240200) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342663) (lf 828759099599880230) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 62125695688745) (lf 981879282806915112) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966972615) (lf 8486457142587358347328) (lf 14966972615) (lf 14966972615)) (node (lf 16175194347) (lf 7231799293808627335180) (lf 16175194347) (lf 16175194347))) (node (node (lf 14026940553) (lf 981884783653765174) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 8264961094718503436332) (lf 136902151184567) (lf 136902151184567)) (node (lf 990909030104334484) (lf 1035947774753685594) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007709) (lf 1044926382947483668) (lf 1007709) (lf 1007709))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 9150638997438796218412) (lf 14161600707) (lf 14161600707)) (node (lf 1827035) (lf 666607519493423112) (lf 1827035) (lf 1827035)) (node (lf 3162407) (lf 127553683882010) (lf 3162407) (lf 3162407))) (node (node (lf 26940786647049) (lf 1026920777309929496) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 8633941019886220738618) (lf 13490495625) (lf 13490495625)) (node (lf 1071984270166769830) (lf 101164196855816) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3473749) (lf 1044942876830105638) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 891813893100847152) (lf 1335429)) (node (lf 8633913991695749628042) (lf 1035933474257109016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 8265096210403906191418) (lf 129207314768067) (lf 129207314768067)) (node (lf 59930565173291) (lf 855785093397463048) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 112711552835717) (lf 123154631229464) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026328720) (lf 1035930175722176552) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085556937) (lf 9150620994035402981440) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 7674593209172499939340) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 900825487650652224) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 8043645201829859950636) (lf 4362575917) (lf 4362575917)) (node (lf 136354475966664) (lf 8634085149367948017748) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326211) (lf 8191264177221939052564) (lf 3326211) (lf 3326211))) (node (node (lf 6510092319) (lf 1117018061242564708) (lf 6510092319) (lf 6510092319)) (node (lf 125908377247941) (lf 9150449851752004452406) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 127555160989744) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 101166210138148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3408241) (lf 936856486981271620) (lf 1409392645)) (node (lf 96768634470540) (lf 1008922871206674456) (lf 96768634470540) (lf 96768634470540)) (node (lf 121510062301325) (lf 9150593969139103825978) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071985919098699946) (lf 1044943974328483848) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 13691346984) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 1117002666804314152) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 8634031099575349706824) (lf 5704933395) (lf 5704933395)) (node (lf 1007715) (lf 6493929535256949604372) (lf 1007715) (lf 1007715))) (node (node (lf 819742003734659206) (lf 981894679258415176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819325111) (lf 954875282731991084) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 9150593986731289870426) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 6272640665065582018582) (lf 3293453) (lf 3293453))) (node (node (lf 1017911383730471075) (lf 102258474024984) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12027736546106405347334) (lf 1117004869988712502) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 128108474425541) (lf 7010429355525432049672) (lf 128108474425541) (lf 128108474425541)) (node (lf 3473729) (lf 127556100014116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 581639) (lf 3473785) (lf 8191291225207982391364) (lf 581639)) (node (lf 11879702699) (lf 1053967664244621336) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8855337980866691924032) (lf 6375989323) (lf 6375989323)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 981879286095626284) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 1080987063388209192) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308434414017740820) (lf 8855464086054305038408) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798647) (lf 747678904554389524) (lf 7986798647) (lf 7986798647))) (node (node (lf 981886983751221386) (lf 123158993657952) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 8412724198492798189612) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 8855491120846208843872) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 7674728322658879438870) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120685952419553286) (lf 1008900880973791256) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912455614661) (lf 8855473083357955145782) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608643271) (lf 1044917586049024008) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195211) (lf 8781442903887011250214) (lf 3195211) (lf 3195211)))) (node (node (node (lf 109960827576454) (lf 102263909990407) (lf 109960827576454) (lf 109960827576454)) (node (lf 62126769446957) (lf 1053936877918584872) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 8265123235300205346880) (lf 1712209) (lf 1712209)) (node (lf 16040943847) (lf 693631310845132812) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 1053942377691824182) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 8855256905078282829868) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827015) (lf 1080987069562355808) (lf 1827015) (lf 1827015)) (node (lf 761917) (lf 7305703368091958116372) (lf 761917) (lf 761917))) (node (node (lf 778271) (lf 1035947767908483083) (lf 778271) (lf 778271)) (node (lf 8338874188302428700867) (lf 918836590779252790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1071931486360158216) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 7231871359099246788634) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 864793387331960856) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 7822320309438543102010) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608659657) (lf 127552475922440) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391835) (lf 1044957170481479718) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 891813892698193962) (lf 548869)) (node (lf 90068884478223274941366282) (lf 1008908577555300376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 8633977048683239768122) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506789388489) (lf 7674593206973476683784) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 614411) (lf 100064886702104) (lf 614411) (lf 614411)) (node (lf 91882494582086001678942224) (lf 1008906378532012072) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843385361) (lf 9150566950839874437184) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 7010456379322219577356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570256915) (lf 112162669420602) (lf 5570256915) (lf 5570256915)) (node (lf 105015911276715) (lf 7822257251347178405932) (lf 105015911276715) (lf 105015911276715)) (node (lf 14161600663) (lf 1117018065604640868) (lf 14161600663) (lf 14161600663)) (node (lf 1949918) (lf 7453367392674450538516) (lf 1949918) (lf 1949918))) (node (node (lf 6375596055) (lf 1035951068658057312) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 8855274924974350483510) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025212113) (lf 101165137092630) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 1044928582373425178) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3539303) (lf 7674728336952530599984) (lf 1204363)) (node (lf 33538124898341) (lf 954873077803057176) (lf 33538124898341) (lf 33538124898341)) (node (lf 8634058124478159274122) (lf 9150539925943575281722) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288167125515646877738) (lf 1071957875511640072) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918828891447050372) (lf 131950455947288) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691405331) (lf 112163071459368) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579089) (lf 981896882375311432) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367919587536) (lf 1044931879968833548) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14295408787) (lf 1008911878707740736) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244527) (lf 8855301941074556616748) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584816600607743361050) (lf 8855464092651374805076) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 6125012669280108625942) (lf 3547567) (lf 3547567))) (node (node (lf 6510092313) (lf 1080990363735162982) (lf 6510092313) (lf 6510092313)) (node (lf 7822338331541218279556) (lf 8412616117599299239990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 6124949611188743929864) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 882798990016725028) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 127556637884486) (lf 9463472261)) (node (lf 1433647) (lf 1008926169741606936) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 9150620990736868098106) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 8781587002582412951560) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695883) (lf 128652189450280) (lf 1695883) (lf 1695883)) (node (lf 1507476) (lf 131955086458920) (lf 1507476) (lf 1507476)) (node (lf 14295916739) (lf 8486484168583169130568) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 8191029990041315360788) (lf 679987) (lf 679987))) (node (node (lf 1261021641035644936) (lf 1026930675532202056) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7084410014100092207262) (lf 1080976072298594348) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321749) (lf 9150621008329054142554) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 6494019608349008805910) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 125351036780568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165251) (lf 9150539923744552026166) (lf 13893165251) (lf 13893165251)) (node (lf 129757741859012) (lf 8191020976244990836744) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227973) (lf 127556905418788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 3375485) (lf 8191264204709729747014) (lf 1122313)) (node (lf 12819226795) (lf 1117021358502264856) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 1026932878112227392) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929839) (lf 1044916486805815308) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 401425) (lf 1116987273641295879) (lf 401425) (lf 401425)) (node (lf 855785096552530086) (lf 1117024657037197352) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295916693) (lf 8855491107652069310536) (lf 14295916693) (lf 14295916693)) (node (lf 25233924212) (lf 127553281228820) (lf 25233924212) (lf 25233924212))) (node (node (lf 761883) (lf 131955086680176) (lf 761883) (lf 761883)) (node (lf 6644359235) (lf 8634103141776224976940) (lf 6644359235) (lf 6644359235)) (node (lf 15101321435) (lf 8855491123045232099428) (lf 15101321435) (lf 15101321435)) (node (lf 3326235) (lf 1044949472826228758) (lf 3326235) (lf 3326235))) (node (node (lf 1035923583015338118) (lf 837769590141796376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 7379562422871689527354) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143526599) (lf 7010456377123196321800) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 936849888703545382) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 127555698245674) (lf 286739)) (node (lf 102815948431523) (lf 1080966172666970136) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 981896881435787322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 1044928581165465608) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1663115) (lf 105562176487448) (lf 1663115) (lf 1663115)) (node (lf 132504104607919) (lf 864793387331960872) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771728) (lf 8855446067257749012544) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792662171696) (lf 765688905285795852) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161191059) (lf 1008908580441292858) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454634) (lf 8486340038001930223660) (lf 104466155454634) (lf 104466155454634)) (node (lf 1745097) (lf 1117021364139524202) (lf 1745097) (lf 1745097)) (node (lf 15973728446) (lf 8781532965983954173972) (lf 15973728446) (lf 15973728446))) (node (node (lf 14966579355) (lf 1080987064931844192) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 7822284278442500816950) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 96764875374628) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 7305793443383040573466) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3457387) (lf 7674737344151785357360) (lf 1597587)) (node (lf 33538393350181) (lf 1035937872303685656) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 8634058113476532584506) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962027) (lf 7453367386077380771848) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647179) (lf 100064618266664) (lf 647179) (lf 647179)) (node (lf 1532083) (lf 1116998268757737512) (lf 1532083) (lf 1532083)) (node (lf 8265082710607389065360) (lf 1053954476413370440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085497268139327664) (lf 7305793435686459179020) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 30238650343447) (lf 1116998269764829248) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405495) (lf 8043681230626878980140) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066955) (lf 9150621005030519259220) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 7231817313704694988822) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 1117021358502264839) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 9150485880549023481910) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 1044912088490803208) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 891809487940616228) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 127557308973136) (lf 13221601413)) (node (lf 7449485359) (lf 1117012562409111576) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898083468) (lf 918844288031850560) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726117) (lf 5682263784414951669772) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 136348770959400) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 1026937269984591912) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728659) (lf 8412724213885960978504) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 6272586620770541846548) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1080973870792310856) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389105) (lf 8412670155297269645356) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853205) (lf 8486529217773582450784) (lf 14832853205) (lf 14832853205)) (node (lf 3162391) (lf 8781442895090918227990) (lf 3162391) (lf 3162391))) (node (node (lf 56628003282983) (lf 136347495235608) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 8634085132875273601078) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 675614713312362504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227975) (lf 6494019617145101828134) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79790579942186610048679940) (lf 3473789) (lf 1044949476315889738) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 900814488306286632) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8043735284817523802176) (lf 13893198023) (lf 13893198023)) (node (lf 13503521126143398363182) (lf 6124994649384040972300) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 11879456909) (lf 11879456909)) (node (lf 855784546461073558) (lf 918834391084875820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832803989) (lf 1026937276964044884) (lf 14832803989) (lf 14832803989)) (node (lf 1007707) (lf 7305658332095684329492) (lf 1007707) (lf 1007707))) (node (node (lf 761877) (lf 1008922874092453972) (lf 761877) (lf 761877)) (node (lf 14161584323) (lf 8855473077860397006892) (lf 14161584323) (lf 14161584323)) (node (lf 15101321423) (lf 9150639029324633423974) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 101165404815386) (lf 3277089) (lf 3277089))) (node (node (lf 26940786663461) (lf 954863182198259736) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399365) (lf 8265006138411358617658) (lf 14027399365) (lf 14027399365)) (node (lf 1071984270166999238) (lf 747672307484622856) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3375445) (lf 7305793449980110340134) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1044949474168406058) (lf 1106053)) (node (lf 8633859947400709554314) (lf 981890277923356696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410282221763) (lf 1080976073238118458) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117024664621449416) (lf 7674638242969750470664) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 9887652990688889487364) (lf 119855827861528) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132504104607889) (lf 981886979388424232) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595533) (lf 8855464081656258527296) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107185) (lf 6272640659568023879692) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 1080966174210916410) (lf 12013756563) (lf 12013756563)) (node (lf 4362575931) (lf 7379562415175108132908) (lf 4362575931) (lf 4362575931)) (node (lf 2040009) (lf 8855419056655101018196) (lf 2040009) (lf 2040009)) (node (lf 3252619) (lf 1044943975133790228) (lf 3252619) (lf 3252619))) (node (node (lf 999903581552459926) (lf 1053967666459263076) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125907840344261) (lf 8486367065097252634678) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 101166881873968) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 1044949473094664218) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1071984266475061296) (lf 1409359877)) (node (lf 97318390292621) (lf 125358016593944) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 8486511182484352008250) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071986469458690218) (lf 8781532959386884407304) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 1008916274136809512) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 8265096218100487585864) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974947) (lf 1044943974596919308) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 954873081225707592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 8633977040986658373676) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867162) (lf 8412724223781565628506) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178765) (lf 792716001010810902) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 1117024658312331376) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 1026932877441138742) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382426148) (lf 6124985639985762959368) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375425) (lf 111063023042596) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73735) (lf 3408249) (lf 7674737351848366751806) (lf 73735)) (node (lf 4228243495) (lf 1080987063388209176) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8412616123096857378880) (lf 6376005711) (lf 6376005711)) (node (lf 16175177933) (lf 6493920523659648335884) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187857) (lf 900814492534374444) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 1080983764853276712) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 9150593976835685220424) (lf 51132995625029) (lf 51132995625029)) (node (lf 958549) (lf 7305604288900155785236) (lf 958549) (lf 958549))) (node (node (lf 837756402512576650) (lf 116561923891284) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953567408) (lf 8634058105779951190060) (lf 12953567408) (lf 12953567408)) (node (lf 14832804045) (lf 8634112177562782056544) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 936849887629803542) (lf 3293463) (lf 3293463))) (node (node (lf 88858040197222780681601030) (lf 900814488306286616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142154308) (lf 8634103147273783115830) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13208400238163494748198) (lf 7231799291609604079624) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408201) (lf 7305703377987562766374) (lf 3408201) (lf 3408201)))) (node (node (node (lf 79174032212100) (lf 9059893259) (lf 79174032212100) (lf 79174032212100)) (node (lf 62126769446959) (lf 1008900880973791272) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 8634031095177303195712) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 7305586270103599759372) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 8412535047308448284716) (lf 16711688377) (lf 16711688377)) (node (lf 1827027) (lf 1117012568046501978) (lf 1827027) (lf 1827027)) (node (lf 1007677) (lf 7231889370199221420052) (lf 1007677) (lf 1007677))) (node (node (lf 253979) (lf 1008926172358901850) (lf 253979) (lf 253979)) (node (lf 15235342531) (lf 9150666019036560490540) (lf 15235342531) (lf 15235342531)) (node (lf 14967070927) (lf 666607519896076296) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 6272640667264605274138) (lf 3211559) (lf 3211559))) (node (node (lf 1333091880732508196) (lf 1053942375476805656) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 128106595131529) (lf 8855301948771138011194) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071983720075411622) (lf 882780298319003656) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490133) (lf 7674737338654227218470) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 936849889374634032) (lf 1597573)) (node (lf 1417261) (lf 1053947873035026456) (lf 1417261) (lf 1417261)) (node (lf 8043708269824413548682) (lf 8412670162993851039802) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 882806691161735176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774698310208405636) (lf 125353386082328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080969475564880016) (lf 1053944574500093992) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132505178579145) (lf 8855491103254022799424) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1044928581433901068) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5704425491) (lf 900825483422728203) (lf 5704425491) (lf 5704425491)) (node (lf 532541) (lf 8265006130714777223212) (lf 532541) (lf 532541)) (node (lf 1794139) (lf 8855446078252865290324) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 8191291198819703324692) (lf 3350935) (lf 3350935))) (node (node (lf 204817) (lf 1053968763756265483) (lf 204817) (lf 204817)) (node (lf 117111747289221) (lf 918844287360761910) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 891803990382395428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 127556503666756) (lf 2483134469)) (node (lf 129754184655018) (lf 1026937269984591896) (lf 129754184655018) (lf 129754184655018)) (node (lf 130306155323533) (lf 8855464078357723643962) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8781541966586139164680) (lf 1941613) (lf 1941613))) (node (node (lf 1433745) (lf 119856096297000) (lf 1433745) (lf 1433745)) (node (lf 12416606357) (lf 116561923440680) (lf 12416606357) (lf 12416606357)) (node (lf 6107586627) (lf 8855392028460266979400) (lf 6107586627) (lf 6107586627)) (node (lf 1007699) (lf 828744804740546580) (lf 1007699) (lf 1007699))) (node (node (lf 1677910037) (lf 1008916276754251848) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 981896880496263212) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 8634103167064992415834) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 55528088969251) (lf 105557411561496) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736546106338197510) (lf 8043735279319965663286) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307766132933) (lf 7231790284410349322248) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 936856480001851428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122439) (lf 3506553) (lf 1044949475913236548) (lf 1122439)) (node (lf 11879702695) (lf 1080989262411497496) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 9150485886046581620800) (lf 7449731147) (lf 7449731147)) (node (lf 15906480301) (lf 7305577262904345001996) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 1008900883591462956) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1117015860944044072) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 9150611991234194735176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 792714901499183124) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 125358016913508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033730115) (lf 8634085127377715462188) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 9150639026026098540640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 1044942875756363798) (lf 3195163) (lf 3195163))) (node (node (lf 88859811120685952352403462) (lf 1026915279751708696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 9150620988537844842550) (lf 13490512069) (lf 13490512069)) (node (lf 128108608643239) (lf 693629111821877256) (lf 128108608643239) (lf 128108608643239)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 123154362793995) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 1080958476085461032) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 8412697187890150195264) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 6125012663782550487052) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 1080963975187660854) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665770) (lf 9150404810258172526636) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826967) (lf 1117015866581385312) (lf 1826967) (lf 1826967)) (node (lf 14020074998952721350716) (lf 7453277320681902964756) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2080595991) (lf 1053962168901124186) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 7822257256844736544822) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 666609718516678668) (lf 6510338129) (lf 6510338129)) (node (lf 3326247) (lf 1044926383350136858) (lf 3326247) (lf 3326247))) (node (node (lf 58827831877675) (lf 900822184887795736) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638012041) (lf 8043681238323460374586) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803303) (lf 6272640657369000624136) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440987) (lf 1071984265803972646) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p34806 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79603181e48843023c2104425811e10920f6c06303d907a603181e883cf018c0f341eb80c607aa10ec08d043908560468214842f023410b4219811a0862848c08d2121086e046821a879701941e5413d80c204f203ec05f00f9028604480a0813f022404f40a58112029203cc05f00f14216045908482b3022c0ac41578116055a0aec08b02b941de0319076a33309bc89a510380c2440a8cbc5ab00651e3e421878ea25f038c89751958cb61c0a8c9c65f047d464612680e706960a128c7c04701da42b23b1c0830ec546361a5832a8ec705443b18208a317132c29e478b8ca609023b1c78b0ec51ece40487b28fc71ed43f151898116063c8c247878f0e0822849c08d21251d1e3008078816f1d1c05b518781ee11a406a518581ee460e23580d48eeb1dd404b51818d1612328bfc085223945f63e5872aa2f7015c043871f22c545e63af87cca2b30d8c8ac511ba23602da879c25121e545de07b9172a2eb1f343eec8650fb945ce046825d01a9108e04784228e83015c05b874110c61cac039800510951f3e14a80d48e8b02dc3a0874510c6214c39587cf00e2001c1db4427811e109a8b8c06304be03528b7c3d5091545ae0c0808322d545b61669100a2d704048b4c2cd2239459e060829ea2cb1cbc3c4516388a6015c1b183d30771457e8af80b6a2c31f94246515f8e8a1cbc039474b8e9602da8aec4f10a39456e02b81430265456630f840ea28715fc8a151578e5e1fa287bc741016d212e87b81d88efb21ac42586c88e7b1cf43be51558d4a0a7a8a9c05703e200e403751518e5e1e5a8a7c14301c207cc1259100a29b0d2c144514b8afe1242891c349053d440602b912310121df40eb800f000a4402891c0570e661d5c891511ba23607723d8c8350f61442e05b910b0351452610f8298a21b005405b910d0e291e36404878c8f8f214c3e35147821244ca3eac7b50fa945161a7869b053d1dd63ba80b68e871d0c05b50a1816e42842455143816e1244850d0a10e81450613186a6a27f03bc14c420585fa081289ec08504091e9643587a48f1720d43c5473d90121cf289dc8590f751c6e38d87eca273097c0f246e38dc644de37f885710d621a23c0c8430f0143b605b90ed00e101de05e80c900ed1b9636984bb0a861b92392c7250fed1ff643587fc90b3216c42c47498e9202da3f8c11d05851e8e43587f08e530d3439487a2a26b11b406a513380c2064416e813c8f0f02dc88687868f0b218c3c2477990a61de2397c8530e5d44be02d81f3225d447602c80b7223a04da898c8750f4544be01b806e8e73219439c50efa1de0a1a84ac6c90dfe425442450fb8d9243ec409512790ca1e1a88dd11b0ef1445e02d91268eeb1d0443187368e3f1f5438dc0b70e3e1d2a389c7750efa1c4c38d872b0fa6445a896c745016d445e88b8072a257214c3e751298efa20243e9512783620762892c363077d448e0378003026101de0248076a243023c23380d4a23f447405b5119a23202da3a9c8530ea544763a9911b90a61d1288cc747218204c23cdc71b0f35445e00383b88e9f218c3a7510780b2441a88ac059007203840a1911380de02dc876d0ed0e5543f687e8774a22305fc098510f90c61dd23afc8650ebd1f2e43187ca8e2f02dc3a287170f9e0eda886c8650e85442e876876a82b7022c0ad5109817a0a62883c101220b02dc3a287170ea604ca881c10902791d563aa88350ef54406098806f21ff1d3c87ec8630e551d36432874ca1f721d442450f5811a43d285bc08f216d43e638d877c905721ac41550f78efa02dc38d8748a1eb099c10c50f38362075a878c28521df02dc3c990ed90c61d0203dc05f00f5210634787238e4621020afc08b02bd1e8633b87088e4f1c9c3d050eb836a06dc36846e589b61fdc37287258e4a217a874c6d90dc1438e87187a28e43216439087bb06991ede15682c28e531ca43db479d90ea1e72873c7f110d62032872c5510e05213642686c89007129c35547f390b61fca3aec7250eb91eae40188110f551fee43a87faa1c721d442a50e18a4a437e36487ff10b6213286ec31106260aec10b50dba1aa1b4286cc297051e035286bc6950e054356016802f0b5d434e0dd8269042d43461338214a19f099410b44c1897613041c480150f86218c38844b78ca2154420d8444895b12b406084b6a19b006c01783a6a1970cd418850c980be03cc03b509f86e6427a863c08f08de0dcc21350c58eea218c3c950c38fa2430641a8754a17f0f2c2ee86d0a17b0abc16050bb818e033401950b98dfe205c42d886ca16f11c421350b58dd21472859c47901a942c62aa844aa15f114c24750ad80be01da402c863100942ae2aa844ea153197c38150a788d612d2852c05f07ee01e2851c48b0f96428643187e4a13f023c237841ea13b161c381509b811e0db484d43dd88d201941ee836b0795426e2148467083d426637f834d10d221ac3dc50978a461bfc3fd909590ea219a849c269043142460d98214a11f1b4c37185b7211b215c40ac86b1029422e32f90898aaa1c0a843c5410a49421608c8158a1071b2c2f985ef04da0792373c6d30dcd420636986db0dc941fe18f831b17ed41f618f8321164d132626384c9006541ee324827d0d2541e637882a5064a0c5c17f5077836609940f646e18da61b8283ac48319fd) (ReplayFast.packedGroup 6 0xebe32a86ae874b0e9400f83aea4f721443918692a4f303c405152538c0a494a93bc6cd0b8d49d63fb886ca4e71e8c40a85b50d861362938c4c509e949be15782c4a4db0e7427a462790a220bc313526b873a171a934c7f30f4d499e2cf8634a4cb154420d8534a4c720342c149a58b4600ca4cfc7f710be1b824cac7f309b5262642b86e092e3216426d86b90dc125862d185a10065228e41488669003131429a46258c4a228c88a89888c4b26544d28971100220bc3318625133e2584451898924c315548ac4625810e02143208624932b228c4c48971100220bc4ca908912c11f3e14687cea483150c920524d8cf603524b8d261114626244b8924d0e05265631f8994a4c3228c4c4856d12e249848ac8960a4c3228c4c4870b0e0e09bc343925f88da163292ec26f0d0d496e137870a92fb18fc38149718106021c29f854d0aa625f49208970a4b30a4c1ab48a38346228a92bc2130c6d495629f8702a4a7167c2e15251855e0c3a927c2930d55493632b8960a4971b84924c8591059491e3d388590dc1491623584ab01a9265604380850caa19344ca899f2487164c31352418976149a91fc05b0fa644ac87c912d0016076291ec08708be204291dc5510a7521262ea8825109148e602780a0a46f1ce43e65235877245f4039523380b2214c8618136865309341a58328a463169431a522f849a0d2c3a487b3065148b601d83d1077248ae8be8070a45309841a79154a44f15342aa815900360282912c0470141488e01081588ae715cc2658534a443062c0888156a43f197c22645318a62421290ec117055e055a90dc0f3214b012c8525219831604f290bc185059a04c290ac4cb0a9a159c29a404181be010404b51b78c9e46da909c15702b6046429a5211853a034c258519789fe1c2a836c3f910e9419e2d69196a0cb419c22b846120c9419e836845520cd483e2f386d0a41b0f4c245520b87f601f21bac37706ea1b42904c7d5076d1e1e042825305fa1e1a903c555088948161b783a6a40711a41e55201906a1ffc29151ff8cf21c1a8fec1ad22a643f40eb51fb855a0b028fcc3eb00f147de07991f587fe01f28aac0f722a947ce1f083caa3e3115c40851ef80c2064406a51ed8ada1c2a8f5c193027947a6328863aa3cf19fc38351e581e643da8f1c4590e854786344866aa3bf44cc00d90aca3bb006485651db8b3e17028ecc64d23af19d431c51d584c61a6c14e51d3887a1c0a351c6a30e0547461318708a39f06541a351cd8aae1c0a8e5c6570e05472614c829f0cb2090a8e3c33301a9471636682c2a38709840ca9184a167065485951c18256043416051bf86ba0eda8dec653048546660c88061233146ee1b783aaa3730b8c36850b384de42ca8dbc59f0c7546d68ab848aa3671a2430851b187ea01ea1fbc3f700f51c668608718a35f11a425751ad8d3e1c0a8d5c0f1087a02828d4d13110cd469e01883a8a34b20443a5872b0faa01cc00383b6a2c320448b046c98f5a1b228d1c2af0629468610f80a2a33f0bec1a3519d816e201e4038562a30f11dc1b583caa2f70d1c1378706a24b0b74892516f86ba0ee28b5c1912205456e24f86aea2b31944381514f8afa14721b8c2fb06920d1a1b7c37106de1b428a6c1831021444603790ff2221452e37482f8a24b44cc089831522370d1c13791158ada1c1a87bc049215942fe3bd90c1026d421e0a1911090eb1ba430a477581021dd2425c05b1095130602d911a897f12fc260487380ca42fa438c45b22f51c4e02e871290df05e488a4205810a0812435c0e522dd21a622b914a90cb09348a64863810e456242dc25722d5214e22e91248e8f017c3a3484d80ca461a421c17922b520e60bc914e80e7015c039406f80ae01ba038c05700e101d602b80748c4b1bb431246278dda189a311c6ed0c45188637686208a471bbc29145b98daa16e20ebc05b03ad025e0408096840f02141034151810605421ddc05d07750ee602e83b88817021c20543b780ba0eda1dfc05d077d0ef602e83bc83b7016c0ed41df80b6077a0ecc05b03b1077602d81dc826f016409b413380b204ca09ac059026904c602c81308813021c204440d810e103226ec6d709b9138636b84e089bf1b5c26f44db8dae136a104c0850411103e043840e85ff1bc417f45278dde149a292c6ef0a4920de3779086860b1bc418243038de20c0a180c6f10601136636b84d88b771b542dd45b58daa16d22dbc6d50b6d20d642d884c9047216c411481790b6205a419c86b10d11dce42987729023218c87b471190c61c423e0c86310651efe3e087be8f5b1f043d647918f821e423c1c7c10f051da63e08768901f204440747f790221fda3edc8110fb520be421882e904b210c41247d990861f6240cc84310311c7643a871c905321d4414481f90ea207a3dac7b51071202e3da880a8fdb1ed43f64809901220da403c835100d1dbe41a876e8e2b219438a47c590ca1f123b8c8650ee11bfe43986fe90db21c437f486990d21bfa433c8670dfd214643786fe909f21b437f46c990a21b22424c84f0d911c7642486c8802b1c7400a47198e32005238ac71500291c463888014a3370bf40c08253065143ce02d90f2a223040402c9110a273018c89c50d3811a434a867c08d219d434604690d0883f023c20f40a78112029a051c0890145)) (q (ReplayFast.packedGroup 6 0x23404588c39d1e3daa45fc029018a079418c86f1011a22cc46182a50c963a0c17f83050646052c7d288bf0aa24d22741c53f0da646a2735c95f0e024bf4062802903ca087c05c808f011202340ff8e83069e4c6c8db863923aa39ac17e8ead04523ef2735c029018a0794044808b1cd622cc47d81c11ee939ae73582291e4e3dc2735ce6b1cfe0b34743531b91fa3e1475d8f6d0aae258a75dc08901163aec9784e8392be3a0c1ab81ff0e02023c046808b1f0a18e431d87050d9614f49a385571eda4c6a7c2d3210aa2258a792c1f103de382a4afd2fd05ee377c4af8f251f0a0c64378821f268a4c8c98b8ecf02963db46f0897911ea15249a153239e4a3e1438186550cae4c8c7479349838222f2991c0c50052079447d93231d9d4d1610f80c501724d127c2c21f018a02e47c29345a5020a749a24f8583fe3e129a2d34522b24d1e0a58958a68b023c046808b0a7614e4365863d0e0a0d5a7c2c08f01164c8429d8de10d9e3db41624f259f0a07fc9a28e839d063c929a2c21f018a02e414e87030cae19344b14f85818a00a40f2821f01720224046808b1d023ca47bb8f6b04623e041a7829d0e063e1432b82cd11e13a0e044808b045208847414f9983fe362a4bfc08f0112128c225495f85ee377c18c86f10e0618fc7cc897f1d9e15140ff895f11fa4d0e36d93418da61b8a4afc14b043e031405c808f011a46dc3268651053a3c9445e81c112bd25fe17b8ddf0e063e649a08fa312fe07fc76753418e0619444ac8fa3811e022c2b585389d9f3b3c0b18ecf011202340b08e549d1f022404681631d1d3e667b68de1017243dc01480c503ca3e8c47888b3018a00a40f2821f0172196c328865711f60a747cc4fa39eda378405c90f7054a3e8c9919341117a25640a581c11e494d0610f80b9018a0d3c14e86970e114cfe0a5932aa647087c05c90f71eda37841528fa3018a4c8c14e865512bd4c8e1528fa3011e02341ab832326464cfc0ff8962a67f0a9436d8319248f491c17f4fa3843e1b4c06280b90cb6194432b829d06ae0c8c99f8f9912f63e8c4cb533f8da622fc4638fa38a8a4c9a7ccc08d03823c9499081ff1f4637c40f98f98a67b151c4b8531b811e023498d49718da621b442787f712e14c96047808d0c8a192c9924fa59f4a3cd41668f98a67307fc3114de1811e022c2a78de0a6070c8c8f64ddfa5fa246c6ef814b13024c0c2a8896aa607246c97e8ddf02964c0c4c04f6d804e00640954f698976136a792c089011a022c73e8f6b044a3db26f0c4c50a75377e6f080c50052079446780b90032022c45590ad1ed23c940a18dde9ed3023c046808b038226748db89b303fe378c0f88f769bcf07fc7bb4de191d237846f34f279ed20b347924de19206031405c80190052022c45590ad03ca233c6e68de102863c9a6e6c2cd1b9a07c47924ebba6720b3475d816d1cd5379e05c80890032023404588ab047a0d3c79690ad0286379a99dc5db0da14ce6044808b1d9a05b473f533788fa4cd642887230d19362e378808d01160c146c591a8a667194c38153318cb20902997c82f0f5121064208850a65b214440c85b4a65707447bf4ecf811202340458e8102da3b3a994c82f0c454a1e2fe92869147228c31153278de20c64974532592c64c8e8db895ea643052c4bf531f811e022c977531d811e237490a88e0a3af023c04691d6a63718ec98cc6cd05894c5e98b89ad0c92238a98bc6410c8a239298ac5930b6d4c4e37892e88f770d343dd931190b21b9a978c08901163b4e9788ed2a61f0c8c38542d38db60b4a986c7a50f3d3b46044808b1d0a05b476842d385a61b84985c72710c14c2626d87f710be4202983c14b23520c02980c08f011a1914325930111f94c1625a844aa607023c04584cb0a754c068db88faa5ff1c9426d52fd804e030c09e4e8d82da058474652fb818a02e414e4995932a213a97cd27509b14bde33a86aaa5eb1b4c370885725e7205441986bd0b6d3b4e769816d1d0d4bc60b081631cb54bbe26585750a794bb613281b303cd4bae87f8130a5d319140ff886722620bfa973c1b903761b42972c6d103760c52971c08504921d22207c45b06c60efc8ba840ea3e70dac8f952e188be0d8c2e783bea5bf173c1de52dd8842109c96dc55125154b66043845d10214b5e12b818922594b560f881ad0389028e077823701454b4e0c6830b02ad4b46352846909614b3e3239292a59b164c84752cb8b764b2684686e0a58f4ac406a808b062944de3699081063a44da962c31d04fa4262924d2490c454b0e34792c18e462172915d22b076d4afe31e8651083d4af623b870686ef13f41bb87070bce0f2a95dc3d307794ae62f681eca56f09841a352b584c20a62959c61f0cd94ac6046826701a94abe13581e4a55b15d40af52ab81fa040472752a9822e057a882c059220945968b2913ca54f06c489e52a58b4e1b42951c2910cbe026c12052a1849206bc1108206a53f1a2c144527f88de49fa94ecec709fa3b0a88fc179223e04d294dc18d0616099c1a3529986164342150c50d0a260e9a14dc2a1017e0a6a94bc32f056a0c3a94ac31f17d54a4e2c885b6a523207c409528f8aa61c0a946c6050dd54a2e2658536a513042c0ab5287872e1702942c2f305d14a0e17b8358a5031934381527f86e60f2a93ec8171059) (ReplayFast.packedGroup 6 0x3e644d9461b8126226404a82a50c3625ac4c98557119e45644d948cf9bc226042a088e90c8a07fc6f089810632052c6c5461b8126226447483191326025415286f1117e25d436b854712b225fc30d89b70c92214441788cf136607fc993832311ea26a438486630c46163c2c9899d0cb626dc4c980c7017223cc94384b491f317f42e048f3811e0224046844911e60e5c241895491eb1b742cb9094919f023c04686510c76163c2d290950dba26a230dc093113225d44ac89930a8e23a404a88bf011e022432b861b089615444c0814b1b9a25ca30dc65712ea25fc2a388e9011e023424f861b119e46dc4d988f509b2136c1bf811d238a170247ac1ff06320a943fa87ef105e44c447c88e105fd233e467895512ea23a40158019133a0eac1c288f491f3198c0ff864511f2188a4bfc08f011612e425d923b1301186e47480c5011e023401486990c7226cc0ff81e5011a233c30d85f9135207447e8461b919e25544ba88e900560064046899d0756186a4b9cddf136525b62e1895d8d9a0b024acc093113225aa47cc5970cee26a247ac1c11f6923ce0ff900a91e3047426d48998a2222fc0138019263e04ac768814b12f2068c44c48d182560b1a443c5170c21220e34c84b490f70314333c02903c908b614e8358812b0254116461b870a07047d3422d91f2068c4434095917e0254116855511e108b60a5895911a1024e45f92fd0c36220c11688f912ba024c04acde311e9024e479854b26020c6436986f1029612ec43387fb1052490429288f108ba052c479854b260221ec18c808900fe023404589630aaa240424e88fd03fe101c7408f291b16024c04a81870d8a0aac15486230e2a199c3a149638aaa25fa4aecde10aa623d40a58959811a022c7c181ff11fa4564478422da5fa22fc30d888312b237844ae822d251e25e2116c6d3018a02240468029011615140a582a506321bc47c18e851e5608b437f87ad06020b340f28f7a92bb186c45f82a506320224045863f12ba15140a58d8b1d0a08a47b7495d910625646f0850d12f1256630d8883130a25644ae896f12da15144b1496d83fe1914152831912da362a4aec3190c8a3a5a4acc883130a25644c6915912b925664c2895912e612744ab496d8296258e7d1896c92b3186c4c283190de2152c4ac89630db61b4c4bf93170dc5256630d89850a961b6c18c86d30de212744ac863f0dc52566047808d011618ec365853b12b11276047808d236e022401580190ca212726efc64d23ad261630d8883130a15342aa8ddf054a07fc322853f06324d1c6c54ddf8c36220c4c285550a9a14fc3808959854a0c6437889630db61b4c047808d0c76163c9928957212a12ec4ac49858a7e1c0415286db06321b4c378808f011a25bc4ae855112f212ec0a58dcd131a46dc31d89850b1e192c84a4dcd854a0c643228f98933f1fdc26c499b8caa1c0a4cbc8572101220e2a4861b06321b4c37888bf1106267c36d86e110ae20cc31f86490c8a192c4cd91d7132d267e2a486d3260223ee41988570dcd22ce2d2867d0c79220e047808d236e152418c86d30de202240458883116623ec8408857106618fc32287031f0a3e0c1168e8491f7023c04691b711fa07fc80748b3811e02348db83190da61bc4459930111fa219c41981ff1052215c37086b70d76188c99388e38cc6238619187089167031401481e5011e02348db83190da61bc4045908110ae20cc31f8645262e17e438189a11f0a07447bd48838a920c6436986f1110620cc42b90811165220e047808d236e1914463461b917e2344441861a91b7052c180461b91b6152c18d82a50db61bc430d48dd86363a3a30dc6d3011e02343708857106618fc46c88dd0efa163c31d88e30c36187480448dd811e022c25c84bb24762372441c50d1106068c47048bfa5fa0bdc6ef88bf1b9a23ec468899f06361b6c378897d1d5a236c6f088dd0a8a4d02756c31b1d2f152c747c6db0de24d024bfc65712fd1276226844b093a0eaa4cfc6db133e236c2ab88d8933f14fc4cf88830242136c25d81a326393a1e08e933c91f702240468e8704e20d3c7478e971d5a1bc447d864706363dc42a5854511e6378447a4f718da620cc7b6c83d0d1e3dae33187089d2f3a1c062802903ca0d3c36d86f10da63b3c31f865f06363a5c7b68de10dc63c9e2a289589d9f022404682429d7702240468ead8cba090a747c089011a3a3c1214e979d9e4bc417e8eba9d1f3a0c32f89669d0f0224046823c9d07022404682932661373645f88d301120234121865f120d22fe17b8ddf117e23ac73588b50db61b4c047808d0642373448785492102215c41986ed122a46dc48881c125e939ae047808d0c8a192c48a91b71221373636d8dcd1216378e2a68fa29b9b37343818555120d37362a286ef064218fc9a0497b88be257e33788090e91230e0b18e50917f257c73588bf11863b3c7b685571179230e74180c500520794044808d118625ec6e681631d2d3736044808d03e2058c6d4497b81724772461c21f018a02e40448019011a022c7408f77046207c47c08f871bc60a743038078917f39ac4af92fd05ee377c45f897b063202340458dcd0382230a6e6c8fb0db60a94923497b8052006406281e5017202340458e83038223ec8568e8712f6052c6e68f769d0f153c7b68ece9d07))) (q (q (ReplayFast.packedGroup 6 0x3b127c2c06500c619dc2fa48af915e0bdc7c24f87886e1c0a7c2cf850342069444d4f85924e068c4474f7180c6018419e82b505dd22be28b8511115d3ce6032806100be3d540a18e209e5337d40f78e10934f07cc0f88faa915f1bac06580c9004a008400b8f2b115e17fc30283ab134e220c352870906b23ce24d3c06500c6017c8228fe71c4640f41e888b711de07444a448af819a02ec031806100be12d48268f571fce388c7b889a720720b3444288af00da23ba4d3c0631fce019482280c900421c14828825908c6269c7948f8c9eef004c1df4f2980c23d5c0bf808300be388c79480e1220d3dc602f8e2300c63f9c06580bb053e3ca480f81f311013dbe32e8f49a4ee0b02468c021002e234279cc347055e04ac1614f2b80c6018415682ea9e53018402f8f570286388a768c65d0b913ab60f88e449d5701940318e978b3a17ca748c06500be38840f9901c9d1f23cc9314883819a02ec44142ed80c6018419b82ec9d0b1cc43e883d3076e001c038432982f60ca2735c24b247d38ae125884a9b9b1c4c0ec4d958d961b3c0de4d8d835a239612c81d8808f011c4724d8b809646c26c3c7c70fbd33c685d83ca970f11dc1e549b78b4a18f24d9c265036608e4867864d053926b6218836d083d26a612780dd2259269e19a92ac934743ac0f249a1881619ac40487e0933b14840a8497582fe040409b496780b2061c3a4492d899a0dec368491984a2077a48bc705231a38aa480c185026d23fe2a884130ae5239607680788f531b6436d91ed222a15b413787a911ca23fc6228919122e2e1c341834501aa236c60b48ff8db61b648f691150f5215b4472833d04de24041a088ff17ba1a0c06a88db177523962aa8c17067a2eea3d4c31b23da445413786d911ca269c36d87a912ea0d144d18d6d0cfe03542b6892d11b63422496c6d90aaa3422472d1ed0db61b6488a87a912ea0d14341867d11ca155468648e5a3da445413789ab135a03542b688db1a191ea68f6911504de15b436c86db0f522f7448088ff0d062eec472833b173606844fc48e58aaa035446dc4a50b191ea63d488e50aa6155446d48e5a22a15b492f91ed0d761b4c35a83230f524ba449688e52152259a496d1ed0ada445413783450a1a0cdc3d4892d11b733c451c86db0d761ae409081a109b649a446d49938242136a496c58d094a035449681a1114d25d65ee867d17c11ea68f683230ada1b6436d86bb0d6e1be429f850d1302147c945814906021ea441789750b1a3e8c265856d2516445490a84730a2647b40c6826f1326142c47c806506e619f406a84a50841264e88a847323da09bc17191ef094a1b444c2c4730c5a0dec21049818a8a152c68b497f8d761adc29b85350292100c180932f0c4125ee428882f0c41236e8f6856d0646236c4bd88fd066a2f2c5c3854d25160524180497ba3da0c8c2b68c8517361534945833d02920c045fb48dba3da0c8c4bd8b9b067a236c5fb497ba3da0c8c2b688fd066a236c5c34975a22a198c5ee8bcb0cfa48545f084030c4125ce03181e7005203524acc857102a16d2489c5450dde0a940a590e0922319dc383490f89861b42485c04900f524261c289078b2616d247ec3370e1523e6265853524fe142a479c6470a8e23ae1c2927291d3106c22648d38b3a23e2467c2b3024e0b12465c6650b2e188245ac38f073600ca44cc04f014d221e08e82c690fb410471383d12091025603f8ebb012a01fc74188bf0dc521ee30886ea8ec738047f083d11fc51d1e40e878303ed1b8e44386ea812b01fc74180951d76183a360cfd11fca187c7f64095818a00a40f2807f1d0622fc04a8901119608ac4d3409580fe3a0c45f8089011a02548de88c5018e031446386870cca414a04ac07f1d0622fc06380c5011e023404a900f20961b0434389a10c3e414a04ac0c500fe3a0c45f80c7012a1b043434095818a00a40f2822b012a414a360c089011a46f204ac08f011a198c332809511f908ae0e88fea812b194c31c40938c061baa03fc093012a246c03f88bf11d61b6c97e874706461b8437186db0da6234c735808d0116215c42a879d045620cc37786c10dda36546c38d8d05a209440d8817f02021d8a115c91911a6031405c8089011a22d414e827b1d4208ac8004747812601fc48c88bf11d6234c97e80c5017200a43a388b48dc715142a586e28e8f09ec0f2829d1e923f54166901880ff22fc049809512361b4c47588d31cd601fc43d890f21021d1c42b887d10660224046900f04563aaa43ec6ed1bbe245243dc09312c6241a3a3c5470a821b8e4848de11215186e36985490dc501fe45f809311a623ac97e80c50172022400c802903ca22d430d81cd03a2244c3a385f9122207046fa8e9101b23ce40458f6f011e3edc489868910fa01fc0bf867712f63eea30dc8d3011202347e88e9904523e7204ac09311a623ac45f887b0a2a1bac04a89130c36025448988d3018e031405c808f011a246445a829d113209ec0e88fd9236e3f3c48a86870c3e3f7244cc9111232234c06280b9116a0a7413d81c103a23e6a30dc605122222d40e081d11f39025648788d3018e031405c86030bfe17ec45a890512320a7425a891104f607042418fb08127186c28a861b012a024c4b5855511323e8c4c0489991d2258c4db864906320a940a5854524c2) (ReplayFast.packedGroup 6 0x36f48a28db8859f44b489583bf00220d9c1b2911d059e403a165c5cf04b244b489583bf00220d9c1b2911d059e0b2c807c6e10e3a2152466cdc51b7e438480787028b9b017c2be8409119a22bc2e68ef71b893c1e3e8912b218244b400481329def0f3406680bb1e0d17362be88af119a10242e6805f00ca15f41e68e3b0a3a13bc066857d01760f3425a805f00ca46b471e45cd8b9a23342048dfb879a033405d805f1dee0f34457805f1bf614742778fbf9c8a3e1e7d187029bf722bc02f851d09de46b46fd4ef7896a37ea720c8090cdd38c62c986430b6d386637388a88b9b23342e64e038b3a170a6f6c06300be457470145cd879a17347d183cd1f0d35ee70c8e088fb71b9c1ed87db10bd173602f84091c860f34457915d1c6214741ae804509de39142e680af1c2e35e62e88702922f185c30a859d0b8d174606580bb0d42185c32e829c815f018402f8ddb02f2018c70381ad1af235ec0f780e7015e040a2e6c1a310ed040e12580550e861d24715871521f217442e68103020a075c38e904110aa1b8445440af80c6017c703824b00c2376c0bc80c900aa00840578463076a116c72381d91c821ddc3bd87150f6204046f6853302be0bec48b48cd88120f34457806300c2233477b915d0a3a13bc7df91b107a2475c7f890d71eb9475e06680bb1f9d46c6457851d09de46c28e2c51d09de46b28d8d1c5235a019403180612361471606680bb00ca018c03084b523633fdc7b190d783e2411e0a188809f7f23341e68ef708123efc1e888af0a3a13bc06680bb00ca3f3c7e14fbf919a0f34457851d09de457477b8409019a02ec7df8fcfa35a12d27d3c5910b693e6612b916c9def23342048ef7079a01948348fa31f0f22bc787cfa50a393bde20483cd115e033405d83d11dee417c783c4af1f463c168e6851c9def233471fc3cd115e4572466c409079a033405d88cd1c7e0f447908f0d1d2312bc7d18f869c7f23340328f16919b10241e688af019a02ec0328e3f1e26233425a4e8b885e397a466c06300ca3bbc78986a51dfa07cc46686e710be203c2c1853f235938fe20483cd07a2268477180631de207c44578e3f1199268606680bb095e12d4352888300c63a2c7768f0f1df6038c0f989a11d223c1a4d0c0631dda173c12c846300c23b0406680bb096a1a2406580c900aa0084011808706c6268430c861f1dee085c10f90ef1f4e05fc0ac8ed49d2310ac8d64e8b886e46b2735c1431ea538fe373885f101e15242c149b5a07e0f44823428980ca018c1e8803b1fc6407412c80e100de1ccc3cd81a5051126ae822899987a240f24b2ce6b001a0efa464c06500c63f8c74886a5208d16062c087028baf110c381448582da0584745447f8e9e04c2204c47f07aa10241e688af00ca018424285d722ba050c7ad48a58e06196c32a89648baf121423f840900c205140a1929c8b731c0c1d485818c7e195c4d589b51332164c4ac86e6890b11fc24283d50812120c1e688af1152224c373885710ba20544128581113e1474261855724d9160645385b9114219dc2c045b98db216442eb85b903e222022c0c06500c617dc2c785a50b6a190c452448588fe0f5445788a911263c1437388570f4604742c084e1239a225223fc0650812017c71e805f081201940308dd902f222bc1e6851d00c6381423f84851f323f3c6e080fd027e232412c824b1c7e1a6c70a4fcf89de472c0d18892881310247ccc1a31f9d38be1e688af0a3910261e688af0812147402f83d3079e38d427683cd11a31c0c29dc025002e195c32a83a888130f3c1e9847f090a120c45780c900be00847cc8e332362102429d81591bd114ee02f80611bae018c7018055010605fc42d8e290e0a38dc12c85cf12bd102602f8e33098a153c204853b0e06033401288d08813147c02f80631c0614cc717836308121f7c89592e121ae38da8d8c3cd0a3946a61b184089f330f344578f990a39441e0bf9106a31b032491150518a9e1c0a7ccc3cd1f323ca26d9cda31b3e058c6d94da382da05846d14f99804a005c32b85bf0751234632b864d0841232643b9104915f22bc46890510dd23e648c6851111913ca6276870291930f3406580bb00ca018c02f8025002e3ca47108fe320720eac30288c9053e3a42794c3cd019602ec031805f004a005c1e983cf1c02387c1d5860511920a7c794518d924e068444d5053a07238827ccc51711a23e62828c8d1115e414428b85111f32414c85f813f21c2456601080170255438602f8dc8a19f004c0029234a17f018402f8ddca0a7019403083d302863d924d5c6570ca226aa828c8d111360694447504d807601c41c587c50e59412e14983589e0b3f3c32b88929b7f01946df83d307aa3c126dfc06500be37041e78dbe91a314444685041825e04b4886503987a60f5481d48d19fb21ba446850198e561f2c1db500f804a005c2df83aaa0170bd4375500187a639227ecc2f70dd53f5e32e87029f9f226c24188a69193182430288b709062322795c2f31e553ef61ae922c9f770194031805f1c0a3e7e7cf81f51fad3ede47b898703a223027dac55722b13ec609f8dd49d7f050c0a28ebe9f5742fc0ef4fa7819a02ec2578fa321c93e9627787029f47033405d84b50cae12ba70cc1ef1c313e6e0a181451d913e6649f8891034e24727c6c143028a)) (q (ReplayFast.packedGroup 6 0x160644a82bf1c8e137425c86d083a71ba4251851d09de475a06fc0df07a60f4403480af079a074c23080cd0176018c03080551e123b0477689a10962061c2c586a50e763bec72e81430102385a0e9c0af0ab6037c1e983d100d20f34032806103a640f43748d75090f1474273850a876b1ba41e6861483a7033405d84af096207262c591ac81bf0f4c1e880af08c201a41e680cd0176018c030805520be3d7c7fa84af0962061c2c5814310ee385c351902a80d30f3406680bb004a005c0e48069074e13c406f81d307a63c8415084ae83a7017c1e68025002e0e9c2788dc881bf0f3400b802500d20ea42df8f29074d01a642f83cd01be074c2aa80691c6e3c821b2c8070fa101a605781c91c56037c0e9857d08c2017c0348dc50ee610ec6cf80db0b7101a671586e9015e072406f81d306ca061c2aa8461079a018c6bc83b5090e10ec2188ef11b0a360c7808f1b010e0d8c034448780c601547318e531cae10a473080870286385a1dac3cd0aaa0d940c386e91af20ed421484a301b202040c38461079a18542e584870286018c02a8e171dba07d4440448780c601547748eff1dbe050c429917d22a50ed61da8f0086cb15541e680611c6e3b120e9c0df015e072471583cd06fe01841b2848713423b140c385811cc6040e22085d680d3092c0f980e300aa385c89680692256040c1df800f03a644722c0c3cd06fe268437483b51e02174438184ed21690ed606c803500c63bc402a81f3076a3b8a243ce3f1e410d9602f846100c237146d88773085210ec0c38dc31b3e372406680bb096a017c0318db700aa220c3528dcb1b724b8489589a881bf02bc0e484611c560f3402f83d31b9216041ce80df0afa42d206fc05f0ee60d940308db1030e0154243871b01be367c22088a48e371c6c2474487890e16e23b9c081010e367c2188dc28b73017c1b280611b62061c02a919c8b0307241e98e2b00be372437483cd004a005c1d585811dc213b4468850d131d16060128017079a0eac2768e2b0392017c1e98dc90dd20dfc2418580839338ac1e6837f015e019401280171c86217c7898f170dd207242be8483216a13b445285b88393019402f8dc11e2e3b1c37480611d86061c22b80e500c63bbc1e680551db626b4896874b0ee61fb40e4848f1dc31a2430b41c98b623b8401c81f1035a072276dc51f00ca017c6e08f171d8e0184761818708ae039402a8edb1dcb1d2c405855e9db702ec03280170102021c72f8f1108620282763c06300ca3bbc125825704b23bf47818f19069e1a6c6be49ad819a019404080871cbe26b47884e9183fe41e2392c7250dcd391e03280610d96142a721c3cd1c86162c71b4e43879a033405d8e909c7f10dc71bcdf70e0538ae057855b00ca01841608e298d9e142a70bc0e303e6092c709c811220a1cac001806e9c0f06c44254dfb84a2445a6fbc0cd017610e429d84b09bdb07c48fe4dc78aaa0e9a6dec5cf11411e563b887948e77005c7179278876b092c0d682310eea025c1da873b0ef207626dac1ef1c5535f606580bb053d35de2a18f688597033405d869f085a12c2057c2cb015e35d62869158919b009400b83ab0cb60e9a42fc4f122b11d7682a92292051173625883b38cb6185a1b3c4f1025502be2e68d75119a22bc16583cd00be0d9c2e688af132235dc4c386d90dc2217c3ae88cd0da621fc16583cd019a02ec031805f22ba147444d84ef028e36d41e780af1f9e381a057c3cf076a0ecc45783cd00be173c6fd80451afa220c0578e429afb06b40bc80cd0176017c7238d7d096a1a9470d80e703de040a057c3cd00be220c6de80af1c2d36d60bc88af1322261c36c86e110ba1f641da887f079a017c02a8ded1c660f6c2e780e91c6e36f4709824b016e1ec412581790e0a38a4166834b065935de45782cb079a45742e682cb119a35dc6ba88af079a14742778db51bee256c6e386169bef017c2fc8983118237dc0e088df1c5f19643814db5915e0f3416580650b9a23346bb8d751322033405d806300be0f3c6da84b5131e381c373885d0e4638fc2ce88c10bee198c6fd81ef0d2136d61e6851d09de472c4ad4d779aea22bc1e6805f06cf0d9c28e84ef1c6a0f3c7df48cd9c5e233416584ef1aee17344578db512b6472c032805f1c7a38fe1e686169b6b019402f83cd1c7a36d44ad8dc78cb6245a6dac4ef133535de71f82ca86cf0f348ae42cb86ce0b2c032805f1b8223362e68d7486cf0b2c032856d1e290b2e1e680cd01760b2c1e983d106ce3c847868f230b123a421b3c2cb07a217341e6836713420f4c4664d75913601b446048cd9dc6018c77881f111810d9e16583d107a6018c0308055004a005c1b38f1f1de63b1c78582a1028610a477280e122a621dc90a8f1d007206b4396918d06c63b6c080871486cf018c03085670b123b147788ee3231a3b640708f8d0202454c167d0ff10850b2e1658515115d0b2e2e6805f1b8e017c1e684f7059614342c2858911990b2e02f8d7700c636dc0308db11aea0f3402a887f13223bdc6e290e108aa0d9c07482cb1b960b3c2e58dbd1b72017c0318db7118207bc6da4dbd8d361852167c87f059e261a1b3c06100be05e46d842cf80be36ec1b28d7700c636dc0308db11aea015416582cf1b960a8c99d436580be018c6db80cb0176096412b824b1b96) (q (ReplayFast.packedGroup 6 0x1a407e83cd11021c5442180e1006e018c860873102da01bc74e81f11d25220601e83d307a201a40648021110215440ac81611f21220e3d184d8910300f41e883d300d202ec00b80a102da3ac243ec05f1b45217e4438068900f37dc06680bb087612bc3b9c0df0e051cee35087028e2b009400b84410e7516e60bc80fd0265139e0c381328813416c1ea906887671c0c350829c8337066c89742cf8afa10220cdc0fd059d00f61d9803d00d2051407080c90176019403180610042005c0b6816103363fdc7b18eb51f2a05e404f8157043e0bec27382371f8640548a981ad04a24592273c0210192055c17d806100ca3d8c0318ff7205e16e489781f322da1cac82b878525a64a9c80a419b80d205b401e814501c201941e680bb00c6018402a801707aa139c38a8f551e8239dc7ad8f650142027c22086e90862087c6bc8f611e9616e40438453225e07cc395873310221e6c0cd82848e2b00840648069007a0f54273815902da01941e680bb00c6005c38a8e9b1fde028422187730e051c5603480fd0192008401e83d509ce05640b6814500ca0f3438a8ea91d5e3adc37487731af23a94167912e8ee7009400b85510e7713b41d347158176005c050809f0cbe032401090e502b116e603280210496095c128902325a6400a273c16100ca02ec00b84851f1e040c05043b380d20f3406680c90176019401083b3095e12d427385b90aa2056424245b980ca46b40b68eb689cf033405d83cd1f46474c25744bd83e23eba240c58b09790ece064802100ca01a4240848502b215340b68ea9079a1c0c75b85890dd20eca240c0bb002e02842aa83cd097900f6034803d00be019406480bb002e05b40b08dad1bd6028404f9227215100f602f806500c23764034817901fa04fc09987570f361d441e6803d1c7605b42408dac881315fc204448181d2017c03280611bb205e407e813f02661d5c3cd90c100c6381405d8055002e027c10f85b91c1a139c11b84830902385443f824b016d16e602f806500c237640bc80fd027e04cc3a8912700c63814064802104a206c489e82fb02ae05846f5403d80be019406680bb095e12d434485b9007a010c6d6843b1c5916e602f806500c2376407e80631c0a01540b68dad087638b421784e71c7238341af82ca89cf02ec00b809f043e018c032805f1c0a08dc6fc8e1503de092c0738286859702140d8871481bf009400b85531b8d02be42e86e080d301a406f82cb015e38ac1e684e71f46017c2dc8dc889cf033405d84af0dd2139c28e84878aae0ed626184f4815f037c034806500be02bc7108e1f079e388a057c06901be1cec1da82cb015e156c1e6806500c21ba4243473b80ca017c71e871b9c6a0f3c72244bd8e361c0a165c4bd05951c6e06680bb087e1cec25844bd8e361464057855b00d2037c25e8703079a0eca38dc0af0ab601a406f84bd0e060f3402f91591b9214541d944bd8042005c2c5855302560ed21ebc06100be375c1e78dda876b017c6df8dc487671c041eb858c8597037c02f8d751b910a261e6806100be375c1e78ddb1bba162c37482ca81bf0f34032806301be0ecc1ea82891fc63bbc7fb8ff90dd212f4165c3d70e050a2616583b5051217362c58702851303341da80bb079a12d434482cb076600ec06f8069015e019402a80e102fa17344da88c91e72220c352806f20920a24395846504b221fc40845cd82fa038406680bb096a12bc032806100aa16e47618f1702863b1c44186a51e323bf423281f300de1cac96c88111e22020474545b99f4a45621dac3b307aa037c0328fc303e20ed226ec2cd107112f6010801709de04aa1dac06100ca411c7b142cb87660f5406f83cd05960ed40328f131e2e1ba41eb42cb876600ec1ea80df00d202bc1e680cd019602ec032806100aa008c4d589b51eaa1a7c16581870962410c32f8651087e117407082171d52401c1288775044a0a7480e43b581be019403083b51eca050c032888103e23f121dac0af079a1ba41da83d7819a02ec34f85cc876b1c042ad806500c2163424340978462025a1d9c0df00d202bc1d983b500ca416422b80611eb6050c25e43b580ca41640308f5b0afe050c44d43b380d2037c03280611eb6050c23e903b20b60f5c37487d91152074e42e86e681bf01a403083d103a639ac1da83d307a201a438d83b501be128c2aa83d100d20ecc0a181d287670f340308f5f0dd20ecc38143b583a60f4c1e88069079a01841da84dd02863d747af84e7819a02ec27384b4876b018473541d381be0f4c1e880af08c201a41e680cd01760194031805f00aa074c0c383b5135626d47f085b9096a220c352887d2036173c07181f312ca385a2dcc46109790ed605783cd00d20f441e980df03a6061c23083b50b72128c38dcd751e1116e632b84dd0b72417c3748f0e8b7321dc032806300aa139c7fa8e1720561a742fa8dbd20c5139e37491c489bb3c244d08f0c876b02bc1e6806907a20f4c06f81d308c2033405d84bd096a3c2403483d107a6033405d83cd015e118406f81d3097a12d482f855b09ce0ed225ec1870afa145428688a9112a1b9c42b87a309ba12f425d85818266157c405875889cf391c032806300c2142c2f984e70dd2160439288a883a7156c06680bb00c23d4c7ae8ec11ebe1ba445481d3096a1b9c42b87a30a1a) (ReplayFast.packedGroup 6 0xe5c4694e93831604440ac4e8b866a1c2a742c92d084d39e62c88647265939de41e868c9ceb03dc14f4e43899e04e42854e3f82421b9271dc0230196087271cc3a10b8d38de24f8607072e1002719c059223d38b693e85b69c5719046b54e198346286a70bc2690d5924de01e89368c4f1b543134e0d84d21aa2702c1b304ca08726fcc1a51945189e37686430b26189a3c3cd730c8e35a20c0c1810f0d37de0728e849bd703ac94f4de580b64b5a438c187246510260728870851311f420440978ca60a2201fc03f012d0b2e02d82ca933b060c4ce49098c862422474c55111d1376e01c92d49baf118c96f4dd181ee4b426e7c65722b50816129820490d303a4434486581ce2192431c45b10c5214e02e88529af306d46bc453b84be14ea6e6c18f135112762aa849c919719044654dcb84da4ae26e3c1112431371632a92529b8703cc8ef4dc18c9e499a0e3c5df038d14c60c785309b7f01348d54dbd8c5e434a6dbc265212136d62e788769b6309c41ab4dad8bf613f42f74da3866e1c226d0c83d0d1d36160e0864b2525360e12f81ea8e8b1d14000800d245535e616b81e8936b204448cc00d076d239632385b491a3167c32785c2919b4afc31b48a58d264b04373489fa1fe01c2449c2af0621220e07880a4910308848c8487d88e609a4318868690ef433c6e6485f83622462403c57525151dce18d92948ebb1d743b986471a051dce686875d8c82190c682474d96a21924698440987a6102239ec0f3053d1c6e1c28ab08e2b0fec023460d835a095c0eb45d781da48922e8c18f251116fe2d480328b0317845c344bd9f3e07cc25e453b8bc607aa243c1112265120632885ab083218d2167c2990cb20a7a144c213047d071e36590eb0337097c0f34141809e027a06fc6d90b22256437040698b9e239201ec0df00c2050401e8069079a0a241e883d3038e066c2408f87059d12060308551231a120421b8e7502c63cba240c061059f05b473c419b838e0f341678715087a066a167c3cd07a2018406680bb059e12d440391ad1ebd0b3e2eb819a838f0f340a280e107a600dc03080cd0176018c0128017095e066c7a183a90b623cec0f881ad22a61cb43b8816d038e468473c4289828201a4030805f051205b46d0428980be050403080df10be00f41e682890336376c38a90bf059e1ba46bc8dd300be01840318dd11b9e07bc460428980be01841e680cd017612d4257843d235a377206fc141007a01a41e680df05120f442c580610e0612046fb816d1ce90a2606f814110be00f42e683cd1bee0a2206fc14110be00f41e6819b01be42fc37489b5007a05043b9819a87af0ab416240df879a00f40a0819b00c2217c034803707a63d9c374806100c63d0c06f8025002e3cec0f881ad1af23d34071824b0e0614ec2df83a90c1a110c2e58e7903b21cf404b419b80c20f5c1e883d31eb905063ae885f007a16041e883d30e9a121c82f86e9079a018c7f88069028205e40cd871b204e41742e885850e051d7642f803d0b020f441e9874d090e417c3748069028204741e6851d0986220427a448780d216040a08877007a0f443a680fd10be04741e680cd0176018c3ae84b5095e121c28e86e9115e3fd40c3846101c2066c882902b04b21a7483147d98aae13d23aec0690b02050401e83d10e9a03f442f83cd0196018c2be858902f2038438d8ff3033622943ae471b8afa01a42c08141007a0f4407e846109ce14343ac8515112a202c454855f11061b9a2c0c069027e1d3442f803d00d20f342c087d90a3a22bc38d855b1c8d1f6608e80c90176017c0108017098613d42ab854f02b202846d1471b879a017c37485110e3622547d185c1113e0e1471a45818b02145445445818e9a01a407e803d0a1a225437388570f461f641e78455114215f402f88970ace38cc0c385808fb31b9c42e87d907b6143444a8893070a227c3edc65b21111d3642f806906fe360c43e86e9027e22a43ed885f10fa1ba4034813f02f203f41e68037119a147426a812582661d443a68124919b01a442f887d027e15f446683cd01be1ba46c288d10c2d36161ce8892919b0384034885f10fa1ba409f88a902f20f341bf80fd004a005c1d588950b7a04cc3a9876d03520d240b782f90dce0ab442b86d10f4612e426c48a18a8612ec26c487d9b060dfc03480fd079a04fc0bc88a10afa21f428e8e1909aa217409987d90ea21d341ed8037024921f6450857d00d204fc1e6806500c2009400b88af0ab6144428583a7119a132c8c68703086e1c54440887c914301a409f889b0a2a01a409f889b079a009400b88a90a1a0eac4508d849107215c2a184bb1105228636c8eab114136161e68069027e22a42868895004a005c1d580df06fe1b8442b87a300ca01842b68eab0a1623e425c88970a8613626c1c069027e21dc16780e902f200f422a83d301fa0474064805f026644143ac87530fda1db424781a90d1205841a482771afa379490e82c49aeb06b46da49b58a7616fc30b4773879a1dca4d6c77703b126ae3748616935314cc0ac49a182f2039c88249658b1642a2464c58b09691d760bc80fd0eba1d4c3b681a902da0d2475991551d4522962be817901c2032c05d8017100e1d743a990c10eda1cc40d4915306920284251829f1f591d7627392170eba4182440c03d07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4cb62d083950b8134362a18d0c9ba7051409f8dd2a6531d7c3965323994a151c654532188ce12ba952c5a30b850a361218245051a08727d8c2ad254908ce0ff82329d7f159c9454dbb9d7e3ec46dd44c7872a131c27a531d8ce618da97cc08f25f14c6e0ca8310a62f02e40628298a62b097410c531189961b42982c0d326094c3e12e8214a1bf02f486f5109819e4422982c0c105314c0615782c2a5f30db401952f185260912832c45d20c94ba6133821ca5cb187c10352df86f2107a96bc6cb0b8d4b5618e8fc4a5a3269c55e52cd84d6079a94ec475079544fe15686d0a0e31abc96686a8856f0adc368506b85721b4278ac6af1e2a44fa6fac36b0571269e94e8df5134e3e72800d06b200241c215cc2b1056600ca15bc2b705714ab627d86d09d4b1b4c752529da55a4a72966c46d095d0ae615c8032a59311ac25748b7807a22da960c26d03cd4afe16382c5055a0be295cc8cf058a0ac401952ad83ea07bc70052a79c4a40840f98feaa53f133c15c86d085cf1b3c173529d9faa269c708474580ba1d1294ac13b0a150436086810f0da14a1e46088f70456261a6cdcd9b24f549f6131829ea38f0cc48e352798976150c7fa5275807a235a939c5930c4149b619a830e91c7238c1a652678daa3ada931c56d1221497e8739314a4a70cd48f64ff59fea219a927c2f706a9492e19f84a58cf61c2224ac4a5092a0352924c50b078a1472923c7e30815490e36885bf8b4e16fa91ac6db245948ce1c884f4a45b164c3218f28a44f074c2db52258c864b328d8c6012361133626692a4a447192c3218b74a43319dc48886a923861a9a0e9c81903a547f62bc8706844f0be416042238c961b54111883310ce3b7441e88290d1e08848d54223844620f440a882b262a089c8d5508da11a1b9a8efc0eb0d16093c87751dd8cc6188a8ebc4a90d59474e325864316a142368469314a0c71e8c83151c585f242f28d8c3c50be9439e40e88150f7e20f41a688e30d1d38b640b92ce96d3439c450422f85021a3a111c5930d1e088c1178e2d23552d9e5b386410c8a190c5b451ab8b26188a8d0d2e51ec5463637690b9120d45b63c8881ca2cb151c2a08cb48f7b1ef41a64f6d84fa4b144198e8f86463db273bc4831d1d23ce4798e76a2b7140c2fb515990a2164c99451458b2e1b74332914183a21752742c4790e15104e2bb84130a7112862398e848927124c250512f867e1c24134925089bf44bc26f4f0189ee1c1a681cf011a0544be3fa8819120d447e36a8edca22f43742c150e184da268a47dc6d311f51ef639187bca1bf03442574dad8b3a36b286ec663201d435e14088a48fff4c443ff50d3901e160a85fc6e9217942d68308d76a1234b04349506389b6418608e82c4a0bb1334368505b855e0bdc160505984fa210282bc2f30f6d3fd63fd8524908b3fd46c58e08901f203c42250558ab64c3a824c55b20521882823c27d0d1d410e1bf8f129077207c41d503d84fa09ec5554f95866a3e5281dc471084140562ce9014a053198c38350278bde1f0e13681e48e231c443e1838aa04716742e25015878a17ba778c6551de1403e2ad8706a00f19542e45003897620da7fcc01d00620e9a7fbc59d0da13fce92486e08e9b1d34320864516a53fc636d86d917853fbe13d927a9f9f09ec1194fc584f20d327e1cd3d097634827dfc089011e02e40639304912300f44484faf85760c3a791c4711e453eb62cb86650c450c4e1888313011a0aea15ec08b011a0c4a15dc2bb057a00ca7cac313011a3e527d2c0d301820a72762c33506a91136762844c9f47113407884b49f3f097410b4f95866a437418982690e1136f61878dbd0da13e461b68420968b2d143228641168d2d667c88d490c8a2d627c8c6410c922d5a5b9cb730c8a19045bb4f8f8b4616746784f2f8c8219145b048d38cb6234a15ac2b5067a0c426b3c2b5067a0c3a686c6ef1e5d2dce6b9864916e92d165a28d0c884b0db42124b458c922d125b3cb730c92191c5b34b739ace192c5b94f8d809a3e1e077809e9ed315242a28d3c9ecf21648744f63862a0c4413382169ec3195c8e64f5d8caa16742fc85c099ff152467f4cf98a9233e27adc54918c93c2632a8f089ea719649274d138a8a152468947218e421b827a6c6432592241a7a1c64b1065267e1c28907133e206a7a0c15906293cee36e90de9e73168c2e344d9870a1362797c4bb1e253ca60e0908e9e4711cc3834ef79dee206a78fc81f10a93c762c886d9211d3c6e36e871c9e33215c87449a58b92170c1d089a49e2b45043574f138dae4be2788c4a30b193c3e2ff86ea9e17127c30086a69e1318143534f018c863c02781c2b5065e0c42681cd030c962d12780c645168133b62a5854919d93bfe138823e9dfb07bc1a64efb81e2028277bc7f709c13bce191870c9de316742fc85c29ddf134c0aa85369ddb119c2104ee9867a1c2a771d27509c13b861b9846f08413b7e01e893e9dbb1bb42c986431db742e42db497b8dda164c321897a9d8f06940d08a509d8b109c233844e92a700f44a9491d807a24724a5c03d12953b0e12e821c9d8303d403c4eb78c8e23ea250c4a101a93ad626680329d63190c9214eaf86f6109a754c7cf0d553a9637685970db2403a751c59d0bed3a763fb881a9d371fec0a5924091971b6492588ca91a7) (ReplayFast.packedGroup 6 0x40be20d923aa05b15342b58536a04b09b40f54fdd8a9e201a7ddc45309193ede27c84009f0b371c28542d185a20b540c281329ee31c1c2ba8f4f88e2107a7a5c5a50be13cae17887b69e531514792c31b10653b7e17891fa853320bc14c47ab8f56149275ec6d522b13aae07591809c8f1f5400a4e378a064b9a70dc05722bd385687284209b9f43ac0f448ad811a022411e88ac9b9b03d402f819523052646046826501a918d622d8363076d086610c8215037618d24c7c1111b99262e0c38136930f03c4233842f0142007c20f4983828a050c75e49778b3e18da49fc6750d51249e33a863691e7120c32388f2921b038c03948f78b4a073246fc6310841230615282d091370f4482f487f80ca0184346c4cb0aea142a13fc54b268109d670085cf1c410156460805512ed037e97f86e080ab09d44c386d90dbe037c02a889b124e1b8442a879d04fe09c434d868d11ee3edc4ad91c512191a3636c86e110c21efc346427f81be09fc46f86590d5600f449f887f01bd256e152832505a1237e01e893f01be0154303898304fe09d44c386d90dc2215c3318659114a19d44c5489b81be015444d866304fe0a4c32c8275130e00f449f860713061b6433a898b131222964158299853246aa44dc27f01be00f449f8f5310ff127c4ad429983fa08fa13fc275130e00f449f80df00aa181c4c185910db2237c3258f2880ab09d44c386d9131200f449f80df00aa0a64149827e8533037c40a803d127e09d44c3806500be237c6c289831c6e256a02ac0df007a24fc06580bb00aa0a6413fcdcf12b5015613a89870db21b8443087bf10ba209449380df10fe018c030805f00aa226c33186751316165c2ea85d31f6e073c7b8890d062e0ab417783230e0a0d3413f81f31c9205f4230919c9137037c32c8275130e1b6436f86e110c21efc49380630d5209c434682f9250d1a367b88709121a0c8c9b042838cb20a4c354427581be00f449f86011f09037e70d88a500ca018c06f8991115e156c72385f281bf3aac47b803d127e386c4c78e151306191c06f866300ca017c36d86e110ba1c8c347868d08fa10041bf889b259609d41414eab931e38544c180df0cc6018c0308f2b055a264475582ea9c3738544c188a501be198c4c7803d127e180c4c88e1b263a23da755c2f1254a249a70dc98f114a00f449f8603132238544c1864701be198c36d86e110ae217440a87230d1e226c13a8e1b050709c40f78fba84eb263c06f86630c8e1b6c370885d0e461a343478283007a22942e5887f08aa09d41ae90a3077138ee3f4848a84eb09d414186db0dc221543ce8857102a191c96585b5037e070c0f786c50b2a410416a4e1b9c6219f44c54e15914a38542fe8ede9c2b3aac452c8a512ef264401e8517127d22964c7898701be033406586870cc61b6401e86e1127e217439188a5124e0a04347863f0c8e256c4c1839711c3167c2e348a581be03340658687130e1b64370885d104a198c42b82ed1f6e17542c889830c9e21543ce88f70d8a0b442cc86c30bb21ff401e861906461c0c29f870b0ab615d44bb852308b60edc3e681058fba102a06fcf4b01be04144c386d90dc221543ce8da311ee3edc47082d1054a243419a870885a714a438141cd8ca6495a082c98f007a24fc03180650bea17f44c186470da6037c43f805f00aa17dc6d1858f0d9a169447b870913161b6c19183350dda1b848478f4d121a38ec42b885d10aa070c15287230f3a0b04168877d05a60d3c0f781cd1e4a0d8408288a50d1e0b2c0bc80e923c5037e031806501be3a8c4c185f5131e00f449f860313224d949af88f681bf263c49382810176032c14f887f130e40dc06f8e1b1322183c30a86d90b621b8442e87231c29037e06f8f4b9322386e80788ae81bf261c4c780bb01960a7c031892705023f74332898b131e249c4c3803d127e02ec065829f050240dc06f89830b3e193c1f985c69c2b00f4140903700ca018402f8055039e386c70a8f4b20660fe41f98669205e40940728179028600ec8764e1b807a40dc030805f0b9e1a447a78e1b07e60394816814306ba413281bc06500c640dc81885cf1fb5037e36f806500be16c432380df0c1e435c1bf847d08014d9605d80cb053e0b2436f806300be4d8e17c89a6a6bf0194031806126be17dc36682ef06461b9c4308f711b461efc486892705024d8618b834ca6bf198c98ed2a5124e0bb617882eca54b191c3738281258537ae1278dea8b7304fc2dc50658ab64192939c64d263949ae32192728827154420951ab8c8646aa689c54b1a25241e3218906a45f196c935403f81ba00fa474c65111d137461f28dd09d7f153475f522b8cba4a92820c059208123d637688f4a233016488c512582f648ba783c1912249112602c8f06888f11243808446a253173c970912903b91dee1ea803b00e100163bd873100de00140ec4df7828637dc1e990c110860044001922aa6bb020c8834f438daa3d0a979c6d525e54d6e2b6858ca69b15349a650cd80a24334095525ba4b61c1a9acc04900f14d5e3428708a12342443705355850242629a9c9110cee1e842fc91c30d51486690c87a0a6a301441d3524d8cf249329a7c33b067203529a6c56b0b194d2e68786411a214d261228243051608729a3c04b00f54d1631b933d9b6e17da998c3250699)) (q (ReplayFast.packedGroup 6 0xa62170c58f23b907ee13d81c1210248b442b881503f50b4e17b804483a727142268a57008a380c52882f114320bcc52c92bf113a01541698a3d03a6198c95242d3855a243c46781290b7d074e0e980451c0629444e282d305e228640e089dd244e4e1436a82e114aa24245158a35078a1e0426585750aa2201c38784870a151e062268a571c06294436a9385244e271416981c113ba011417982f114320b8452a86ed14b2291c2a184e9863e3ada170c2ad0b4a18dc10992312622281c2018a470de20c5c2a18e9b10cd074e02282f303a62962169ce0314a22714022938505e60bc452c8a19211a113452b82811c0629449c285cb03a607ee2dd85b70d6e1b8442e87810e4607ec0fb868f0d2603943bd825908b21cac3e08670820f17dc27b84a105c21b42022d2270e0601142ab8a34808b380c5289385008a2964375860314560b4c2ed867d14aa489c38184e9055e1b3c29f85e1020e28f44cf84bb148e15d44aec53d2442142a274c53f0da20b0c25c84e9133e28f2169c95d0e0e4e1c384870705a60ab427b86d085a709ac0f281b50581041e9138403020e0b4c38384fd1c2a169431b90370bed385620182d30e0e13f438481071e46489c05784a10bee169c70a8eae932f070471844a184d6268a169c04514b21bac3018a2b244e380c52886630cfa2954935882d102e242451e91cd1469041e0228a590dd60ab4083867d0bb64c442504107a6ee286479192270e121c1c19e8a07062e041c0578fb105a6109a057c3790a5e109a022c045015d0d860868032820f1bc42d282ad0da2489c33e9231270a380c52886d50e0e156c2978a47121e4a1c51e4045a44e011452a867d2462169431b8e0314a24e1436a810714321c1c38187090a520cd45238a07132e0b2e3778f28820f1b6c0fe86e110ae1e9483c90bd140d011685e8045015f47ec4f940459dba2774503938b1c0629442c986ed0c32113452b9227270a1b542e580af1032241c2db804505820b1c158811d020e286438193490a7e024402686ff23821da40b9814b0a9e291a083c2a50db60c94370885710aa21843d2877d0f3a1efc83c8dd306c2256c9bc82490362041c14082ca815f1b6c057538ba17a0c6c5034edd8642380c52886d527264e2c76e53938a7e489c38145d1a476174429a5227a44e28d432f89dd0ca229542268a57270a380c52889c5038209ec718881d0f2208cc5038ec50642439c50c4233863208ca92fd2e7042d489e51a865f13ba194452a844d14ae4e147018a51244e296417b89c5143240f40e0831d24bd489e7018a51146a194452a85930cbe27749c2938b244d4e4636885f726a743ac9a9538f8de24e3618d9340a71319f42f751a7803a469a9a9c26b05c2079271bc04d014d113644e805526a64e241bf8e370b4a16a42d386cb1222380c528889d00aa18045158385146a28f432b85570fb215d4226804d024e00ca9c4ce370b4a29547018a51120e206442e93890dce29629c4c055113a4e229c5c1c1138938de44e80551c6e29649c4c5ff26a74d4c90c4e379c6e4d4e32b8a349c6f380c528867726a627744e2936314aa249c4888e37206e4e1e27e85f69c6f1e84493826726a619dc488833d268a38dc10a53638382074c7185353946a015444e8659243227142ff86010f4224440ca867726a6295437693870f9e1aac25380d500fa4d3c135834326c54e1e32c87a1064619dc48893851c06294436a846b0aee1aac7a98a4704e2286418f854521314d4e32c9352a70b380c528889d00aa18fc32586430c8e277451a8a5514ae16949a9c67d26ce249c48887a1082a065495887cf1005380e51a93530cb6380a9c1d13927030ac4160537f85364df632e8e02a6f719742e14dad9b5a1c1a9a9c5fb0bfa4d4c7828a34a6f30ab415789f3140e4cc618b9330a6a7196c51a45f98cee17e432a93530d4d4dde19b8354a6eb19f438353738af61c2a98dc47908e248c27d0c18f263537f633e85f09bb3132c96f48c183a223026bdcdd91af637f26eccdd903e607c47d94dd99f4207d47ed479580ae016402e8dd8838b038c12481af007208840fa82850f2a07129b8c6e907e645729b7c05701c6092405b5151a2b207d48a8536d8e0e470c384536b8a9a05626c3c35f0816361c1c552738b4a49ca43ec69b10f94da632d85c8a40f128c90353678ce648c273fc16d02c239fa6dac4631b694d960bd80e90e953a167428686a6c309a410e535f8dba07444ad4729a0f20c94394531da69e1c2a97fc6d70a9620ca744c16102da3a2276bced71cbd3b367668e52a597007c03c4ed582c63b5276bc1631dad3b360b18ecca50f052c93c494d8c3e2532333c66701a9456601c9158a4af00e403847998ede1e62905c1f30009478e87581e682030404099519da5ce08528c1c18d0616484a78bcf2107a63c5a8c0c1b30bc6079a8afd2e721a145468a88284a217093488549b393661c0a796c17b1e5945660fa806ea1e300d403850ed8c92191c59950a3817a03442584f9188ce3e4282fc01b20bd374e15283009b73063c0ab49839306374c6dc4e81810a020c740505f805e0ea2826c13f1cb141060428249044243c281dc0f5241540de0d9826503c940ce0068013109526b61f9887492ef0db481d47198c9e25da165c2cb13590b5632c823e85a30b5416880590e31) (q (ReplayFast.packedGroup 6 0x3eae004800b1f55431634580eb048e09ac1338e531caa4f2c7288dfb218a4f6aa07c0851aeb35d47284975848e097c1308e531cb606c416681df0eaa25d2863ce6901a602fc22c846308ca117c7318e5f1cca39841e483c5218e169493988cd0ace12d2863c575218d50364398e66a81705e40bd94099c9a0b9472d54078e0a399287ec0f71cc6115422b93fd1cbd3e6687e80729c1703cc6cf80f71cc6035c05f8e0b1ca6501c7cc81e6a80f035c0798d9f01ee398c7058e53017e502472f940703cd50260798d9f01ee398c06b8df6a80f035c0798d9f01ee398c7058e53280b06d40db8f369f33115422b8e5f1ce63992705c085028605e412881f110de3e6422b84591cb6382c73254038286500609e8e4c86e30924110915106e244f29ffc5e31ccd4ff62848e64a287115c8a153fb87da399a9fcc00f03b14fde00c808f01723984733807907fa398c1f693cf1cbd4fd602f80f301a94fce1e985891cc54fc60bd824d10214fbe72782fb02ad4fb60428253225945de12582511cae45dc72a53eb87ca399a9f4c1f11cb20b7c72953e7a2b239429f2ce5905be39329e7ceed279d4f360bc93cca79f03a402e8453010e47dc72b918127c64f3c89653e3a25618d28c0c2470492092c1278e551ca646047344eed879e397402583cd00f51e26125845500ba03ac060847908e63994730808702fa15fc40887e51cce1e241e790a51cb91e2622a848a8ae7395c0fa80eb049e1a2c97682870a77088472a41e18366090c329865f0e0206d418a823d03c2078c018802d00c6056429d8e6301ee3bb42b986668a7706cc121865d0cbe087c72a85cb05f606ac22a853b1cd209543c483cd079e469c72e453b836608f40f1853b1ccd4f861a78e588f1344f43c493dfa2560ef29eec1b5058937362308dcd1cc9370e02f917122e6394c6e18e5481cb039403953db844207bc14353d985be39623e0c3d30f814f5e36782c4a7ab40dc9e9c2db1cb1381e0428e06a7a3395494d8e4ea79f05f40bc8e65279b13fc72653cb83de39429e4c0eb04b207cc9e3c3d31b693e462148f909b9b116c22a8e611cc6023c6e653c5885239724c7c17902ee39344c78e4e8f8311549e287c10fca3aaa9e2c24f0d16115433753c383ea39429e0c4ff1cc94efe0bb8dc71c9d382e3828e689b87399c87183ed1cbe486c72e80f3010a096402d85cf08c60d7472c8dc31cb601f41e683fd0772382c73153bd8b9e0d7423183be922f17f432e891687c30f842c053b98dda4ee29ddca370342319a79bc4f90da139ce28190ea9cdb39b411482211ce539b673682251e6d4ee637786f1185d4ede7358e1ea76b050c09a53b38bee184a9d8c56f23fd3eee2328810820b3eec30f81050fcd4ace9768242885f10bc7704f4b84aa4aca339c6731e954ebe8828449275b00441db4fb99f723fac0f88e24861f0c540c6830e8a57063c295815aa75740ec6bd53a981e210f496453a5a74a4e8a9d3c6cd057e0ac4159837d00a600ca9d2c1a303422aaa9d1c9c5034a26fa9d0c11702ad4e7e07a9358a73b192c84c539b85ee313a989c3d3079e38d2871c0f300f9380e3268ddf0cea380c38386a70ab616244574f27862e0a94192931293271bc4376891492f312ec4c9496fa102438c83c49638caa4a3a4abc9791bc2152c2a4895712c625ba4bcc5490a8a3c9c4b18978a6cb1ea49a052c58ab623f28d1c089011a1e2a785c6571e153d4606280c3068e1e824bdc6d512f526de047808d136d17be36685ee9daf19249624ecba26241e26f9c1431ea1230e4618eca9b5717343574da99be20252242c4851dad36966d48df31b4a08846d54df3844a08a46f9517989e20eaa705c7d526c937c6046808b2345214e4299179133936a66d48df10462382a9c4c5a52711269632d89a48b83196c2e053998a92152c60e523b805e134491d8db90a694e5e2a48c70983715142a58c1aa72b15142a48c2898fb15242a28c7c86270c4c1078fae862700cc0aa8312a727023404791b6812f084c04b938b84864e1607780a0a6f31bb43209340a68b15d438348418da62102952c3210a9220ca943c6470d1d489e741807ea3bb03f427341db835a07c40ed518d8e4e209a8bed17d0c6945b621780f108ce12c28a0c1952561423600981d8887710ec91c4ff381ca1dea7e2c64323193ca62bc91fe9e4b166c1684f098f3a219a77fc4a90d5d3b762f885f7078a185a74dc6dd2281380e32686751c061a9a70ac6050caa3c24701d36d0d5136f62cb86651fe5291e18685311b7911362d281fb8cfa18da0e9c317064a41e41a681fd1dfd01167018a5103f619f452a86ed0cc6074c2268a57138a011491393850daa1c0c29f82f714320a04347883d063e20ca0fdc44d14ae380c52889c5244e4e143848707064607ec4ee81c104f6291c19a8a19063a3f143dc87030a7e4bca523c9c513ba07045038a4714aa08cc8b68e30948f16949a2863711ef140c8af41fb8e120c8c2268a571c0629444e29227270a1b540fd8a1905021c0c29f82d3140e23dc52a86ed0f030c7c84c42d38de20c5c84c41fb85a6074e0e989f3089a295c7018a51138a011491393850daa172c52c82f90db642040fd870310ae21744ee853f0f021c2419a8a07133f1bc479247818e46113452b9227270a380c52886630cfa1a3c52a829984e2) (ReplayFast.packedGroup 6 0x394c13184e4815f4f3c7308471011e01ac0578e5701e645c434d8e5309cb173c73440af8b9602bc72881ef1ca601f403d80bf282502be9e68e51230209c434485cb279e398422a80e900ba017c3a084e51caa02bc73485cf25da394a057c0bf08e21a5431880af25ce091410b474188e2023c22a80e900ba01ac06a87411ca6173c73490b304d2396c72a834b20811d06035899104da395473480850442477a272c085044243ba224c449076d064ea0f8e5283171c1472d4165a1f2217a035c96503160f340b28e6301d2064c72f806b1ca603441ea8e5d1cce47cc27e85cb0bc214047328e691c9a1dac8468259001e4d7472d818d1c9d062e0b28e630316115c7328193039f13f472f418b92ca059473180e900d6394c0e7808300020024727818b031a393472d8143113e485a0e7ce6702ca398c07481931cbe01ac72980d109ca39a42f091f31cba073c12b8e5b032a50c4732877b0afe46d20e7c1931cbe139473485e102ca398c07481cf00d6394c0ba874103e6395c72c869b07d221d2272c1651cc603a40c98e5f00d6394c02d8175211a0964896872f00e2000c88281d58a0239320e7c5cb0326397c0e78d9f27f6064c72f80d1017a4b2c1e541cf8b96064c72f81651cc601ac729805b02ea03440e790a3079649fc1ad836b1cc23974043803b225a45843e386890716396473385b11355073e0358e5304ae07540e78e5b286250cc27250eba3e6399a851c1931cbe35fe1f48e6683270594731806b1ca6016c0ba84551afe39340c8818b0326396c7278e6504ae020c2bf80e910221f949ea920d1b3d3eee2bf85629b030f3c8df4d7f82ca398c22a80e91bee25969ea8d9e8ed711843b58e5e82cb059481d8d9e8f274304421476b88ca11747348d811cc105960b28e5b031a03840ca8e6503223934955943100d6394c27390c10e62454c72841659cce01ac729817501a202f40678257286a39340c581931c9e399404180e102ca1e4c72b86a512ca3eec3b581a90afa35fa7ddc06b1ca6016c0ba92d91022398423284611cd2397c1f28d8186e616024b2c34922a91e4e0b294351c9a03840c58e4f0106064c7328e6700d6394c0ba80d1017a07cc1a58965035215f43c98d7f87f212d23c9c06b1ca6095c02d81750d121a644328e691f761e4a4b2c165286a3934070818b1c9e020c0c98e6500d6394c12b805b02ea1dac3b78811000a11842e590eb1cbd0596a1a8e4d01c2062c7278083032639940358e5304ae399c23e805b02ea35fc6c0908d1cd2140472f846110221e4c4b28e5703e64644432864902ce059499a49658d320fe485180d1017a12d44b291d4a86b050c0358e53059a05d409a806b1ca60b3412b8e6702ea033c3ab87b321f250d40f98e5722aa50de1a4832ca86b01ac72982cd0c1a3942a19d0ff00e950c60c8942582863932394c3170e51505e973821ca1d7117473083e324fd038e071915889cb06440c694251c9901ae03593d909c901ae9ea806a9ce74f4c72d406b9c9a367c03580e1028639cc73494310366394472a803900de1cac399874f0f36505c8758e5aa82f05d40c692ab026539ce6cf942b1ce646f601c8e509ce7050c0358e7301c205d48de806f00124baa8ded08d00ae01ac0ba80e11ce644448898e4f04b6063472d406ba7aa367c035908d237a39a29eac0bd239347d473343a787fe399a035c0cf1b3e01ac0f58e5127d2393472c82db074d01ae7338d9f00ae05d405e80cf0b96178c2f28e691cbe118c0358e4d0322062c72d8e4f04b6020c07087430e92449c404866f0d12505c0f2903703563954102821f04f60a7472b406b9cce178c73485e51cbe118c6cf806b1b3e02f406790371ca207d472b91c91b3e39640fa8e57069e0e9a035ce5f1cd2172c0ba82c9026a1d643ea83bd077e01ac00680112232096c12a93d51cb550c6067942fa7fe079a875c88121d546f672881f521d7399c8de8e56a11b033c0a18e4d1cb2423472982df03ca13ec875508da856050c72685011cbe03840ba80570322396c12d818b1c9e020c8968779225650bc6eb83bf00da4232a17c5cf285b140472f542b88c6119472f93dd89fa3992739c2c909cb033c9ee81e4874f399c6cf80e11cb605d406880bd019e015c73982c903ca40dc0f58e51003a00c40db81b51caa172c2f285e303ea1b4472f8e691cae118c9f68fbd0e5e397492b83cd07a6398c27286a5074e50a614e908b096939ce7338d9f01c2396c0678e5103ea395c8de8e6904b650a472f85e503ce4bb472a8e73010a39942328e32a37b034405e80cf0d36178c8ea868725da46f2a14c17504b6118c2248e33010a509e0068e55077e172c9765425a10e393aa11d037010a3952a10c2c903c9507e2f28e669c17095473482491cae4ffc70553d5a7aa3952a0ec24d04b6395c73480f708da45c2a0dd0371ca9506612f81eb282f4fa4728541588a60d7c2055413803a079aa08c0090261257e1ba83ca81d7172c0758e6304ca395412f8e5704da39a402c824701a602fc97193ed101244ac33786710d12187c7338e610bca397c1de83bf079a0d749e284b081d7099472a808504be395c1368e6900b2091c07584590d16257a0efce690d16116407585cb048e14047268059030a003c72982651caa3904971400f830a01641668fab225a44743bc800f03bd)))) (q (q (ReplayFast.packedGroup 6 0x3547318e57059a11ac2338e5b1cb23994730834f233e214a0c9c0051cbe118c08d8e530b9e044c726817f0106016408a87490e9643e43ea81931cae4f2c7bb41938226393408d8e53032639641668e5b000a397c231817f022a020c02c874b0faa1d2440487430ebe07b42e780fb005e01ac1a7834705f619bc33881510d12186428f873d1b3e0a7c73a80c11cc6109c2efd1631cc1064e00281931cbd07b60028e5f08c6046c72985cf022639340bf8083022a03ec164911d0337001472f81131c9a03ec010802700d6035c07480d51cc611ac2338e6510e2398208dc02d023607b4073819b1cad07b608d81ed005a1d9409941ed800a397c0898e4d0042009c016806b08a2118c23084551cd23994731826d230a07b406a80f5065a367a08dc02d023609ac9e981e48237046c0748e63207603846cf411b8b96396c73385df0bc6046c0028e5f1cd2064e231813382263934041817f01f6045488e411b800a397c7348463022639340bf808300b2045407d802f005a0b2494f8e5701ce079481b87430e92034c72a875f10120bf40a8851f119a109c43a8e60800b044c72681791dda394c7608d9f000a01e60f88e50800b00bc01380210036044c72685ed059a396c08a80790b96064c7608d9f1f560b240358e59000a395c1a783470576213473180e91c0e395494d84cf023500160898e4d1d82367c03c85cb022a03ec07381f30286001486081329f5709841338e571caa039c0f98e069ddb507c03c4ec1a7f6006c03d41938036064c6cf83eb00f5064e0898e4d1d82050c0c94ec180f217b40898e4d1cce17942f08e531cd20b340f984591cb6395c7768e62832702b405980790b96044c726811501f604cc86080050325240672d92b11ca91f8e0898e4d0042009c03591c301ee396c8b882cd1ca501e601780791afe0f2a03cc1131c9a045407d801b0182114423a846f08d239947308e63030e021c07491051afe01e43aac1431b3d17b60898e4d022a03ec2f6845108ea11bc2348e651cc2398c0c3808701d244722f6c01b1afe240473185ed1d82367a2f6c7551cae00bc6bf84cf0796044c72680fb09fa39940c381372182050c07385cb0226393408a920b1ca61f8c2f681171cd2393c232935c8eab2404731802f1afe0f2c010802700d61d5407b884d12ca45cc8634901a7ba03a40178d7f0796172c26781131c9a045407d818708ae44740418fab1c9e394c08b87e28eab044c7268059022a03ec017911904be098412e8e531cb639540c28085233644b40748e6327d60f2c2e589010eaa217a88cc1131c9a045407d802f0042009c03580d527ea035c6cf814302f204c488c90c1010600043988e4f00e2045c08c9228a53f097c0169420a3371d4c09b47b3a23a1d9616481e88ec31d943d9878d0ec21de40d882cd040a075c13c919a9aeb039c2e78d749eef3ddc0345229879a5032776ce592452399a089c113058939ce31686d0933b0084013806b01ae03a406a846d1cc50c46188821c8fc717ac36845e98bbe399a08ac115048e00b40f281150bd239a412d8e728ecf0f4c7768d9e8bd30454123802d285d15862f486d0822b02ac12380fb005e006c0108027005a01ac729825904ae092c1288e691cb6395c72a856127ea367c94f82fb05760c2c7278767042e1f3c72887050d0e39943f1811509a6393421381431cc2454c994899c8fc74cec73347679ca6095c72d82591cd2501c72982511caa096473486311cc2186412b8e5b253e0c2c72782fb016a03ec290899d0ece1f8c206529f9ca6092c72b806b004e091c2b082571cb6008406a82511caa0964734802d043a43443178291253e0d1a2b0ce5304b239a42398e6108f2399401091771cc6094472a82571cb602d4058824701f600b433f821d05f60c2c7278521133a1d9c405857f0ac145de12c8e6900d611b48bb52ab8c5e1b4290bc4730c5a4b72906c189277e0b7472d514382fa450a8efc45908c6117c7318e5f1cc2023c426519184c6493406a829f08f223f2196c1790592035c05c8e5700d6019c0a180f91cb20b6c72d941d06960cb43d7c7af0e5e4f9a8b0c0fb02ae4aaa89ac1850e5e016407493ed1caa1cac004881104ae394c9ff92eca16706140a191bd21461cac3a793b4a14703a403883d31cbe399c0e38f36a11b116412d912ca08305ec72d490d83e62432057c0e900b6172c73383ff0dd2362c30a8e5d0d1202bc1e78e651172450a4d5c26f00be01ac079834f27ee0a7c33c80d492cb098c89a489f82fa0f4c074846300ba095404280b710221d2c860872b0faa227c4b285cf1ca6360c72882c9007201cca0c8e4d275a262a4b2c08504aa118c02e80e90e961f5495d489f80ba03a43a587d507a6172c1de432f84be0a7414f845508e2060473091630fa620241978e5504aa21d630f8670865f097c10f84711cc2458c3e6912710ea1f5439a83d301d240dc0d982391ca24c6c9a48039065e01cc72d93e904b639340c2840890eb4bb40f3877b9caa06ac272c25525c906062e581811ca6097c6c1829f053a4acc32e860f05ea39620c0c4e51b3e172c22a80e900ba01ac2e78e6908f2098c34387050c32396c3a0917301aa395404581b10302393a3a0c25700c239340c282cd1afa0d240a1832d0f5e1ec43a99411016d139603593f7279e3984238917127ea) (ReplayFast.packedGroup 6 0x397c0608e531ca217a473493c92392367a2f4c24b08e6398423c8e650ece021c07484510f12367c01c817d1c35159673484731cc211e4732876706c6021c02e80e908a206cc72a824902fa1c5a2b1c1870312502207dce590ac6395c12980850a76038416482df05ae39347318e3301ee097c035845123be45c407d8e688ac709c429d940b0592395c073806b27a6396c2b18e5905be39349f3916125d5158e29d82c901ce0bec3d783288a77050c9f2440f881e360a26ed1eb1cc9103e07b8e63065b396416bc2c905be0b6c16b8e4d2166396a17ec0f70b4a034c233829d246208e431e41ed8072093c0738db500e6394c39580630f0a01ac12792a11b6a39544c88e52822f045c07a8d9f03da395c7338e5905fa394c0f9824b01ce0014035832d0b96176c72881ad03b2443c39591590286500c72682d925590cb6733869920da396217ec0bf0bc607ac16f832d1c99045e2368e6700d6045c17e43e1a5a6393a08bc1ed1cae092c73383e11cb2039c34c846d07f21ba425a86150b12172c2f08e651cbe045c0be813287c311b403582b72796394a17ece53056f09b42f1897284cb0dac1f041ed9cce1a6423680f704c60fe4a1484b0833703dc381865f0539062e16486a505ca39d4a1b8e5a82cb17940aad40503cd054632982448237057c727411788c2397c1f2876a81d703dc4b240ad9b3e050c075818b015a02d403181159ca60b346f68e5081d703ec03580eb04c6461207dc00500520064015808f1cc2399c22d8e5f0bc20f9467840eb9b3e395c054845100d603540758e530e0a0cb407d411385ae396207dce5b0696367c0a180ad016a399c72885e322a241dc29d40eb89ba062a054c26d04de394c26e8e5a800b00bc0028e5f0236393c08b811901521144231846108b639a47328e610a6639cc21340a98236393c0898e4d022a03ec010802700d6054473280a901d639a40aa847901aa0594731918901ea395c6cf81431341059605481511cca066c0028e5f0226393400d8df703d903ae0a88e650152066c08d8e4f000a397c0898e4d003600840758e572312398c6fb90c91b3d04de03c8d9e81d7001472f80eb1ca6173c0a88e650152066c0898e4d022a4f2c0bc8132815303ac72980051cbe044c726811504ca02a415b8e690b9e003c72d826104ce395c72a93cb218a37ec731877f0faa4b849de8e6121363972054c0d301d6394c0a88e65000a397c0898e4d01f602a407480e71cc6395c3f1826304ba04dc7348e550eae173c0b242b781d6394c0898e4d022a03ec13782691cb639540c282cd22fd09960758e5302a2399408d8e4f0226393408a80fb0a6639840438265056e39a41378e5b030a45a215bc2650236393c0a88e650a66398428f80eb1ca6001472f81131c9a04542e7800f081e396c30f82671ca9099606981511cca044c72680fb015203a40738e631cae1f8c131825d026e39a472a87510fba0bf2075c2b704ca097c72b80e7022639341358e5b030a03aa17ec11b1c9e001472f851f0a66218c7304265856e097c72b80e7022639341358e5b030a099472a8085022a03ec01687b2856f046c7278119005e006c0108027005a07940f385e9056d066e010802700d6035c07480d508d6398a0a8c02d02a2394c17e826b2842054472982fd04d6044c72681870236393c08c8117022a03ec0cd911d010a021c72a8e610616381431986d0833700b40cd85cb03cd0bf672d80051cbe03ec0898e4d05fa262c3ac87d50ea60544729818700b204542b1911d27da509a2b1c11b1c9e04640738e5704be478c2e5819a85fb0544729929f1cae039c16481131c9a061c01681e901d607920a8d00f02a2395c13182fd02ab046c727802f005a02140438e5502aa398217ec1511cae098c4ce81131c9a061c08a80fb220a44740a1904d059a367c4d58e5a82a3006c0a881ed9b3e0e9c03d41938b9e4f2c099415181ce044c7268187000a397c08d8e4f022a00bc01681f30266173c7348151010a021c72a8e6104d205562398631043a055421341518226393408a818701f6050c8824133a47e40cc1df411b8236064c73481131c9a020c0028e5f022a0084013806b04c6267409980d527ea03dc6cf8e63028611548834133832639a40898e4d02fe020c0028e5f00b20454228847308da1d2c7308e630faa04ca08dc1931cd2044c726817f0106001472f8059022a395c07381510e961f5408d847308da3984731813386c61d9c1db411b9cae039c0898e4d02fe0454041805902a21d2c405811b1ca604cc1668e5b032639a43828e65022639340c98e6902fe00bc2b285630a3e14847308427083e18a4381857f0856398a0a8c1131c9a046c7298133059a396c0c98e69000a397c23094068267395c0a8811b1ca6001472f81131c9a07b472d81331b9a20e46cf41339cae039c09941ed82a2039c08d8e530226393442d80051cbe044c7268021004e01ac228845501aa398c07a84dd1b3d054607381931cd2046c72981131c9a05fc0028e5f022a03ec01780d304de09a472d8e55059a0bf43b0813302a2116c28f8e610d02109a0c9c11b1ca6044c726817f0106001472f8463032635d472b41938326001472f811b1ca6173c0898e4d04ba25d472a4193800a397c08d8e530b9e044c72680fb0042009c03581ed0326035c07480e70336)) (q (ReplayFast.packedGroup 6 0x3ec0c58e5304a2217c0898409038f0b249df8e4c831703ec0fe8e5f020a012c6cf8e63004639848b187cd0fba01a4733806b00c6071c12f8667056e45c431e92971cd2022c12a861f10c6393c204814d122903ee0fe80231cc2397c0258d9f1cc60f4c0348e6700d603ec72981c704be25cc15b91710c7a0a7c300894d1cd103ee082804b1b3e458c3e691271cce06c4128840903b639a482084e504c24522011ce5f1cc611540258d9f07a603a4034810500ae03ec01181811caa0a7c1308e5b20824f7c9f6418180d635f48b9402380d201ac04791711ca6397c22a80e9020a012c6cf8057040a39a413180d50046018472681131caa18c410e83350e82396a089c4550096367c07480571cb20d3c72d9041059a4fb43bc885e81f701a4035808f22e2394c7318e5f1cce012c6cf869b03c239a2034ce5f1cce034c034870101f606040ed91551cd2398c1028e53038e07549eb81130da1060622881050096367c0c08e5301c2078c73182051cd211e4239818b1cca398489580871bca094e9f08e5a840b012c6cf81e184b201e40f041e38096367c070845101a60334063805700d6045c8c2846722ee39a47328e6102fa021c896912b25c107860258d9f01d24f1a0c5c04b1b3e045c23985df1cc5060607d82930e0204142288e672566178c73481811cc60bf40c581d5a06e090a0c5c04b1b3e0384380800500d6078c29d8fbd1cba0fc421b84ad26d63c0c9a441819cce012c6cf832f1cca227c72a832d206d03ee08280d31cce475414e8e690096367c3528e6307a603a4344930508a2015c002806b01f6394c7288e59069e396c16b817b206e500c72a92570e5e4fb207dc04b1b3e0f4c22882591cb20d3c72d817b081239842388e6510d239043f540699cbe034c733806907661144069804b1b3e015c002806b043e1c0c16782391caa394404281af03e2394c72c834f1cb603840bd80fb04a61d246c191390f1a0784102871680d3041472f804b1b3e0604731806908e639848b187d50e6a46f40aa406988a2397c0258d9f020a060473180e907a61c4c8678e6900d2394c0c58e6108e2399444f89b31ca9062e2288e5f020a012c6cf81811cc60f4c07490cf0e2639a40348e531cce100c23d873b065d0606082845101a603340638e6700d6045c352918508ce39a414e8e651cc2087c0c58e53030239420c5c3630096367c1df87cd0fa2449c86087b103aa0b242b1818b276a39320ead139206e1dea0c5c56303160b9412d8e5a8303087c6c681ad0eee449c2728703047239520aac3d301c904160aa8e530b96399c0c081db1cd2173c72f8d7f24fe041473186a51ba20f74234829b1192487a082ce670302076c73481551ca6173c72f85cb1afe49fc730845f010e019412c804b1b3e015c002806b01d204148b984751cca39440f881ad007205f489691130ef2075c1649402820b03a4733818103b639a40aa8e530b9e397c2e58d7f24fe398422f808704b2012c6cf8e550362041472e836b23e64a749828e65043e13943c6896703a9041630f845f00760f541af8d87020a16c48d941db8d3649f20c0c1551ca6172c73381810d121a6c352828f052639a473182590b9e397c1f480e900d6477c1a4804b1b3e015c0ed927f08ea3984732808727c2396c0c480b70e961ec43da832b0cda3d2c17d8619262a39520c0ce670302475414e82610e110606733832903020fa472f418182aa394c14582871cc60604733432982aa394c14582871cc6399c1948e5f030306049f0870a8653172c03581db08ea40a423b8e6883b701940ed80d4850f172c733806b022e39a42e78e5f08d221341f281db80560f2a0aac5cb1cce097c97681551cc61a9414e82430cba0fe430841558b96399c9768e5500d6076c734825f12e6055472f804b1b3e227c73281810d420a1c9599304850f3b7c6c141db84be25cc0638d8300c646420aac25f02a902be0ed80391f31012e73382871cd2012c72f83ed0b02007c03d404b850e39a41948e57230240ec73180e9009639340bc805908aa0ffc1d3904d268e397472883cf07ee44b4895866f0cd6394c0f780ae87ef021445c8e5503de394c2f192ec874f012c726903b1cc603a41948e5723020ffc22a817907ee0e9c9d743f78652395c8c0804b1c9a40ec731845502f203a41ff800d08920e9e1e793471cb90a1e1948e57074e397c81d8e630bda394c9e58286874f198c1b2c4fd0e0d0ca61d390e28097012c73182d987fa03d403e404b809605f473285091cbe4f3c4c78e60809701ac0258e5701e64fdc1b282d9065239a473284711b850d9673093cf28590ca628084570096395c90d8e5d0ea2397c1e7835d06ca0eda16cc47304c64fd2025c00500d6012c72f8e5907da01f409e807b0182141c16c801f10e5012e1948e5d00960fda3a8c57f27810ca622a918101d20f3c1ae8e5900ba0014035813d22660b2472d83b70fa244ac3d8912d0652020c9f7471782ae393a335c455079e45ba2f6c3ff08aa47dc6c5866f1cae397489583cf0fd23aaa143ce5f0d16093c22a80e90bda394c2e78e511b1a1dfc3bc87b50f2e19ac143886527b6186410f8e5b1caa43d418382c48bdb399c1ff85ed0f2e44ac337c45500fa362c03d80bf1cba00741e7835d03ce172c1dc45ed8d1637ac43283491cb6396416d914a8bd3) (q (ReplayFast.packedGroup 6 0x394c125804b1b3e07cc006872b0f96443c00580230302076400983ba8047012c07c8006801700343958e57001e394c125804b1b3e0f4c731818109fe002c732400d9cae003c72993c10496012c6cf81f308c205f400380d70096367c02b81330302398c1e9800c801f001403593d9027900368d2800102a9002e23087cb000e035c0258d9f00ae0efc006817d1021001e00580071cbe04bc003942c8017003c731808b000e397c03280230056394c125804b1b3e07cc073800500d602a472a808f1cba00ec1ea80691c361cac043800b221e39840eb846f05924ac4082408f81523954046800f1cc6022c0038e5f00ca008c0158e530496012c6cf80e700ae01ac1b5808f225a021c730846f2562035472d826903be001c72f80871cc211bc875408f81523954046800f1cc6001c72f8065004601ac04780e507964ac406a8e5b04d2077a072c0230056394c12580e70096367c02b808b000e397c2378e61010e1d2c3da81f3001e398c23b8e690d1643bc10f80d301523954336861909f2497a054c00f1cc6022c0038e5f004600ac729824b0096367c0f980e700ae021470392e3225a172c404872f00d239741b5808f24fe2e1c7308e690c3e1a2c336408f8096367c011802b1ca607cc0078e630e5e01a472e800707be397a034c03b07aa0392007c117000e397c23480650096367c011802b1ca607cc073806b011e02a49588e550236172c1ee8e5d0076003c3ef872f0ef201bc07d90f2801f01a40038e5f08d2046c2e583cb06b6003c7308e6900d6019404780a92562395430f808b0815046e0078e611cd2001c72f846900d6019404780a92562395430f802b1ca606c404580230496012c6cf81f3000a37ec3bb91270fba082417d840d0a3e053408d408f801e398404380071cbe11a40458065004600ac729824b0096367c0f980e700d60594703808f12010596011802b1ca6092c073800f1cc2021c0258d9f00ae022c0038e5f03e6172c1ee8e5d00761404a129112811f022c011802b1ca6092c0258d9f03e6039c002806b09820b2404740a99cb606140c493fd1c9901a60038068801f001c72f80a90b9600ac0038e5f0046059472d808b1ca6092c073800f1c9a14243874165800e397c234808b00ca008c0158e5301ce01ac9588e551cce0f9493f85cb281e1404097c4fd1c9a061c73240a9a7d649fa045c08b1c9a001c72f80650046012c6cf806b285639a40978e6508ae11747318e6101524482097c007039d022e0038e5f0a12399422b84650226398a003c165000a01ac00382c9280205e404540fb85920014035812f2801001e0038e630096367c01180e70056394c12581f30302045c734887707a2397473381dd0efe1ed48948e6108ce3e4407d861923c106062e7811282cb116c2308e611cca001c731846b0096367c0b283cd07a24fcc9e284ae82cb001c73180230056394c125804b1b3e07cc0738db50227045c734408b804600ac729824b01ce022c73484630325022e00381171cc5001e1d880230056394c125804b1b3e07cc073806b279217a41e984551cd2001c72a808d04d203540308e4d011621e4089408b830a060472d40078056394c0258d9f004607cc9e48e69076217a40038e5b04de05940c08e4d23de022c7278183280d06060c3940682cb00ac729808508aa012c6cf83d30046092c0f980e70227015c8d240078056394c0d8808508aa012c6cf83d30046092c0f980e700ae469422a804b1b3e0f4c011802b1ca6092c0f9811303ae1dfc887872b121a001c9044113830a071a015c02b04da09ac3844069a7d6397a015c0630046012c6cf806b00d2398c8908e610056397c9e18112805701a4731806300d611a406a802b1cce17941f29202822701a473180630046012c6cf806b0806044c732846b1322035472a81171cd2187c0b28181079a07b4728418188d6012c6cf84b527e622ea0b2c1171cce1a7c31c88c6822701a47318023000a01ac08b8e690226093c073804b1b3e015c91e872b000a01ac72891590a76500a089c563030e5002034ce670046059472f80690b96178c734804b0f82367a034c1651cbe008c138804b1b3e01ac728803903ea0554399879b0ae6079c2b289728047395c733802300d2394c12f8164820b396c047c2cd280101a60258d9f00f201a473180e91cae008c032810500d63964047917308a211d423784771ca239947308e69035a021c6c6825921f2044c425408f9cb201a473180e91cae008c03281051cce012c6cf805700d6395404282511bf61de487c8181011e035422884750e923994089d20d12ce3932047ce55011e23140898e608303395404280e90096367c02b826304c239a472d90412119044e2ee85e10c7a39a430f88c680d3395c73386a5004611a41f281171cd201ac03291731caa09544648dd1020a1c0c21684391cc2397422f861f06be102c3f088090ce1008e0828e671cbe01a401181170d4a39a41fc84b11192044c0cd84630096367c12e8e550e0610b421c8e611cba187c1e8840b22ea0ee2089c36306ba398472e80fb87e210a4258402380d2397c082804b1b3e01ac73180e907a611540118e6122c644ac3f480fb1caa02348b991711ca6044c0c086890919044e0308e4d0096367c0bc840904ae094a07dce5f020a012c6cf8e63004639848b187d321f2) (ReplayFast.packedGroup 6 0xdc66ec86d0865f16942d4821c865b106c2e884d30256014402688e8865301448bc41cf839e39b473842eb8c0a0ca2174c2e905d60cae13591e2865319542e142fd89fa17d2172c53f23950b764eb851503462cc216bcf3f02863802167c2f323f50ade1409020850f196c8e6426d8646374a134c64f11c1097e37882a50ef9096e2ba84cb24c9094e4cf8820844b008c365902e84130fe4256420588aa37da0f6c6970e05079e9a793732499078e2f1902483c315bc0efc6830e0d07761cb936883b70c8418d8b1483b301946fa41d78dae3b8a0eac15702ba063c29a41b383662b0a0e7c0911cda3cd41188f4683970074016812a838f09ac8e74031805a00c47fc89a5075506d602891ba83671c6c55f41b18cea368a0d7d17b0e1506b68a3819ba6e604f20c9c3e5235d062e0ff806a821f043c75a41899182463474d41858c464cbc17f41838cb241420c0c961009505ee085815882cb013477d415f809a028203cc70100f204de93b82c4826b106c8ec41338bfe4862098c9610b8904be32982130485046e32b9088822f190c75e41159ffe3f340f88e4a8227044c7e5857f1f91044e089811503e215fc7fe41158afe3922089cead1ff5041633a870881f7196414986ae81cb4c642e240b5873e1f62059c6b90d6a152c4ca40b1878a3a5a056c06d1c4902a63de868e811f152c0908994811715ec94a4007800e3a9c74a82211d3d01e61ca83a309e64ae2035c6411f59012e32e85c6805704a49374023883647a2009c1290589003e2a585491a41003636b9278801737a47be81f11ee5002602491f8800f001c80282291f65001e11882251f51001607491f080070014164800d1ca6002c7268003000e3944705941a800b012c0018007000a395c07c824f022500160068e530006002c7268007000a39547058e50800b003c72d8009001639340258d9f0286001c06b800525a6393c8de9110801f001c07b8e630012002c726804b1b3e050c00180b50162035c12d91bd1cd201bc395913508fd003672c800d001639340258d9f0286001c06b8e5122a61cb43b8800304ae396c1258e57069e0a6c10f8dda801b000c12c8e690496395c34d8e668013012c6cf800900f2394a004c003016a001c05c804b1b3e01ac0048e5b049a507472b8e63065a004a004c003016a022a001c0ad0012012c054800701f2003473080231cbe002c7268d9f0056394c001872b0e9e443c9f5927f0b964fe4421400d80163934025845f08ba0032001c02b1ca6002c726804b1b3e050c054800701f2395c04780090046397c06b806f001e000c72e83dd0b961e4c905402b9ca2002c726804b1b3e050c0548e57011e001c06b80bf00d6456439587330f0a1e6c0598e55110200ac72d40b3811e00240118e5f283e41da056c0a91cae012c9e18d9e815300240118e5f000e02fc03580f723be398c73484531cc20dcc73383e90b01023e00482c90166002c726800701ae012c6cf8e51011e398c07b8e5702864564395874f0269023e0118e5f08ae4f72011c00b1c9a012c22a846308c2398c006ce69015a3992004c009001a394c011808ba7a6002c726800701ae02fc0258d9f03d639440fa8e571cce03dc2f28e631bee397a011c00b1c9a012c6cf8143001639340bc8022805706bc1b84023801200347298023000e035c0258d9f00ae46f48894023800a01ac0428087010639547308e4f03660c2c94c8e0502be194c2968702801b00240058e4d000e035c05f804b1b3e0014035800d1ca206b4015872b0f0a443c0eb82c90116008c72b83711caa21bc04183e08117002c726804b0ea900ae728804b1b3e00e4006800b1c9a001c06b814300dd008e00680090016393400380d70096367c0bc91011cb20b241a78023010a020c9e8402380163934003817901ae012c6cf80571c25003602581368013002c726800701ae012c6cf8e5b028604540068e570012396c009c04b1b3e394401c8007001639340a180f71cc6061406b8057227240dc0da8e5527da1cbc851400d8096367c9e1804b1b3e46f4004800b1c9a396c0c2804b1b3e015c00380d7001a001403594032225003e0258d9f0076003a006c00d1ca1003e00380d70096367c002806b280601ba006c0090016393472d804b1b3e07d40068e53059a22c2006d4230013002c7268e5b030a001c06b804b1b3e0b240068e5300260024728800f1cc603dc72b8143026243fc8ac40138592002c7268185000e035c0258d9f00ae44b43a9800f0016393400380d70096367c02b800500d6398c07b8e57210e4fbc892400f8096001c23e80f900960cb46cf400d8016072c15682ee8017001c06b804b1b3e015c002806b001603dc731800d0f96004c00794030a76396472982dd0a02396c72f817b04ae0f4c4da4013800e43f4005400f8026394c0258d9f00f2004c729800d221e003c1648805000e002c07b8e6301ae012c6cf8e511bda183487e80b104b2396c73487051f763992009d3d9001f004c0078e52802750b400687cb000e002c07b8e6301ae012c6cf800507a611546eb8635077a39a473085cb1cce21f472a82510e8a05f426e400f801a1f2c003800b01ee398c05f804b1b3e103c2e589a30a0e397c87e92ba801b1f94003800b01ee398c06b804b1b3e140427f8e5f1cca0f4c22a857f0915002ea168e57001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ffc12d86f117f5032e38587070646198c17f86c50c45032618f85451fe902ee32b90aa80cb15342a88ca8804b1bbc84b40218b4a194c99e863c802f005c3928021004a0bdc163851923810096010872505ee0b0401288ae80c71bc42c886d321d24d0442b881504be135c7d3406186ba0e2202fc6b50d7e037a02ac65d12d900962ad806080430084012403d8db638fa012c8b70042254c01080c9007a0bb447786db00be24dc840885710b21e8c031805500ca253c36981210ce2152c06f893b0d7e48542a6840b0e06009446b4065807a237a031c021229e017e01e802100c6017c0324063804200f40318065a39a24ca031c03d0042197c499405f8c7e00f401082ed11de1b6c032806324ea18744a7908104f6217421c88250cc6017c327894b228a3a8c4a4405f819602ec14e802100c6017c30b8d7a8c3b00f432a864d128648d44a540c99122008601088a71151008617680210a26229c442908110ae143c44a887f112e01543d18d77079a228402187fd0f4a12ec44286db0da614fc064888b054a0c6c9c7814b04be16cc80183052482157430e8d86914f144c0d180548043143c01040cd87f23faa010c021002e033409582c500c301940308e28819b1c940108017129a229a012c0cd004a194c32f8420914f156c28980c9114d232618d8448914f21fc02a88a70646068c44a888b110a225c18d877a914f1c9438486630e060d5c31f827103da068c45488851192229a064c0c9004221fc0ac89230e4925360958f2a925f1b6471f49278976023a492c31b25fd248e19a889291cb3a7447242ed85da1c9248ec2af24d924562a79270921b11541db49018c1e35ea470c3170ecd1c9639288e100a91c960d2872487770b341dd48e9864a0eea470c5130e4a068444848df823624ca46dc47d2121232636d84388fe31fc46bb488f8c161baa392c91d0a2e143c497888f12461c9443f86711249231e36a8e78861b1b44186919c91374d3c1aa42898512391444d90688bdf1b3436785f321c217ba144c289262638f2462c32115d1230e33e8dac9183451441dc83b0d1d22ee1a293729173492c38486a70d521c1c1a0918483cf079c9a7870891630c94460930b21d121f643e88c2913f058c0b0800291033e4c0b08f0c90fb05b40b08e7c90f31e44119452f8a5e11c496f48779d4e058c7c5487584f20a045bb48718daa1b5c694479986361e62268c4d309a200ca437cbe519460c94626437986f23ec20b4ce7b1e6205a4764486595ce2a0413e8aae90c739d406987c090bf1b8442b882b08720884311485b888248e2429c6d91b79212e25586aa90733174408c1a519a9084632985ad042218da0bbc17902ee3cb23c5c2130f150ea61d4858c901b152467e480b88e6237a020c667246e0102404c083229920060c6830927411fae05e80d10969016e02c805b1e890d8602f804906c11f8e0d9903e8fc3152c679416b82d64bfa3efc321160d15a62a685690a711f660c8835522111f4e0c8813c80df00dc070814500dd1f46042824922591f0607b84b4889719ac8ba86348283155425186af089603bc225814108891ef69118b6b0c8a35a23dac56b0e151ece46883970c290b462cd859905a11ec636a8647133d1ebe3b3930d26bd04660ae815b1d26046401780d10796142a3d5c18f02b51e6625d86f113291e5e1b586a1079509b6136870a8f2719f491847898b2e3a6a3c2c43b04891dfe3238c108ef7152c0a584bb0ef50406080876c8ef71eac6e947798106148422e8ee4850b039c1428799035104063a981008eef1bc447d47718a9230f23b5c29f04791d9e1928dd28ecb4e8486d81568ec3152c9cb475f9586191c563475794a2190c52a473b947e190c521471b8e761c6a3aacbd90c862f823a8c75114be190c53247518c8e190452e474b946e191c51c4749a0be13d2284c509191a068452a474594ae069451047419bf2358239dc9850a691c6e2658575100e1c2c368818d27411c5e47c871389fe488494546c78cea4d1235cc6cf282d1a862bc92bc8d3f192482343b38b4a0eca338c54312f106b608481ac8cdf0dec90b44d98a8e136220bc417247508ce32282328cdb02149b7445988b23aaa335c45b2351199e22a8d808c1b197c87245878b0e4ea22f6c557246517a632b92068bcb16946fe40d981b243c216ac29305a9178e32689268bbf196497845dd8aaa236a2e8c54f1001173e1fd939e8b87193c8ed45738c9a4d9a2b2c0811d0110ee078843a851b196414642238dda088a26fc64309bd121e2438f06875315347a0417f8b423e3a080c17f02010db6027836d08620ea22b1d053208914ee13581ea8a5b24440e387a08a13068c0d28a1e89cb1b1c18044dd8aae42a2260c575100e1c2c24388f8891b20cc241880d222e4cd223fc5910b361c4223dc6dd118111e614b86550c0e3bfa23bc64b2172361223ac6d90c964d02237c57723fd0e9e1d38f5288cb151c73b445f8dae2652224c54502963fd221cd2c30dc110a62ce922e811f1b5c047440f8242037a206c5911d35102e1908649109d1026152930687fb0c7c9aa43f7863e213a1f8c31726810fb62aa8f1087cb15ac38343e18c923f3a1dec3a50756013c85843bb9be638721dccf590286389a1d9c67d246218f43298db6874f427438193a904890e7e36a86d71971) (ReplayFast.packedGroup 6 0x942ad870f06464d0435d82fe840f150c25d80a90b22081c15286dd0efa425442b83170dc2317a103c0a9171618ac5d741b181522ffc6048c0b0a863adc18f8be681ff331466f8c5701fe336432887930806150c25d93750ab61ffc29140ff998a300c18b8cdd19be150c25d89451282186405486d90362037c370934110ae19243d187fd01fe228433480431b0e403c29141b199be1b646018317198a150c4a289410c3202a4331888b0c9203fe36c83170a8612ec06f86e110ae21743d287a3104a228402181b10d8a166c2cc838b08fe1f2407f878d06020c14193820683631df42e982ab05520d743884021873e00840d882fd0c5232bc6538bfb194a32ac1d387f9173d0e9e2a184bb074e1edc65643a78ed2190c2c980a90eea1b7430e86630e121c1c19183a68ff30bd49bb47b78bfe3f623bac5970ee918a633a864d1bbe0414383833b06720ecc31493330ff2156217ec1b100420e7c6538bfb194a32ac62784bb0a8621fc65786430f6e0b3c17e452d90f2207217ecc4f17f62e7c4488cad0cee17fc29682fc8f6f005c3218593062e150c25d893501521c1c385891123fe198c6568891173e0d1445181fd03fe1edc5954891862e0a9447a487f989e24d433a864d020a1c1c0ca83b304ce18a43fc882d912232a23fcc01727624914754462984ce0864314915e8f6f19643e7823e8eeb0a9436e8835240220b482445e383822ad22b7c11d0f6d0ece8ec887f0bc506c6010839f0152329c6598bfb194a32ac2a184bb0ade313c3b481b10cee24443d082011b46156c1918caf173e164c36d9201074f164c05488350f4e187430f82ff06322cac32c8293074d06c63b484bb195632cc65685910db206c4657861d0cc6368c1d98b9e8ed30a9476f8b9e8c3b02a441a882d235607f40ff82d5165506c66598cad0db232ac2c884bb03622e7c12f8f188adf329c25d8cab17f602a418b856f1222156c1008caf0c861122100c7a10cee169410085728adf32cc18b8543195632b436c856f195e190c445456f926a19d432686130c7a06643534527854a1b6c41a45258dba20d226fc6130c790e1e05483171ece213a100d09f0c524e420cfc0170c9a19d4353863d1bbe1c1c8e181048333005c9b64021873e00843ae856f194e2fec6528543097618746278895112d05ce25d85430242137c1c3814b0b2635dc3fa87ef0ff2067c0cc8819105e1fec89887690b6e149c2928173038210142ad87750402032a44bc0a905ee0b1c08e8994912b0c6c5fd461d873e1872448c1a7144918766528317015212ec2a18995024228922b7c0210eba0e7c6538cb317f632bc6528cab0152150c25d88fb0b260c5c6278edf173e1b6c12f898887670a94752414f9de60c020a6c14d029e44321bdd081174d00861bd862907664dd433e87930c3a22cc010865311ed0ece1d9839f194e2fec6588ca51956150c44b43b38ade185c9c485e5213e0eca2b7c37b09720e7c0548ca719662fec6588ca5195632b436c85430c8e16442b780a911224d02314d2df0a5e479a1bdc37b0e022254314837b0a7e0e7c5fd8cb11956225e55886110dd64e6c44b864701520a0484c832505e62e7a44bc317273518a61bd87010c5222562d2867d0f261c2484f93908c530dec29f839f0152329c6598bfb196232946558cad09761b6432385910adf4d0436c853f062e313c87480df10ae047412f8f2b173d0dee1cf80a90ade100c84f8f23083e0dec36882a3112a329c5fd8cb1194a32ac65684bb0a86191c2c8933316560c6444b8c4f0e0618a43838da30ab62e7c79d8522912f416486e8024912b1b4433e85f726a61c22448c31926662caa445c0a9268115be1cf856f11664ccc6538bfb196232945958cab195a19242a18319111632ac324839f0152214440c8d850365222e05488a10fea1fcc40c8fa7180a2cd418c884e8deb0c6418b8b1687e3191c1f8462b8db20fc22b7c56f0e1218ac381461d8cfa1c222b7c2670e06194c8ce41cd809a49ba054c6ed0c3a02a462d81cd034a334a0e6c515039914e62ba870a85db154420d8023230614e20e6c6ed015215bc65e86ed19d20bb437a805f023a49ba054c1cd0aea073436380a90e1522162a6856b0d9614d431683e48adf15bc93782ec90971bcc35e895921d120ee39286d08f1706945154725802e419a2b7c1cd05da00ac0a9c0171fba054c2a785751dde17446f084c5055e490c49688f90066440c9738d6681530bb419e81cd055e02a4265856f268a371c95583148adf132c2ba93450a161b4433f8376815307349a286ed19ce187462d83230cc61bb437986f715760a0405441cd8dde0734661861d034a314a0e6c6ef0dda33241768725039a15bc8f34725867e1a0438441cd8dde073428a8ccc8e431bcc35e828110763a6a0e6c0170dde187462986ed199224f417686b50dee073466586750c9a0414191834101aa212c1388720839b005c377861d18a61bb4664893d05da1ad437b86e110c21efc39286630e0e1c240ca832301aa0d34138827d165e194c109878b039a18e404d887f8b563d3a392c6b50dde187462986f308720a0455a461d8dde18743928ccd0dda332417683350d6a1bcc38481050cc6332c6d884388e4b416c176461d8aea187231ec64d127d187674582ec8a334a2c6e388f885db1bc43768c070dde)) (q (ReplayFast.packedGroup 6 0xe1c65d40918a8a219c898814b12221e842ad832309ca0322047c00d18a20084012808f04050036012809106f2067c68984070dea0e7c05484bb093a003462f8b1718aa192c952844910ae156c204400d801a192c0d28b30893b315c23fc1a5199d067e1bc8091004a067c01043a790ae1e8c1d3877c889b08749b082670e11067e1548e2f0a7e067c203839f001a190c66981a518b500360068c5f080b069466b400d863602a4202814b001a213c2ad8859081324448748c58880b12ec054884f10b243a405484490ab624441dec1a519a1067e71786570cea067c1de86ab085615cc30943bd802e0a5430989110f4215cc939847122810de6012811b00410c0e00f90b68557192c3218b368123302c5f3818518060084012809116062ffc2a184bb094615541558bff0a8602a418e8f4310ae192c25d8657226e3c4c8748b7b06fe3014222891106f242da155cc030c960c745ff802500420e7c0548675055644dc5bd4091830a023e2aa8e2e804b0e7c0128091011e2ff465f8cb90c8e0c6c65a80a905ee3b7c1aa8ba10646145465b91650811023e04880250042023c5188c0919960c0c59c831905ee3b7c1aa8bad06461202181c65f21120ef20fdc65103f5023e010802501220c0c04790ed080a0bdc76f83550646113423f8b2f174628a4152849d1992194484481a3198512760ff82ff0f4e205c2f18e30891320d43d38dd28903052c33892691ba511fe22682f70152150c25d888708bd113618c82dc880b0bdc1aa83231dbe331418d8ba7054a052c18091310fde19c4516408fa1da2ffc581832113fe12ec054808e8607008401280910606197c84482a9080a330c0d18a28880b191c32f87030a7e0e7c17b9377063612ec054808f080a27aa181c9ff0cbe4224136c1a3180102460128091197e314465c864700422ff418d8cb5073e0bf4596826d0a82145465b426d84da314217ec65f0e061554101c1a5196d02460128021073e0244101426d81523db2048c0a905fa02446658c53165e0b3c5d183250a963b5a110c52d1c61024618d80a90976150c226809118ba2ce43258221175a0a941928f2719ce052c3bd87670ab61e9c9ba8ce30b221492110c2f30a8612ec054856f08bd0246048864704d90246323854309760c6c054885110ce21b440c872322621fdc0a584490ab61c1c385866306461a3c18083030d8a16dc110809115d911362a1831b0152337462b8b3321da3db217ec65f21120bf4203cc53034a330a17ec65f21120aa417e83bd99aa068c51842fd8976197c381853f063602a43238867077a44c417e43bd8976197c381853f21120c6c054886d0fee02445c581a517490aa666781a31459080e6018bff18122f9c323854301520c7c1018f6d1605080e32f9089030b0694600409191e2415a012c0210122009465a8bfd063632fc6608cb90c8e0e7c76f8ba104062cb40c28323055215048f68cb68553330476f8ba10db6222a0c2cedf17420c6c0548185197a1944381853f08110616152859303fe4c9c0c285410cc6445465b42038db60c6c1de40258122009410182a9199a0c6c67586470a8612ec1cf80a91dbe2ebc202c6ff0f5a0bf60a5844920aa374a136c31b0a8602a40a5800d0dfe156c3d6826c85530e7c0108091004a0aa410182fd19963b7c5d686db0a8612ec05493410dc2215c3d183f184be0e9e2d988a085fb191c17e8edf17461b6c1de8b2f074e1944664923515690e9e76f8ba30db602a41d343bd8152197c1d3c7030a7e4d02154c0910636080e6058bff0a8612ec1014235a46a2a42101cedf16f61b6c06f812113fd00960488021073e33146018cdf19ba009431f86410a8612ec76f9089174e333c36d814b01be1b8409188570f461ff44509003248205362ae8d86804b0c6c2a184bb128a2504054885110da1c8c3fb823519b6222c35b86db174e23f46d1856d0ab6198c667800d004a4cd434788a31aee122420384050492080c6868043029908d60549343174e368c33e888b0db2336207fc0a91dbe4d0c5d34091812232d465f8c510a8a32e41cf80ff17f906c60e08ab281ff330418b8326812300841cf80ff03620aa46628ccb199a314c664854b0c8e0ef45d18317015221447e2878f0e460dfc1d38b2f04fa07fc83d82350c4e11f40488403088d0e9e15680a90cbe42241628e8719850aa61cf80ff03620fc41d38ceb0c8e150c18d8c5f01521bfc3d6844d05522eba226c14b0ecd0e9e0d8831b073e03fc1f8844d074d0a66391864705321a3a226c0ff03620fc42a180a9062e1134673864311f511360d8839f01fe0fc418b82fc87e3150c66e8c5719b60f5e18b80a90c8223ec66f42078d1e0a0455c41b1873e06c460140ff80420e7c07f81b1040e332c6668c53062e0f5c66383270cfa151c88a8cc287af02a42a586d907e10ef618b80a90a964d0a103c39f004203fc103864718ba191c32890891021081e1cf8021040e03fa1d3c2fd18b90d7605488fa864f02a475b42fd8152150c75b42ab802e12043288555093a1c243838343068a156c24a802508060ef422242078152150c0d8820706360aa643687f71aee04741eb42078a8612ec32880a9040e0c6c41986ff10ae1eb415482ab2102317a155c0a920f207f49a1844d19c90aa605486ff0f5a2ea45d785a50f2619f431b840303fa) (ReplayFast.packedGroup 6 0x1fac2bb921308250246011806381223142011c00d00c60194011820704b61bac76f83550672053a111c651083615447d184b6840f018c17b8022829f15440a7419f83820f820a7c4cb0aea23fc9a288070d0e17847c2414d9bc60bf2011c14d1072152c0328025063600341cf80a9029e315c32386ff10a21e4440c860d162e2a9432381c107c2447c2db81fd18b6163c011414f873e0034012831b029a053c87681a50a9602a417a8b30829f00343068065801a15d4006814f00ca068c512414f89961c6c383414d8a2a018e012800d073e081c0cf8063029a15d4660822319ae151c18d85512152053c59d422392aa088a0a6cceb18be0534202414f8aa2132c12d853519d2100c0ff8626829b317c18b8647198202a42b5854b10ce053489886bb0e160c8c18081610165053600b856b18be0c5c32389550152213c4339131029e05345d7414f862e02a4152876720f205240fe902d044a12e467485931069018e0068575029e018c65f819f004a003405488fd175a1b6c11a8cd50a8e0c6c9a0855112f908d64a882238aa2088a0a7c00d0aea00940318c5d062e32fc006819f0aa2081c1cf80a9046a33542a383790d76132c12d88070a6a339c0a484030c8625ec43386632262053a1bcc063197e0e7c0068025040e067c11a8cd50a8e317418b80a92682190c12d8ce6846b005c62e8951046a05345d642358f520c5c84088570f4a1d9c83c814903fa40b411284b919ce164c12f4063833e081c012800d073e0de411a857511fa191c18d806317421b6c37088570f4a20ac306825b165a32f40ff80ca80c7191c1ae8547174a1b6c03186e119a2215c9ba8cd30b263d3426b825e846b00342ba8379001a067c0128235040d0e1e22b848a846b08d41018c50846b08d43238551070e1b64383870b0cc60c8c1ae854719a24dd4265897f19a50d76323835c870f191c05493410dc2151c42e8c550e461c1c331928705022ada1bcc00d033e15442b58de3044600341038647033e1544012839f046a0de46288327070e15ac36c83e50e1632ec33183230cfa132c4bf8cbc870f005c6f1856b0dc2215c3d2837b029a2e821bdc1670ecd0de60068025033e08d410380a90a96499a11ac60d0de9067e6528cb306f208d41038025001a32c499186470636067c1bd43799962003411a856b11fa081c1bc8cb30c8e152c1bdc0a926821b6c5cf43798636009211acca51962081c012839f046a32cc2a58326846b0c5c6274207804a00341cf8cb9195615441038235199e151c4be8cdf01520c6c4278859066f3b7c1bd42358aa2251c2b5822391fa177428c81e1802e078498e420798ae00346558cb9004a081c6678cdd0a8e0f5c12d8cda840f00346558cb9004a0e7c2a58cdd0c1a43b462b83170152214439183e50cc6081a012c00d046a300c0068c09004a24145fe8bfb05fa30042a390e50c1a19445818c070552088a17ec0170aa215ac38585dd06764c7479192130ad100966018c09004a00341cf8be717f6145418f864701522ff460085470c1a2c0c17ad0590553198c9a24025801a009411acbfb030b195c87240259816300c006802517f606145bd819f8aea23f20c2c60d04b62c0c11a8c06804b2f9c6018c0918162ff4006839f01522fec0128b7b030a30042a384e8830b005c482856b029b0f94385826f068a12549a640258c8e2ff436d86e1004a215a047c31f268100960548021863e4bfa006c017073e02a401080250cae003404782a9244e04cc0cf814d196a32e45598ba11976052c0e881850972373c79481e7017a056c17b8f7a829b067c0108025001a023c1cf814c833f067c5fe42a9a0160bd419b8da30d360d4a0a6c11b05523b7c00b82f70dd617fc32b809506aa0c8c19d814d17462ad466386dd0b223ca40f390d9094e1aac3318188829b0bdc37585ff0236053425d811b0152164418d814b01fe0a9436e8488833f0094006808f00420e7c6018bff002e195c4828133180a164425d8a9101520bdc76f8b7b0dba412c5818d851026206c38e87f705461fc2047c00d004200941cf808f196a2ff465c8c51002e151432b8939026632ec18d80a915660bf423b8b2c81230684513408f86f2003401080250cae0e7c047831b059e02420a6ccd1034628ba048c14d080e02a425d82a9012231645c58aa5030b164415286dd03a2244c86e8848812302441de414d802e3d440994091897602a42c8814b012203fe5d281a313d5024615286dd0d921d9a047c18517cd003600b8021004a195c054800d011e02445fe893919722cb418d811b196e459479481e7094e0a5c35586630cea32f40ff81168123023c0068025073e02a41c3831b06f2344c0488cc5199a2cbc325884f10b243a466386771b4642045d1409186f2344c1cf8025001a023c1c3819f1dbe0c6c07f84bb01220a9436d84bb0152222c1d386e0812302a4576864b0122112433a900e81ff12ec18d8b33199e3b7c0a58ba70db603fc32286e110ae1e8c3fe8d77114220dc920812302990e1e0548c0317fe302c58185430c960c8476f934316f5067e51980c98346335a048c0a901224b1446440918152213c46488590ab643a44888ba919c2164c293408f8042009400680171d063ca40f3809b0bbd0036012839f0152003465a8bfd19723304628831b011e2cb432585450122))) (q (q (ReplayFast.packedGroup 6 0x3262a58ca4812312ec1f8408fa5ce086a032cee909fe08d2012c37510e5003600685110049018e33a81050e0e06541a38267076500ae14b8802804b0094032800d1ec232ca012c08f00ca045c006802500c60cd43d0820b01220324015815324dd03266638b2f156a070478e4091822e009419a88930a3e4dcc101408f80ca045c006802500c6023c10586d30152333c59992a510ae0cda047cf610aa6023c9408f95012242140ac817b0e91024619a85710e1a07b41ab406380ca045c012833524b10096032800d0192018c325802501fe02441558135165d03fe0c18f61194d00960648063001a18fc01291cd0121009628f8065022e0324031800d05263d84100802480c7045c76f806300ca00347b0852d033e237407f419f9802068c4ff40c9833e0322100c20109bd0326601811701921b6c1078ccf0a924e3a107c065023632aa105c63f00ca00348e69051033e02441718024833f003431f819e822f018c08b82078f16284a0cfd1cd1955045e03181a10add0196006851100c9032676f8ba680cb0324032854900c63352032c117019214fc03282070e06018c29690a90ca215242a28cd71662334c66186db0b26423c154885e822f032424e800d022e3b7c2b441179dbe14fc381855d085a2e7a064c1170192067c67541178192045a0cfc49d01523b7c10393431759045e518849d001a0c8418d8b39181208e40d18cd4819303241058117041e302a08bc20b040e019436a80a901921bfc3c8849d123a07f455e8117033e2cea08bc91d03fa0cd4054821319d23dac08b420f801a081c03286d50152219c898849d1dbe2ebc107832310a21c8c38486631b621a3a107cdd30292052c7ee8ccc841701941ae80c986360c8424e800d0416302c5198b3b04720322105c321093a00341078335057a0abc449820b0e1614c43688013119e1392105c49d066a3b7c48e8065040e09b436d86e110ba20941058a6f166a07442c88f6b0ba9082e48e83350416084c170ce850e1108e619a891d0aa61c0c11c835684db07f45d48aed10a6084c5d5420f863627fc031826c83c3204c41491aa80cb1274006894719ba337c10785490a8a32ac6678cc5098a15ac03285d10bba336c20181e111963362107ccdf19ba1b4c4a3849d001a02a4103833710ae2164415899f0816300c5998335055e247400981fd0426083c66d83270e120b843684207801a18fc8e68206893b003424e8a130a1a15be0d18c54893b0034288849d00c620e42b7831f0daa02a475b81a114651276031849c8adf15240d08a2a8ad315245d2455d8a8a2e8a296c549195114962ba87168a3319f43874207840e32aa23fc57901a910b62b5934d085a174223bc5710e15077e2bc81de873f0d0c9ab41b1a12643d438740638a1a0036006806320b606c217ec1cb0589080e0bd926e83cf3ca40f341b18a3a00349298062811f15ac745406380c631440478202814b03bc052406385fa023c23f8c550a8e248462b8063001a0e7c05482af154a146432b91cb0266154462c8c53097606c42968c5b0a4a11dc58b452d8c8641844ca4525844a0abc92581051e5214b41d341b188fe1464031800d044a492c49081b11e5214b406a4519989e11fe00680632496023c6f882250a323ca406a852d0362003411291cb0aa237c492580d50a5a129c2a582af073e02a423f855d0556213c3f981a50a49157632b8675020a1aac1918271034a02a49ce8b308a5b195c6f883790a4f026c1224525a16a330a28cc08f1059005e00b889a89a3005c26844e9802e22e2098c0170261060600b81808063005c018410f802e043a272c0170b7d135e00b924280f3005c03c44d3802e41aa099c0170265079e00b81e681d7005c0754313802e0c4a264c01712c112de00b93a6892b005c98e4493802e17e2244c0171c2911be00b8fae8893005c9a7441b802e4932209c01725f1102600b91c68573005c15c4407802e1252202c01725710f8600b84928577005c15d43d7802e26921dec01711690e9e00b92c686f3005c3e74371802e436206ac01701a900ce00b8032864f005c2644301802e420a171c67504260b8a17ec08f0a390bd64108e9a811f018c047811b189d0b8e1d98706811f018c08d81a11449018e0478062846b0abc19e9284811f08d40478c550346284a11ac08f03421e2a112c2af04470d047d0870a843316ac82e408f8a2a147400680a90ada3ba404785550432315c62e8c5f1716191c2a586db044a4d0210cc017011e155400691ed06820cfc2b69115044a088c4aa82188447005c2aa8663001a3ba41cf8223046a254410c42358aaa152c32380a920b24d0c8548aec844b42a40d84223802e15544a38218811f313c659854b073e02a4655820704461ea404742238a960c7c1934219892a1632103c647196106c618f8321162d01962b5926480473b84210850b005e04f2006c023001a11bc0328551099615d436393450e1624440d8853d0cde3b8421083710a1600bc17187d280cb008c032800c836306340ab84d30ec901962ba8064826b195c33a841b026a08640a7c26702090536770853c8123192c595406592221c5a012c643195d008e012800d00ca15440118cb906360244854814d165a32dc0a78549197a06c488f414f996e152465f85510152106c32887931976231c1bf84b70446) (ReplayFast.packedGroup 6 0x4e9428792bf001a185c48580ac84ff0a049988a0081771b6c37088570f4a1bb436f82f90176082c13f854d063e42f40d0887f0c8a3a449a18a010a8a0fb42b58a048a9b09fc2db86df05f202ec105851d063e1bb40d085bf050e276213fc6df05f202ec10586db0dda1ed42e9854d13aa2854322827e8a9b1ed405d86df05f2082c2db86db0dc21c3442b87a30fb6266c2a68c610ce2318a3dac6df05f202ec2db820b12c61c3636f851d0dda178c3228321050e3d6c47d45e3850e2c622e9d0bd055516fe32293430a7e266a2dbc0bb0dbe0be4303865512d9082e75d92bf1ede42f416085d10415125e1ca82b885ff26f424b89b881771b6c36f82f901761b8442b87a50e1a178c85e82ff0342174a17fc5b717e216fc15282ff060a0c8c0a587b518fd1c3605d85e31c5e15549dd420ba57e0bf410591c08bc702ec3d743038a9a38ba113c6df238902ee36d86ed0dbe0be432188af115242047a6922510ae0dfc41590bd05564d0c11388b10bc6195c05d84a30bd2100c93586630d5603bc95a809f06061c322f1c5e30382008459e48b1916a4e62113c50d0dda190c45488af0dbe0be436d9225217a0aac9a18957116a4e544588417016a089a45ad08110c21efc42a879d0db60c944ad834d03de4e92458ca9303822c12454c8af0c861b6c37686df05f21b8442b8815105638c4483837f217a0aac45388b1116a22a42f484031d624bfc4494303a69a0c0a45ac6df05f242f436d86e110ae205471886ed0c860aac453850d11632c7c0e08aaa915f1b7c17c92bf058242f4158828d009a470445780a10aae38ba457c659017e0a5435cc6b9047d22a655381c11631229e2a488fa91472bc46bb8af291372e4c5c78b970a8f1b642a34897824229923f8c7f124cd017e090854b00be4bfa1aec35d025522563228641164d0a8602882a088db44543a4846d26b5224e5f581ff1635224618b831d16090c6658c831917d1222e93786b90589186e30d8a188ba7277c7488a0888ff15ec23f444b8896174a443c645254921fe08d89d890f3233c0c0804b0d9a004a24ecebb0cba4cb491585c9074612723d7cec71c3232221bbc6a106ed02d636780b48057195c0154755862e1eba018c6d9116100a601480308ae7115c3aa420581c208121ebc57307ad02c62fe80b08177128c05d44178aa2105a2b9c5a10ae521c6369887083131b740c446b180ae444a25bc6cf096d0cb62a8832c81671ac405945478a8e4d02436cf5d122d00c600e803090bf039c9f8400582fa00123aac17d1f7502be0f880ae812f194c04b43139d7601e20c0cebb03010af615e831288df0af423745958eaa191c3208bd687030e042ca85b490a7068c5c9484980a247023efc31b0fbd20e6190831b162120a618f8828906f0c844ea483586422baa416c31b16f120a618d89fc90370c7c1908b2490230c7c18d8be8900f0c7c18d8bf48f1b15443c6851c889f197c04e8051048a113c13888da8fef1b343fb82b88bdb1b3c15f85ec86df0dbc1d6c0510759200e9dc88fa8fff1a0c00b44eb8da20dbc275935089cb09fc63c419789ca065a3fbc3c90bed1fce2a48d1c8d3f152c2a28bbe8bdb17b405a43a790c21efc42e872304fa238c34f40b58562045c05a82b886834944449870b148e1c2219fc341067e0e9a3c6c3c509961e323f8c6f10d6a1afc3768c23081e28323f7c31b064229b23ecc31b06422c323e7c31b063e2fc212fc25f10ad1f2618d832116251f0e2a48a508f6f152c51f47ad81621f0c80a47a78a8a2f2a3c7c13d005e10823c6c5751f0a4a2a3c2c6db26f11dd63208ac48ed30f147c2918a8ecf152c2a48d1e8e9347b492e91148e3b0f14915859d204e02c238dc6db0db22f52171c2e3063a0c5c58747179cfe3b322bcc6f10dda2a7a193c579064d1bfe37f93408e23152c67746ff8db61b645dc45b7863e16da37ac32106362c3a364c801031a4a2416146c58fb20d540ca850a8d7715245da466f8a96318231bc54b13dd18ae2a58b8e8c53152456046278c4e2bdc3218afa8c4f19143258bd68c3b033c10b861c85fb0ac417e461d866649422fcd1d3169e191469245eb8a962ec22f1c54b157d17762a4854b1a3517562a585491599102620483568ba30e541588116847308e435745c18a8a2eca2dfcb21192a07fc5f845b786422c822d9c5b3062e0c7458945b3964e0c645fb459b8cb643922ccc6f10dda3122224d1ed0ada1774224458b8b16339c3228b388b1719043248b36819715ac0654579862e0c74586449783fe25ba1d7c497075d15de37886ed162115ce1c985c08ae3090c11f80ef02bd14c6086812a898b1b6429884c48adf1bc43768bf4894b0d0c25245698c922d0a2aec4d10a69154e32293408a6319043248b6c8a5b299432289e289bf197412244c59ada19145b744a7817e034c259449d822e101224cc11709e9125e3c285c888ef085c12e8e16885b04e417743f18342069452943c3a68e17221d9c4a7092e03521aed0d502190cde1a28476864f2c8418c8bf085c72c8c18c8bf285570c7c18d8321160109b6261850a832f0c9c368413b8276065a11cc0f120e108d61a28343041f126425480d48417013414641178252045a100c7010b161a9a0cfc6cb0bd6142a0c1c7010d51054e1e185f4826b042c0ae4117824e00ca07fc10b0255)) (q (ReplayFast.packedGroup 6 0x4aa35cc04b0cba1ae438147b580a203fa3d6c7df109d1ae69a4804f0882216c9c29205017e1ae231bd38f0642274a1ebc4ad0c6e0f5a3adc28900191d461148da68e4700dc01a80028e3b03840d4470d80a20b1a372c2f11be222fa330c0f72421158e3308f87088d13968278e2507aa40fa1c8c56309ca2664711414989e20e440a4440585e2101493788be8c6f02e406384b48c57242c163422d81a6030411645a78d9a169c2d481170585178e2a581210ba70e1477b89088b7f07fc5aa45bb8f820d62272d039079e387a1edd0d30d250f662cb86650311005e1c08016877f098c34343818a2e144c2e9414786361202096c7052721005e27280170b7e2b9417885e314ce33a40368be3136226bc699862b0242152c6b48787070a23ac270875b0fae1fd40a383d907b620640968455070216ec7d383bf037e070c723462b8a3a1f6c687461b80a20ca4017812a8b7f16fc2f1c50d0ba7299c0d18d5e8b7f14742df8edf17c516fe6998a670ada47b474583230d92312c75f831b0902352a00bc0170a2a35740d18a64802f144400b420b9ede13c410540178a2a1fe400b858b9486068c68e40178a2a0bdc37583930dae3b1400b8bab0152003455d8c0706aa17ec2b7831b064633842c58f0908f5005e28a82f71d8a1bac1c985bf0c22077c2f185d3131a005c14883588bc72d9c41c85d31aa230e4378852c8ba711940d18a5c8b7f145417b8ec50dae1bac1c982fd0bf615bc0f483550646174c2df8649034627822e9ca55179e355c56d812100da0744775890b1c0116fe41c85bf0906068c4e58a0d13c21bc47f745bf979e355c61c8adb133e1e7c23d456f9ede150642482c68a5b1b5c4288819070a16d43618f1289cb328428a850888cb119486e88f28897232c332844a898f152c376864112e1102e67a854119f50fde2a28b3e87cb151463143b58a8a31ba1cdc54b0a8a34521ccc31f10590e4e2a587f281231e8c048438f808e3802151c4bb0545097e25d825e826f35dc450811d06fe04da151c6d30dc2215c2c986ed0efa0a8c831437b8bfa1eb2189c3251dfa256a181c4c7076a0e8c20242ff8a8a34da13fc0bf0621089e75d8f6f05820e3c1cd82b884170c4c75d8879058a131c1d182b882e31bb4443416f87260ae20a4c0b50585032e30381dc81770e6443c4021804202ec4fb81a1173102ee01086df05f21b6c37088610f7e02ec50f89cb0196278496a8325217a2832065c0210176287c4e586db0dc221843df88570f4a0c7c1138a0d064a23841a6814b0a120a04525830314c902ee0d080210176206c36d86e110ae1e8c3d2822717ea032c63b86711906142475f81492606374a065c50d019502ee0d080ba8197008428440bb8db61b8442b87a300421b7c17c82270ade201c05d8c770a960484270837f1ede32543f88c9f18d2046c28440bb92561b7c05d827f192902ee05d8c9f0c8e229c646908b18d102ee32c928f0a11017e5a886e516ad0086376802100be27a44dd80bb13a20c74322936311f627d431b828713d902ee010805f13d21b9c42c89bb0dda1b4c05d89f90c82435c23e831f07ee229c2a289f3269a27c205dc02100be27a436f82f9063e02ec10589f481771964376864311f6229c31b928f13e5017e0d0805f00421bb457588350c8a229c5c988fb0a1a18aa02fc1a100421bb436f82f90da623b402f8b9b0dce190442b90bd058220b45bc88fb05962e345c88417016a18aa02fc0210cb2017c8448b8c80bf008436f82f904162e5432186ed1726229c85e882c80431bb436f82f90da61b6c37088590176008402f82ff0536032c1bd8641063e0fdc45383e50502059c0b8816f1f123a8477c810b009a029c143812a87cb27143ed89c086f714b41bd40cb8db61b8442e872310b21bb436989bf144222544ea883704f6102c30d868f0a8a198c1f28a1680bf0684272864100421b6c370885710561e9436f82f905fe16fc2f185d3217a4de402f854517d6224c0658c6e8bc71b6c3b085d326f116fe28686db0dc2216437686d30bc6102c1438f5a8b6f068c58f44e5834213922a6c59d121d139605d82ff20fa1b6c3768895114e323c28684e4889f483c28542ff80421b7c17c844f0dbe0bfa227d2bf10923dba17fcebb04ff4afc7b785d1058102b62fe871c804302ec36d86e110b21bb436f82f90da600842db80ad0ea2286c3db83f6815b068436d86ed18e6325c2a58641268242f43e74021815a02ec36d86e110ae205437686df05f2190c71885b70a9a16fc85e8829268614fc386827f089e0bfc0e0802113b51c360108a448b7f190c3768a151442152c38693408a9b06842db86db0dc2215c40a8e310c8602b437686df05f2153485e85bf03821c349bc853f0cde113c2a58b1a889f1b7c22792be8e1b42f436f82ab10224afc2aa844f889e47022dfca8f124a2aa22a6c5b70db61b8442b8815015a02ec63c89090a990dee36d86e110ae1e9485e831f141e0dec9a145b78a1a02b213fc6db0dc221843df827f13811536289800c815b02ec36d86e110ae205442c86ed0dbe0be436980ad0ea215342db8e310f860fda2dbd0bd10524d0c45a8549140d1536376861b217a20a2056c1a10f5e1b7c17c86db0dda190c85e80ad0ec24d041558811257e0bf432f91c1009a0fb61218ec3048902b636f82f90176) (q (ReplayFast.packedGroup 6 0xbc4006850d09da07243fc905f038a0d3c07d8175232e04b20bac8071d7205b479040fb913213c493784ed069e0bc494081ed01f6371c27f8713027a4004212817520ca36cc78b814501c21c8c2b282830e2e094435840fb89861354136897703aa05dc09683311b661c8c07d8f1686633b240b68e7a825b3e6c09642cd8e2e0b34769420180160d3c0e2820110f10a3e0d987d68403002c1a78201052647b42564201801603dc0e286e505ee198444186a30d3a0804147851d085613bc25b82c486570a5c0f341c98d4612b20e2c2f700160d3c0e281c90dca0c0e03c8258850721fc6d941c980160d3c17b86e5038a0afc0e48259a3da14720e7c7a30ce107262a684f2838b002c1a782f70c261e8430b412d9b9205b46d741259ec21472080c259173d03ee07e8124814f184c256875a80a71694487400b80a6029c3ed80a700a60bc400588d101f61434162926f01ca0bf436686b91132086c28683570ff20c8c4008d7b1d7e001c08040fb814e002c029850d219a172481185c50e021b2c2d08357228e03ec27e92030b1903ee2b6850a8017002c02980a705ee03ec30a82c50d9e0acc2ce8357226603242f09114819304b4285400b814e0bdc02980fb0c2a167428682fd05e2047415f90cd04d221b436885311e6e12e426584fb009a221c09a821b0a1a0d243fc800b019207240e781c51675073e6d28143039d07264f58a27261228ca005c00b07ee2d240e2c6e710ae1e8c26d88a316a21f7c3c28b52820326e453a8a7314d61fbc2408a6c801715f46d281cf02f2071425e806d07a21c74080800a838b1fbc0a189cf1386273426389ca81f7195407d82c50d9e1b3415981c91336171c355858504ca0d5c899850a81f7195428690cd0b8e1b2c2d081c913361aac2c2858106ae451c28540a780a60bdc17880a70c2e03ec93090892116143417e81c524de003410d850d0aaa1fe46bd85e3000e110c21f85df0b19071615f80530a1a0bf417b80a70c2e03ec845908924c2155437282f106ae1fe46bd800d0bc6071410d8007087e4d6a0e2d26106620ccc203833481f70bdc053861700a60bc428682fd01f60b141d283570ff220046bd81b3110103ee029850d05fa0bdc053861705e20e941ab87f9228e35ec0d98e351ebe050c4e040a780a6046c05382fd00a60bc407d82c524de1b3c36682b3038a072417b861305e20d5c3fc913305061c0441a84fd0b190a0e0e487030d5616142f0850a81f7029c17e805305e20c0c07d81c586560a0c10d83a506921fe46bd81c4865719346d540fb857e1b9407d8dab0e021934204861d1ec611dc1958886866b221c7b182170657159c08583a8838b06cc71a8fc120560714809430385ee184c9318052814f1434029c2f700a6029c0dec2870a39029e05382c505ee014c37285ed0a39060e222927f051100be01783aa814f029c17b915c814f0bdc28e80530aae04a446784c3057e1b9417b83571ec2185c8e684d721520cac00683350306045c20b80a68307194487a8d7b037a060c11cc3770511060e21f800714ee068c4dc40a7898604a446782bf0dca135c1958d7b0ca218fc08b88a1087e0dd4144405385ee029c372851d00a601e603c830280a7029c16282f105621fe417b851d0d9a014c2768703030635ec3098617106a064e27e89108307029c16282f70a3a014c27687030c7e49bc006835710020ac40c18613116238bc940889921a21fbc2bc884c83070bdc28e805305e2029c00682c506ae200415887f9080a013c0c184ad0c2e06c475c81631f2d060e05382f70a3a0bc416282b10ff213b438186cd030619dc2f84183906a1a541b24053814e0b14159835722660bc415887f905ee147436686cf09ea1c040c18d7b0c26185c202819300a5060e17b851d014e0b1436784f50e020bc4937800d06ae2004159913305621fe43668183080a014c0c984ad0c2e21220c9c23903261aac2f088ae8327224c0788192880b0b1415991330dca1fdc2024183801a184c0c188b1895a21260d88f2102c23e5a0d8cac109062b1a0c1c6130e021abc0c190710e0a03c4122863d036221223fbc7f7079222be382826c90f3003438585df89fa0a220b2cf370eb5029e15f86e505ee14748ae84c309de233c09485df02ca057c05380c110f238bc26b8617001a257c14445df85ee147409488cf09de130c8ae8357057e1b9426b84f3065604c42ef84ad001a0a24454c3771e6d177e28e84c306ae4a042ef8d7b14e2001c87a92d32341228617b888721a24ee43f7884d800e20de53b88a7150113ce30a8613133613cc41b46a788d212d224dc13f1bb9102624d84ab0d461022147c70103061a9c14790df1099225641c92250fb1221e1578f630c3a05ea41bc887106d224e34c87f90bed221e32a8f38906f19542e386cd0b4220da43fc87d03e21c5a424c00714e104c60728129026120de08b82c4900f201c51a48358d2a4eca416c9a715610b5616a8e00903737c403f4807890628e2114cf331e7a08a473743538bee4e4489c835285ab3f8c1e98fe685070b549b0828281f703ec2ef8dbf1c5d178e2f189b88ff344e495783568fe7014429847f180a20eaa2f1ca7914fa178c53947d79f26058c759442b88564c8212cc1d11959095e80e901b07a23842128c25104b2095c80847c39072200a3dbc02f003e) (ReplayFast.packedGroup 6 0x15ac44282ed0e150c6601092610631109602d8411084a19240d38d52884b069c5ae44198db21b6c5ea86b50db21b6c9338bdc882f4d0437786f10d7e103c50240b3816631cc0908a1a816710446398c7f143602cc71f40fb834a07ba02dc05b01f5104620886490c96325a208cb270c8e2c82202cf63080a05ea204c283144510160678217061d0f6e61381d3178d0f1e0a58d44876b324c5f9864727190eae78e840a825b04b45b843a9863a41621d1c45f1066368469a43a189e2186a1becf37051109f613e872886cb31345f28a691a6a051c6a6435994c2068464c4353984a0484507407b80f62ddc3238b6a866b3e6c24d8dc883df192c3238b6080ab01540f781ec80b7016c32389de86670e8c24b416f874205ba198cd330b7e309a195c26d065635aa18cc89106310cae3238d1086074e2c11f42f18a96151468c42cd8a960ed214ed32511b1053627e814c852741d4659428f8daa1b5c51f428383460684648426d8c8e341a12cc6d51db509461f88a1c849738c49678d6e82d31b840b488570dee1bbc37892f3185508ee33f91fc845b2f4c3bd8d3c841715d49a284d12316107431684d284031bbc3788c3283df192432389df03462d7202ac05500b507b64f181a316c1076637786f11855075637786f1186107266b9911f1ad505a6370934110ae20540b441bd883247a20b4c7d9259e1bd2096ca631a5e351c1908926824b0494324864716810496682864b168d03ee02d89e2814f29a40d18d6080f719243258d6a80b719243258a5e80ab192432581a31aa5002e00580550afa011c315890b00f64d1c03e82f10dca49bc162850d003a006c00f80bf017a030406b80f301ea1b3c36687f9027a48741ab80fb22be3afc88a856d08924d6c285909f0e020f2c2f0863b0b8e003402d800702d2178c0bc88770e2e07bc1258fc71eea1de47e5407992160b1202ac00b014e0bc417b934700fa242c03d80bf017a03cc07a82c5003a006c00f81e5027a1b3c366805506ae01e432a85c680f3030403c8613079606f435640798cee4e1c4884055814e002c485926f00fa02fc02380f3058a1b3c07d86e505ee015403c851c81f708f41228653282d015617882f70016242c937800d0c2e01f405e82c5008e03cc03d801b243a1b34367813d003a02fc0f2801f01ea03049a386e5042a001c1ab81250796147428585ed122a1c14466842701f604b402a880710ee07240f7813f1dcd072609f8ef4824b185c2f2857716ce049443b871703de21f2096d0351ff607bc7e441258fde20da053c62b001501567af83cf1ec9002e76f800b06b2049402a407f856604f202ac00b06b2015403f908b00161454286856f0016185c1d280a70fc501fe00583591036002c16086cd0d9e0b1c85e80551f4a3e3403f82610d920a7405e80f70a1a44542b6844922064d6c29887f30a161c0400f85811e92029c147407fa3da015600591fb00fe002c02a92831e1e36a41954055801601fc2888541001604b402a865b1e9104b6005807f10f601fc005812c838b068c50141498906191c1ed4131950e068c4dd412d8dd60b0436786cd0566493c19d813d019213f409841018ca23efc392407f9dbe01fa05ac895268101fe28e80550016155c8e5810100fe04b493f855700fe0b1c1608287025205dc05a83c70b76111432f86510ac60d62096c3c9029101fe6f8812d00fd05262d380b5121d040600580550aae472c08086150986002c85e82c705820a1c4678095001a04a436682b100660524144837d082216ea080c55723960402096c65f1f7d040616082870c2e17ba02acedf00aa04b408041318bc21c1a096c00b09fa1bac28882c72382007c2c087068203002c02a8511025a12b417e85410ff204c408083911059040600585110a821bac3088f6f045a0b1c13482c10d9e42f417e821b0ff212b40e285112382007c375861104d210841c88ab1195e0404360413185821b34367851105fa0d4c94182c70a22470400c82c10d9e04c40e2c6c52206493c0dec7050a1506c60ba828881f7185425681b1202e41bc07d907280ab015428e413185221ffa07dc61f1589029e1608fb9056244e202ac00b058e04b40e2861501f6002c09380a700aa4bec16085d10261029e09681c50c2a002c25681bd055e0ac404a800d022e029c1b584e4838b002c16380fb025a002c9c182c10562072430b81c51f7222f408b41c9858204a49c1820b25f60d5415c82b30fa61fda0e2c3c90bdd029e30a812709e204c405341bd80160b02096cedf025905de38681d8825b03ec092c2970526206c0f340fb86b2002e00580fb024a0d3c37282f723da457428e85ed0589049607d82f7024a1f6c0de412581f60bdc092908b0cbe3c12092c00b069e071443c80fb00160d3c17b81251f4a04b2092c4a3024904b68f687c081f704b40ba80fb00160d3c37282f7060505d627890cc825b071407d800b069e1b9417b80e50b8a168c2d0811704b103ee0058201074a143427681c90e060bc427881c5001a03ec149823b02ea04b46e385011b66051478b40fb84020e94278800d0016143427681c9038a226407d850102ee04b40ba4177801608041d284f1069e03ec280926f234e226417887f909da130c82f81c525023b840ea812d06620a0c16689ba81f708041d284f124de469c005930f1132))))) (q (q (q (ReplayFast.packedGroup 6 0xaac35c801d0aaa4cdc2c6401d85561f8c36987210de214340c686b9109e2164327859f23da15b48bd8191222a007405e82f9215a14c46dd90e913911f8e2b691ed22f602f488a9025053619243f1851305f201f430a92a68fc706342868a7314ea29ec36c8e3f13711c868f683230e4231145898aa117ee43a489d92d48e4314340c68c1b222a198c15587e30fee1bbc2b38c2d152e1c845c047f78da6213c42c87f721022ba45bc827910811fde3698a6d07522a3a3f1c18d0a1a19245878b09160e1b6471f89d28a53194c33e85290f251f5e61e81a517f117f6572872917c502669be865d0bfa3f5c4368ff9089a090c181809910b514a629487028fa71b6c33047c19a62352444b8d768bfb17f49be469f92d205cc67b432186420c6c582461d9a82297c3388d2688ef1ae434f847713021b6c30e47bd8556112447d456580422dcc2828a8115a62abc2a585648f0f141413d8ed70f0d1ee65bb8c4d1ae6328c6a681ff029609e47c0478797f232843c38c868b27164c3d9c1c104b11eb625682931b351e6614d8a8115ca2a8c4328ad90f0f07fc0a58f808f0b29b454c8171153d1dc63b88b7c8ef7420478f91448ee31b8442e88251826451460b4691984a2dfc8a28c208a8300849a5800f0a0a1114240854103a720cc43387b9104244c40e986908903312c6138c4d0dae1904240431385f215ba0e4c6d504fa20cc427879f0f72208440b869106260722240c505188e312c3b88c4d090245121ecc3d9188115ae9c081e887b335a46b58d6517b615ac1ec42f58b26229417a477997821ec45e2474d84d223441f986148e931ecc134422791a2185417c82268e530c941fe462f8c5e31ea391c64717751c76323875f18d600c468446958d2a30f238bc1a508111a566488d3d15be052c34a471397a61b746ad47119f86356c87d8d84816b070432580b4824317e4321812113c11b964e38acf0ce22b52225c6d32772344c370885710ba21643d188250dca4d043d687c90dea20e46bb844a8dcb2d646bb874c8897165c22546c58316328225ec00f04961b5c25e46c18ad2161637088610f7e06942c2461f80422f8c30f8ca08caf195c5944357964e2c4c5b7935f15f9017e321805e85ff1f6417f88fa84d7360c0f5826b06ad1ae62a2854b15951ac66c28d0a831709ec332868f107a20fc4158823031645145c4406b905e01ac68546ad9b2e12f2351c2811b3115a62b4864915de2c140188b188d2b2f4c6ad875518791a460108b9d193a328c8a28ca0897b00842828b730e82069425e83fc8cdf18ec55745e98caa171c75785e88c3f312c6a5861f1add15965728ad3151a2a8c0ff86d70ac903ee37c80fa8cc3110c9a0465795fe2dc458a861f16b518ee0d28ade8b0b2d842c292d48c6735346518ae71ae2313430f8be48c5f34645e38d2f15a6309c30fc14b0ea9187613d84388a5314a4383449b89362d2217fc54905fd0eae67f83ab19f1113e88a856d089d06368f68ebf031a446a222c31f06362fe20a3ca23173a051c5fc41ef83de1112308ca210346323a2f6c5090cca0fc22f5c4830b06203c348442b885630d22f1c6ef0de22812213c55508d909f63c386431c55092e6138bc718f62d5469a833104f9072612581c88283195c21381408ba31ef44388505001e309c5e38c7b06621592213d0b723fe109a2b5c56b1931131e00784c68277035423f8345027501ee438807b0556080417880a706b204b42dfce2d109d16ee32d86cd1c720ae22d9cca10342299a27ad26109a1053e27a814f072916862798408828f051c64345859876323c1928bd08aef45ac8cb43958cea0e54082456b98820c945ed45678dde1bc45f64565863e3b2c43345638daa1eba279c1a109e510160e584048a9f1b2c88a91ed0ada18bc243850b0a260dda0a6c575099606bc385850b031a05322a1c4ff035d000e7448ed50005150636b8cf28a4b3aec26445058de21bb462544f5a12643d438444f3834a29620cdd1330335136e05f84d7868e0b82268c74923da15b4068917a898f321c3cc8c7a897b30f41928bd2896f3b5c251401d803e0074340867f042a107c31d418f899e1414899870a82b7056c0c6818f0e15128e0d089e489371924688405b90ae1e8c1f8805a892f08dc3198446812f025c026812e87371bec93393ba872b473c38341558d9214f201cc03902a90cce1ca8116864f0ccc48740b5a77202d4193839a8903207c43343278dc2489442b88152526350c2a18d2a85c70b8c19381d911f50b8e24086b70d6a1b64171825889031b8497a8857102a16cc19392cf05c5059e0b386e6874f1bc460b42cd8dce1b4c0b3c2ab02ce0b3423b83a7130111de2a585451695059e42c884f0dde1bc40ea8bed074e2c2201ec1670079117e33e9375038e1c2207dc2ab08324d0420880fb034a1112224c6f10dde2fb40d28c28888b354c3248b5c88871bbc3788c0e88570c945e64319a6824d0c36c8b8485db130c15f8127025220ea059c54f0a1e149202dcc8118ea19c450e403d807a049418c8c110de21c4447d403d86320084176805b14122e0c60f803d1855016e059839b0de223ec0d0805a82cf049418c816708561bc460b86f117d21ad437086f1074e2c1221fc40f140110ae933936482cf19bc2f586e710ae1e940b3854b1819059e0b388e085db) (ReplayFast.packedGroup 6 0x2b9c88a850d031a02640ad829b21261ee200ec59d0cfa117c6e0801d0bed012e07d804b081214340a38c7a8097037c07d804b001e072428284f323da14340c6832310e2422c17884b681bf03ec636804b01f609b400781c90a0a037c67f87d703a621c456487291779074e00780fb0096037c0e48563088a1414136863b050233fc419883d0d26143c14941c98b4a19f422f8edc81bf09b422291150a1a0634331867d0fc221c49dc8833107a08bc564404b81f6003c02580df085231ec2048147a3da0634191814681bf03ec0258c6c815b09ec594404b81f6037c00781c90502012c0568429062612f2056c44523da14340c6832305e2422c5b981d28097072414080fb01be1414007859d088a4d2c0fe8cff042202b432e804b1d760a4c193869324f620f442386d70f4a1efc1ed4211850212f414d8cff269614142ce8445121e0ac41bd87ac83fb4d2c007844523da143419187e10132074e28290990dae092a0e4c0fb01be19bc28683130ac9037e007859d0cfa117c38c8dc101be17da07dc00f0042169433e845f0bee3b7438c8dc101bf0074018c03104ce0d1c05e829f01be13e48af40df809610c426f4031879219f44db85a50a32140c2dd86d0803b0f2433e8f70801f00c40078d7117ca31345738ca30eaa052c6a6818d0e81003e0188445003a037c27a81fd001e03ec64c8bf9193a2e7455786d50c8e1bc42c886dd054a42540e4825b0552321c25d8c7a81f700c400e80df09ea003c0fe865f088a03ec282827d0fae08441ec86d50bfa214414c866503a62f7a007c00f01663da2108cae315be2b9457085490cca1b5414c885083fb048c18940fb81be13d401882b681bf00c46368031003a037c07d865d0e9a134409185411779048e05d8615093903ee14084f304da47b4286818d06461f8443882010f01037e56480318da6008401880df01f613d412d87490552048c64d8b9b17ee325c6428c790db243a42c8825e8247112436d86e110ae21543d2879d02464d7c1e388e08247069461d40fb81be00c4010801d0e9a31ac83f80fb101a0e9c5dd86db26861b849858c1726be1c746b140fba0fe0084329911523da15b4286818d0f52198c340917b1302075437080bd2682215c42e829f047e1e9441281fd01f6047e3918bd881f741e4622840d187d037e0188aad01be13d419240df958e00c6010801d01f60c14018822704b61d242b38c7d0c1e0aa406f811f0732226a08fc0210db642041da934110ba1f3c412840d0cc608440f482f90455037e63e85670da6191c38d8bf118fe2e544948c9318e638fc15286e103a212ec06f885710aa1df4091811f0f3a0b42154c7490c1e0aa2113c03101f600843a682270de22fa2113cf5b10220d5c369884f10b242048748b9680630c1407d8021050200c412d87490c1e089c1548d13069a0c7c47d434d8dde1bc46ce8b811b06100a154c4c30a1e0be46e7862b1f71089e14086fb0c8e1c6c37088610f7e0d340d2842a80630c1414080fb0042089c676874d0062204447d86b508860aa421c4227860a03ec010801d098602cc6e7822707ca183c0188369073200f63bb803d17010da61b484038dde1bc46c981d1185900c6323877f1a0200c45db4305a74a03ee00e80210ca644548f6856d031a422c381868122f6089c29f80bd0c1e0a7c07d83050ace2e341ab83698db620449a043578c8e319a182c28105f2408207dc75f154e0c7c3e98a82803b007426880210e820074268802116e619bc07d8c9d0d8a2ca207dc01d09a20084337829b050212f405982f91ed21ab200ec0fb003a168215bc25b034a1a5207dc01d05561b4c15b835706d2096c0ea80fb0816213c3d3842518f903ee1b4825b003a0adc1ab82ab01f611dc64d841118f22e6c6428bf721d2052c15288570f4a1ff4182924103fa100c8db4477884a11260d28bd0884b1b6c2c240fb856e0da412d81d5003a0c6407d4369803a0adc36982ab101a0da4205884f0de230ec0d28bf6881721648748d59034a326a1b4c01d056e0d5c5dd8c6b0db61b021abcaad064b069456e42b7803a0aac1ab82b70166096c676840b0de22fa414d82f90d450ade1ab801d05360aac224832511f6344c63e850f06320be430982b6864b00741ab84490c92191c212832515ea069457543258da60aac36d908110ae215443087a30ffa1e743df832516022c7458f8b1b16462354152814b034612ec6bb81d124821df4091811f06d23c92192c281069a0c940d28b0a884b0c64212440b8ad223ea1f2c40b0b824e5401883e484b34d0435b86d90e3609640e08af88753213c42c934321d22a221abc01d27490c662cf9393064e170c2878614807b1bbc18c401d831a0074319850d031a18bc36b820105e247b40ad8323222a4094331829b007a0d5c32b84f504f6342c1d48bf9173a321c0e8814b1ef10d5e1008a811dae2aba01ec4f5093500760c6850d05561c84378801d007a11f41ab89810f5213d4092934086af1c8437886d3222a198c0c6850d05561f8c23b9334807b14349ad8555007900768f68323003a1ea42c684f50dc22154430879d0f7e0d5c96a8c6a8b1b1ea40c6850d15a22b5c71f89cc803b1c8437886d3222a198c0c6850d05561f8c00e84771082213c13d828110b24204575401d8fc61c8437886d30ada4454331818d0a1a)) (q (ReplayFast.packedGroup 6 0x128401882f9068e143c05f826100fe1aac7b092c880ff130c38085a7121e17dc158817707921262013c031004d00f69488d84804f003c7b0850d001e018c013402da5ce1132013c021002f1c5c34a400f801e002c01e83c50a1e005c00c802725fa22fc09582c306aa1b3c36680c8802f003c005803d003a00b4287878d01f6029c469807f0132191c3788d13012a077c1a48107002e02440ed818b0b2627945aa8b5b11ce05ca07dc07f0de2003c005803d003a00b4287878d1a2604dc005809511a6077c08380910b2a03ea09bc07f001e002c01e801d005a143c3c686db0016143c689809511a621c40ef81070dc2024442b8b67133d01fe007801d038a003c005803d003a00b4287878d11a621c403f40fb828e23ea03fc00b003a143c689809511a6077c08386e72772215c0488b670f0a01fc0a3883280ff344c5b387c327721b6c03f922d05fd024632f8091092a0a44293409586724d5a048c4f708fe505c951407f96222c2458682a3160d00f6007801d04d600b40e4815b0016143c01e80a70dce215c04a860f0f4604dc0ea8d130636187420c807f039e02445e881a313f1024636980911a76068c526407f9a2e34b4568933f178900f6007801d04d600b40e4815b0016143c01e860f029605ac07d403d801e0074135800b005a143c0e48d1302b60d2401e807e8393096c06f414b838a04f40c5818903a23dfc0a58d3d0346293a0e2cc3d034628420b5c31b02d61bc468986e724ce106442b87a30dca07145e48e3f13e907160e28a5b267e29220e2ce3f034634da0b5cd131fe21b8442b87790f62348c567933f1a2903ee68980fb04d6071432386e710ae1e8c0b589e70ce22e020b5c7a302b61b6c20b86f70392074c71f8d77141605ac99541d3940a068c61441c9952e38fc4de41c58e36282471f8c2a81f7071460e4095801e0074135800b005a143c2cd80fb02b6344c01e93b9089a025405386d30dce215c3d187c1039207b432287c91065073e18d88a71a7619c452b41c98ade464c145818d869e0b8209bcc31184a0d4c6bb40958016143c689834900ff01fc00b8095027a190409b86d703160624129914483172b7c0d189ce826f19045e38ad31a3207448a2814b104236241654095988e2a8c5c48c27186628448a281cf104101fe005850f0cb601fc09b8d132772025209bc6410dce215c3d1865b0b16062c09b8a4a83171e8c33881a31a71047e4e581a315b501fe025811f0dce215c42e87a3104a04dc03f411f952e30b43bd8b8080ff1a4454a404b941a30bc611892f188500f6007800b005a0e5c134402d801e002c016803d03be0f1426585750e164dd43b4850b06761e3a01ec00f007a012c08f802d003a01fc60c4125875a0b1203fc07f0016041c1c0831b01322b24679869f1475041e00583c50b4a19f49ba81070e1102666aa81a314c101fe31f875d024a1c0c2948558807b047c007802d03be002c1e2807f271217bc2668421013200f42ba876881330bf4180407f801e002c01683c5007a132c2ba93450a161c2c99d819100fd00f608f800f003a1564381803d0c7e33b43788095863623ea01ec01d16fa1b6c6768c0d087e12ec607402d801e025400e804b0c1e09ac01e8ac9183202642ba934501be1c2c3318323067600b46858bbd03a21b74265850b07621764413872708f502660ad813d013206265e981a313f504f653181a31ab502660e880991efd047e018800e8133052c67b403d801e007402586d3006233b401e83a701321b9c42b88550f3a305c09e85750e160c8c4cf8d0908f6047a09ec00f003a00c401e8c170dce215c67686d30ab21c0c31f899e807b003c0258031003a00f42ba93450e16198c1918188805b488409e802d0036082a0c4cced031a06240c58b7d1822420442e8825081a304a0c4c6470efe1d2c677871b176e340420786c303110636676875f1526062e378816986361bfa01ec00f009600c400e85590e06062c31f844319da1bfc0b48653007a33b436d938f0ee230520b4c1470fb21f7c36d908102d2215c0e087a30c6e19c459f418b806200742ac870302621b6c31f8ced271e2a4a04cc80d15422a2c18d875f268500f635d8b7d063600f2035ca97153629b437784748097003c005801d01f60dec0f480950062012c06f844d0ab2056c3818fd70c7e0264564806b1ae235cc6a68b7717ca31340e8814b1bcd01ae564806b17be2f8c0c58afe80d72b240ed848103b6141467f8d0f1692062c0ff8d2f00d61b5c4284099801e002c07d837b012a00c400e804b01be1564381863f1fae026440685990f9206345ee8bd10a8e2f120c6c599268503ee01882fc8133003c00e80950062012c06f855901321c0c7eb863f01f61bd441c877b028f0c6c46240fba77233b447d40df899615d49a2870b04de1a1c350847312b90266007801d012a00c402585790eea33b436985591fae1fbc1d4404b8016193c2cf87030ab2132c36882b105660ef413440318a1e002a00ec5130015003e007804b003a07240108ca3034a35842868098803b0074025800f085200c465180df013321bc0c683648063003c00e865b0b3a008433e845f0f261c6401885f6803b012c00780991946008400e81c88133012c00780990392008468840998096003c00e80210132037e0d28d608133012c007801d0042) (q (ReplayFast.packedGroup 6 0xab49b883e90b8e1b2c045928900b6048c121809d01be13241a1842c80b719740e5805b0ae24ba412e831080b7072c26f815302be4ba413f4031803a003c00380990176183c28684c3055a243c76f84ef09e2143c091890b001a05dc32f919310c6060a00ec00f01320ab400e93110aea4d14385862d068a4a248c5401d813204d40078edf000e051c8fd82ed029a183c00e81cb0ca60ab410c851d0062016c121809d01be0d0c09c405b8062001c0078edf028e47ec04c82ed029a183c00e851d1a2604d443881cb0ca60ab410c811d041a037c122827123ca39d407d837f00a21fcc09c858f0646016c2228359014e080473c864703ae426463a405b86fe344c08e86e710ae20543d1805b09c21dcc2da81d9106503ee20084971e6d016e37986fb0dce344c0e5837f00a204e419187bb00b61ebc463861081bf027404d8033027611fc1e08e428063001c0078edf028e47ec04c82ed029a183c00e8d13055a0dbc221807f0062054203fc8111a26110c28e860f10e209c48f2810708021404177832300aa0cac0b440559a2623ec3dd839b0c2100c602680310ebe046c564401d85da072c00782ad0432422c2a7836f06c2144c0c5800c800f003c76f82ab01320ab4003801d16ce01543db81cb06ba086c2d78049262201fc09a93b9023d0156007801d1dbe0264286850f121601fc9d2401d800e037c04c800700aa003c76f807b0a3a0f340e5821b0556047409a8d13277203ec5b98799014e16cc096805f0cca1a3c00e883c81f7344c3de84c5089501ee289842708da433430a87010b91015600782ad121e143409381290a1e0a1c264817f1216185449a83d70361001e0078edf0536026415682190302183c08080070a3a01549888575065a03ec06483eb1c8501560078edf1a2601ec02a87bd06b219bc0e080ad89462ca2003c1cb0c1e0a6c1558337222a47b42b6851304764a2434090d112161fc400683cb1d7e01fc1448e43025600640268407000e06cc0564101855a0864487850d024e04a4277850f0b5a1c9485d8101121600341e580b9096606c20c0c319029904e617784ff02721c3c0198681017206020c5c6530a9e17341be418985ce063c177418586b210241008d1305564e7425141578b6e275203dc05500f6344c17140fb8aea03ec9a28345130a055c8c54181853e468a0bbc4ad047105ce4b5895711f501ae34d806a82cf0c8c0b3416b8cb605aa0b3c8710536059c17880950f3104c62d281310da105c632e816b8b3a1fcc2e341698f0231b20a9c23f047a19740a7c04d06b905362cf87f304d102563dc87870129052e0d081a50089051e0468089017203143b5413da31e479411e4123855a4b9c97692e926c21c3c27f82ee817704a4093800f055a048c29280bb030210a42754137800e35ec4564131a6ea14bc459412191f625aa08fc6b911f61e6208dc81111f5041e2538e7481f7465c17740c99af64e9205ac561258102b653c8a7f14ea29ec540884b0a8a231a04cc00f1e564afa007c00f013215d474591c48133003c0568099238902b6937800e81330abc865822302f502565ba8b2916ee1bb41fe407f85362402035c69901f2106a031c6750c7a1aac107861280bf21d4056404b8d06054a01ec1e11c6100c62eb93851af500ae1578315061e080a013c28908020032011c6810cfe035200ec82b10661b5c3598d330662188a00bc8330f3e4d7a007c00f1e52005c2658575263e1b1c488870b003a002c0f38185067611e43b28023231500760078017268a19ec2ba870b0d8e0be41a386c903224b6c0a64017801e3ca400b89110cee15ec018801d0016079c1b8860123ad0076007801724c619dc013801d1e16147200ec00f002e498c0188493004e1e84488857b068e099c9398021088a0c8c2ad85591c5e1f5c2e880950459005e0078017244e005c0058027001e079c00e8479052e12a443880632772024403f92a30056198c025803d027a02642c8818b00be01ac6c28813103e10340c4406b8346279202fcbd30e262d8c1528710807b2c546238aa31712310401e840c809721c402593b91a260c6c03580c900be189c12c405fa772344c36d80b52682048402f40c98e361b849a0885d0bf2189c41280c90c8a1e245b240c99a7e38fc52e40b58db602d2035d3b91a2604c408f86db00d6190c9a0406b8aa629e2025cd1300d6032402586e710ae2174412817115d22c3c2068b0c8193344c0358c37186a2c2c36c80b480d72a743f7806a80ff003c00b81e7052e002c2548063004e11e4438801d0ab238bc03f80c9159204f404c859116921ac44098cf7277233cc0c484bb054a3c6a064c00f002e079c14b800b0952018c013801d08f21564717807f1a064ee4689816880ff344c60c8b7d0db6340c190866080c7193497b4017801e018c010807f0236005a04ac0210e2d01fe0318021002e018c0078f290846008417c8027222a47b42b6911b017a306403f83130cb2024411f869b0d3a144c00683a500fa1392048c2fd089901fe010815b029e2b2430f865703fe40247c1900d0a4233da031c00f0c9a0e54082867500c6098413387190c7a1aac24f8612804f003c01880270aea24440594031803202e406180c525fa377c91390ad00420be41a389311236240c47488aa804f003c261850d004e24443d086770af6) (ReplayFast.packedGroup 6 0x19441c982211c624e64873805f0ec1048e1728cec822f045408b8d7a820304043a24121820a094208fd18f1af5046e28b800a822f02cc1df410f801631740d08a3080eb038403a410780ba021c22d912c820b0fc40d18c8a8203068c0d08c8e81f317ec9bd40d589fe035438540b5a4de0b1c07c82c50bde03ec05a82c7058a0acc0cd833481f7001c17b83eb00fa13f406e870a816b03e416286cd000e49bc16382f7056217bc05a85f10cee145427e870b018a35ec9d140b59b9602d207cc0070dd20b1a075c50310e5037e32385be81bb02fc05e834681ab06442a140d381ba1f42067c45310d5031e18492a88187033c06140c5a56e0984061c0bd053d02ee0f180b58e12071c38340b381a6459a058c69d033102be95b8708805f006c01740ad8a96270a054c0bd2439029e29d90250e110276485934701c9026e6d9808f07a6121204cce6b02860f447aa40959fc611847f440918bf61baa001c003090a0f3c047c89f1d1a3b62045c5490a962d3203dc4fb237101ae03d838500d501fe37886ed141901ee323852c80d71af435f80a911ca1362031c64b0f65008e3288213025e027404d806301120aec237830f067e008c20a863880a7014c1f6406580ca001a031c5ab0379017e82d8006806303a48a14019803200c202dc4130ab9014e026805280ab09341a5828480a70c0c0af80bf0439012e36f800680934cec90780268063030c04680b9018a031c4b990ad0061004e2d281fb0261003e0468030800f001c00782b5055a0264085804923f6004c16f822302b24c442ba819e8027001c00782b5055a0cf400940499ace0ad419e82ad25da004e1778e930aea3ba2003c00f000e004c15691fb05b60076384870b09ee1582009c007001e004c02482fd003a22ec2528f2924c6244433b8e2f0aea016c2ac85a5065e464c031828c803b003c02491fb1dbe4afc00982fd003a001c029805f089a04f402584cb0aea01aa025c049001e3b7c0a3801d00264afc003805300be147402a804b078a01ec365808b0bea1a1406a82ad05fa1134266807f01d603bc20082430cbe049202ac07b0d96004c007800700923b7c95f801d00a6017c28e83c5055a0bf4226814723f613342ed807f07e60fe402a914709fe1c3a02ac2711a264ee443882ef0a160c8c1a1847f216e03bc12184470c7e204402a9099081101fe009800f000e012476f92bf003a014c02f8d1327720bf4226811d10e2464c3ae811b1832052c263407b8026003c00380491dbe4afc00e805300be344c9dc82fd089a0474438913f1dba14c425c8663009a090c11e863f0cbe09c408d88110745017e76f814723f60bf415691ed073e02448a3844f021e0134121823d0e0239d49ad40498026001c02486772362498c28e4049802602640e5801d000e003c029821b0092132c2ba91fb00be01ae92491470e15012602486cb000e00740298099026a004c0e5821b001e3b7c02f93b910e20aac6898b6710a220643de83590f3202b44cb85b280bf003c76f8007055a47b4227848723f5012604c800f002614c402680490032001c00e8edd0d061a1402981350396086c76f829b00be04ec07c80bd0a3a0f141f082090be5017e5b3800f1dbe059c8f6405ba2b644fa029c5a50cfa3b72009c00f1dbe001c156890f00a616a402d8013119e065c044828d028d016e0078edf000e0ab448785a90986014c00e84cd011e0264094811701724c5c856803100b6255c7b089930556340c090405b8a1e185a018c089026d0076003800f055a153400e81710589007600782ad000e3fdc26584cf02ba02c42a68ef11dbe172c164809903960534095816b1216086c00c804d03be062419183450686035406b8b4505360b343f08799015a28ec04a87b900be36946c88d8f00da02ba003c01d000e02640e592cd25821c2200ec007001e0ab448784c3036e02d49668708800f001c794800f094a22ec04c801d0062072c10e805b0cb2090c0a9806381120de202dc0990062072c3db801d001e001c156805b06ba16bc00c804900a2013489f818900c601ac28e82351f6d01ae45d806b1e01018e00780071176129479480990062007402d835d00320354028804903961edc2d782ad0956018c289816480c7016c289861280b70264018801d000e3ca432a805b0196439428e87b7028217a42de87f280b7026401887b7003a003c00388bb25123ca4210805b13364bbc2ac405b801e12940e5821d0f6e3b7c88a91ed0ada47ec243805b0542401a02dc6550f6e181c2c090cd25ae142a018c01d000e02642618129005a00c432c84dd060500c60078edf0a1a007400380b300623d84681807b00b6018a03dc62919f20eac0e083f680c70a0c51d405b9a060aac4014031801e3b7c155801d01664ee404c8129024e0ab44878007050e132414e8172803b003c76f80071e52129445d8099055a08646ef864d020a19d436380d50646445400e814d00c609c414a8871030a0aac68987bb0ace1ebc0ab864b11f50076156890f0b5a045a003c0070132007401881cb00b60d74026807b0cbe0fb203dc00f055a026401881cb003a1edc02d85af26220d740268051000e3b7c95682ef25d2054c121807f0e0211b202dc0070cba00c400e800f1dbe051c04c82ad00f6147405385c903ba014407f805a814f19740e587b723f6)))) (q (q (ReplayFast.packedGroup 6 0x44066800880233f9c000803b00223f840748009079a00147f987350fda00f47f4857f070d004600483df1fc60fd47008051002204ac08480f0806b0fcc7f5400980024d6403480351fc2004403980090ec601847f58fe70bfe1edc9014073800a002c103406980221472030c0351fc2000400487630d4e3f9a01ac03500220156028812a80a71a944d34035802200bc08685bd1fd500460088fe709aa00042788fe100a600d401dd0f71c0100d6004800500763fcc39687c500c200d47f1405380223f9c2788fe100121354002800126b2380401d8ff30e5a1f1403d838c801300041e783d51fc6002470040118002004406684ad1e5212ba008c55709aa13c47f085cf1c020004070801100a61d8c234804109690046070803b000a01c4395872d0e9e1f1403083891fc6004428088431e7d014e01d8005079a0f8c0388fe30e5a1f14030404d8a2a001a020d1ad1fd500e62198702806b0fa47f540058002001470080351e7e04fc87b8eea806b00147008feb006a3f9c00090a51fc214041ff91f71fc6011c7ce8fd51d3208c402040359fd6001416c8e0080631444003400585820ab40028e9900ce0b5c6e381631ef500163668067028a3bac16b8001009a14040508531245e13c428787630019000605e8001000a3a640768069000a3a640768e0100ae03bc7ea80391fd205f401a8fe70afe014c22b800101ea035c05e80311fa201cc10f89a700ea015439587310e6a3f7c3b787ed018e06a44348f7b04ee2022018c05702fa15fc22b8085049219b43e880310ede1cbc0d4828100e901ce0028e9901da380402b80ef1faa00e47f4817d006a3f9c2bf845700021b3436780d7017e06e410a830d060e3dec7ef80830696442a034c2ad026100160b68eeb00a602f40b1800480a701a47bd805302c63a62029c03900021b3c03485370aa21c0429e8f7b01720584775804d1c6e0abc15c82b1083a014a034c0a900010176402855e807f012c4e74039806a3f9c01f8fe100d200e47008ff30e561f2c333805c80d304f401cc03900bb13f47f14039807e3f8401a8fe70cce1f343ee8038807f00fc6c58e00807f00d47f3803d89fa03dc7f1403981da3a640b68eeb017a01a40b1851f000b05ec7bd4001800200147f180391d32030401a8fe701e63f5407a803f1fda00f422c403f80ba00d47f3845500e603cc7ea808110be1cdc01f40c1800a3f8c0008e01006a03dc7f34069817a05b433580d2807300147f180351fce03b40778039006a3f9c00080051fc603b409e80691fc2115407a80d70e561ccc39a879b0fda036424880c11fd503de27f80f1840a3cfa060c0ef1faa03b401a8fe708aa017407a80d707e6043c0608fdf0e0a3fb40788fe506da012c30292d081e3093c02e923d033a269c6f540d980020014076813d00d23f840778fd5006a3f9c7f1845500ba03d43458fed1fd60fcc03980c186460d2c42f8351123d01a60768e011fc603d406b803b00e21cac01a8fe70f96199a002c4fd00030014000402587d213e401240059fd200d42bf8fe680033fa40008e99006a3f9c22b80051c0203cc7ea8135007b03c43f34005806a3f9c22b80f501ae38ec03380f5017a1cbc06c91fb026100060008fe31fd200147f48fe501de03b401a8fe7007a00e670089a700723e7201ec363006a3f9c22b80f52031001600287350fda00f2002c0351fce115c07a80d7000a122a01ec0f5006a3f9c22b810a800b017401a8fe708ae03d43f487e5225600f448c8004807b03bc7ea80c1049e09247f68fd10c6200f44968420807b03bc0768e01006a01a47f34001806a3f9c7f48457000200f47f2837301ee3a6407680ef1c023f541278249026a3fb47e887e910161cbc034c4311fc2269c03440f79fd200d47f3845701ee1cfc3f6813481ef3fa407b8e0101e604da07bc0351fce115c07a80d7236a019c07a80f6807b00d47f3845701ea04d43f487e70e5e1f1c3ee8739007a3f5407780f31d32380407bc13b01b100f61278249007a00fc74c403d81da38047f58fed01ea00d47f382651fc200ec034835f282a0e2c0fa803c800300d47f38fe908ae03dc74c80ed026a380401a8fe701ea035c09d8000826b03d401a8fe70217035c245400180ae1fa43f2872f000a000403840f7806a3f9c7f4845701ea035c04085011e7e01640c390a081a73bac0698fe481eb3fac07a80351fce030407b85e109fa04d47f480f301da3f5474c803f0e6e20142b940f78e0e13f407ac3cd006a038e7f382d51fc60f3c9a38fe0806b03dc07a8fd51c0200d409c80e31f3903c639c803e81a7058c7bd810b135101ee2d8800c80e71c147ef403581ea380402b80f11d3200d404080f71faa02f405c82d7028a04c477581090a0213fc7f180951fd205f40a080730e561cbc3e5885f01a646fc1db8fdf1fa23f841ad807b03760144019414181ea380416b81451dd61404084876300a20d9a039c0f501ee035c4d38072827b13fc16b413b8a020b5a09cc0f701e23a643968739026f3f5401fc03f1f3904d67008fe705aa0f548f98fe08263380416b814522063baa097c1a5147904b636a864710cd04a638391cf0e11049e1678006824b18247ec41238e8e3612049c2f70126002a045cced0a7e022c8ca85dc811717546898ced0c1a022c0e081230ece09ec37c86fd24aa) (ReplayFast.packedGroup 6 0x283c50686410a92008c24680070dae00ea011c023000d005600380150047046c4144015800e005437581a50045005600a8a0904d2001c00a8a090c12280412d815b140a017c507805d0906167c1bf839d14061fcc686864913a64ccc21b8441011d005600380730096180c50583cd140201ac500859100be283c32386d50c321524003888d111204b446380df00c61fec40f81bf0386274c167860d1f6a279c5028a030dba103425f83830cc619a484a8707054e156c00a92470a4501ce02f8a0f0c8e1b542a4805d14021234035c25b0bc5017e02f81a513f9017e0218006807b145c02e403b8a22280a011c2f713f9008650c89f303a2008452c8a55113a29443ab806b13ba00ec0118a56807707442e580a70002165c32c80570cc600ec74d82f51042209c138869b0d3a20ac3c181f91ff600f431040579c5e19643848707032a017c09492b700b2099c355860b00ad017e02f8e2e80d709e40e0812280bf1c0437484e8802f0c5c00b405d80ba002c509405d809a1e2a025c0070096002c4df81a50a2a2712025c04b0c163f6428d93a48027179481b8012809700fc4e38071000e01344e2804b015a270c02f851700d60172025c04b0a22273a02fc31b063e26f402f89be807f27043ed93a3023600fa038c04d15ba01c40d28aac80e3012c08d8ae680df0494005405b911e016a034c59d01f1019e3d5811880c317ec811405d8016013455b81a51549016e946800c80b31c140ca92b70d51015e2c3824080a71bc4045801f0dae4bfc74782d280a30f3403683c31c11013e2b580368083001c28b800b0081011e17982ad0e1a46ea021c2f7111e002a020cbef0342281a01dc40d25223e9a01cc2171f3e383201bc1d1000100d613a8e268067145c003401f800e007c08d8c708047199414088c0803f068451e401ba4de008c04b40118266029a004cf2f16be19246ae40059f72045408b8263031900060288e99006a000402b838e8003007c0088fe701d2006c7f2845d02fa021c0048eeb007244b43a1912702c23dec0238011006e3f847f380e900363f9400f845d02fa021c0048eeb000a0dac0008f3f01fa4412000c00100a23a6401b8fe1009e027c10f808902223a4c9108033057a0bec18581ab227a3f4201cc0511d3200dc7f0804f006a022401c8f3f0076011c0218fed049e01047ea4047806a00440288e991fc6014c02382d480a7006c7f28363225600444868fe680870dac8c385e70a0e134a01dc01100a23a6401b8fe1009e022400f8fe70afe03a40be855b00363f940048eeb000a00043b687e9035242bc0b08277013e216c7bd8fd5046e0444749805b1b2a14d201cc2470022007c7f3857f01d205f4002800100723f5401d868900861d4c3b691230351010e00485b91dd501060288e99006e3f8402782551fa2040c051403b80123bac008801f1fce15fc074801b1fca117401d403980123bac00f80111fce15fc074801b1fca117401c803b891e1fa43a985b88073002477580fd003e00447f3857f01d205f4002827703521db43a984e6806f00d400880511d32007c7f3857f00363f94002803d071d00d600f80111fce15fc00d8fe5000a00dc7f180351fc200f41f58e00806f0f3400d8fe506c6007c0088fe70afe03a422e848b0fd244ac4864011803e05f400d8fe500123bac00280371fc2010c0088039079a0fec1f18e011fc60384038872f020d00e60048eeb007205b474c4039806e00e47f1803b0e2a1d8a01cc01100363f9400f845d02fa021c28080691e7e430402c8039016d00ee008801f02fa006c7f2803b27c6041a01cc0e1071d004605580091dd600dc7f0804300363f9400280111e7e00e470085011fc61d8c039403980223cfc03d8001049a09241278fdf1fa23fb40469198802300dc7f080091dd6007c2dc80111c02014474c804700123bac07e801b1fca117400283cd07ce01d47f14011a1821cc43a9876d0156091c0048eeb006e3f84021801f02fa0014000806700e201bc3b183cd1fd611a400884b50afa06a41a4827322aa3f52008c6a50d32004201bc0091dd605b421d8e98803f3fa427e8037003e038c00f8fe9006e13f40048eeb008200e43b140419fd211ac01b8589000212bc25a84370081007e00f8fe88077036c070838f1d3100e60b680471d31007e27e8fe300363f94004801f1dd500de27e8fe300363f940048eeb079a007e27f863500ba3cfa00dc053003610d401c401b80c23f840048eeb000a000401b8fe7003e034422884711fd205f42bf81610bae02847bd8e0100363fcc01d8158803f00dc7f380611fc20024775801f09fa13fc7f18f3f08aa0f3c8df805da18616e200fc0371fce01847f0800500023fa422b817d0afe175c0508e01003e3fcc20f803b8e56147c02e4037800200dc21783e324fe45b48d7803b0ce501ee7ea91f71fd501d627387590faa46fa039d17d00e101a60048eeb000a14048ee8f3e80c30184000805124723a62030c43100a7014474c4037806e380402885d71d3100de0308fe300123bac03380370e561f2c0b68e99130e10ec2998fe10ec602548df403781c20024775803700ce119c002800100de01c41e684b100a63faa030c0091dd605847bd4051801205b4775403d9fe6455c067403ba22a1a642f085150c290026026800880233fb41278fd48013)) (q (ReplayFast.packedGroup 6 0x3c1e681b503be00546bd801d0942037425a802c802b0f3400386e905e6003c06188630bbe06ba008d0bd225e019400881eb00560d2400780070dd2005c00d80150e7a17b40024015805600548978011000e005c374806503d60d2400c81a10041006e00783490201006608f84de802b001c288801f225e0044007801705c20c8c0158009005e005200bc0070dd2234400386e9225e019400881eb00560d240078017179a354c6a781d105023f6c00d829a802f006c00781ef001e00ac00c801100ca005c1f84019850209e45b0401780560d2400781010032070400b401180ca0abc0038011217e004a016c6cb006a001a008c0110d96001c0328511225e02d40e590bd03ca1ba427c85f2802300b40038511003e00ac02283490022145c00386e9225e01944d182af0da214441a483770bea02d400386e9001e06d4485804910c635ea008c00700ca144437580230c06003400883850f5d00b6015800f000e17ec9be800906820c8c017802d002b0c7c00a402f86921bb4284401589aa022c36b8349002a4262008c0070c0617ec37482af260218ac00881b50132387a016c511003d00ae1a493a4802f361440e878303ee07445c9831d21cd0056080827b0031004626681df0bc203ac383400f800e005c374800f0cee001c00b82f30a220bf43d092af032617d2007c007002e0bcc05385110022380c17e800f002a0abc9378f63039a03fa00ac0070086463c0088515002a1c0c015843d1e2900ae8c780a50191005600380430022145401b80c8801f001c00b82f3014e144402185150022380c00780150e06472c019800d09820e94015803700ce00b4064903b000703ec001402d800e1454021890b019100ae157840524dd006602a805a802b001c28882fd0022380c38080390a2e001c00b82f3002a0abc937802b005e06b43464015801e0034003801705e61c0428880430a2a004400a81af00b214ac27e85750e12156433d8019262e02c487182890c36026a00cc6af00320eca00ac0070086005c17980a70a2a004405e910900fa0322008c0071c06005c17980430cb238bc76780570cf219ec00a8379044a004412183ed005a138c17e40118cb2001c76781331c5e380c007801109de053a008c0071c5e380c00b86591d9e010c179800f0266015c33d8015231e19e41bc822501aa02c4008851500760cd4010857b022500ee19a804a802b19643578245047e36fc445400f800e181432a800f075e001c00786551d9e122433c8e2f05d6168c30285c91b8a0a541bc885b044a0fb2007c007002e181432a85c91b160bcc77880a705d6168c366858f008601346e28039001e09c498b91090912106c33180ef0076035401e803f0a120cd400a805b0c8a07fc31188310f2208cc7e981f11c1d00fe19a803e807b195430285c905d61b342d1803b1b16163c021804d1de23714179833300ba032c9d2811d0b920dfc2848063007a014402382dc80c7022c00a805f09c21fd4417805b0c8a4ce202ec6550c0a172428b817480b727540d289dc80ab06842db40478452050c6ff87511bdd00f608281d10342214a01dd26f062a0ccc3da400f800e005c30286550b92362c1798ef1014e003c35786a907de19ec01d822524de0ecc0ba403b800e005c17986550c0a172435783ef1de2029c6c58d7b007e1aa433d83dd001e0bac365804301aa142c2bd83b302ea0cd201bc007002e0bcc02191090d2e02ba01acf370a2e1d6a010c02114a500be794837503260f2a012cdb910021c2a00bc007111e18ac00b402381aa15dc9804017800e223c3758605002e42f478780430a22011c053803b134e00ba00bc0070dd6005c15780370d42009200bc03508fa001c02d8391007a001c37586051e1e223c021837709fa49fc3508501079613e428a8511227e1c1c3db8023011619d49dc8dbb0e76012c00a828f142a290400b89ee807b001c3758f0f111e010c26a805506ee13f43508501079613e4012913f24b61edc8f182af007600f202ac4d5000e1bac3028f0f111e010c01b90bd008e00ec05389a7000e223c26a80430dd6181401b90bd005f00bc0038055008e03546dd804a80771a6c3848261025100de003803508fa0e4402d40358076001c37586990e0e1a943028f0f111e40ec01b80a709fe00d41d0803d9b76269c0254037855a13dc27f82e8806b001c01d903b0dd61a643838709032a162478784fd0d4a016c05384ff007a00dc1dc93b7006a001c02193a4806b1e540368e111baa3884098803502f2093c0738463277a189438f4037800e40ec02186eb0d321c1c2c48f0f09fa1a94302805b009600c402e8037070a017e0978a14806f00dc52d405d84ae00040f98e1e807b001c01d86eb0d321c1c2c4855b0c0a016c01e89f513e600c404589ef0aea160c1c28b6913e100f600386eb0d321c1c27f8f0f014e40ec021858909fa181402d803d276e0e142888a85178601b401a403d972a069c5e6403b800e223c02d803b007a13f402e403d8076001c375888f00b647fc01e82ad00bd00f600386eb23fe00ec447805b007a0abc02fc02500bb18ac1c8403d800e010c4478f0f0dd61c1c34d80a70e1603740d7819100fa407c7ab80011c4607cc0a1804a8077001c44786eb0c0a0e8416340238a7215d40aa4015802a01340204015800e00f400a807f00be) (q (ReplayFast.packedGroup 5 0x4617e93a503ca35ea000c1270012001c37482f7001e035400084fd09f203ec454870b057e03142508010800300140938009000e1ba417b8019001a000415f85ef1af2005481d801d206a40ac1e79030802b001c00482f7024e0354374801500210066002800700121ba417b8127001e027476880610536004e05380c8800301e40068005024e0024003851101161ba417b8001001e009c00a87eb035e156c27b90a7017e268c09493ab0cc617ac0384005800e049c004800b014e362c28886e905ee003c00982c5036a23449d28d7b000a040428486650241004e00381270012002c3cb80a71b16144404582f70002003c36682bf0566066c714855b0026003408081490f5d004e00380090dd20bdc007937b053600466bd89830095002e00583771e6e0afc05a400b800e144437485ef099a002c7fb80290601002e19480b4801300c400580070dd600242fd8603001a024c000800f02021ebc232805e8017068c0004009800e003c37181270032001c3758609014e003c160862b274a269c14d8ebb1ede0b1c0b781748003001c16780070236001c00880a7001600246448a1915562e4c64581d100021ba4288801f003601b41c288448023002c00480070026008437485110116007c00380930bca323464480b5023a0042010c00900160114009800701262aac5c9800f0dd6008c0008603001a01b405a90bd1216269c6ea80c50775004e003809300261bac85e80ba8027001c0498c890dd21444045801f016a047415f8013191a00462e9801a8017001c09380110bf636b428886850016079403085170051002e00880070bf6002400c8aab0016008404e8d7a8043004400c800911a63192008c019024e002c004800f000e029c008401980de001a008cc8f15562e4c64581d100021ba400c8fdb207a2c7a005c00f000e0044167800a8023024c2fd937e801700240078007014e002c17b86e919160a6c5558c8f1da223446c58c8d0cca0012005c009000e1bac304800b15562e4c0278c8a8013003c003834900220084004829b01660b3c7eb80c500d21c241df859f04d223444d6870d09da14c41634009800e0b3c010801100560d2400480a7005a35ec6c585c301ca003c03b84db21ed00b60038009014e0d2400880210056003c0168d8b23ea02fc05e826909ad00b637489a68013001c0088021008200ac288808b003e00b40038dad0d0a003c46185fb26fa00242ce83170de2268c2e284b9208500b600380910bf63a5c07d8d7a8043001c0158349002214440208317001e1ebc08086470502014a00ec00f0e7a03148e8401b8a2e003200bc00705e602d415f85110dd2) (ReplayFast.packedGroup 3 0x1c28a80070a2e000413881270012001c37482f700160afc05a80a7000602740644003800e049c004800b057e02d405382b305ee001406a800104e21ba40068011004a003c81d918f00050046093800900160afc05a8007014e0bdc00280d5000209c43748d8b001f35ec01d400b80160034002800104e201e400380090dd20bdc09393a51af6005c053400b824e00240008271000e1ba417b809d00160184009400b8012001c374809d05ee049c00082710016004a002d26f1216049c004912f000209c400385110dd20bdc0084001824e002400385110dd20bdc007800500020abc897926f1152242c00c802710c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34806 : (runProg 6 (evenMask 217) (s34806,get4 s34806 0) p34806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h38 h52 h64 h76 h82 h84 h90 h94 h107 h108 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34806 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R Z7633 u28 28),(R u1 Z4 1)⟩,⟨Z1038,(R (R Z4815 u38 38) u76 76),Z1038,Z1038⟩,⟨Z1867,Z5525,Z1867,Z1867⟩,⟨Z2698,(R Z6808 u28 28),Z2698,Z2698⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1200,(R Z5071 u84 84),Z1200,Z1200⟩,⟨Z2036,Z5627,Z2036,Z2036⟩,⟨(R u127 Z2866 127),Z6920,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4360,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1470,Z5222,Z1470,Z1470⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5738 u38 38),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3207 126),Z7123,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4644,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,Z5423,Z1715,Z1715⟩,⟨(R u16 Z2469 16),Z6031,(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3512,Z7332,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R (R Z7695 u28 28) u52 52),(R u65 Z25 65)⟩,⟨Z1077,(R Z4835 u76 76),Z1077,Z1077⟩,⟨Z1920,Z5546,Z1920,Z1920⟩,⟨Z2740,(R Z6841 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R Z295 u78 78),(R Z4030 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1234 u84 84),(R Z5112 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2069,Z5648,Z2069,Z2069⟩,⟨Z2917,(R Z6982 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u14 Z453 14),Z4424,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5241,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3333,(R Z7165 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z4696,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1757,Z5444,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6714,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R (R Z7499 u52 52) u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R Z7747 u28 28),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R Z4863 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5575,Z1968,Z1968⟩,⟨(R u62 Z2774 62),Z6869,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4162 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5141 u38 38) u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u57 Z2102 57),Z5670,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2944 57),Z7045,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z548,Z4489,Z548,Z548⟩,⟨(R u127 Z1595 127),(R Z5262 u38 38),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 Z2351 62),Z5825,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩,⟨⟨Z877,(R (R (R Z4757 u38 38) u76 76) u84 84),Z877,Z877⟩,⟨(R u107 Z1796 107),Z5467,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2607 u122 122),Z6741,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3620,(R (R Z7544 u52 52) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R Z7815 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z4892 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z5598 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2821,Z6895,Z2821,Z2821⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4228,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1378,(R Z5181 u84 84),Z1378,Z1378⟩,⟨(R Z2162 u44 44),Z5698,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7088 u82 82),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4535 u38 38),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u1 Z1668 1),Z5295,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2425 u63 63),Z5850,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3445,Z7272,Z3445,Z3445⟩⟩,⟨⟨Z956,(R Z4780 u76 76),Z956,Z956⟩,⟨Z1847,Z5503,Z1847,Z1847⟩,⟨Z2645,Z6766,Z2645,Z2645⟩,⟨Z3668,(R Z7589 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7646 u28 28),(R u1 Z12 1)⟩,⟨Z1049,(R Z4820 u76 76),Z1049,Z1049⟩,⟨(R Z1893 u38 38),Z5529,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2706,(R Z6816 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3993 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1207,(R Z5097 u84 84),Z1207,Z1207⟩,⟨Z2050,Z5632,Z2050,Z2050⟩,⟨Z2878,Z6924,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4384,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,Z5227,Z1485,Z1485⟩,⟨(R u107 Z2233 107),(R Z5744 u38 38),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7147,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4655,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u38 38),Z5429,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z2485 108),Z6241,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3521,(R Z7343 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,Z7709,(R u65 Z29 65)⟩,⟨Z1082,(R Z4841 u76 76),Z1082,Z1082⟩,⟨Z1951,Z5559,Z1951,Z1951⟩,⟨Z2748,Z6848,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z304 7),(R Z4042 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1253 57),(R Z5117 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2075,(R Z5656 u38 38),Z2075,Z2075⟩,⟨(R Z2926 u128 128),(R Z6994 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u90 Z486 90),Z4447,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1574,Z5245,Z1574,Z1574⟩,⟨Z2323,Z5777,Z2323,Z2323⟩,⟨Z3341,Z7176,Z3341,Z3341⟩⟩,⟨⟨(R u16 Z783 16),Z4704,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1761,Z5449,Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6719,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,(R (R Z7510 u52 52) u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R Z7753 u28 28),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z4877 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1973,Z5581,Z1973,Z1973⟩,⟨(R u62 Z2787 62),(R Z6881 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4178 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R (R Z5146 u38 38) u84 84),Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z5683,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2948 57),(R Z7051 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,Z4494,Z599,Z599⟩,⟨Z1606,(R Z5266 u38 38),Z1606,Z1606⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5832,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3388,(R Z7238 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4763 u76 76) u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u107 Z1805 107),Z5482,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z6746 u52 52),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3639,(R (R Z7559 u52 52) u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z156,Z3874,(R Z7825 u52 52),Z156⟩,⟨(R u71 Z1171 71),(R Z4901 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R Z5604 u38 38),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2831,Z6900,Z2831,Z2831⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4248,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1390 u123 123),Z5208,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2169,Z5703,Z2169,Z2169⟩,⟨(R u108 Z3117 108),Z7096,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4545 u38 38),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u1 Z1678 1),Z5300,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2429,Z5858,Z2429,Z2429⟩,⟨Z3458,(R Z7307 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R Z967 u84 84),(R Z4800 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1852 108),(R Z5510 u38 38),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2652,Z6771,Z2652,Z2652⟩,⟨Z3691,(R Z7594 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,Z7659,(R u1 Z16 1)⟩,⟨Z1056,(R Z4824 u76 76),Z1056,Z1056⟩,⟨Z1898,(R Z5536 u38 38),Z1898,Z1898⟩,⟨(R Z2715 u84 84),(R Z6829 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨Z247,(R Z4002 u76 76),Z247,Z247⟩,⟨Z1222,(R Z5103 u84 84),Z1222,Z1222⟩,⟨Z2055,Z5636,Z2055,Z2055⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z6949 u28 28) u82 82),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4400,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5231,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5750 u38 38),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3317,Z7152,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z748 71),Z4666,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5435,Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6405,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7372,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R Z7716 u52 52),(R u65 Z33 65)⟩,⟨Z1088,(R Z4846 u76 76),Z1088,Z1088⟩,⟨Z1957,Z5563,Z1957,Z1957⟩,⟨Z2761,Z6858,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),(R Z4131 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5127 u38 38) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2079,(R Z5660 u38 38),Z2079,Z2079⟩,⟨(R u57 Z2933 57),Z7011,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z514,Z4464,Z514,Z514⟩,⟨Z1581,Z5251,Z1581,Z1581⟩,⟨Z2334,Z5783,Z2334,Z2334⟩,⟨Z3355,(R Z7186 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),Z4715,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5454 u38 38),Z1765,Z1765⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3610,(R Z7517 u82 82),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3841,(R Z7762 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z4883 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨(R u126 Z2806 126),(R Z6887 u82 82),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4196,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5154 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),Z5688,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7058 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z625,Z4504,Z625,Z625⟩,⟨(R (R Z1653 u80 80) u94 94),Z5273,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u126 Z2382 126),Z5839,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3424,(R Z7248 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z926,(R Z4769 u76 76),Z926,Z926⟩,⟨Z1822,Z5491,Z1822,Z1822⟩,⟨Z2633,Z6751,Z2633,Z2633⟩,⟨Z3647,(R Z7568 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,Z3878,(R Z7846 u52 52),Z163⟩,⟨Z1182,(R (R Z5062 u38 38) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5610,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2851 u63 63),Z6905,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4328 u38 38),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1421 90),Z5212,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 Z2177 108),(R Z5714 u38 38),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7102,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),Z4571,(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨(R u65 Z1695 65),Z5305,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2437 127),Z5866,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3489,(R Z7311 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z973,(R Z4805 u76 76),Z973,Z973⟩,⟨Z1856,Z5515,Z1856,Z1856⟩,⟨(R Z2661 u123 123),(R Z6794 u82 82),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3708,Z7607,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R Z7688 u28 28),(R u65 Z20 65)⟩,⟨Z1073,(R Z4831 u76 76),Z1073,Z1073⟩,⟨Z1903,(R Z5540 u38 38),Z1903,Z1903⟩,⟨Z2719,(R Z6837 u52 52),Z2719,Z2719⟩⟩,⟨⟨Z285,(R Z4020 u76 76),Z285,Z285⟩,⟨(R Z1229 u84 84),(R Z5108 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2062,Z5641,Z2062,Z2062⟩,⟨Z2910,(R Z6961 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z431 65),Z4412,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R Z5236 u38 38),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u108 Z2280 108),Z5766,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3323,Z7157,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4682,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1752,Z5439,Z1752,Z1752⟩,⟨(R u57 Z2521 57),(R Z6495 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3548,(R Z7489 u82 82),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R Z7736 u28 28),(R u1 Z38 1)⟩,⟨Z1106,(R (R Z4856 u38 38) u76 76),Z1106,Z1106⟩,⟨Z1962,Z5568,Z1962,Z1962⟩,⟨(R Z2769 u125 125),Z6863,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4143 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5132 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5666,Z2083,Z2083⟩,⟨(R u57 Z2940 57),(R Z7029 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4476,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u127 Z1588 127),Z5255,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2345 u125 125),Z5819,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3373,(R (R Z7205 u28 28) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4751 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5459 u38 38),Z1788,Z1788⟩,⟨(R Z2584 u52 52),Z6737,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3615,(R (R (R Z7529 u28 28) u52 52) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z4887 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5593,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2813 126),(R Z6891 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4212 u38 38),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,(R Z5170 u84 84),Z1370,Z1370⟩,⟨(R Z2157 u44 44),Z5693,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3020 57),Z7063,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4524 u38 38),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5289,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2396 u78 78),Z5844,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3430,(R Z7256 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z940,(R (R Z4773 u38 38) u76 76),Z940,Z940⟩,⟨(R (R Z1842 u44 44) u52 52),Z5496,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2638 u52 52),Z6757,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3656,Z7582,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3903 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1193,(R Z5067 u84 84),Z1193,Z1193⟩,⟨(R u71 Z2023 71),Z5614,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 Z2859 127),Z6912,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z386 u80 80),Z4344,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5217,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5732 u38 38),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 Z3191 62),(R Z7118 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4624,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1703 65),Z5418,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6009,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3501,Z7321,Z3501,Z3501⟩⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z4810 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u108 Z1861 108),Z5519,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2693,(R Z6799 u82 82),Z2693,Z2693⟩,⟨Z3715,(R Z7616 u52 52),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7636,(R u1 Z5 1)⟩,⟨Z1041,(R Z4816 u76 76),Z1041,Z1041⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨Z2700,Z6810,Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3984 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1201,(R (R Z5091 u38 38) u84 84),Z1201,Z1201⟩,⟨Z2047,Z5628,Z2047,Z2047⟩,⟨(R u127 Z2868 127),Z6921,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4364,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1471,Z5223,Z1471,Z1471⟩,⟨(R u107 Z2226 107),(R Z5739 u38 38),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7138,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4650,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5425,Z1720,Z1720⟩,⟨(R (R Z2475 u44 44) u64 64),Z6149,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3515,(R Z7333 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,Z7698,(R u65 Z26 65)⟩,⟨Z1078,(R Z4836 u76 76),Z1078,Z1078⟩,⟨Z1921,Z5547,Z1921,Z1921⟩,⟨Z2741,(R Z6843 u28 28),Z2741,Z2741⟩⟩,⟨⟨Z296,(R Z4031 u76 76),Z296,Z296⟩,⟨Z1235,(R Z5113 u84 84),Z1235,Z1235⟩,⟨Z2070,Z5650,Z2070,Z2070⟩,⟨Z2920,Z6984,Z2920,Z2920⟩⟩,⟨⟨(R u14 Z458 14),Z4430,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨Z2316,Z5774,Z2316,Z2316⟩,⟨Z3335,(R Z7170 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z4698,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1758,Z5446,Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6715,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R Z7501 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7748 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4864 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1969,Z5577,Z1969,Z1969⟩,⟨(R u62 Z2777 62),Z6875,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4168 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5142 u38 38) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5680,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2945 57),Z7046,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u16 Z551 16),Z4490,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u127 Z1597 127),(R Z5263 u38 38),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 Z2354 62),Z5828,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3384,Z7222,Z3384,Z3384⟩⟩,⟨⟨Z880,(R (R Z4758 u76 76) u84 84),Z880,Z880⟩,⟨Z1797,Z5468,Z1797,Z1797⟩,⟨(R (R Z2608 u82 82) u122 122),Z6742,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3632,(R Z7547 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R Z7817 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4896 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z5600 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2825,Z6896,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z340 7),Z4240,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R Z5185 u84 84),Z1379,Z1379⟩,⟨(R u108 Z2163 108),Z5699,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7090 u82 82),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z4540 u38 38),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u1 Z1672 1),Z5296,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2426 u43 43) u63 63),Z5854,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3446,Z7273,Z3446,Z3446⟩⟩,⟨⟨Z958,(R Z4781 u76 76),Z958,Z958⟩,⟨(R u108 Z1849 108),Z5504,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2646,Z6767,Z2646,Z2646⟩,⟨Z3670,(R Z7590 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R Z7647 u28 28),(R u1 Z13 1)⟩,⟨Z1051,(R Z4821 u76 76),Z1051,Z1051⟩,⟨(R Z1894 u38 38),Z5530,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2709,Z6818,Z2709,Z2709⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3994 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z5099 u84 84),Z1210,Z1210⟩,⟨(R Z2052 u38 38),Z5633,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2888,Z6925,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z5228,Z1487,Z1487⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5745 u38 38),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7149,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4658,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1735 u38 38),Z5431,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u108 Z2491 108),Z6245,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3522,(R Z7351 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7710 u52 52),(R u65 Z30 65)⟩,⟨Z1084,(R Z4842 u76 76),Z1084,Z1084⟩,⟨Z1952,Z5560,Z1952,Z1952⟩,⟨Z2749,Z6851,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z305 7),(R Z4044 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1254 57),(R Z5120 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2076,(R Z5657 u38 38),Z2076,Z2076⟩,⟨(R Z2928 u128 128),(R (R Z6999 u28 28) u52 52),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4456,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1577 u63 63),(R Z5247 u38 38),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2325,Z5779,Z2325,Z2325⟩,⟨Z3351,(R Z7178 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4710,Z811,Z811⟩,⟨Z1762,Z5450,Z1762,Z1762⟩,⟨(R u121 Z2550 121),Z6720,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,(R (R Z7512 u28 28) u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,(R (R Z7757 u28 28) u52 52),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z4879 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z5582,Z1974,Z1974⟩,⟨(R u62 Z2790 62),(R Z6883 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4180 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R Z5149 u84 84),Z1355,Z1355⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5684,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2961 121),(R Z7054 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4498,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u16 Z1614 16),Z5269,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5833,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3390,Z7241,Z3390,Z3390⟩⟩,⟨⟨Z917,(R (R Z4764 u76 76) u84 84),Z917,Z917⟩,⟨Z1814,Z5485,Z1814,Z1814⟩,⟨Z2613,Z6747,Z2613,Z2613⟩,⟨Z3642,(R (R Z7564 u52 52) u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z160,Z3875,(R Z7830 u52 52),Z160⟩,⟨(R u71 Z1172 71),(R Z5058 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),(R Z5605 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z6901,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z344 7),Z4316,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1391 u123 123),Z5209,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2171,Z5705,Z2171,Z2171⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z7097 u28 28),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4548 u38 38),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2430 127),Z5860,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3469,(R Z7308 u82 82),Z3469,Z3469⟩⟩,⟨⟨(R Z968 u84 84),(R Z4801 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z1853 108),Z5511,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2655,Z6772,Z2655,Z2655⟩,⟨Z3694,(R (R Z7595 u28 28) u52 52),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R Z7665 u52 52),(R u1 Z17 1)⟩,⟨Z1058,(R Z4826 u76 76),Z1058,Z1058⟩,⟨Z1899,(R Z5537 u38 38),Z1899,Z1899⟩,⟨(R Z2716 u84 84),Z6831,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4006 u38 38) u76 76),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1223,(R (R Z5104 u38 38) u84 84),Z1223,Z1223⟩,⟨Z2057,Z5638,Z2057,Z2057⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6954 u82 82),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4404,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5232,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5761,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3318,Z7153,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z749 71),Z4668,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5436,Z1744,Z1744⟩,⟨(R u57 Z2512 57),(R Z6443 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7375 u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z7717,(R u65 Z34 65)⟩,⟨Z1098,(R Z4847 u76 76),Z1098,Z1098⟩,⟨Z1959,Z5564,Z1959,Z1959⟩,⟨Z2764,Z6860,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R Z4132 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5128 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2080,(R Z5661 u38 38),Z2080,Z2080⟩,⟨(R u57 Z2935 57),(R Z7014 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4470 u38 38),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1582,Z5252,Z1582,Z1582⟩,⟨Z2336,Z5784,Z2336,Z2336⟩,⟨Z3357,(R Z7202 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4716,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5456 u38 38),Z1768,Z1768⟩,⟨Z2566,Z6732,Z2566,Z2566⟩,⟨Z3611,(R (R Z7520 u52 52) u82 82),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3854,(R (R Z7768 u28 28) u52 52),(R Z87 u82 82)⟩,⟨(R u7 Z1143 7),(R Z4884 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5590,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2807 126),Z6888,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4200,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5155 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),Z5689,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7059,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z641,Z4506,Z641,Z641⟩,⟨(R (R Z1654 u94 94) u128 128),Z5274,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2386 126),Z5840,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R Z7249 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z932,(R Z4770 u76 76),Z932,Z932⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨(R Z2634 u52 52),Z6753,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3649,(R Z7576 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z164,Z3879,(R Z7848 u52 52),Z164⟩,⟨Z1187,(R Z5063 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2019 71),Z5611,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2852,Z6906,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),Z4332,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1424 90),Z5214,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2180,(R Z5715 u38 38),Z2180,Z2180⟩,⟨(R u62 Z3181 62),Z7104,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z677 14),Z4576,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u65 Z1698 65),Z5307,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2438 107),Z5869,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3491,(R Z7312 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z976,(R Z4806 u76 76),Z976,Z976⟩,⟨(R u108 Z1858 108),Z5516,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2663 u123 123),(R Z6795 u82 82),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3710,Z7609,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z7689 u28 28),(R u65 Z21 65)⟩,⟨Z1074,(R Z4832 u76 76),Z1074,Z1074⟩,⟨Z1905,Z5543,Z1905,Z1905⟩,⟨Z2725,Z6838,Z2725,Z2725⟩⟩,⟨⟨Z289,(R Z4022 u76 76),Z289,Z289⟩,⟨(R Z1230 u84 84),(R Z5109 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2064,Z5644,Z2064,Z2064⟩,⟨Z2911,Z6964,Z2911,Z2911⟩⟩,⟨⟨Z436,Z4416,Z436,Z436⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5237,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u108 Z2285 108),Z5768,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3326,Z7158,Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4684,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1754,Z5440,Z1754,Z1754⟩,⟨(R u57 Z2522 57),Z6513,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3550,(R Z7490 u82 82),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R Z7741 u28 28),(R u1 Z39 1)⟩,⟨Z1118,(R (R Z4857 u38 38) u76 76),Z1118,Z1118⟩,⟨Z1963,Z5569,Z1963,Z1963⟩,⟨(R Z2770 u125 125),Z6864,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4144 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z5134 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z5667,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),Z7037,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4482,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u127 Z1589 127),Z5256,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2346 u125 125),Z5820,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3375,(R Z7210 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4753 u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),(R Z5461 u38 38),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2586 u52 52),(R Z6738 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3616,(R (R Z7530 u28 28) u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R Z7801 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4889 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5594,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4216,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1372,(R Z5174 u84 84),Z1372,Z1372⟩,⟨(R Z2159 u44 44),Z5694,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z3022 57),Z7065,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4526 u38 38),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1659,Z5290,Z1659,Z1659⟩,⟨Z2401,Z5845,Z2401,Z2401⟩,⟨Z3433,Z7265,Z3433,Z3433⟩⟩,⟨⟨Z941,(R Z4774 u76 76),Z941,Z941⟩,⟨(R (R Z1844 u44 44) u52 52),Z5497,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2640,Z6759,Z2640,Z2640⟩,⟨Z3658,(R Z7586 u52 52),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3914,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1195,(R Z5068 u84 84),Z1195,Z1195⟩,⟨Z2024,Z5615,Z2024,Z2024⟩,⟨(R u127 Z2860 127),(R Z6915 u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z387,Z4348,Z387,Z387⟩,⟨Z1447,Z5218,Z1447,Z1447⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5733 u38 38),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u62 Z3192 62),Z7120,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4628,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1704 65),Z5419,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6011,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z4811 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 Z1862 108),(R Z5521 u38 38),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2694,(R Z6801 u82 82),Z2694,Z2694⟩,⟨Z3733,(R Z7625 u52 52),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R Z7641 u52 52),(R u1 Z6 1)⟩,⟨Z1044,(R Z4818 u76 76),Z1044,Z1044⟩,⟨Z1885,Z5527,Z1885,Z1885⟩,⟨Z2703,Z6811,Z2703,Z2703⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5092 u84 84),Z1203,Z1203⟩,⟨Z2048,Z5629,Z2048,Z2048⟩,⟨(R u127 Z2869 127),(R Z6922 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4376,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1472,(R Z5224 u38 38),Z1472,Z1472⟩,⟨(R u107 Z2228 107),(R Z5740 u38 38),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 Z3257 127),Z7145,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4652,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,Z5426,Z1726,Z1726⟩,⟨(R u108 Z2481 108),Z6151,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3517,Z7334,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,Z7705,(R u65 Z27 65)⟩,⟨Z1079,(R (R Z4838 u38 38) u76 76),Z1079,Z1079⟩,⟨Z1922,Z5548,Z1922,Z1922⟩,⟨Z2743,(R (R Z6846 u28 28) u52 52),Z2743,Z2743⟩⟩,⟨⟨(R Z297 u78 78),(R Z4034 u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5115 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,(R Z5653 u38 38),Z2071,Z2071⟩,⟨Z2923,Z6985,Z2923,Z2923⟩⟩,⟨⟨(R Z464 u26 26),Z4438,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1554,Z5243,Z1554,Z1554⟩,⟨Z2318,Z5775,Z2318,Z2318⟩,⟨Z3337,(R Z7174 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z4699,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1759,Z5447,Z1759,Z1759⟩,⟨(R u121 Z2544 121),(R Z6717 u82 82),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,(R Z7503 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R Z7749 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z4865 u76 76),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1971,Z5578,Z1971,Z1971⟩,⟨(R u62 Z2781 62),(R Z6876 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4172 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5144 u38 38) u84 84),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2115 121),Z5681,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z7048,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u16 Z557 16),Z4491,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u127 Z1598 127),(R Z5264 u38 38),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5829,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3385,(R Z7225 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4761 u76 76) u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u107 Z1799 107),Z5470,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2610 u82 82) u122 122),Z6743,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3633,(R (R Z7550 u52 52) u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,Z7818,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4898 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R Z5601 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2826,Z6898,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z341 7),Z4244,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z5188 u84 84),Z1384,Z1384⟩,⟨(R u108 Z2164 108),Z5700,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7092 u82 82),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z655 14) 16),(R Z4542 u38 38),(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨(R u1 Z1674 1),Z5298,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2427 u43 43) u63 63),Z5855,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3447,(R Z7276 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R Z964 u84 84),(R Z4782 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1850,Z5506,Z1850,Z1850⟩,⟨Z2649,Z6768,Z2649,Z2649⟩,⟨Z3689,(R Z7591 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R Z7649 u28 28),(R u1 Z14 1)⟩,⟨Z1053,(R Z4822 u76 76),Z1053,Z1053⟩,⟨(R Z1895 u38 38),(R Z5532 u38 38),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2713,Z6822,Z2713,Z2713⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3995 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1212,(R Z5100 u84 84),Z1212,Z1212⟩,⟨(R Z2053 u38 38),Z5634,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6927,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4394,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1490,Z5229,Z1490,Z1490⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5747 u38 38),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7150 u52 52),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4660,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1738 u38 38),(R Z5432 u38 38),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6255 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3524,(R Z7357 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3805,Z7711,(R u65 Z31 65)⟩,⟨Z1086,(R Z4843 u76 76),Z1086,Z1086⟩,⟨Z1953,Z5561,Z1953,Z1953⟩,⟨Z2757,Z6856,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),(R Z4124 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5124 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2077,(R Z5658 u38 38),Z2077,Z2077⟩,⟨(R Z2929 u128 128),(R Z7007 u52 52),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z496,Z4458,Z496,Z496⟩,⟨(R Z1578 u63 63),Z5248,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2330,Z5780,Z2330,Z2330⟩,⟨Z3352,Z7179,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4712,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z5451,Z1763,Z1763⟩,⟨(R u121 Z2551 121),Z6724,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,(R Z7514 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3837,(R Z7760 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z4880 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,Z5584,Z1975,Z1975⟩,⟨(R u126 Z2800 126),Z6884,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R Z5150 u84 84),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5685,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2962 121),Z7055,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z615,Z4500,Z615,Z615⟩,⟨(R (R Z1628 u28 28) u64 64),Z5270,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),Z5835,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z7243,Z3413,Z3413⟩⟩,⟨⟨Z922,(R (R Z4765 u76 76) u84 84),Z922,Z922⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨Z2629,Z6748,Z2629,Z2629⟩,⟨Z3644,(R (R Z7566 u52 52) u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z161,Z3876,Z7834,Z161⟩,⟨(R u71 Z1174 71),(R Z5059 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),(R Z5606 u38 38),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2849 u63 63),(R Z6903 u82 82),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4320,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1392 u123 123),Z5210,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u108 Z2173 108),(R Z5710 u38 38),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7099,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z4560,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u65 Z1692 65),Z5303,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5863,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3471,(R Z7309 u82 82),Z3471,Z3471⟩⟩,⟨⟨Z969,(R (R Z4802 u38 38) u76 76),Z969,Z969⟩,⟨Z1854,Z5513,Z1854,Z1854⟩,⟨Z2658,Z6774,Z2658,Z2658⟩,⟨Z3696,(R Z7596 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,Z7668,(R u1 Z18 1)⟩,⟨Z1070,(R Z4828 u76 76),Z1070,Z1070⟩,⟨Z1900,(R Z5538 u38 38),Z1900,Z1900⟩,⟨(R Z2717 u84 84),Z6832,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4010 u76 76),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1224,(R Z5105 u84 84),Z1224,Z1224⟩,⟨Z2058,Z5639,Z2058,Z2058⟩,⟨Z2905,(R (R Z6957 u52 52) u82 82),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z428 65),Z4408,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5233,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5762,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3319,Z7155,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z751 71),Z4675,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5437,Z1746,Z1746⟩,⟨(R u57 Z2515 57),(R Z6455 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z7378,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R Z7725 u52 52),(R u1 Z36 1)⟩,⟨Z1100,(R (R Z4852 u38 38) u76 76),Z1100,Z1100⟩,⟨Z1960,Z5566,Z1960,Z1960⟩,⟨(R Z2766 u125 125),(R Z6861 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4136 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R Z5130 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,Z5664,Z2081,Z2081⟩,⟨(R u57 Z2938 57),Z7017,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4472 u38 38),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u127 Z1583 127),Z5253,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2342 u125 125),Z5786,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3359,(R Z7203 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),Z4722,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R Z5457 u38 38),Z1771,Z1771⟩,⟨(R Z2581 u52 52),(R Z6734 u82 82),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3613,(R (R Z7523 u28 28) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z7773,Z88⟩,⟨(R u7 Z1145 7),(R Z4885 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5591,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2809 126),Z6889,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4203,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),(R Z5166 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,Z5690,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7060,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z644,Z4508,Z644,Z644⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5275,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2388 126),Z5841,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R Z7250 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z935,(R Z4771 u76 76),Z935,Z935⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R Z2635 u52 52),(R Z6754 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3651,(R Z7578 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z166,Z3881,Z166,Z166⟩,⟨Z1189,(R Z5065 u84 84),Z1189,Z1189⟩,⟨(R u71 Z2021 71),Z5612,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z2853 127),Z6909,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4340,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,Z5215,Z1427,Z1427⟩,⟨(R Z2187 u122 122),(R Z5727 u38 38),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3182 62),(R Z7105 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z705,Z4584,Z705,Z705⟩,⟨(R u65 Z1700 65),Z5308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z5957,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3498,(R (R Z7318 u52 52) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z982,(R Z4807 u76 76),Z982,Z982⟩,⟨(R u108 Z1859 108),Z5517,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2664 u123 123),(R (R Z6796 u28 28) u82 82),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3712,(R Z7610 u52 52),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R Z7690 u28 28),(R u65 Z22 65)⟩,⟨Z1075,(R Z4833 u76 76),Z1075,Z1075⟩,⟨Z1914,Z5544,Z1914,Z1914⟩,⟨Z2726,(R Z6839 u28 28),Z2726,Z2726⟩⟩,⟨⟨Z292,(R Z4024 u76 76),Z292,Z292⟩,⟨(R Z1231 u84 84),(R Z5110 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2067,Z5645,Z2067,Z2067⟩,⟨Z2914,Z6966,Z2914,Z2914⟩⟩,⟨⟨Z440,Z4422,Z440,Z440⟩,⟨(R u62 Z1515 62),Z5239,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5770,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3327,Z7160,Z3327,Z3327⟩⟩,⟨⟨(R u16 Z768 16),Z4688,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨(R u121 Z2535 121),(R Z6527 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R (R Z7491 u28 28) u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3827,(R Z7743 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z4861 u76 76),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1965,Z5570,Z1965,Z1965⟩,⟨(R Z2771 u125 125),(R Z6867 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4148 u38 38) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z5136 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),Z5668,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2942 57),Z7042,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4484,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 Z1592 127),(R Z5258 u38 38),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2347 u125 125),Z5821,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3378,Z7215,Z3378,Z3378⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4754 u76 76) u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1790 u43 43),(R Z5462 u38 38),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2589,Z6739,Z2589,Z2589⟩,⟨Z3617,(R (R Z7537 u52 52) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,Z7809,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4890 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5595,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4224,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z5175 u84 84),Z1373,Z1373⟩,⟨(R Z2160 u44 44),Z5695,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z3033 57),(R Z7082 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4528 u38 38),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u1 Z1663 1),Z5292,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,Z5847,Z2403,Z2403⟩,⟨Z3437,Z7267,Z3437,Z3437⟩⟩,⟨⟨Z942,(R Z4777 u76 76),Z942,Z942⟩,⟨Z1845,Z5500,Z1845,Z1845⟩,⟨Z2642,(R Z6762 u52 52),Z2642,Z2642⟩,⟨Z3663,Z7587,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3918,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1197,(R Z5069 u84 84),Z1197,Z1197⟩,⟨Z2030,Z5625,Z2030,Z2030⟩,⟨(R u127 Z2862 127),(R Z6918 u82 82),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4356,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z5219,Z1461,Z1461⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5735 u38 38),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u62 Z3193 62),Z7121,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4631,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1706,(R Z5420 u38 38),Z1706,Z1706⟩,⟨Z2454,Z6027,Z2454,Z2454⟩,⟨Z3505,Z7324,Z3505,Z3505⟩⟩,⟨⟨Z1023,(R Z4813 u76 76),Z1023,Z1023⟩,⟨Z1863,Z5522,Z1863,Z1863⟩,⟨Z2695,(R (R Z6804 u52 52) u82 82),Z2695,Z2695⟩,⟨Z3735,(R Z7630 u52 52),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R Z7645 u28 28),(R u1 Z7 1)⟩,⟨Z1046,(R Z4819 u76 76),Z1046,Z1046⟩,⟨Z1888,Z5528,Z1888,Z1888⟩,⟨Z2704,Z6813,Z2704,Z2704⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3992 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1205,(R Z5095 u84 84),Z1205,Z1205⟩,⟨Z2049,Z5630,Z2049,Z2049⟩,⟨Z2874,Z6923,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z405 1),(R Z4380 u38 38),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1484,Z5225,Z1484,Z1484⟩,⟨(R u107 Z2230 107),(R Z5741 u38 38),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7146,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4654,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z5428,Z1732,Z1732⟩,⟨Z2482,(R Z6195 u28 28),Z2482,Z2482⟩,⟨Z3519,(R Z7341 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,Z7707,(R u65 Z28 65)⟩,⟨Z1081,(R Z4839 u76 76),Z1081,Z1081⟩,⟨Z1923,Z5549,Z1923,Z1923⟩,⟨Z2744,(R Z6847 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R Z298 u78 78),(R Z4038 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u57 Z1251 57),(R (R Z5116 u38 38) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2072,(R Z5655 u38 38),Z2072,Z2072⟩,⟨(R Z2925 u128 128),(R Z6990 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u90 Z476 90),Z4442,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1555,Z5244,Z1555,Z1555⟩,⟨Z2320,Z5776,Z2320,Z2320⟩,⟨Z3339,Z7175,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z777 16),Z4700,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1760,Z5448,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6718,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,(R Z7504 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R (R Z7752 u28 28) u52 52),(R u65 Z62 65)⟩,⟨Z1129,(R Z4876 u76 76),Z1129,Z1129⟩,⟨Z1972,Z5579,Z1972,Z1972⟩,⟨(R u62 Z2783 62),Z6877,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4176 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5145 u38 38) u84 84),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),Z5682,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z7050,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4492,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1600,(R Z5265 u38 38),Z1600,Z1600⟩,⟨(R u62 Z2360 62),Z5830,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨Z887,(R (R Z4762 u76 76) u84 84),Z887,Z887⟩,⟨(R u107 Z1802 107),Z5471,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2611 u82 82) u122 122),Z6745,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3635,(R (R Z7555 u52 52) u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z7820,Z141⟩,⟨(R u71 Z1169 71),(R Z4899 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z5602 u38 38),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2829,(R Z6899 u52 52),Z2829,Z2829⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4245,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1389 u123 123),(R Z5190 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 Z2166 108),Z5702,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z7093 u52 52) u82 82),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z4544 u38 38),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u1 Z1675 1),Z5299,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2428 107),Z5857,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3449,(R Z7285 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R Z966 u84 84),(R Z4799 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1851,Z5509,Z1851,Z1851⟩,⟨Z2651,Z6770,Z2651,Z2651⟩,⟨Z3690,(R Z7592 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R (R Z7650 u28 28) u52 52),(R u1 Z15 1)⟩,⟨Z1054,(R Z4823 u76 76),Z1054,Z1054⟩,⟨Z1897,(R Z5534 u38 38),Z1897,Z1897⟩,⟨(R Z2714 u84 84),(R Z6827 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3998 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,(R Z5102 u84 84),Z1217,Z1217⟩,⟨(R Z2054 u38 38),Z5635,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6947 u82 82),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4396,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5230,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z5748 u38 38),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7151,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4662,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,Z5433,Z1741,Z1741⟩,⟨Z2507,(R Z6357 u82 82),Z2507,Z2507⟩,⟨Z3531,Z7370,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3806,Z7713,(R u65 Z32 65)⟩,⟨Z1087,(R Z4844 u76 76),Z1087,Z1087⟩,⟨Z1954,Z5562,Z1954,Z1954⟩,⟨Z2758,Z6857,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z310 7),(R Z4130 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5125 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2078,(R Z5659 u38 38),Z2078,Z2078⟩,⟨(R Z2930 u128 128),Z7009,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z499,Z4462,Z499,Z499⟩,⟨Z1580,Z5250,Z1580,Z1580⟩,⟨Z2332,Z5781,Z2332,Z2332⟩,⟨Z3353,Z7180,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4713,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,Z5452,Z1764,Z1764⟩,⟨Z2556,(R Z6729 u52 52),Z2556,Z2556⟩,⟨Z3609,(R Z7515 u82 82),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R (R Z7761 u28 28) u52 52),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z4881 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1976,(R Z5587 u38 38),Z1976,Z1976⟩,⟨(R u126 Z2803 126),Z6885,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,(R Z5151 u84 84),Z1361,Z1361⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5687,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2963 121),Z7056,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨Z1637,Z5271,Z1637,Z1637⟩,⟨(R u126 Z2380 126),Z5838,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3422,Z7247,Z3422,Z3422⟩⟩,⟨⟨Z924,(R (R Z4766 u76 76) u84 84),Z924,Z924⟩,⟨Z1819,Z5490,Z1819,Z1819⟩,⟨Z2632,(R Z6750 u82 82),Z2632,Z2632⟩,⟨Z3645,Z7567,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z162,Z3877,(R Z7835 u52 52),Z162⟩,⟨(R u71 Z1175 71),(R Z5061 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5609,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2850 u63 63),Z6904,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4322,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1393 u123 123),(R Z5211 u38 38),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u108 Z2175 108),(R Z5711 u38 38),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7100,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4564,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u65 Z1694 65),Z5304,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2435 127),Z5864,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3472,(R (R Z7310 u28 28) u82 82),Z3472,Z3472⟩⟩,⟨⟨Z971,(R Z4803 u76 76),Z971,Z971⟩,⟨(R u108 Z1855 108),Z5514,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2660 u123 123),(R Z6793 u82 82),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3707,Z7605,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R Z7680 u52 52),(R u65 Z19 65)⟩,⟨Z1072,(R Z4830 u76 76),Z1072,Z1072⟩,⟨Z1902,(R Z5539 u38 38),Z1902,Z1902⟩,⟨(R Z2718 u84 84),Z6834,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4018 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1228,(R Z5107 u84 84),Z1228,Z1228⟩,⟨Z2059,Z5640,Z2059,Z2059⟩,⟨Z2908,Z6959,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),Z4410,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1504 62),Z5235,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5765,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3322,(R Z7156 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R Z754 u80 80),Z4680,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1750,Z5438,Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R Z6493 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z7390 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R Z7732 u52 52),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z4853 u38 38) u76 76),Z1105,Z1105⟩,⟨Z1961,Z5567,Z1961,Z1961⟩,⟨(R Z2767 u125 125),Z6862,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5131 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z5665,Z2082,Z2082⟩,⟨(R u57 Z2939 57),(R Z7020 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4474,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u127 Z1586 127),Z5254,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2344 u125 125),Z5817,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3372,(R Z7204 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),Z4724,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),(R Z5458 u38 38),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2582 u52 52),Z6735,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3614,(R (R Z7525 u28 28) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,Z7777,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z4886 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5592,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2812 126),Z6890,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1369,(R Z5169 u84 84),Z1369,Z1369⟩,⟨Z2141,Z5691,Z2141,Z2141⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7061,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4516 u38 38),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5288,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2391 126),Z5843,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,(R Z7252 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z938,(R Z4772 u76 76),Z938,Z938⟩,⟨(R (R Z1839 u44 44) u52 52),Z5495,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2637 u52 52),Z6756,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3653,Z7581,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3895 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1191,(R Z5066 u84 84),Z1191,Z1191⟩,⟨(R u71 Z2022 71),Z5613,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2856 127),Z6910,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4342,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1433 90),Z5216,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5730 u38 38),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3183 62),Z7110,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4622,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u65 Z1701 65),Z5310,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2441 127),Z5959,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3500,Z7320,Z3500,Z3500⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z4809 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1860,Z5518,Z1860,Z1860⟩,⟨(R Z2665 u123 123),(R Z6798 u82 82),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3713,Z7613,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R Z7692 u28 28),(R u65 Z23 65)⟩,⟨Z1076,(R Z4834 u76 76),Z1076,Z1076⟩,⟨Z1919,Z5545,Z1919,Z1919⟩,⟨Z2735,(R Z6840 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z294 u78 78),(R Z4026 u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1233 u84 84),(R Z5111 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2068,Z5647,Z2068,Z2068⟩,⟨Z2916,(R Z6980 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u14 Z447 14),Z4423,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5240,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2295,Z5771,Z2295,Z2295⟩,⟨Z3328,Z7164,Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4695,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1756,(R Z5443 u38 38),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7494 u82 82),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R (R Z7746 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4862 u76 76),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1966,Z5574,Z1966,Z1966⟩,⟨Z2772,Z6868,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z321 71),(R Z4160 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1317 90),(R (R Z5138 u38 38) u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u57 Z2100 57),Z5669,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2943 57),(R Z7043 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u16 Z547 16),Z4486,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u127 Z1594 127),(R Z5260 u38 38),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2348,Z5824,Z2348,Z2348⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z868,(R (R Z4755 u76 76) u84 84),Z868,Z868⟩,⟨(R Z1791 u43 43),Z5465,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2598,Z6740,Z2598,Z2598⟩,⟨Z3619,(R Z7541 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R Z7810 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z4891 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5596,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2818 126),Z6894,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4226,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5176 u84 84),Z1375,Z1375⟩,⟨Z2161,Z5696,Z2161,Z2161⟩,⟨Z3071,(R Z7084 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z651,(R Z4532 u38 38),Z651,Z651⟩,⟨(R u1 Z1666 1),Z5294,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2423 u43 43),Z5848,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,(R Z7270 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z943,(R Z4778 u76 76),Z943,Z943⟩,⟨(R u108 Z1846 108),Z5501,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2643,(R Z6765 u82 82),Z2643,Z2643⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,Z3947,Z194,Z194⟩,⟨Z1199,(R Z5070 u84 84),Z1199,Z1199⟩,⟨Z2035,Z5626,Z2035,Z2035⟩,⟨(R u127 Z2865 127),Z6919,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4358,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1469,Z5220,Z1469,Z1469⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5736 u38 38),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7122,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),Z4636,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5421,Z1712,Z1712⟩,⟨(R u16 Z2463 16),Z6029,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3506,(R Z7330 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z1032,(R Z4814 u76 76),Z1032,Z1032⟩,⟨(R u108 Z1864 108),Z5524,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2697,Z6806,Z2697,Z2697⟩,⟨Z3737,(R Z7632 u52 52),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34806 ok34806)
