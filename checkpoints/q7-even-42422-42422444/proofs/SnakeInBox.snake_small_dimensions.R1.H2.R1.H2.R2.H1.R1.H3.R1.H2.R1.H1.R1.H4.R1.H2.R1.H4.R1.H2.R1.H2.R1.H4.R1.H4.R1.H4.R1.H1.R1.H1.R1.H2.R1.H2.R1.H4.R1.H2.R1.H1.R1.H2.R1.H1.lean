import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s26608 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13691314252) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 8486484158687564480566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 6494001586253917896712) (lf 7449862223) (lf 7449862223)) (lf 13503516619794991923246)) (node (node (lf 1269899) (lf 1080990363466727526) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (node (lf 14967038163) (lf 7305631306099873546252) (lf 14967038163) (lf 14967038163)) (lf 1958111)) (node (node (lf 1812127763) (lf 1035953265466703896) (lf 1812127763) (lf 1812127763)) (node (lf 1532087) (lf 8265123241897275113548) (lf 1532087) (lf 1532087)) (node (lf 15101321375) (lf 7305658333195195957270) (lf 15101321375) (lf 15101321375)) (lf 3227975)) (node (node (lf 121506572230797) (lf 8855491083462813499420) (lf 121506572230797) (lf 121506572230797)) (node (lf 4899512329) (lf 8855473108646722584676) (lf 4899512329) (lf 4899512329)) (node (lf 8121016421) (lf 8191147093527231856678) (lf 8121016421) (lf 8121016421)) (lf 3441021))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 126456320278586) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 882806691161735176) (lf 62128917192777) (lf 62128917192777)) (lf 7584211025)) (node (node (lf 7527046280383705464964) (lf 1116978477548142616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 131956428636256) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136354475983048) (lf 1071957875780075532) (lf 136354475983048) (lf 136354475983048)) (lf 3326221)) (node (node (lf 85771907383428) (lf 9150422815860589019164) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235342531) (lf 9150666036628746534988) (lf 15235342531) (lf 15235342531)) (node (lf 123710025113761) (lf 828750302701420570) (lf 123710025113761) (lf 123710025113761)) (lf 3539285)) (node (node (lf 14966595743) (lf 131952938975276) (lf 14966595743) (lf 14966595743)) (node (lf 99740291233317385788735498) (lf 909823889604427824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991345) (lf 7453376415266868084784) (lf 991345) (lf 991345)) (lf 123154362794008))) (node (node (node (lf 11074084997) (lf 1080976070084001868) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8634112156672061128762) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 6051198665889813790732) (lf 132505178579089) (lf 132505178579089)) (lf 974899)) (node (node (lf 1695883) (lf 13690830872) (lf 1695883) (lf 1695883)) (node (lf 12013838485) (lf 8486421118188385828936) (lf 12013838485) (lf 12013838485)) (node (lf 990912328639266970) (lf 6125039689778361270292) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522841)) (node (node (lf 1261025489527685140) (lf 8486403079600620503068) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125907840311429) (lf 1053968763756265556) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 828755800662294560) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 1008894837821505680) (lf 8634085127377715462188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535388872717) (lf 7231790284410349322248) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 8191264204709729747014) (lf 129207851638955) (lf 129207851638955)) (lf 1008892087498440732))) (node (node (node (lf 1368199) (lf 1008926172358901850) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 117661435084876) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 7674521151578461880332) (lf 14430134467) (lf 14430134467)) (lf 7986798679)) (node (node (lf 3288604689) (lf 1008918473160097816) (lf 3288604689) (lf 3288604689)) (node (lf 828762948696850582) (lf 8855464086054305038408) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101305037) (lf 8191246162823429537812) (lf 15101305037) (lf 15101305037)) (lf 3375405)) (node (node (lf 8043618172539877081226) (lf 8265105201110486532124) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127008023060679) (lf 8486511200076538052698) (lf 127008023060679) (lf 127008023060679)) (node (lf 129757741613220) (lf 7674755349754201849888) (lf 129757741613220) (lf 129757741613220)) (lf 3359091)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132676) (lf 6493974564656153624584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315497005) (lf 1116987274648551468)))) (node (node (node (node (lf 286731) (lf 14630838362) (lf 286731) (lf 286731)) (node (lf 3288653861) (lf 8855446061760190873654) (lf 3288653861) (lf 3288653861)) (node (lf 16040730831) (lf 7453232278088559411208) (lf 16040730831) (lf 16040730831)) (lf 132507192090799)) (node (node (lf 80999653353768227677749252) (lf 1117021359777448042) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 128657222615126) (lf 1433767) (lf 1433767)) (node (lf 14967038103) (lf 6494001588452941152268) (lf 14967038103) (lf 14967038103)) (lf 3227907)) (node (node (lf 14161191059) (lf 1117019159478976536) (lf 14161191059) (lf 14161191059)) (node (lf 1499295) (lf 8412724216084984234060) (lf 1499295) (lf 1499295)) (node (lf 14967038159) (lf 7453277321781414592534) (lf 14967038159) (lf 14967038159)) (lf 3195211)) (node (node (lf 990879889489084556) (lf 7379517379178834346028) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14027399367) (lf 9150666049822886068324) (lf 14027399367) (lf 14027399367)) (node (lf 7584145481) (lf 7674728331454972461094) (lf 7584145481) (lf 7584145481)) (lf 3383707))) (node (node (node (lf 1335443) (lf 963880280480464968) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 8043681238323460374586) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553901350691461298454544) (lf 7453367386077380771848) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507192107217)) (node (node (lf 385035) (lf 1026915279751708696) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 131956697071716) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 7674737324360576057356) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260687)) (node (node (lf 84023517438318590189256710) (lf 117658213859356) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 1008926169741606996) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 7674566195271317061658) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359067)) (node (node (lf 1302679) (lf 8486403088396713525292) (lf 1302679) (lf 1302679)) (node (lf 129207314784459) (lf 5682227753418909384712) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 8191291214212866113584) (lf 1925227) (lf 1925227)) (lf 126452897726488))) (node (node (node (lf 13221601413) (lf 119856096297044) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9150666026733141884986) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353681) (lf 828743704692031500) (lf 132506252353681) (lf 132506252353681)) (lf 679987)) (node (node (lf 1433759) (lf 15033171992) (lf 1433759) (lf 1433759)) (node (lf 101167016476820) (lf 981894675970031688) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241869909) (lf 7305631310497920057364) (lf 6241869909) (lf 6241869909)) (lf 3326235)) (node (node (lf 85232590957989897410068490) (lf 8265060165114212745244) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026930679425286276) (lf 1117021358502264916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693667) (lf 8191120068630932701216) (lf 7315693667) (lf 7315693667)) (lf 3506533)) (node (node (lf 2617548835) (lf 8634112148975479734316) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 5903633718300100444168) (lf 114912724082885) (lf 114912724082885)) (lf 1062978719843958954) (lf 1035913685531148316))) (node (node (node (lf 79791760533807327459983364) (lf 1053962168901124186) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 126457528238156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 981902380672499858) (lf 6272586616372495335436) (lf 981902380672499858) (lf 981902380672499858)) (lf 206716307161204)) (node (node (lf 10805715085) (lf 125351037141016) (lf 10805715085) (lf 10805715085)) (node (lf 32439015923739) (lf 9150620998433449492552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 7674539171474529533974) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 33537319477275) (lf 9150566931048665137180) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466154191170060422) (lf 8855473103149164445786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 6494001601647080685604) (lf 6912794663) (lf 6912794663)) (lf 3252619)) (node (node (lf 15369281699) (lf 131953610063926) (lf 15369281699) (lf 15369281699)) (node (lf 8707854107422429315212) (lf 8191075019440519381000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726061) (lf 1008906381149601846)))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 1106053) (lf 1106053)) (node (lf 401447) (lf 8855473083357955145782) (lf 401447) (lf 401447)) (node (lf 14966972615) (lf 828755799051681800) (lf 14966972615) (lf 14966972615)) (lf 16175194287)) (node (node (lf 95117487743109) (lf 918820090991050776) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 125358956118106) (lf 3288702993) (lf 3288702993)) (node (lf 15101255881) (lf 7231889365801174908940) (lf 15101255881) (lf 15101255881)) (lf 3178761)) (node (node (lf 12013756563) (lf 94568469331996) (lf 12013756563) (lf 12013756563)) (node (lf 5033730115) (lf 8634103159368411021388) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7674728322658879438870) (lf 53332689952801) (lf 53332689952801)) (lf 3178833)) (node (node (lf 2214846491) (lf 112161729380396) (lf 2214846491) (lf 2214846491)) (node (lf 114912455598217) (lf 9150666053121420951658) (lf 114912455598217) (lf 114912455598217)) (node (lf 843849) (lf 7305703380186586021930) (lf 843849) (lf 843849)) (lf 109960223064088))) (node (node (node (lf 872488965) (lf 1080973870792310856) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 8855337977568157040698) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709085573321) (lf 7674737322161552801800) (lf 123709085573321) (lf 123709085573321)) (lf 132507124990160)) (node (node (lf 81605370723245044590002182) (lf 900819985864507416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 136354877866086) (lf 1466515) (lf 1466515)) (node (lf 122610379350171) (lf 6051225691885624573972) (lf 122610379350171) (lf 122610379350171)) (lf 3227925)) (node (node (lf 963857191810515078) (lf 128653330300956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042086981) (lf 1080983764853276756) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 891813891624452122) (lf 7181492323) (lf 7181492323)) (lf 3490139)) (node (node (lf 53328528777241) (lf 8265060173910305767468) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058124478226456714) (lf 7231754255613330292744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176133265261609002) (lf 1071964475802632260) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 136348502523928))) (node (node (node (lf 7231862348606289805445) (lf 126452897726548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90673421238059478307651596) (lf 119860189937736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8855446076609906966672) (lf 7674512144379207122956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1728691)) (node (node (lf 1187857) (lf 16107044888) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 1080973869248577608) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321741) (lf 6494019607249497178132) (lf 6510321741) (lf 6510321741)) (lf 3244321)) (node (node (lf 102814874558611) (lf 963856087936303132) (lf 102814874558611) (lf 102814874558611)) (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 8191147090228696973344) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003)) (node (node (lf 12013838499) (lf 9150638997438796218412) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871693) (lf 7231799291609604079624) (lf 130305886871693) (lf 130305886871693)) (lf 7315742821) (lf 819749699241558060))) (node (node (node (lf 109960357789828) (lf 1117012563684425818) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 14362001492) (lf 3288719403) (lf 3288719403)) (node (lf 12544308434414017740820) (lf 7453178237092054122508) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1007675)) (node (node (lf 11879456905) (lf 1026938369496236056) (lf 11879456905) (lf 11879456905)) (node (lf 94905178115550791936065562) (lf 1008918473160163404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12913153249393756454942) (lf 6493974572352735019030) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473723)) (node (node (lf 33537319477269) (lf 8855446047466539712540) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535120453701) (lf 9150666044325327929434) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 8191102056431446442020) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 8265060179407863906358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 828752500516749320) (lf 5436465223) (lf 5436465223)) (lf 15906676941) (lf 918836587893719098)))) (node (node (node (node (lf 1597573) (lf 15704580202) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 109963645616186) (lf 303113) (lf 303113)) (node (lf 53331750412361) (lf 7231916385199915925512) (lf 53331750412361) (lf 53331750412361)) (lf 16040911055)) (node (node (lf 112710479093893) (lf 1026906483658555416) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030833297) (lf 136354072559706) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354475983048) (lf 7453277316283856453644) (lf 136354475983048) (lf 136354475983048)) (lf 3178765)) (node (node (lf 46731190542357) (lf 8264961085922410414108) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161584323) (lf 8855473095452583051340) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 6051252716781923729434) (lf 15101321437) (lf 15101321437)) (lf 3391829)) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 101165137092630) (lf 1663051) (lf 1663051)) (node (lf 8121000009) (lf 882806693846089776) (lf 8121000009) (lf 8121000009)) (lf 9328820248))) (node (node (node (lf 4630618117) (lf 1008918475777507404) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8634058113476532584506) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178579145) (lf 8191291192222633558024) (lf 132505178579145) (lf 132505178579145)) (lf 132506990543024)) (node (node (lf 1433745) (lf 12482723864) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 918844280784126024) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 7305604288900155785236) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 18143619768341) (lf 900805693018800156) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311491) (lf 1080987063388209236) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 6494001599448057430048) (lf 15369789603) (lf 15369789603)) (lf 3375457)) (node (node (lf 123705863938193) (lf 9150503889449974857772) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921925) (lf 5682263782215928414216) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900137643) (lf 1071967774337515594) (lf 130307900137643) (lf 130307900137643)) (lf 918820095219302428))) (node (node (node (lf 319495) (lf 136348502523988) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 128656283091016) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 6124994649384040972300) (lf 5839167571) (lf 5839167571)) (lf 958549)) (node (node (lf 5435957261) (lf 1026930672914726936) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 8855419050058031251528) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 7305793440084505690132) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 1035913683047972892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 98531217821735768226848774) (lf 9150621006130030886998) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757741859012) (lf 936849888300892192) (lf 129757741859012) (lf 129757741859012)) (lf 3285391)) (node (node (lf 15235080355) (lf 109963377180726) (lf 15235080355) (lf 15235080355)) (node (lf 121510062301325) (lf 5903651732698609958920) (lf 121510062301325) (lf 121510062301325)) (lf 7584194637) (lf 1026915282369413164))) (node (node (node (lf 221195) (lf 1080987065200279648) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 15435874388) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 6272613637970259607564) (lf 52232641372183) (lf 52232641372183)) (lf 761917)) (node (node (lf 14027202705) (lf 1080983764853276696) (lf 14027202705) (lf 14027202705)) (node (lf 102816283967642) (lf 1117004865827668044) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321435) (lf 6493992586751244533782) (lf 15101321435) (lf 15101321435)) (lf 3547567)) (node (node (lf 88521223397525) (lf 9150611967044938924060) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535120453641) (lf 8634112177562782056544) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008761233574) (lf 8191246171619522560036) (lf 127008761233574) (lf 127008761233574)) (lf 3219847)) (node (node (lf 88859811120685952352403462) (lf 8486466144289054965814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 7674584199774221926408) (lf 6375989323) (lf 6375989323)) (lf 1957999) (lf 1080966174479351866))))) (node (node (node (node (node (lf 155653) (lf 1106004) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 8855419040162426601526) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 828753600028393480) (lf 14027448523) (lf 14027448523)) (lf 132507192090855)) (node (node (lf 1400971) (lf 1080990363735162982) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 123159664394326) (lf 11745452199) (lf 11745452199)) (node (lf 14430134471) (lf 7453205258689818394636) (lf 14430134471) (lf 14430134471)) (lf 1949918)) (node (node (lf 10134659219) (lf 1080989262411497496) (lf 10134659219) (lf 10134659219)) (node (lf 1532079) (lf 8412697194487219961932) (lf 1532079) (lf 1532079)) (node (lf 14967070935) (lf 6494019608349008805910) (lf 14967070935) (lf 14967070935)) (lf 3260743)) (node (node (lf 121506572181645) (lf 9150638988642703196188) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436416009) (lf 9150621013826612281444) (lf 5436416009) (lf 5436416009)) (node (lf 6913040457) (lf 8781442903887011250214) (lf 6913040457) (lf 6913040457)) (lf 3473789))) (node (node (node (lf 1204363) (lf 918844284475113544) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 128655343566906) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487368) (lf 891813890416492552) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 7584210993)) (node (node (lf 7527046286980976582794) (lf 819749693805658136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131953275027600) (lf 136354475212896) (lf 131953275027600) (lf 131953275027600)) (node (lf 16644833480) (lf 7305793435686459179020) (lf 16644833480) (lf 16644833480)) (lf 3162383)) (node (node (lf 47830836387863) (lf 109961632350236) (lf 47830836387863) (lf 47830836387863)) (node (lf 14161633475) (lf 1026938369496236116) (lf 14161633475) (lf 14161633475)) (node (lf 15101305041) (lf 7231844337501482516506) (lf 15101305041) (lf 15101305041)) (lf 3359063)) (node (node (lf 10671579287) (lf 136350985551916) (lf 10671579287) (lf 10671579287)) (node (lf 120410416455883) (lf 936845487368699952) (lf 120410416455883) (lf 120410416455883)) (node (lf 925769) (lf 7674737344151785357360) (lf 925769) (lf 925769)) (lf 123154631229464))) (node (node (node (lf 13221568645) (lf 1117004867103031372) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 9150620990736868098106) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353737) (lf 6124985642184786214924) (lf 132506252353737) (lf 132506252353737)) (lf 1007715)) (node (node (lf 1302663) (lf 688152) (lf 1302663) (lf 1302663)) (node (lf 12416491669) (lf 8633995070778330677320) (lf 12416491669) (lf 12416491669)) (node (lf 999919527894007962) (lf 6272613642368306118676) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195163)) (node (node (lf 1261021641035644936) (lf 918820091528314908) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1026932878649893058) (lf 1080990361923141716) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15772442787) (lf 7231889376796291186720) (lf 15772442787) (lf 15772442787)) (lf 3375461)) (node (node (lf 123156108132496) (lf 8855446056262632734764) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344827939109294114947140) (lf 7305577260705321746440) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1071986469458690250) (lf 8781560015069509140550) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 1008892087766876188))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 119860458373196) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 5903651734897633214476) (lf 14430134419) (lf 14430134419)) (lf 7986798647)) (node (node (lf 5436088337) (lf 1035940071326973976) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 9150611991234194735176) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 7674755343157132083220) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 1286173) (lf 8265123215508996046876) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 9150593986731289870426) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 8191264183819008819232) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 6778363941) (lf 123157516910646) (lf 6778363941) (lf 6778363941)) (node (lf 8117504253868195217548) (lf 7231844327605877866504) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175177963) (lf 1116987274916986924)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 9150593966940080570422) (lf 2617548809) (lf 2617548809)) (node (lf 13893198023) (lf 7674593206973476683784) (lf 13893198023) (lf 13893198023)) (lf 16175194343)) (node (node (lf 81000833945388945089052676) (lf 819740897712504856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (node (lf 14430036119) (lf 7305658327697637818380) (lf 14430036119) (lf 14430036119)) (lf 3318163)) (node (node (lf 10403111059) (lf 1080992560946429976) (lf 10403111059) (lf 10403111059)) (node (lf 102266796621982) (lf 8486511192379956658252) (lf 102266796621982) (lf 102266796621982)) (node (lf 14967038111) (lf 7674638250666331865110) (lf 14967038111) (lf 14967038111)) (lf 3342667)) (node (node (lf 990878240020267148) (lf 8633895976193365557292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912455614601) (lf 8855491124144743727206) (lf 114912455614601) (lf 114912455614601)) (node (lf 925799) (lf 7674737338654227218470) (lf 925799) (lf 925799)) (lf 85770966892568))) (node (node (node (lf 1597587) (lf 981894678989979720) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 8412616119798322495546) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912858317001) (lf 7674728314962298044424) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107185)) (node (node (lf 385031) (lf 1080958476085461016) (lf 385031) (lf 385031)) (node (lf 1499315) (lf 136354743648356) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357961242) (lf 6124994653782087483412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 119857237147676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 1026940568519524436) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 8781370839695903424538) (lf 1859683) (lf 1859683)) (lf 3391835)) (node (node (lf 14966579351) (lf 8633977040986658373676) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 5903588682303826657288) (lf 129207314768067) (lf 129207314768067)) (node (lf 59930564976683) (lf 891820490707484740) (lf 59930564976683) (lf 59930564976683)) (lf 126453166161944))) (node (node (node (lf 11074183301) (lf 123154362794068) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 112163608428616) (lf 33538124898317) (lf 33538124898317)) (node (lf 8855446076609906966728) (lf 7231790286609372577804) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 111830139851395718072385586)) (node (node (lf 1695903) (lf 15301640216) (lf 1695903) (lf 1695903)) (node (lf 11946721428) (lf 1008916274136907848) (lf 11946721428) (lf 11946721428)) (node (lf 6241869901) (lf 7453205263087864905748) (lf 6241869901) (lf 6241869901)) (lf 3440925)) (node (node (lf 87421711769747) (lf 8486421093999130017820) (lf 87421711769747) (lf 87421711769747)) (node (lf 1026932878448541828) (lf 1117024657037197396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778806341) (lf 7231916398394055458848) (lf 6778806341) (lf 6778806341)) (lf 3228009)) (node (node (lf 2886000675) (lf 8855473077860397006892) (lf 2886000675) (lf 2886000675)) (node (lf 130306155323595) (lf 6051207670890045292552) (lf 130306155323595) (lf 130306155323595)) (lf 1071985919098699946) (lf 1053928084040663068))) (node (node (node (lf 79174032212100) (lf 1080983766396960858) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 128656551526476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 6493947545257412608012) (lf 46734814781461) (lf 46734814781461)) (lf 2039992)) (node (node (lf 11879456909) (lf 131948912214040) (lf 11879456909) (lf 11879456909)) (node (lf 11585104750433446281258) (lf 8855491107652069310536) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690034775) (lf 6051252714582900473878) (lf 53332690034775) (lf 53332690034775)) (lf 3408183)) (node (node (lf 15944730714125) (lf 8412724189696705167388) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093574) (lf 9150621008329054142554) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61029808136231) (lf 828753601907441700) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 11611185285) (lf 136351656640566) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898083468) (lf 6125057697579801018376) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177957) (lf 1035927978913873974)))) (node (node (node (node (lf 1138821) (lf 15301959780) (lf 1138821) (lf 1138821)) (node (lf 319497) (lf 9150620988537844842550) (lf 319497) (lf 319497)) (node (lf 16040714439) (lf 7305676339897124077576) (lf 16040714439) (lf 16040714439)) (lf 16040943847)) (node (node (lf 95118293082253) (lf 85767544340504) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 126458467762266) (lf 7583703085) (lf 7583703085)) (node (lf 16711950551) (lf 7453250294686092181516) (lf 16711950551) (lf 16711950551)) (lf 3211529)) (node (node (lf 14161240211) (lf 7379472334386467536924) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 8855464088253328293964) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348688) (lf 7674737329858134196246) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244369)) (node (node (lf 2214846487) (lf 11543412780) (lf 2214846487) (lf 2214846487)) (node (lf 13490495625) (lf 675614719150833672) (lf 13490495625) (lf 13490495625)) (node (lf 8121098341) (lf 909828291207708714) (lf 8121098341) (lf 8121098341)) (lf 112159246352408))) (node (node (node (lf 1409359877) (lf 112159514853452) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 9150503897146556252218) (lf 129205167055019) (lf 129205167055019)) (node (lf 132505178595529) (lf 8191246156226359771144) (lf 132505178595529) (lf 132505178595529)) (lf 132507124990128)) (node (node (lf 1187979) (lf 918834384642424856) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 131957099724906) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 6125012668180596998164) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 963870385950048390) (lf 131951865233436) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 1117012562409111636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 909828290133966874) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 10625473221738958618640) (lf 8412634126500250615852) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8634058123378647646346) (lf 7305541231908302716936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 109412288176133265261412394) (lf 999907981276201030) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 774704907143184412))) (node (node (node (lf 1105927) (lf 128652189450324) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 123158724870216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8855446076609906933904) (lf 8191020978444014092300) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 15168323762)) (node (node (lf 1140957193) (lf 16643981336) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 8412697192288196706376) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 7453250299084138692628) (lf 6510321693) (lf 6510321693)) (lf 3277089)) (node (node (lf 120407060603027) (lf 981870486714220572) (lf 120407060603027) (lf 120407060603027)) (node (lf 98530627489893313900199942) (lf 8634103164865969160278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681061) (lf 8781442900588476366880) (lf 130307497681061) (lf 130307497681061)) (lf 3457387)) (node (node (lf 15235063971) (lf 9150666019036560490540) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301381) (lf 7305586267904576503816) (lf 121510062301381) (lf 121510062301381)) (lf 7315742797) (lf 11543863340))) (node (node (node (lf 109960827576454) (lf 1026943869403299936) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 14630469716) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 7674539165976971395084) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007709)) (node (node (lf 14026940553) (lf 1080981565829988376) (lf 14026940553) (lf 14026940553)) (node (lf 12550824107) (lf 1026932871938080844) (lf 12550824107) (lf 12550824107)) (node (lf 12913153249393488019486) (lf 7231844335302459260950) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506491)) (node (node (lf 85837127663781805736280084) (lf 9150593952646429409308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4899528773) (lf 8634103170363527299168) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 8781397866791225835556) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 1368103) (lf 1026920777310175286) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 7231862342004387381256) (lf 6376005711) (lf 6376005711)) (lf 15906676909) (lf 102263910203450)))) (node (node (node (node (lf 1138823) (lf 16107233392) (lf 1138823) (lf 1138823)) (node (lf 401417) (lf 117660227125306) (lf 401417) (lf 401417)) (node (lf 53331750395977) (lf 7305703361494888349704) (lf 53331750395977) (lf 53331750395977)) (lf 16040911023)) (node (node (lf 112711552966797) (lf 1035913683047514136) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 125359358771296) (lf 97318457409680) (lf 97318457409680)) (node (lf 15034138824) (lf 882806691430170636) (lf 15034138824) (lf 15034138824)) (lf 3195149)) (node (node (lf 10182728842672787832836) (lf 8855256896282189807644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15235326147) (lf 9150621000632472748108) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 6125039693076896153626) (lf 123710025212113) (lf 123710025212113)) (lf 3424597)) (node (node (lf 6375596055) (lf 125355869110316) (lf 6375596055) (lf 6375596055)) (node (lf 58829979623499) (lf 101165808132128) (lf 58829979623499) (lf 58829979623499)) (node (lf 991333) (lf 936849889374634032) (lf 991333) (lf 991333)) (lf 117656804573208))) (node (node (node (lf 4630683653) (lf 1026932874555457612) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 9150566947541339553850) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724066449) (lf 5534689831825006821388) (lf 114912724066449) (lf 114912724066449)) (lf 1007735)) (node (node (lf 1695889) (lf 1026922976333217816) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 7896125307828606435400) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867210) (lf 7453178241490100633620) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326231)) (node (node (lf 13745439023113) (lf 7896107269240841109532) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 1117015860944044116) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 828753601639006240) (lf 15772475619) (lf 15772475619)) (lf 3408225)) (node (node (lf 88521290514576) (lf 1080958476085788716) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535388921869) (lf 5903624711100845686792) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 7674737355146901635140) (lf 131407411962059) (lf 131407411962059)) (lf 85771235786780))) (node (node (node (lf 581639) (lf 136348770959444) (lf 581639) (lf 581639)) (node (lf 130303739125925) (lf 131954818023496) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 6493929530858903093260) (lf 6107603027) (lf 6107603027)) (lf 8121147495)) (node (node (lf 2214731785) (lf 1035937872303685656) (lf 2214731785) (lf 2214731785)) (node (lf 12282388647) (lf 9150566955237920948296) (lf 12282388647) (lf 12282388647)) (node (lf 15101305051) (lf 7453367392674450538516) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 8043492070650799079562) (lf 1080949679992766492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768159698950) (lf 9150639020528540401750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129757741858980) (lf 7305793446681575456800) (lf 129757741858980) (lf 129757741858980)) (lf 3309935)) (node (node (lf 12013887651) (lf 112162400469046) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323533) (lf 7305604282303086018568) (lf 130306155323533) (lf 130306155323533)) (lf 7584194605) (lf 1053936880133685292))) (node (node (node (lf 352267) (lf 1117015861950873696) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 15704342612) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856248672326) (lf 6493974566855176880140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 14020074998952721350716)) (node (node (lf 7674638256168252833928) (lf 1117012562409111576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 8265105227498765598796) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195679) (lf 7674584207470803320854) (lf 123710025195679) (lf 123710025195679)) (lf 3178821)) (node (node (lf 88521223397517) (lf 8634112140179386712092) (lf 88521223397517) (lf 88521223397517)) (node (lf 4899528713) (lf 8855473106447699329120) (lf 4899528713) (lf 4899528713)) (node (lf 130857387475110) (lf 828759099599880230) (lf 130857387475110) (lf 130857387475110)) (lf 3375485)) (node (node (lf 127005875298467) (lf 9150548930943806783542) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 8191093033839028895752) (lf 7449731147) (lf 7449731147)) (lf 62129856929895) (lf 1116994971498381370))))) (node (node (node (node (node (lf 548869) (lf 1138772) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 9150566945342316298294) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 7231871349203642138632) (lf 14027448519) (lf 14027448519)) (lf 16175194347)) (node (node (lf 1663115) (lf 1080992562489983082) (lf 1663115) (lf 1663115)) (node (lf 1433771) (lf 125358687682646) (lf 1433771) (lf 1433771)) (node (lf 14430134423) (lf 7674566187574735667212) (lf 14430134423) (lf 14430134423)) (lf 3162371)) (node (node (lf 10403094675) (lf 1117018059967332376) (lf 10403094675) (lf 10403094675)) (node (lf 1532063) (lf 8855419052257054507084) (lf 1532063) (lf 1532063)) (node (lf 122610245099679) (lf 7231916392896497319958) (lf 122610245099679) (lf 122610245099679)) (lf 3293511)) (node (node (lf 720662262378037388) (lf 9150666010240467468316) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912455614661) (lf 8855491123045232099428) (lf 114912455614661) (lf 114912455614661)) (node (lf 843877) (lf 909828290939273254) (lf 843877) (lf 843877)) (lf 3506557))) (node (node (node (lf 1335435) (lf 109960223162440) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 131953878499386) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 936849886690279432) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 62129856716849)) (node (node (lf 7527046286980775231620) (lf 11543085080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131953275011216) (lf 126459138850916) (lf 131953275011216) (lf 131953275011216)) (node (lf 1794139) (lf 7453367388276404027404) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 47832447000599) (lf 112160655638556) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 1080981565829988436) (lf 15235375299) (lf 15235375299)) (node (lf 15101304993) (lf 7305631313796454940698) (lf 15101304993) (lf 15101304993)) (lf 3408215)) (node (node (lf 1302683) (lf 7527172396562072010796) (lf 1302683) (lf 1302683)) (node (lf 120410282221763) (lf 5460866824533992112136) (lf 120410282221763) (lf 120410282221763)) (node (lf 991305) (lf 8781541988576371720240) (lf 991305) (lf 991305)) (lf 125353386082328))) (node (node (node (lf 10000375941) (lf 117656804573268) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 8855491099955487916090) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 6272559594774731063308) (lf 123709085524113) (lf 123709085524113)) (lf 1007699)) (node (node (lf 1433735) (lf 14362001432) (lf 1433735) (lf 1433735)) (node (lf 12349489316) (lf 8855355999663247949896) (lf 12349489316) (lf 12349489316)) (node (lf 1810525) (lf 6493974571253223391252) (lf 1810525) (lf 1810525)) (lf 3244315)) (node (node (lf 1269787) (lf 7896125283639350624284) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 1117019159478976596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8634112179769926238370) (lf 7305676353091263610912) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424613)) (node (node (lf 123156108116112) (lf 8634103141776224976940) (lf 123156108116112) (lf 123156108116112)) (node (lf 100344827939107644646129676) (lf 7674512142180183867400) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071986469458690218) (lf 8781587036667273412678) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1026906486276390940))) (node (node (node (lf 1122313) (lf 1026940571136852058) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 123158993305676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 6051225687487578062860) (lf 14698569923) (lf 14698569923)) (lf 7986667575)) (node (node (lf 5436219409) (lf 1080976068271767576) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 8634112164368642523208) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 6272586621870053474326) (lf 14832738461) (lf 14832738461)) (lf 3506477)) (node (node (lf 18143888236565) (lf 8486484144393913319452) (lf 18143888236565) (lf 18143888236565)) (node (lf 7896134315035445444742) (lf 8855464095949909688410) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927751) (lf 8191291205416773091360) (lf 7449927751) (lf 7449927751)) (lf 3424627)) (node (node (lf 11611185315) (lf 125356540198966) (lf 11611185315) (lf 11611185315)) (node (lf 8707800064226900869260) (lf 7305631303900850290696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726117) (lf 12214919222)))) (node (node (node (node (lf 548899) (lf 15033491552) (lf 548899) (lf 548899)) (node (lf 319525) (lf 8855464076158700388406) (lf 319525) (lf 319525)) (node (lf 14966972619) (lf 8191102041038283653128) (lf 14966972619) (lf 14966972619)) (lf 132507192058063)) (node (node (lf 81000834017446539126980612) (lf 10469212184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1958063) (lf 136353804124246) (lf 1958063) (lf 1958063)) (node (lf 122609976631495) (lf 7453232280287582666764) (lf 122609976631495) (lf 122609976631495)) (lf 3350935)) (node (node (lf 12013723795) (lf 1117021358502264856) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 8634085144969901506636) (lf 1597507) (lf 1597507)) (node (lf 8265145767599913156766) (lf 8781442895090918227990) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457357)) (node (node (lf 990879889489035404) (lf 102266124582956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13490512009) (lf 9150639029324633423974) (lf 13490512009) (lf 13490512009)) (node (lf 8121016393) (lf 8191246172719034187814) (lf 8121016393) (lf 8121016393)) (lf 85771235328024))) (node (node (node (lf 1597603) (lf 981894679258415176) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 8486403096093294919738) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 8191237149027105013768) (lf 123709085573325) (lf 123709085573325)) (lf 132507191877809)) (node (node (lf 385055) (lf 1116987273641295896) (lf 385055) (lf 385055)) (node (lf 1532083) (lf 128658296356966) (lf 1532083) (lf 1532083)) (node (lf 104576584816600607743361050) (lf 6493929535256949604372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326223)) (node (node (lf 118209782145171) (lf 125354795368476) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 1035947767908483156) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 6494019610548032061466) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 1826975) (lf 8855337969871575646252) (lf 1826975) (lf 1826975)) (node (lf 8043708269824413548682) (lf 6124949611188743929864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 909834889216999492) (lf 61030076604459) (lf 61030076604459)) (lf 128652189450264))) (node (node (node (lf 13221666949) (lf 123154631229524) (lf 13221666949) (lf 13221666949)) (node (lf 33538124849165) (lf 13422461000) (lf 33538124849165) (lf 33538124849165)) (node (lf 8265082710607389065360) (lf 7305577262904345001996) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1859795)) (node (node (lf 1695919) (lf 15435874328) (lf 1695919) (lf 1695919)) (node (lf 12349374612) (lf 1026930672914825288) (lf 12349374612) (lf 12349374612)) (node (lf 6241869853) (lf 7674566191972782178324) (lf 6241869853) (lf 6241869853)) (lf 3490077)) (node (node (lf 102815008792731) (lf 8855355975473992138780) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026932878649892996) (lf 8412697199984778100822) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693637) (lf 7305703374689027883040) (lf 7315693637) (lf 7315693637)) (lf 3309929)) (node (node (lf 11208532131) (lf 9150620983040286703660) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 6124994647185017716744) (lf 114912724082829) (lf 114912724082829)) (lf 1941613) (lf 1080949681804935196))) (node (node (node (lf 900799099506311300) (lf 1080983766665396314) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 131955086458956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509879364) (lf 7231817308207136849932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1007723)) (node (node (lf 14026940557) (lf 136347495596056) (lf 14026940557) (lf 14026940557)) (node (lf 11585104750433446281242) (lf 9150666034429723279432) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690034719) (lf 6125039690877872898070) (lf 53332690034719) (lf 53332690034719)) (lf 3359035)) (node (node (lf 33537051025429) (lf 8486511165991677591580) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489704943750) (lf 8855491117547673960538) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 7453232293481722200100) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 15369347237) (lf 7527172402059630149686) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 6272631650169745866760) (lf 1695823) (lf 1695823)) (lf 16175177933) (lf 12483387450)))) (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 8855491097756464660534) (lf 3288637449) (lf 3288637449)) (node (lf 16040845519) (lf 7453250292487068925960) (lf 16040845519) (lf 16040845519)) (lf 16040943823)) (node (node (lf 112710479126669) (lf 963856087935844376) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 128657491050586) (lf 7583703057) (lf 7583703057)) (node (lf 16711868617) (lf 828759097855049740) (lf 16711868617) (lf 16711868617)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348640) (lf 7674755344256643710998) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342673)) (node (node (lf 6375612447) (lf 117659287601196) (lf 6375612447) (lf 6375612447)) (node (lf 14027399305) (lf 738672810515529750) (lf 14027399305) (lf 14027399305)) (node (lf 7584129097) (lf 999900283755282474) (lf 7584129097) (lf 7584129097)) (lf 112159514787864))) (node (node (node (lf 2483101701) (lf 963882479503720524) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 1116994970223018042) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353743) (lf 8781541966586139164680) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919390896)) (node (node (lf 1187975) (lf 1080963973643681816) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 136355146301546) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 6272586620770541846548) (lf 122610245066907) (lf 122610245066907)) (lf 3211543)) (node (node (lf 963870386419851398) (lf 136349911810076) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 112713432342723) (lf 1026943867054456916) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772459235) (lf 6125057710773940551712) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 8633995055385167888428) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058124478159274122) (lf 7453115184498247565320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 109412288167125515646877738) (lf 1071965575314260038) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 837755301926486044))) (node (node (node (lf 73735) (lf 131950455947348) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 125357748158536) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609772716176) (lf 8781316788803793485836) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 991349)) (node (node (lf 2214731789) (lf 918844280247222296) (lf 2214731789) (lf 2214731789)) (node (lf 12416639143) (lf 8486484168583169130568) (lf 12416639143) (lf 12416639143)) (node (lf 6241820749) (lf 7453277320681902964756) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 120409073885339) (lf 1008892084881096732) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217785703672605851654) (lf 8855464093750886432854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 882806692772347936) (lf 125909316706469) (lf 125909316706469)) (lf 3506539)) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323589) (lf 7674521149379438624776) (lf 130306155323589) (lf 130306155323589)) (lf 7315742765) (lf 918828891043889196))) (node (node (node (lf 1138699) (lf 1035951068658057312) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 15033172052) (lf 7449485359) (lf 7449485359)) (node (lf 12544308438262509764628) (lf 6051252709085342334988) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 893021)) (node (node (lf 11879587985) (lf 1117010363385823256) (lf 11879587985) (lf 11879587985)) (node (lf 12550824091) (lf 1035940071327039564) (lf 12550824091) (lf 12550824091)) (node (lf 12913148743045081579550) (lf 7674566193072293806102) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522875)) (node (node (lf 85837127663780156267462668) (lf 8486529180390187106332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 8855464099248444571744) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387704518) (lf 7305793448880598712356) (lf 130857387704518) (lf 130857387704518)) (lf 3539321)) (node (node (lf 3691307043) (lf 1035927976699134006) (lf 3691307043) (lf 3691307043)) (node (lf 7449747535) (lf 7305649318299359805448) (lf 7449747535) (lf 7449747535)) (lf 15906480301) (lf 981886982677020730)))) (node (node (node (node (lf 1204359) (lf 16107266160) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 7674638242969750470664) (lf 62127843418185) (lf 62127843418185)) (lf 8855513644349823500462)) (node (node (lf 6346382602072256233604) (lf 1053928081825431576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131953275027628) (lf 126458870415456) (lf 131953275027628) (lf 131953275027628)) (node (lf 16644833494) (lf 909828289194442764) (lf 16644833494) (lf 16644833494)) (lf 3244301)) (node (node (lf 10537312403) (lf 9150404801462079504412) (lf 10537312403) (lf 10537312403)) (node (lf 13624729795) (lf 8855491109851092566092) (lf 13624729795) (lf 13624729795)) (node (lf 15101321425) (lf 6272613645666841002010) (lf 15101321425) (lf 15101321425)) (lf 3473749)) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 792723702625468452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 827465) (lf 1071957878195994672) (lf 827465) (lf 827465)) (lf 119855827861528))) (node (node (node (lf 9463472261) (lf 1053954472319729740) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 9150593969139103825978) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353741) (lf 5682263784414951669772) (lf 132506252353741) (lf 132506252353741)) (lf 974947)) (node (node (lf 1302667) (lf 1116994970222805016) (lf 1302667) (lf 1302667)) (node (lf 12416606373) (lf 8043699260418551283784) (lf 12416606373) (lf 12416606373)) (node (lf 999920078253867162) (lf 7674539170375017906196) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424537)) (node (node (lf 18143619768329) (lf 8265042150715703230492) (lf 18143619768329) (lf 18143619768329)) (node (lf 112713432342661) (lf 1080989262411497556) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007363) (lf 7305658338692754096160) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 1008894837821505680) (lf 8855401020266358947884) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 59928551710789) (lf 6124985639985762959368) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407411962027) (lf 8781587035567761784900) (lf 131407411962027) (lf 131407411962027)) (lf 981870489734168604))) (node (node (node (lf 1122439) (lf 1008923973335646294) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 136352864600136) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 7231799293808627335180) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 3288473609) (lf 1053952271081603096) (lf 3288473609) (lf 3288473609)) (node (lf 12282388631) (lf 8412724213885960978504) (lf 12282388631) (lf 12282388631)) (node (lf 14832853197) (lf 7674728321559367811092) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 8043618172539944263818) (lf 1116978477548601372) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 127007083520195) (lf 9150666042126304673878) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909249589412) (lf 7453376406470775062560) (lf 125909249589412) (lf 125909249589412)) (lf 3342703)) (node (node (lf 15235113123) (lf 12214501430) (lf 15235113123) (lf 15235113123)) (node (lf 121509793800333) (lf 6051252706886319079432) (lf 121509793800333) (lf 121509793800333)) (lf 7315693645) (lf 1080958477629521964))) (node (node (node (lf 614411) (lf 1035953267949748324) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 16107044948) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248672278) (lf 828750301761896460) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1941725)) (node (node (lf 1204243) (lf 1026943867054456856) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 8412679180088710447180) (lf 4094124061) (lf 4094124061)) (node (lf 15101321431) (lf 6272640665065582018582) (lf 15101321431) (lf 15101321431)) (lf 3162439)) (node (node (lf 121506840682651) (lf 8855473069064303984668) (lf 121506840682651) (lf 121506840682651)) (node (lf 5436416069) (lf 9150621011627589025888) (lf 5436416069) (lf 5436416069)) (node (lf 1071983720075411622) (lf 7305703377987562766374) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391869)) (node (node (lf 127005875364007) (lf 8265123229802647207990) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 8781388844198808289288) (lf 6375989319) (lf 6375989319)) (lf 110620845065368920025317422) (lf 13422878792))))) (node (node (node (node (node (lf 155659) (lf 14362402902) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 8412724203990356328502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 7305658325498614562824) (lf 14966989007) (lf 14966989007)) (lf 132507192090831)) (node (node (lf 42334217805837) (lf 1080992562758418538) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (node (lf 14967038151) (lf 8191075021639542636556) (lf 14967038151) (lf 14967038151)) (lf 3195139)) (node (node (lf 12013707411) (lf 1080990361923141656) (lf 12013707411) (lf 12013707411)) (node (lf 1499311) (lf 9150566957436944203852) (lf 1499311) (lf 1499311)) (node (lf 14967070927) (lf 7305703369191469744150) (lf 14967070927) (lf 14967070927)) (lf 3342663)) (node (node (lf 990879889489084564) (lf 100067101294636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13490512069) (lf 9150639028225121796196) (lf 13490512069) (lf 13490512069)) (node (lf 8121098343) (lf 7305793449980110340134) (lf 8121098343) (lf 8121098343)) (lf 3539325))) (node (node (node (lf 1597579) (lf 109960491597896) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 136351925076026) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 7305793433487435923464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7583965233)) (node (node (lf 385041) (lf 900814488306286616) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 128658162139236) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 8781532961585907662860) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 84022336846697872777953286) (lf 10469670940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8338874188302428700867) (lf 1117010363385823316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 7453205266386399789082) (lf 15101206689) (lf 15101206689)) (lf 3424599)) (node (node (lf 14966579355) (lf 8043681230626878980140) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 5534653800828964536328) (lf 129206375243971) (lf 129206375243971)) (node (lf 13282196226605658701896) (lf 7674755358550294872112) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 125353654517784))) (node (node (node (lf 11074117765) (lf 119855827861588) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 9150639005135377612858) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178546321) (lf 6493920523659648335884) (lf 132505178546321) (lf 132505178546321)) (lf 811091)) (node (node (lf 1695879) (lf 14630469656) (lf 1695879) (lf 1695879)) (node (lf 12349489300) (lf 9150503904843137646664) (lf 12349489300) (lf 12349489300)) (node (lf 6510321755) (lf 7231844334202947633172) (lf 6510321755) (lf 6510321755)) (lf 3277083)) (node (node (lf 50031738724379) (lf 8043699236229295472668) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412634141899923931268) (lf 1080992560946430036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 7453250305681208459296) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 1335331) (lf 8855464070661142249516) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114897932) (lf 8191020976244990836744) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986469458493610) (lf 8191291228506517274698) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1035913685262712860))) (node (node (node (lf 4899151881) (lf 1035947770391609434) (lf 4899151881) (lf 4899151881)) (node (lf 1062946280693907620) (lf 125358016593996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 6125012663782550487052) (lf 14698569875) (lf 14698569875)) (lf 2039929)) (node (node (lf 9731940489) (lf 1117004865827602456) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 8855473093253559795784) (lf 1531963) (lf 1531963)) (node (lf 1008927827197264028) (lf 7453178242589612261398) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3522861)) (node (node (lf 18143888236557) (lf 8855419025868775440412) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 9150612001129799385178) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 8781587015776552484896) (lf 7449927719) (lf 7449927719)) (lf 3506547)) (node (node (lf 125905692565667) (lf 128655075131446) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132620) (lf 7674566185375712411656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726093) (lf 100064618512438)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033524320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 9150611981338590085174) (lf 3288653833) (lf 3288653833)) (node (lf 16040714443) (lf 8781397851398063046664) (lf 16040714443) (lf 16040714443)) (lf 16175194319)) (node (node (lf 81000834017453136398098442) (lf 900805692213133336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (node (lf 999917328870719638) (lf 828755799320117260) (lf 999917328870719638) (lf 999917328870719638)) (lf 3514795)) (node (node (lf 14161207443) (lf 1117024657037197336) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 9150593979034708475980) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 7453367393773962166294) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 1302559) (lf 109962706092076) (lf 1302559) (lf 1302559)) (node (lf 14027399365) (lf 9150666050922397696102) (lf 14027399365) (lf 14027399365)) (node (lf 991335) (lf 828759099868315690) (lf 991335) (lf 991335)) (lf 1105944))) (node (node (node (lf 7158066364012550996100) (lf 1008916276754251848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 8633977048683239768122) (lf 129204227498147) (lf 129204227498147)) (node (lf 132505178595533) (lf 7453376393276635529224) (lf 132505178595533) (lf 132505178595533)) (lf 132507057660081)) (node (node (lf 647215) (lf 12214255640) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 131956831289446) (lf 1466531) (lf 1466531)) (node (lf 122610379350219) (lf 7674521155976508391444) (lf 122610379350219) (lf 122610379350219)) (lf 3195157)) (node (node (lf 819742003734659206) (lf 126454307012636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042054213) (lf 1053962166686400596) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 828755800259641370) (lf 7181475939) (lf 7181475939)) (lf 3473755)) (node (node (lf 1318945) (lf 9150485875051465343020) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 6493884492663606050824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261609034) (lf 936856486981271620) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 131950455947288))) (node (node (node (lf 13221798021) (lf 125353654517844) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 117661166649416) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8855378520966094717072) (lf 7453151215494289850380) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1859763)) (node (node (lf 7600842271574581133446) (lf 15704342552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 1035937872303784008) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 6494001592850987663380) (lf 6510321749) (lf 6510321749)) (lf 3211553)) (node (node (lf 120407194837147) (lf 9150503880653881835548) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 7674638256163890004000) (lf 6778560549) (lf 6778560549)) (lf 3359083)) (node (node (lf 11476967587) (lf 8855491092258906521644) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849541) (lf 6493929528659879837704) (lf 121509793849541) (lf 121509793849541)) (lf 7584194667) (lf 1116978478823964700))) (node (node (node (lf 900799099506311300) (lf 1117012563415990362) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 136353133035596) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 7305604284502109274124) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1007707)) (node (node (lf 10805715081) (lf 1008923970718318616) (lf 10805715081) (lf 10805715081)) (node (lf 11585104750433446215706) (lf 981896874993287244) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 105784551419033653416149022) (lf 6272613643467817746454) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440955)) (node (node (lf 18143888187405) (lf 8634085118581622439964) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 9150639022727563657306) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 7674593222366639472676) (lf 131407143526567) (lf 131407143526567)) (lf 3424633)) (node (node (lf 15369281669) (lf 8486403093894271664182) (lf 15369281669) (lf 15369281669)) (node (lf 5436465227) (lf 6493992579054663139336) (lf 5436465227) (lf 5436465227)) (lf 16175177901) (lf 900822189384204346)))) (node (node (node (node (lf 1335429) (lf 15435874315) (lf 1335429) (lf 1335429)) (node (lf 401445) (lf 9150666024534118629430) (lf 401445) (lf 401445)) (node (lf 1712209) (lf 828759097586614280) (lf 1712209) (lf 1712209)) (lf 16040943791)) (node (node (lf 112711552868493) (lf 981870486713761816) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950537) (lf 7305703363693911605260) (lf 16711950537) (lf 16711950537)) (lf 3260681)) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 8634112166567665778764) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323032608) (lf 8781587010278994346006) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3375445)) (node (node (lf 2080595991) (lf 119858310889516) (lf 2080595991) (lf 2080595991)) (node (lf 936859236700815496) (lf 747680009770287126) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 925797) (lf 8781541985277836836906) (lf 925797) (lf 925797)) (lf 9060384792))) (node (node (node (lf 1409392645) (lf 981896878281670732) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 9150548933142830039098) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085556937) (lf 7674755336560062316552) (lf 123709085556937) (lf 123709085556937)) (lf 132507124760752)) (node (node (lf 1302673) (lf 1116992771199516696) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 136355548954736) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 7231817312605183361044) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 7896026205551422750854) (lf 7527172387765978988572) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907571876035) (lf 1035951066443415636) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 6493992592248802672672) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 123705863954589) (lf 8855355984270085161004) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 131407546245291) (lf 936859785516154954) (lf 131407546245291) (lf 131407546245291)) (lf 10470088732))) (node (node (node (lf 188423) (lf 131950724382804) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 126457259802696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 5903633720499123699724) (lf 1728595) (lf 1728595)) (lf 958565)) (node (node (lf 3288473613) (lf 981894675969933336) (lf 3288473613) (lf 3288473613)) (node (lf 12416639127) (lf 8634058121173113978952) (lf 12416639127) (lf 12416639127)) (node (lf 6241820701) (lf 8781442893991406600212) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 120409073868947) (lf 1026906483659014172) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217821732469624815622) (lf 9150611998930776129622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 909828290536620064) (lf 130307497435301) (lf 130307497435301)) (lf 3539307)) (node (node (lf 12013854883) (lf 9150422830154240180278) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 8191029983444245594120) (lf 114912724033677) (lf 114912724033677)) (lf 7584194661) (lf 981879286095626284))) (node (node (node (lf 106507) (lf 1080987064931844192) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 15301640276) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 6125039685380314759180) (lf 1761367) (lf 1761367)) (lf 892989)) (node (node (lf 14027071633) (lf 1035947767908483096) (lf 14027071633) (lf 14027071633)) (node (lf 12550758555) (lf 1080976068271833164) (lf 12550758555) (lf 12550758555)) (node (lf 123710025195735) (lf 6125057705276382412822) (lf 123710025195735) (lf 123710025195735)) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 8855464061865049227292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5436416071) (lf 9150612004428334268512) (lf 5436416071) (lf 5436416071)) (node (lf 130857387704486) (lf 7674728330355460833316) (lf 130857387704486) (lf 130857387704486)) (lf 3187075)) (node (node (lf 6912663591) (lf 1080963973643927606) (lf 6912663591) (lf 6912663591)) (node (lf 5302214727) (lf 7453223270889304653832) (lf 5302214727) (lf 5302214727)) (lf 8855504637150434525356) (lf 1053944576715079738)))) (node (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 8191147077034557440008) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 7526974222789667537028) (lf 1080949679992307736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080961229026328720) (lf 128657893703776) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16644751560) (lf 936849886958714892) (lf 16644751560) (lf 16644751560)) (lf 3260685)) (node (node (lf 10537312389) (lf 102265050841116) (lf 10537312389) (lf 10537312389)) (node (lf 14161600707) (lf 9150639015030982262860) (lf 14161600707) (lf 14161600707)) (node (lf 15101321377) (lf 6493974574551758274586) (lf 15101321377) (lf 15101321377)) (lf 3490133)) (node (node (lf 1319071) (lf 128654404042796) (lf 1319071) (lf 1319071)) (node (lf 99740291233317385855918090) (lf 792724802137096230) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098313) (lf 7305793455477668479024) (lf 8121098313) (lf 8121098313)) (lf 119856096296984))) (node (node (node (lf 10000343173) (lf 1080976069815566412) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 9150611983537613340730) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085556881) (lf 5903624713299868942348) (lf 123709085556881) (lf 123709085556881)) (lf 974931)) (node (node (lf 1433739) (lf 13422362648) (lf 1433739) (lf 1433739)) (node (lf 12416606357) (lf 8412634141893413404744) (lf 12416606357) (lf 12416606357)) (node (lf 999920078253801626) (lf 6051252713483388846100) (lf 999920078253801626) (lf 999920078253801626)) (lf 3490073)) (node (node (lf 18143619751945) (lf 8412616103305648078876) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907571875973) (lf 1117018059967332436) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 8191102054232423186464) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 123156108132508) (lf 9150566939844758159404) (lf 123156108132508) (lf 123156108132508)) (node (lf 42336231399437) (lf 6493920521460625080328) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 7674755370644922777670) (lf 131407411765419) (lf 131407411765419)) (lf 981870490002604060))) (node (node (node (lf 1237127) (lf 1035945571099918422) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 13690896460) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698602707) (lf 7453160222693544607756) (lf 14698602707) (lf 14698602707)) (lf 8121147447)) (node (node (lf 5435957257) (lf 112155823800344) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 8486529204579442917448) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 7674737328758622568468) (lf 14832853149) (lf 14832853149)) (lf 3326251)) (node (node (lf 8043618171440365453450) (lf 8043744272225569259548) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 8412724223781565628506) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062975421309026468) (lf 7674737335355692335136) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 117659958689846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886822541) (lf 6125039683181291503624) (lf 130305886822541) (lf 130305886822541)) (lf 7315693613) (lf 1080958477897957420))) (node (node (node (lf 1155211) (lf 1053967666459263076) (lf 1155211) (lf 1155211)) (node (lf 1450159) (lf 16643981396) (lf 1450159) (lf 1450159)) (node (lf 12618104419007622332438) (lf 7231844329804901122060) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1933532)) (node (node (lf 1543675923) (lf 1035951066443415576) (lf 1543675923) (lf 1543675923)) (node (lf 4094009373) (lf 8855401037858544992332) (lf 4094009373) (lf 4094009373)) (node (lf 15101321423) (lf 6494001593950499291158) (lf 15101321423) (lf 15101321423)) (lf 3211591)) (node (node (lf 121506572230805) (lf 9150620974244193681436) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120437257) (lf 9150666047623862812768) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584145509) (lf 7674638259462424887334) (lf 7584145509) (lf 7584145509)) (lf 3416479)) (node (node (lf 819750800901554310) (lf 8412697182392592056374) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 6272640657369000624136) (lf 7449731143) (lf 7449731143)) (lf 13503521126143398363182) (lf 13422911560))))))
set_option maxRecDepth 524288 in
private def p26608 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f41cf408b80ee022a047c077011d11c632c847088eb196423a44738cb211ca237c65908dd089e03d8226874301f41d042eb8ce20baa256c66f095912ae33784aa888b19bc22242f18ce20bc2177c67105dd0bb633882ec88db196423647599b9624ca3a5c7710ec91c9e3b887268d7b1dc435e47458ee21d123a0c77f0ef9003e3b4800e8df31da43a546b18ed21ac2351c7770d451a163bb86848deb1be437a46e78df21b9a360c6f90d811cfe3a0873e8e631d04398471f8e821c7a387c7410e1d1b363a086cc8ea71d7c3a9470d8ebe1c323a3c75f0e8d1d3e3c4874e8def1bdc3ae47378dee1cda38ac6f70e291cd639a875a8e9b1cd43a647338eb21cca369c7590da51a1e3bc86868cf71e1c33d47818f0a19ea3bec77d0cf51dee3bd867a8ecf1e0c33d46898f0219ea325c7670c95003e344800e8d0f1a1c00746858d0a003a735c0611cd539c63378e709c4b020c712445581061152710c0831c41385628f8e148717018c1c543ad810a0eb2052c07f0149028603f80a083ff01840ff43af810a0eba1d9c0850765081e030820684070184101420180c20802102c061040908fe041823e846f020c11b4239810608e211dc0830475377e0418dde847b020c11e45b7810616da1b3c06306cd04be02f812e826b017c09a413780be04da039c05d00e5027e03f809e813b01fc04e40a380fe028a099c05f026504c602f813080df01740374dd5810237520adc08102b50566040815882bf02040af436980c60da21b5c06306d50d9603183649c0f0c747034df3808237ca036c04300d93aa61468e669d4f17c433f4ea58586364a36bc05f0dad3a8e2a0802e8dc71d7c3714ea18bea099a665cccb02ce05946274ccb990605ac6654e9f807a039c6fd436d80c60db274ec5e904d11c2e37b870a9d37010470b4e9981fe04e40934e978102069c7484e5b839a07c26f0c3771cb528060418de093ff0174020806e8d532804501857f13fd02c635480b09d2b01046fe4e9381f210140674e9181f23a3e20380ce9cbf397c04646918dfa1a42746c6c30dfd3a2e07c8e888e131de43844e89810609ec06743b1810a0ec2743c299019d39660588e5902510ed604283b49d0b018413e80ce9d0702ec1514e8187de0154189837906a939fe38884268d5b1ab40584e7d80aa04f409446a38d4602c23b1c77f0ec6192a73dc51108511b7639a86dc9cf3040c73247078dee1c1a72fce5f01611a9635280b09cef0a043184e7581d60a6a739c3371bd139560e68e548d2b0154069808900d21a5434e4e71898e117427584aa844701ec1114e6f8e2a1bdc3504e6d81d6097414d4e6180fe03ac12e8e609cd709f40ff4e698cf61db43bf877c80d702dc061806a8cd3195422d84c90cd11cae3bf872a8edf1dc43b746ab8d5602c238cc77f0e31399e20480ce9cbb039c72e4e6580be06a416b812e8dab1da436a46958ed21a52731c0570162396409546ed8f121bb26f1c0f70a4e070a34dc7790d351d86325867b1bc61d82730c04701391b6e3bc86da9cbf1a8c3bb86989cbb01fc01e809c8d1b1c1c058868d0d591a9e35380b09cb702c41aa86a70e031da4380435b862611e41ad406b807e01aa72bce5701611ade3b486b69cb31adc3b486a69caf1aa470781268d671ddc3594e558512018416a81fe8d8f1d643634e5385aa0b12361c7790d851bf63bb86fc82bb02040ae4e4f816e0a6a36bc103025d1ae635c87590dad06ce0d9811b0d9e1abe3bc86ae9c0b020c72746d9810a3812345c68b0db1394636c80b10d161aaa727c285047539360308289039a07fa038c05d00e1392e171866a9c93018414481cd04010e46021839082c302040b0468f83ae0764329466988de1c7c334868f0ee5391e26981b10a29391604a83ea9c870ca41f54173828e05ca720c2ab058d38fe704802e8e7b145432c84590e7a1c6c23746e98f121ba271ec7190efe1cea71dc6550cd138e626e867e8ecb1d9432546cb8d961c6e3b8871a828304940a046bf8d1e1afa71bc7310e821bca71ac7170e531e243944e3381ea0a6a718c4e3031138be23d8e2d8e2e1c8e3c487229c57194c714c02900561512713c4e5012a06e40c44e2583ba0a1c11c4e238cca049423e4e21850a08da22ac2830471112e22580bb08a9387e32c845908d9387600a802b068907460e881cf05f1386e17c8e198106073c14282389c2b104470a4e1780ba03c40354ded863a37b270ac4871bfd384e042840b063a0ed2708c7031c1f1d6435c4e0d855a0b12705c0c1018e00ba704c1d103a6194a703c06308160d92702c40d0769380e08484689c0313841f34dff834214326fec0ef1bf70174035406d81de01741c9806c9bf3040c09041c589c20faa0dfc1c5016e06fa6fbc5f50cfd37d620384529be70174078806e9be303d41514def8dfa1ddc3884ded810a102c1d643c9810a0c5c1e4439180ba03cc1c8806c87930f2420183ac871710141c583649bd711842318651058a37a60f781e9005d379e2fa8de589ca19fa6f1c7890ef516de2db8de1850e08ea6efc1d5046d37762fa8ddb89c219fa6ecc66f09960e6c2564445898e12aa218c431088a033a6ebc6550cba19a26eac11302b5374e32685790aea0a2c0ff4dd18caa373e32f86689b9b24cc17e8a249b970bfc4d04dc9898e19bc275845d0951) (q (ReplayFast.packedGroup 6 0x1c8c23e500b89ae04647b750098ab6193c1624fdb8ba63f6a803c52d0cae1d82802c61d0d05400e042808109be12fa62ed00318c20ee462e500387760efc68850019f161452661c4e119853b462f18ed08c97192c7ffc71f08d93ff626a8f3a9ff71c7c3254ff98bd619fa7fbc4e507cd20ee2f0883a9feb16044334ff38a76184c2e54ff18caa3cea661c5ed19851f6604280830bba174c3ec8ebf0fb5373e32a8dce9fdf136426688369faf01fc04185f31fad3fb633e82689fd7136c65a4fe98e6a1aaa7f3ccbf02ce31027f2c21917fd21f62c7859b10f93cee79086889987021403f843d07cd32d6042808109f212fa63cc083196a31e40b3816b198531e665a807f010631140b28c789cd3133c32a87810d121c7c79d4dcf9cd2373a41dc085010617542ef883a9fc70e6c2544fe189ae1994092811908fa38b42374fdf8046004c0904fdd88b611ba7edc52f043e0e6c2da4d1d8cfa062265ac07f010602046348d1d02de32d27ecc269017e02cc1514fd783da09aa7eac5330ca53f4e79b85b09fa319c417d86ec907720f475f883a9f9f02140408fc09da302140418ed09f9b193c1654fcb9f96221c2ed87da9f97173c2ea87de9f93114c1f34fc7810a020422f84c098e705bc0b28c729f8b116c79ecf3d0d113f0e7af846c9f83117c28184c29f7f09f47db46ed8baa087c3bd86ed05d5076e0ed81dd0ca53ef632981dd05f13eee39d85149f7301ec13886aa9f6f07341004fb58ad60d627d9c1011cb13ec61d783b51f5f13747b64fad81ea067c0674fab81ea06840674fa988260daa7d3c27b04aa3e960e782369f4700ac0904fa188be3d127cfc52f0aa13e760278ec29f373e24067808105f13e5e1dd83b91895335e7cb82e499ab1c6c3a84cd199aa335c2d68cd08d231a441a94f998b96179c1d64f97833e124c0e14f9588261a0a7c9c0f701d231422b6c48706421a0c2b68366840f15cc1034f918b5a0e727c7c27f06153e3613f829a9f171cfc3c04f8981060a140674f87851207fa7c2c3db014217bc2284f838222058272cc0571cb13e06027802e9eff14f43294f7d87fe15941aa4f7b819a02ec100801700dd04de0d1810b026d3de6208836a9ecf102c7b34f77834a0bdc142830a9eeb0bdc7104f7389220d12152c0eb01410a7615280b905393dc6272809b03191cf633c873c9edf11642374f6d88be12f27b5c10502b13da62f1867e9ecf0c741b3434d8bd618e21a1c34300320d327b2c0ed01413d8e18b83449ec3193c2af4f5f8e3e1e027aec4c70a293d6e0f682ca9eb30ab41654f5782aa062a7aac7670ea616d27a9c64d0ab61564027831906890b2615582c89ea308c417c4f4f8e361bba7a6c5350b853d2e26e83a909753d2626f8f449e8f1cec2894f4582aa12f27a1c539005d3d0638f87731c753cfe3968f3d8e3611ba79dc76f08de18fc71d4f398a7214dc0174f378e9e1dea79ac46f08da045c194818d07d606bc20b85169e67136c33f478989c21e22743c2971d0d3c662648f189e63184430780cf1e5a11242944f2f8c22033a796c1b9036e033a795c28d0c393ca611885c49e4f19ec31d8e3a9e4b14d42ad4f23839e08e2790c76f1c753c7e2038449019d3c7629785b49e37103c30e4f1988b612b278bc07d07f61a8a78ac07f01d2033a789c4dd09813c4618a838706c93c3e024809e9c23068407b8e8e8ebf015c23c835b1c2204aa359c03700ae0354786875f0d661a62786c16f01113c2e29d85c281af035c1df803901193c261df80390ed13c1e271818c8d231a440344f0589b613840ad8015013d3c0e0d1810b02b13c062fa83e89dff12d46ea4efd834604ba77dc45f09b613dc25d4ef981b200e41e0808c9d7f179475f4ea382b2057408984ba9b8f067c0e145438a863a8a6e0cdc107e60ff46df4dc19b8e0fc46e04ef78056041c084836d1deb15b43294ef38c5a0a8a778c5450ca518ae31582a09ddf01fc0c54eed872a01ca399c321063e194a279c73309e53bae18d83449dd3183c3414ee785560b12772c41106d93b8e02f81a9019d148629081c29dc3179c2e44edf8bce379276ec6150d053b6e07887789db3399476bc0151bf53b5629a85589da7178c768c6050b8d3b3e0d6830a9d9b17b433f4ecb8bde09aa764c27f035a3a42763c5ed1bc93b16090810705893aa60d4805f1d511b3e0da808b0d361b3a761c31b06913b0616e86529d7f14d42e44ebd872601c275dc40506c93ae615e86529d6f098c33f4eb581da060c1ec809e9d6700ec08d4eb19c1207c273fc6a31cfd3abe15682f89abb0fc46ae4ead86163aae1468682821b0b5c0864e998ad23a4e18783549cfb06a436b4e7b888618e272fc413019d372e21c86388f13179c33f47878be237923c2c2e706150c6e18d83190ca504367328135021a0be43c1c30b051a1dfe27e86828efb03bc3bcc03f1bf51dde07b844c8ee30cac236476980ee397a3b2c3f31cf50d6e1fc835a8d2b01dc34a475f83263a623aec0631d251d6e0c98e7c80d3015403445b38cda16ca2dac66d0b6916c633685b08b5f19b42d744a98cde12a22a8c6570aa1023603b808c844b01ec112414980f205221abc05b06ad0d5602d8354811301dc044439d80fa0e721a9c05b06a50d6602d835883f301640fc412b80ae04aa094c0570251049e02b8126873f) (ReplayFast.packedGroup 6 0x38065ea81391789373606380b5089a38e46d4c0c7016a114c2f6844c9b171a042bd48419082388a657c13d027e32ba6bfc06300c21ede305857a8f231e443db4cb590d60d223dbc7b7196935be031806106f6084c6c54d3f8f522db643587a48f6f031c05a87fd101a1e3c03381b10f6e2db42298ec708992db6031806100ba30c45b68c0a996b030c05a81c300c6018402e87fd0f1e019c5f28bdf16db15a42ce881510d620423c8c66b0f2212541718b6d196a34fa5b6c0c7018a030c5b686829a7f018469f821304361a046c04d3f80c201743408c0d0422307a5b6c50d16da0c2a61ccc3917be08445f04cb5818a02d47794c398426086c69c4b6d818602d40e180c7003a00441568b6d0596048426f81550cfe3e140c44be99a7e084c5f44b6d818e031405a806300c21a042bd8b6d0cfe12c426e845105f218cc5fcc25505352db6008801f16da194c25a82f904b607c42f28e1a96db0084008801f0aa607c42f4854496d3137c33f49bb977e084c6674791892a018c02e839705c61e424b3c47d1c5a11b23c8c0c5016a1e444b389bb0bd618e40f6829a9377008400e8011003e0d2c2f6867f057a18c426e86050c1611a4778496792ce21ac031806100be01744dd8c3117aa302c2b4885f0f5204943f549bb818a02d4030821b04260a8c6bf49678f22031c06280c3016a01740108011003e0d2c0f885f5054619fc26e850d1872086c6d4479180c201743c888f99ade084c5fc479180c20174106821918150d463d4879106a21e6a442c5f303da3d84162488380c2017c15582e0910317cc2b0486b80c6018442ac5330af121063918738907f005c0ff40058d2e1c0c1bc8353000a01a23eec64d0ca2077a3b8c0431d791bce06580bb03851bc618b83ac8ddf12d40b046ed8d1e07fa36fc4a7029104060cb8101025518f623083bd864a194a14ac27703f10a46026834a844b01f42d681cb0522089436f86db0dee1a9414a85fc85230a4c1488fe90bf90bae1758a250cbe0c044f442eb85ce0bac1de84e31b990ef617582fb077a37dc4d043bd94da197c81882eb14fa19e433b865b0c7e18f481287510e3612443b88a5a85d70b9c818877f051a13f432d865f10aa0bac77183090fba220c4408b8b0c2a0ef4376897c877b40c43bf828d0cb61f74441865f05d63b8c184888117161854067885516d21bc427e86410c7e18ec32a814705da1bbc37986f50e361cc433d84ad0b9a0e644208b43077a20fc58c48418cb618fc2708b43077a2c623eed0310cbe196c3bf82eb1dc60c2442a86f105ce190431f863b0caa18643098b6d0fba26040a382ed0dde1bcc37a871b0e6219ec256884109c22d1c1de8b1c90830e642e6877f051a221444380cf09fa18fc5a383bd163a20fe21f85291e2a38021dec3bd08d91f763bf828d0c32184c442888709fa1bb62718f2d12ce14a2175c65f13d2215437890310efe17e432a86ed09c2138c17588f88ddb40c418486410caa18ec37886ed10aa1dfc2fc84fd0cb61f7405d84090c32103c29489cb16d240ac0dd8b19013617d470047dda062190432a863b0de21bb442a877f0bf21f743ef886d205637dc42047dda06213f43bf828d10aa16a4184861d196a190432a863b0de21bb417385f90fba23e441f886b0a523cb4175486ba0621dfc14686550bf220fc47c896705d520fe41f902b10d5259e0678f2d01da239247ccb3120562bda472c1891e0e04140b042eb8caa40c43bf85f911ca196c32f86410c7e259c08c846f1e9e0baa472c8f9205623924b3c967205625323eec7dd087e206c06747dd8c7e18ec29487dd1c020f8c2e685f506521e047ff89ba8fbb3c5407487dd1bce06ea65ac3b51c2614f42308ec1091d215637882e720621dfc14684fd0c8218fc31d865509b63f1c7b68efb028a069420782ed0dde1bd438d867b0b9a215437685d3061632d440d8a7d134229b4067846d012e390a42ad0310efe196c42a4ee39422184c50a4855955e184c55946f1a0621dfc27e865b0cba197c320863d0cea131442a8f6d028a0bb43788753204d32d68188cb508be13f47b6877f1df6103c24881a5051a3b8c2478f6700c60c7430980cf087e0eba771d0310efe103c14682dd1dc610fc3298a03881e16ec19283ae90ab0a3450184cb0992133457b89f710ae21545a1895b06121864796901f087e033a501c28d14062da44358b3110da0c2430c84d709aa033c4b3902f160940c632e8a8aa05f10fc816cf2d203d40ae31d863d0736174c3b387530b5d40a63a9872e85d70bac27e8a9713d2136c7b68301028a0bb451242eb8efe0a3440d8aaf103a27a430c861306120c040678ab3144a0bac176821f028a051c4d089330126138c7968188a04f2a2c812d0250efe0a342fc881b155e20744f486190c260c2418080cf156628942d785b107360e6410f8a6d1342138421f80970bea0f9a812c77f0bf22abc54b86131df62acc1cc85ae9147228c043888a82ef021c17f8176a047182c3415021807e01c280fc4e30a513d9e22f84bb1ece123a80ec19f1f1111ae323846b0aa1405617f9014a03719f40c48187008a02821f4c3a907d140662998558a02f1c3c3a44f638ab615640278f62a02b178404383c78ece1c341e350138bea026c1345011866e0cfc017417782ee1b2c239500f8cda3b443fb500d8e2e))) (q (q (ReplayFast.packedGroup 6 0x4e409486b70da21ad436d8061180e030c00e807b04ee072c72c822308320b9c0da815902ca2f6a029c05d00c62f9406380b5089a1494029803700762ecc1eb8c2680a70edc34d805d00c6017c5e980ff00c2301c029808b17660f5c61383cd041230bc60983110b11082605a8011013a0184031805d180e166412b8bf50412306a045c16f0115166605a801104b20272292c3b70d5e1a6c02e806300be2f4c5f2813901fe058c2928bb307ae3acc613458980f6072c3434525806e022e06a808a868f3494293834709c61eba1a3c0c3016a06ea091c021002235da058c05d00c616246188599032a017c5e980ff06de00840088793024a04e40918be50a4a147c619867f016217d42f983470fd502c61f9806100c6017460380c5016a2f1c058827304f2306c3158c3481632f64030806300ba301c0628053003e02c435386c70daa2f0c609823704720b9c2dc8c2f0dbe0bdc5ed4bd9818a018c02e801f00f601f46098c2f0b7208e25e3c0c5016a018c02e801101b203945d98c1b014217b41504bc3839609dc2c881f88f5f0dbc3d747938b1216641b7879309c21ebe67087ea8d9f05bc36745898b320174031805f17a606542938be502721e4c21e87af0b12165469f47938f2e0dbc031805d004200443c983450656309a2ccc36f08ee126a0cac36f018e02d4031805d19be16640ca8bc7089a36a45ec8f1517852f661b78da9018e02d4226805d06e63c545e04bc799be16643f5c06300ba0dfe77d87eb184d06562cc8cdf00c601740ca837f184e2f9429387eb86fa30c21bfc05d06e62f8c2938efa832b166466f806300ba06545e38c22832b30142cc8cdf0fd6018c02e837f17e6309c031805d06de0df4618819507972ecc112cc370cfd065602e806306fa30c40ca836f01aa00e433f80c500c60174029801f079618bc2f185ef0c522f6460d8239186a30bc1398c130802159c11243cb818e031405a806300ba014c00f844f076e17d42f383cb047230bc60983f904ee1da4122829f183530de06380b507b630dc2274bf399be166402e8bf306e62f025f9cc050b32337c02e82c306e608345f94fdd80c601842bc437f803a004429184e302420dfa7d9c05f00ba2f441b88bd49df70ddc77d437f80ba0dfc5e24dab80be01746c6c37317a130162cc8cdf00c6018402e8c0706e630122ccc3810b313626291867e9af3149c6d4459f870636ea2ccc06319be0dec03082131b0d16362c6859f0b321ea43d787a50bd6406266fccdf06de0084008834499bf0dbc6bc8cde89e713cc3814cdf9b12337c1b7837b00ba36ac5e24d8986ee337e031805d1b12363466f8383178536361b78021002236327c2c06300be3d86326848e9b130dbc7b085231b113d861b780c7016a11346d5c3d31b1319fc1eac0c7016a0f546d5844e9aef13841a24c3780223d944b3c5ef0cfd1fae75e87eb06de018c02e80210022259c61b851d18660dcc6c68c2c986f1fac4b38d891aed2ede61b83bf176d36261b7805d004200441bb83731b1a30aa6bccdb31e2935de4b387eb06de018c02e8021002230c41be8d8d184d35d62648fdc92cf0e0475e87eb1af214741b78063004200446ba8d8d12ce36ba6bac7eb1d7a35e428e851906de018c03082c30cfe36cc6bb83791b0e082c6ba4d7780c236241058d769b67008400883490be20d126c6c349068a17c478a4d7980c601841bd8db31b1a0b0c1058d7899c3008400883491d4e0d125e3c37318411fae031805d0fd62f0c5e3838319bd2f1e3f58f8500c633841b780c7016a14743c8887b08a616346bf88748fd70dec7d987eb09261e423f5c05d178e01743f58f609f6701745e3836f1f661e442504fb380ba1fae28e87eb17893e162878ebc9ec30dbc2514b6d8f6216343d4859916d93d3e299855a9e2b00740088de502413bee1b98c2a9a4b030c05a81c298df31bc692816b190131be0b7816518dd3b8e2aa8eb89d7b0dbc3c884a29c7b17d404d83ea9b57008400885ed0bd60d1a5ecc0c700421f9a5ebc1971f652ee6061801d1bca056a5d4c82917762e94422c167177120a64148bab02d62f62414c16f02ca2ea23f3c5ed0bc60eba3c8c7910f1e1f9c24a87fd018602d40e183831dc63bcc09c87eb1052018c02e8377184520a6161806300c201741bb8bf5041a301a3f5c06300ba0ddc5e147e797ae1e3c41481250fd604ec09e8791082e018c02e849b072e0ca46d5884511061f9a422c45908e21c6439d88449b57220c3f44845899e1452414c7eb0f1e2f5c09d813d1b561e4420b806300ba20a442e8397108a0ca426785151c7a11d25ebc7eb1b56030c05a878f03861e4420b806300ba3af45eb87fd027e0e5c4018329100e362e3328459201a11c25ebc06100be084c67647eb9b561e3c3c8841700c601746c587fd100e0e5c1948ebd00be01740318bd300c22f342b48bd7059e19943f54d8b8f1e3af409288068fd7362c3f54ebd91061f926d5c79100c6018475e8d8b1b553bce031805f00ba0ddc5e94ee380c601741bb8be49b57164440a4cd98bd615621bfc0631b560de41bf8cd89b57018c02e8bc306e22f024b3c37906fe36aa42fc5d720011fae3f5885110ea217c2678459024a259a75ec06300ba0ddc1c18c329c8717cc33f488385c6220a716c7e903ee21d235cc1f90d7204aa3e3cde50f8d) (ReplayFast.packedGroup 6 0x3bf6201840f0c693bee233815709793bde20183ae9de73d7c23a431d863a102c1d74b4d88b611645a64c8b991624b23fec0110ff93af671b82f09d77197479d4eb584f608fa759c72b1e8d38f6079806e9c6b10ec0674e2588c200ba6efc5d11e39373619283b48e7f13943b687730e321cfc79a4dcb9d0e18d26d9c71f0e9136ae19283170ab136a619d90188347068c085815a9b1b03dc2294cd599aa11ba31ec63d0769361e07c82a29af3380c3294d7788c6194a6b7c45b1e3238d42364d3f88c604b42474d3d9bf60e5a680c5d115351ce6394873899c304643344cdf9e822f523a5c74b0ea216d265ac04f07d5328e13d82a2991706c44654c37850e18da412c011104930d6143863298670754141823e98630e242bd41c1833a0702617c66d0ba214bc7aa417789ae05da472c4e311c930b626c90148b3303542cc400581be00123afc19b0ebd1b7e2098ef68d9f1744367417385fa05ca0ccc1990dbd0fa626e83e8984f0ffc7da4c2384fe3eb2609c4591fc1301601b8f0c97e717b46e5476581c61d921adc05b06b51a5601886948f83137c3e04bdb89ca38f25ecc5d11f3d081e145820697ab133c7b74bc989be3e825e3c10b1df92f0e2f58f24977317947a644a1834e12823ecc5e10fb12ece338900e974f069c77f4b6d808a3ad24a3c5bd1c4921461418dde8f8f1ebc3e380a08fd70ec41d7802d06463d1411e47c7802e006411c80cd075d1f060aa84be8f7b19f43d8c155097a194417c47af817202ec11c802d075d1ea620884871e211e9620f85128f3b19ac2bb857505120b5420884871e2215743cdc1cd03fd01960328329072d1e5e13e82048f270734101478b8a6a17942ad46ef9f32171236ec65105c10d5e1878356852b072c14a46d38a063db2368c71908dd1a7e264869e8d9f0cc47cf46c78d8e1b3c2ec85d716211b3e3638b850bba2c72363c5cf0ba61744589469f89ae13544a346878a6615d2315c5a10b162ba22dcc0f10545167e17c82551c3516362d185a115c5160e5a28331163514962bf85950b262ba2250c1130ddd11560e781f087ab069c7b54173899a05ca1a3c6530636089629f802e84130c5475d419583aa1152091c10b1cc9031e2f38541074e170a061c29b0bde0a8a058c0f50376070c14d82a30117138c4b3404980920272029c07300e202ec00c83648023017c02e808b00a60dbc008837b1792030c1a3401180a60dec104808b00a60dbc06380b500420044058844d068a048a058c1950116017c02e8225174e05bc0d7820900a6045c1b7837501622f546d4867f07a636321bac4e50319089602e808b00be014c112837717a9089602e805f06de08946c6420980a60dec104808b00a636241b783d51b55082602f805d011608241a3cef317a9048e02f8fb306ea0de4688408b841206540298123011604e41a3435182f6027a1a3c36f00ba3bec06185248117048c029836f068e022c251879106a213a47c2435186de017477d8fdd1b521ea42ac85830f49022e04584a0868f048c029805d068e1ec42498efb0f36147423c837318590d1e091858c84af17c46ed41b58992116c236412384ae0dbc0298195024606d409d802100220d241a28db310d6018402e83470ad2302c0618bde868f214408c87c68117022c3c841b596da048c12b836f0652014c031805f004200441a4879710d60d4424987a10f22133c274848f08ae11b438c873b0a2d048e0ca813916da048c2878195027206bc1b7805300c6017c01080110f2213a423c879b091e0d146d9845f177219fc0da8209068d048e0ca813900a60dbc01080110f42048c2498cb506a1048e0ca81390f420dbc01080110f620d24091865b10d61ea2091c36f032a04e43d8849f0f2e0084008834902460ca471d876d0e32018c02f84fd10d6123c7b384570f3a13242364599806e1b3a2c4cf8b0a2d14961b98be28833064c0708e58879b088c36e8fb8879711a43294347822e017441481850f15095e1bb8052844b0f5406380b507ae1134091867e84130dec02941b5804200441ee8344811711e43cd405386de014c04580c3070635ba061c0c7018602d46bc8527037a04a66f2844c81b70e042cf408b80a6022c0308063042634f2045c0db011635bc02940db8706014a058c2570f81022e045819300a6017c031806104263402045c0530162084c06380b506de11340298063032a01840458c8b07ae0e046c3408b80be018c0308d0101fe031c05a844d076e36a409f80db006605bc045869d0d3e1adc369875b036a11dc24c879109d619fc6e684e50f7902c6058836f0a460892058c053032a04fc08b8f070f16030c0b1801d00c6065402980b118de056c26d816f06de19fc1ea8381194502c60b180b50022027c270836f0449014e031805d032a0dbc02f8bd301fe02c41a38be50272064c09486b70da2014c1048c310a460f3406a83ca879b148c287805d00c6017c5e98193027206d40b783ca8413143c02e806300be2f4c0c980ff027204a435b86d1018602d400880e3036a058c0b7816517662f6c04f809d1e0a37da029c05d00c6017c5e9819501620d1c5f2819301fe04e409486b70da21ad41b780531862038c12b81b502c605bc1048bb284af144475e420980ba018c05a8011013a090412b82091825095e071805d00c6017c5e9819301fe)) (q (ReplayFast.packedGroup 6 0x17ac6b783290ab214ac82a85af0e4a1e42406c5eb1619090e1cd86590cda0ab483c904b0bd63fe48238b0d028a06046b7905706521cbc39885590ea61e0429590550b6a02d4062824304960a6c64c479d8a661e72392c5f9083b13a4341406780ce10742d08aa08cd311846f44421822e19a220ec067083a1684559441d80ce168454b8a7d11a2019c33382ad20f2412c40d905506020ab41728dc91bd6194a033c06715462a7c547904714ca23244cc839b15420a74180829308420dbc20e844b1b4d108615690792096294c40689e320aa12543298a83024a2104684406788422a6453188c7132e0ab454b841f053a411c180907920960a4c40489e120aa194c0338495150204943928841821e04ca392cd091a163d941c78c5b077e3412033c44b00e2019c52844219312108455a82ad20f20c045598a7b0e4a107c5354725919e0a744cf845b13ce0a4c3928495151213ac418c8410a251c96225807114b2019e0338c1c88431c944c9872511861c9441882ad20f229fc4c49047053a108424a8a5f0736107c4efc9b714e11c96392883111a626244ef8495118239ce1cd841f136e23124efc9b51ce6277c46a859111c5277e1e188be8e4b20c44c48725055a41e48258a6f103e0e6c20f9055136e2a343298deb06020b92392c9b513121c944ef849513220e6c20f89b71329277e4c883c3131d1c96156829d208e41e44c48421092a0ab414e90470602116c14989df1fba29842758e230e4a1c643958d75036a417482d4fdd892a0ab4180907920960e6c20f8fdd136e0e3c1c4858b100e2a1c82a85791c9a1572210c44b00e20a4c7ee8a4b00ce108460e4fdd8736107c6d34831931229f455b8301106212544688dc994da116c1cd89e9151613ac6e44831906239ce1569079209641b40a88fdd093520c615689b51ce620c42fc868309d241cc82d814520d941ce395873b0a2641cc53648318a6226d441887510b5e0e6c5364831855a41e4825871b1aea045c16581e910624154820865308c2126a418c011106139ce58c83c315cd0ae6156904b20f241542f582b919b2156c0a88e72a1031184329507f88060ec283dc2ad0be22c340a89079209641542ac855b067237a282ec329022e051482e4fdd8a663f74329846120f541f639484aaa0f70d146f4855ca0f3047c0f782caa0ef3fe42f5817f1ea60b2c32985371bd137268158dc8a0eb1cb438d81b4a0e7107c20d8a5aa0e31174837c4eb1c4541b68288fff1c36005c01683450ab90cfe19f855ca0d707342bc4f55881a0eba580c53316010ae62f58b0d1eaa0ae415d9010a0d3183c2198630a0cf15d4832c28b03fd418e0e79034a0c31a1437d8332a0bf14cc2ae4b0186c215d2578c5eb1e9d27f62f5856093170d842bc498996022bc21e1c45b07360cac20d83c308d91c3622d898913160cac20d839b13fa0f0e1e1870d0e3941768288e1b1ffe157c00b867d20b1416e22d8444a0b3061c0c580e90141415e22d8dd89653005c016834495e32bc426884c715dd2bc657884cb16512c368288e1b0ab527064e085d30baa26c24e0cb0d0bc2270282ac5390a6e4102829c503179120ae008882a93fb06d423684cf13f927d632f865b13e9414632785391ffd2d8e26784c916c5413e26784c9151d3f2603f8085016603047e44d6f899235ba826c4c71665412e04080251ffd391607b8e44a093131c759ce7109d63aca823c3b10eab10343aa50459e4e410e0cf8186a08340e4017903f82a23ffa81ec0bb0a1940ee2758b5ca0730ae415d802e9ddf020477750378a72077a7f4c1c303113c9e0c3818b01d2070a4efcfe913c2276c4ef89e913ce107c1cd89b68eeb1dd4793503584f608e2819c0cd0a1926de2758eb31b9126d64da85d30baa173c4db4b1d963a17542e789d2a06340c42e985d5137140c64e885e1163d3d562ac8f550ac140be2bc85771ebf104c1b24da98be236a2597c66f1ebd2c765c885db13a1273e26784c7165d26d64da8b1d0bc2273a815c72d0e4e388a4dac5d90bb626d223dc47b204f1c9c3965025a04a176c2eb89c4a04b2e142ef89cea02f04bc247501584fa18ca807c53f0ca5403602280eb01393ffe17c828504713fa626384d114c53f867f0894f09a225ca7f0c4d909a62c3a7e1c40f0c6d3ee659684cb15e93ed62f586309f670acc32949559f66131c26689549f672ca426989529dfb132477e4fad9ffe1d227d0c4e302b60be27cfc45b1f3311645a8496389ae258a722c4e51c893bf61988d6e8ec33bf41d8454b8a961d827c5c5dd06623d324b1c4c9099e258a7c2c04f06913d7e22d8f4c9603132426a84cf16013bfe074809c9bbf110c31b47bd8cfa1ef43f58755881e1a0a387c21d1bbd0f1677f8748849b0cc426a87510eaa1d1438786cf049a0f127a1c6370af614fc73543418ac2156c1a08f429cef39dc31c4f558c9e386a7a6c6591f853d1e21e85289e8b10e43184f41878a405c2a84f3b808e0292617c3310ba619643c08689185e1c3c3a283c504921b3a3d8c4df0f610ef619183bc936717444d94efd819a02ec77e4f35888618c2792c7450d9d3c7678e85df0bba26d278ec9c50bc22c424d9c5d50ba626ca78ac45708dd3bf614d8efc9e1b3c3478a894309a2255278ac4d309b22bc2786c4d5099e135c4a44f05808e027a77fc71f08e9) (ReplayFast.packedGroup 6 0x4114182801f03b63e2408b8457012a06240d78a7b099e11bc39086c11512279c0a088ce868f143480243358a0e0e8c25f4063878637942f6830100ce0ab482583030732133c26383d102aa05440a6842b092a11f426384cf1366018c19a833d108e2cc423483470afe2cb2215c84708550f461cc84c7099e0ab41e1830100ce3ffc17c819503ba29cc27282ad208a045c17c8de520a629dc2f6852f08e608742e684e50d0612fc2fc83d1087616c223ec14511d227cc595880116450f7e813847c873312541cc8155028a0f7c180880c87330f7c15683c31bca139418080671ffe0be4822819503ba045c24a87eb14ee17b41cc84738d0215dc53e857f14f10e6629785cd09ca1a0c25f85f907320f442d7843b83121d440d786bd14e227740a088c287bf0c0c156904b0786019c239814502aa05341ef8495087623dc03189b3888a1a0c4d7c40d0a1923de408842a88770ca4542845908da1c5c3948e711521018e272806307c61a0c04a850d082226ba1efc473029a05440aa8303055a412c1e18de50bda1734033849507be1a0c21d8597152d111620783bd076910ae2158e34887717e42978145088a13ac21d88410732018c194852f036a2cbc38e87470ea62f642d882470b2e26f2420cf190d5340a42d7443b885610ec40380ce80c713941f18095135e018c72f444588b6111439787530b5e0e64289c45b088a1cac39d872d0e361394420846f0a260ca408b841707c60b2c04c81f11c1216ce016846887bf0f0c6f285ed055a412c239814502aa05341808151092a139403384e90a1a1e4405d842b082210340e185b3135e0ca41ef8335067a06342348117068e2a5c23a87170e462a042bf86a908b2388c47b49af89ca0f8c04c8d3c8b67116c222872d0e36116c23781b5022e0ca41658375008e34f2239c303055a412c1e18de50b9a13947ff82f9208a0c1400f821d03b6045c22b87e108e61a0c25f85f9073233542d9447388ae139427485070966033c04a843b03120f8c0d7832908e61c647dd4841a0ea416a386cf250d110f0e3868067055a0f0c4208a77099e019c548815509be3ffc17c90450f5e076c08b84e908ae11bc38c873b0a26299c20d8a54932f167455e484b82aa4112420c3c30e1a126c829859d14a10f0e033870d07862a9c41ac59d14b10f0e3868067078629dc033870d0786167452643c3898e0ab4393883507862954387c39b066206d46b7871d028a1d4c38782f8906b292c3e8c59d14cd1c9e4d98f1c8e1b0c0403382ad0e1a12543e887eb028a1c9c406ca7313ba230c538880188ba2032393c2ad00ce1c3424a87d10fd605143938a6b152a2a9c544833120ea39c2393c4cf055a019c38684950fa21fac0a2830110021c9c54888199082078c4cb47278736415c6b7872d06621c9c465845b10311fae7ff82f900521faa400c0670e1a12543e8880114c51f46156904b00ce055426f8fff05f20c141818017003e00b40ee81950f5e0d2c28386810fa23e242bb863701e221841cb4801892a0c0441a8801208a0514460845b13b62984406c4eb205639c23a1c7290e85200622d84a5099e0ab408b811d08de20040a2880c906b129426780670e1a1254156867d20d2212c1658e1b028a0534400850d060606d4811832910c2264c20b84471d6620d47cd49938c723a6c1cb48618e660db2425c2ad023a05fc406cfff05f21fae016846903b51c3618085f70cfe131426f87eb02a20534097880d14be29cc53d839b092a277c20b870c901b17dc33f87eb028a137c262880d14d62a54559841f092a3acc2cb8b52901b0ab42fb867f0fd605fc16581e109be13144068a63092a2a44420c3310d9e1d2438f846d10731164540480d8bee19fc3f58301028a131422d8495101a37641cd872d1ade1c9c19888191ce6240a40cca8520de2792406ca670b2e29b2400c7170e5239c453047eb8bee19fc26f87e1855a3ffc70d82f9005a076c16584951c051f561948cd885730a2c3764067857229d415c806709be3fe40aa86d306020ab470d82cb1c1a39e417c82851ffe007c83c904b0f0e1ebc38687d19eca38440c4470d853a297c53e899313ba230c538841f0526049468542b980ce055415682b90e1a2a7c0338155055a0be470d82cb0f5e1a0426f86d3060220347068e790e1a0b943ce87c7853a2a844cc89e311922a0c54e8293024a17ec68647af89be12fc3f587c70f5e032c7f4470d80ce137c0aa86d306021c34156880d1c360b2c08b84cf20a2194c33f845708de1c5c38c87230e761f4427486810a261f5446889e91c462a2a3eac80d053a0c0417c81951c3641442ae906d070e15e420f86210c4e276c53481f71b051f4626f81550f7a12fa386c06702aa0ab415ccfff003e41ea033c78700cd090e065844c80cf090c54f806704861c3442582b88e1b019c121870d10c20ae2386c2ad101a05143868a6520ae1cb43b78aa31ba20c044f1470d93820ab4406814520f2412c42088390571090e033824310320ae2121c0670486200c15c424380ce090c2e985d50faa0ae2121c0670486202415c424380ce090c40082b9855a20340a8904b057241da121c0671312090c03382ad209641e440681451082415c396876f13121c3415c87e1060237443e8470da0ae1cb43b783c3135e3744180870c9083415c39787530736)))) (q (q (q (ReplayFast.packedGroup 6 0x43c3294a958b92182411b4a8f8ab6193c29b853905962a0608e802e93e70abc158802e93bf0ad44ef49f1890a194a4f3c45f10dd2786204844c93bf0adc01749d193a2360410d8c0c93a308441098c1e939f0a2c1004997932e3c9a4e3c2cd05960aac17249c3829606124e0c463056e194a4dec1ed04d926ce04d8ff6936301341a282ab0635041e08381090ca5206640c8d7b0426305a4cbc1a1030d23de2728f0091c305840c2486f89be12ea42cc1c30309211e2c788749083207c41cc58f102920d6763867f09be0eb2415cf2d019e024c472482588ce12f240cc2110436300a404c6551ff9200e04982688fd711941d747c188b613241ef477b949e276409288be8e87279c467812515111c3e0aa84c08d7b1d0c6ec45258c521a0a21ac43508923e6a289c52f0b5d10b622d8459169d007e2cd801e849b0b94162424788b620e200fc2ad003d06e627e9022832b13e47a4401f803e06e455a801f032a06e41268063048e1af454c424d803e06e453f424789ee2f220dcc49300c5065600f806309262ad4031904b09fa0c141818491092610b403184930922414c1db81950992091c2ca8ada832b414c03184fd0602124c0ca830520960c0c3bf85f91532116c12681b9203e207c19a41b9837205e466b82c6885b216421f83351696206429243dfa0fa1dea0e9c437093d04de031802189c619fa00fc01f026e00840e98399873213242658af887332ccc26a8b0683a7007c031849703a61324265859d1571074e031849703a613544cb41d380c6125c4704021826e10b4010417b8b2e2d2a010c17b09922164182801f00c60e6482587eb00423b1c3298b4b0606210442387c082f7007c437830500c60e64825830110121fac010865303a60c0c42084e909fe41046e68e0902f60b2c194811707bd10b600f80630732412c3f58021085a125c41584c910490f7e5998b51140a144c47d41d386060cd480f81790f8d04de09b81d307be2ad409b81d307be29fc35ec70f14dd0f7e1ef8063092e20d21efc3df08b6117453843df80c6138c33f85f7092e007c3f5814d028a0c0482583df0e1e1af21efc3df09d2200c21f43df93ba29c433283df024a230a09bc1d3003e2a5400f813691c316745644137826e29ca21fc4e31e621a0a0e9c1d3087d211e031814d066a14fc8208099103213fc7968dcd06ea01340bd48198d06407c30c8f2c8f8315fc5a2472188b6117459341d380c6007c1cc904b0fd600843e0881f00c6412c1cc801f0fd6008418183011012194c0a681451d8e0cd4420904103a60b2c0bc901f09d220645a58a17121e1c845ae484186360c940bd48198ca614fc2bf8ab09013047c3e347c180c610b43dec4970ff910fe00f880900c6412c1cc801f0fd6008454c842d8ca6053400f904b00c60c0c21682cb1c1207c400c804f02f61d541da442d866a047c0bc901f09fe125c6e68ec302f500860a6846900420c6c191830302f7138c19a83e302f6025480f84ff019d0cd621f842d019d007e031904b09c6055427c8fff060a1f0433f8303003e1ef47138335019d1ebe8148dd88e5b123c1b084a288fb194c112c53d04490f1619883c50d9d10862308f7e832b177c2e889d080c70654031847c80cf11bc22b865280c7018c033819514ee019c553806706020ab44f2865f0f5e2a44790872d0842386c0a2905714ce3b1c3f0c5a115511086156842105951ebe156815520a6386c54282cb022e337a031c19500ce018c55541958b3606540318aa2832b1ebc0ca87e0901b182c81186331d9218c21e1c72920b506562cd8194849b0ab470d82f90596087408b83c2832b0ab48298063032a27444df859713a63b1c38789b884971424341419580c62ad482984cf0b2e0652123cb711d8e2c1a0cac52f0bbe2a6455b8ec714de0e6c1988195049a16d4123824a8fc3166c3f043cd84e20f323f0c06314fd1c3632b866d0e191f1e17282c68e43116c33287208f5f018c24e475185ca38323a1c74317b11c8609283de8d8336cc36743df87be12aa35ec59d149504de40c8a6280c704dc031847d80ce2a6a09bc13700c62a7a1d1c39b10810656336847c826f0e8c09b8063055a0652125c24b1e8110ae1b0857a8747018c272842a873300a481f419594ea2a3c3878a64826f05541d18063073229d426a830100c6065409b86bd11c1065635e89f0826f137c031813713623b342cb89c2826f05541568e1b05f23ffc0ee8195060204dc03186bd0f5e2bec34081e3024a15dc67b81f716151af626f842b9d9a165c55043998856018c53a866d0cae1744344871b09be055415690450732045c78a442b82aa018c1568fff1c3600a470682e31cca29d446489e302aa137c822811705f2018c21587af09d2299454183310a2704946c5442b82aa137c17c8fff03ba065433c80631d9a10ac2bb87c68857137c0aa85d10bf210aa09bc137026600a415d8ffe88fb0e6c61744738096396a21dc41f0b1110ae82282f90732045c10e8457078733541e143d1a04a173c2ea85d1138d0f0e29785b08747117c15683999f7a3ffa031c3c31bca17b4033806307322aa42ce8a5a8733165c2d18a54828303bc0c6406380c60f0c03382ad02820e640a8814d092a29ec4e789b3028a2a2454a84eb0a250e663f08141855a0f0c272830102aa414c19a8fff05f2) (ReplayFast.packedGroup 6 0x2cc0e181bb09c620147fc880b9972166c4094805900a32e44098593103920167f380bd016606ec0e184e31dde3a9c41b90911fae3f2c08b8c110ce232e432a880b100a1f4c84ec45b05f63cf2608ce8d0fd920de41b8849099620ca14fd0910166004c6fd80bf053e32e404185a10ff2304410d8d8e9fcf3fac05e80b303853d1600d807f004e008c00980250242137c71146a98736174c35484a89a3317b47a24ccf8426086c6674cbf8182009c305877f0c62110c1b2474f8c9e15d2370c24f043e1d3c37040db86f6036a658cfe7196131d663a8d1902d632fa84dc07f0102061405e80b30386138c7774d698426086c10c8d688feb1fd410f88688fe3087c3fa839b0fe131de0b58c769973426c7258820908b21145dd4c6f98de32e284dce8d213302fc05e830a8f9331042a78c4a8f8b1f242c287c49bc3016c06c8de09d5f1c041aa4e8d81060204757488786b63a340cc47f98fbe221c10f87f8a0df14ec837509788be130a1a0c5f1068142562f885589e2719b42e984d90e812efe01584651e262efc25d497392ba133c4b9509389a6133c4ab50918106021475f508f84d603ac04f46fd8a061a0a37dc6fd0df50f5e1eb8f0ea11b1424774508b888e18e2844c5e90a76171211ac231046a07c2842c5e30c0a421431850878bd63ed4842cf310c651e5e72b87970c6536ae3aa8dab075d420e30985c4a0fb130c781848ea0f70a2472681ff03ae0b1283bc2890dd941d6083802e87ab3c4c1ea84ba849f0bec127468f8ca60b6e2be868f05b541ce11682f8a0df184c2ba42db85120b6c0ff40a5808a0292836c2af0589417614e90578be607b47a750558be6156a3cec79d0d053d067a0802e9f7710547dd50518c261a0a825c6130aed410622f8cd497a72674556821f1441015602a805700b62f4a798cec90d0500f601e8f309c5f011c7b24e1f9c3e11647174fe388ba3f8a47bc53b11ed40fe2f88560897b041408484bca057180c7854c6782de05946334d23850e08fa664c40506d5330632c84d70e8131b6636816b02ca31fa636cc6d02de348a65cccb9189932ce6598c42996f32dc0b38cc6997333240b38cb8996732cc0b38cc0971f2e3c2c7859b0b422e025c7cb8f1712162c5c14b8f8b0a165c5c750298b3a2e22813c68f040140960ed8236a03f1034378438583b63882104c3850411401618983f706a93c9605b80cb089d3bb615482ec977f069c0ac41ab835604d243ac8751e4a2efa141c0f31dd907560ea828303fd3d763cd80411e5302e46fd4eb381de070a747c8c5036224a242ec5e510b9397e26d84f90979395e14582049c6f06a409a4e2d89ae3fc26c1c4eb1eb93546305857499db0fbc2134cdf89060e5a656c40d07590eae1d584ba980b013c66f49e78a06279a255ce370955162633881b105fa1622119c2330452018a4b1c19d02b1220e079805d035a3a3a43dc3f706260d4a11dc23b046e07742e14875827e04f465648739aa2353423c8cf090bb14d42e2484b8c0a18ca423c6050b8920be29d89628fd3137c42547a589a21e923b1c96700c51bae3b186eb05a11e8622f8503091d0046423887b110621cc423887b002220bc24a885d0f2213a43f4866b1a4a1e84092805f204638b202fc06100be01745e68ced043204fc67b82c31955211e43a884690ef11e400148759afe21ce43b88750b2e21ca43ac86b10ee162c43a49638bd23ca220bc417072d0fe627483f892ab137c6c148f78bc6397a42fc09b11ed144e2e885128e1f137c387482592c625521f4c5e707d11d6e06a8c048d23136c75943e589be20920f3c5f303cd0f8e32b885e821b015c72b400b83520432002c3e50cfa0f8a001c13d000a0de4707875b0016000c3484bd780f22f5a7fec0411c7d3e6626d8f989acb013470e81209ac735941dd8d629fef14f41b24fe9807e01ba7eec4090d053f0e2f5880c9f7b01341a24f2f81ee399a365c60f1e5d05ce266845b023211bc36581729f770a047d54f9989f214a27c4cf891722176458f4f898b9e174c5904f7f808601c26ecc08100fe37627a0c9df1aed3cc607380a09ce739cc53184d514e520de26484d5106d2cbe2648b2e9e4b04fc09c8bce83cf14e40f3855a9e4306740b04f1d833e061278cc5391b813c56135826d052e08fa586c1ef1619388e0c68189023a388a780c2ab1efd093e10f824e9d6713dc7b64e738992132c52f49b7898e26da72fc6030b89393e6b786369c6b17842ea8a6a9c4702040174e118102020c17c4b0f961e2cec2688af8961f133c26a8b0e9bb302cc05e8fe899bf021466f4dc982a204740c54dc18bd6156a6d9c42f1f85369e26784d114bd362e05980bf0535360e08e8153031520960a988249b03117c3294d6f819a35ba121c0b70485238615888e09af703247274d6f81760a6a686c1cf0479342615682c69a0b06940b04cdf862e00ba1fcc3f91b81335e142823e99ab0c8c1d64c5b85c230be0d481308cd32d3c6bb8668983f11a408482c6983b0a241004c17956a087c5134bc988f22f5a54ac5350bd62ee42e481cf15292d462678fd0969f0aac329486f89be119c0a9886f1eaa1302437c4df10de12f41d781531c151c863908f9916652cb60a784bc93c318e44f08632961b37a44f98afb823a0b1a56dc03300d12b262f082528e9f1d3c2d84abd85c2)) (q (ReplayFast.packedGroup 6 0x1b14364800f0e6e00d42788ba50a22220a429c27918aa01642048852976716f43294baf881e16ec7d84b2f8b5a3112596c1fb0aed28e61fa83ff07f631446268c4f010a1d72034c38300d126ee6268565189a0c3c1f8836f06aa1c0438986210ec9105e0428059081a105c13f886290ff0a3402e805901e2006c151860f019d21f61408e6690f708341088c411be6311a02cc87d174a0164626838d10fd038e06f80e310f5220e0048c3e89e7084c5d2405980b206a461d405980b211e40d68c5280db0dbc1c98e99189501664418c51033e30fc07183f100da310c02c818f016e000c5d281a5187a01e44dd84f30d4e1c041ac836f00e513ce4dd888318a2067c61f81ad18a614441f8806d1886063c1398c4714720dbc27983589473220c628819f187e0fc407180030b562e924ddc06d0ad2310a441c87d174a0e5443e8ba510ff02dc039487d80da084c62140e183b608fa06ec0e101ba21ee61f8009174901b641d80b7019207fc00b81cd1bf601b45d2487984362e92436c21b188d20fe16781fe8d73104c1b6406d84323102004c009188601b427bc211188d01b6077828300e631441c6806d18990026624828905aa20fc6fe4007800e002435c436398aa033405c83f507fe10041fd8c51189a314c627836306c221b429d88f70dde13dc229486d8a06384a434c217188d219e23c88658d02314a431c05d01e2033a42bc61f0539214e1398277188e3a2c622438b8e660e2a427c31b1f01039607283710e26189c3df41d986e2312c021836f00e1075e00b802d03b2075c1c687df06ca02ec037483387fa20cc629406d80da0a043a6c19f016101b60368c4b061e212462a880b0aca3df43108c470e0a3a6c3a687c90b4e199c4e3484d81ca189c214484986f20dc45d2806d189520f616c8c4890770b54624483387ee0fc46278c51010a220a409c2111885202e1088217100b31246218e5518811fe63408c548fef083474d8c408feb024c0c647f38bda406a3ecc66d0fb11fc61628e410fdb012c09047df8906194a3edc4df16591f66337867114711f5e7cb8cdc8fa71f4c67183bf18a11f4e1e083b9189d1f361878f7c8b07160c5c147cb80320d9a3e2c4ff1dd11f0e027834a8f7f0ee467647bb8f76084c1068bf08f7735ac10c8c028f73069417c47b58f6a2ebc1088bac8f6b084c10d8c888f670a0c38447ad841a084c5fe47ab8f461e9e69a821317b91e8e10c820d17bd1e7e22d8f3f09511e363c689ba8f3304440ac478d999e08445de47098f1a35a4384878d1ad22fba3c8c0f31fd11e3610b8219041a3002384c21117d516d6021806e8b5703c403945898bc63b4430290850d0618c4274851d0f21108e2f585330c1632fc2ba429f843e363a110c65d101101d63268d5080373044173801b101601d44028cb900fe008c009808104423d1414f886d0b0e219c7a78d1d024108864058fd718220b9c8488075100a088465c401b9822201400d82e71016424403a8cb91fae08862d08220803719bc405909100ea201465c801b00fe009c0098025022e108c2c487cd1fae388c7e587df09c6215c17d8e6910f116262d08cb889db0bec597429f90163f5c03a82c3053d108e011801302c604821cec11908dd088603f8081030a1f343fc8c7880eb201465c807f0106020403a81851e8a08841ce8869212223dc7fa8864873b32e403a8013100a01fc012801b004e388c11084e51d1a2ecc0408185022e1e9c32a839d21223f5c3fb88530fb242743ed439d844232e4041881311ee166c43f422190163a343f68fd70fa601d4009880500fe009400d80271c4613947eb87d909c63a345d98081030a3d1408b87a71972195417d839d04423f14419439d909239a44314221843e0bec03a8013100a01fc012801b004e388c2728fd70fb23a345d987a71972195479b8805010a020c1cd807f00ea004c012801b004e388c2728fd70fb202040c28d1d0b6a14ac752855a80eb01d465c86671fd63f3c24e407580ea202a09fc21f010a01fc0418081010e324c634839b028e1fda03ad091100a008c00981211d1a3f5c03a87bf0fae1fd463c4075900a01d4009802302423a340598085010608843c687b50f721f2c3d9839b043e334c6a3813f1bf63052110ce8d100a01fc0408c790f561e7c1108853107a1fdc3ed8119010e051c61e42219d1a1fc41cd899080eb021403f87ad000a330c3dd833b197201d42cd886480eb021403f800506760dbc00980230bda048431883291d1a2ecc66183b7100a1e9c30f8cb90cce02043e18c790f560e1c24e8c6f08ee0fdc189887b0dfe1c043848713073a16ac3e280750f462134211811910f901d64028cb90caa01fc03a80810e822cbc39d87990fe6213c72381b10b12051c110858109da378463147c59d1a0bf43f647c38c161f123ddccb90cce128a3d6ccb90872199c66184a28f4f006c03f80270026009426287bb0f4e388c3df84cb098e1eb23ddc07f01023d140c287bb09ae13642698833198621323ddc7bb09aa133c3d6c7b919861f0a3d3c4d3099a3fbc66188628f3f32e4041879f0f2a0e6c3d690910f4d1eae042807f0102332c41d8d2702de31c23d3c7a711ee16043d5487d80fe02046668cbd02ce314241dc08500fe02046658cba903b01fc0418eca902721f465c47d990761f644c84805817a) (ReplayFast.packedGroup 6 0x3603481491885001e0568c53001a038c06e8c51000e311a006c0a9187611dc0348c43015a314c0538c3d003a008c0068193187e002428f8ba5037a083c62386f31f5506f628f80b9019a37fc0a981c0801b01a4621800d029309fc27b400d801a043c0de8c54801b02a461d8069188600341678001189a02b462980a7187a015c00780590d5a1a9437b86db029207d41088c470d0231547bb830b188a0b9c11185ff0482215a0a4c56b0ff100360568c530ff205240348c43015a314c0538c3d000231340548c3b00ae003c00e856b037a1a9c38086d5042207e4623800d03923a5c1aa8c4118a20de474d8ba4837b00046268069188615ac2fc80ad18a6029c61e802b00f601f440b8c45189e103425b83b50b8215f20a4c149188e02e40348c43002a09e20a4c0691886000462680a91876015c007828104f63154622856b00f6394414a4127803a008c02c80d101c6033c2038c50815b00a40568c43051220fc0568c43051202a461d819b0002313423c80a7187a044c088800f01fa049c731807b00fa311462782f71866170432941278052049c2b18200815b10741088c47015230ec0cd8001189a11e40538c3d001e03f402c8281015a043c7318149059e30fc07a830b02a206ea087c0a7187a00ac014807b00fa31140878c4e829308446238281015a02a461d819b0002313423c800f01fa396409e887f174901b60368070821f103c2df823f02ae0ed2053c10f029231540548c3b00f20004626800f003a008c02c8281015a029c067886301ea03e45d28c3f18a204f41f88bc910c9029e0a48c55015230ec0cb80790002313402b800f07da103c20a84090d5a313c6298c510e0e029a087c14918aa02a461d819700f200046268057001e311c06e827d0d5a1c1c087840f082a10246278c5318a2029e1898479014e0d4a087cc4701ba02a461d8197001e01e402b827d0d5a1cdc35286db021e0b3c0de814918aa1a046298363188a01a462181cb000231340548c3b08f2065c007802b00b213d425284a7189e0ed42d48785044d0d8e0008c4d015230ec0a48c55188e1a04629847901ba065c007807900ae09f43568737005613d425284a7189e16fc1da427d829231540008c4d07fa2192087cc47037a01a46218001189a09f4419810e84fb311c06e814918aa02a461d819700f20004626800f01fa219c73141bd82920a3462a414980d2310c27b827f000231340348c430ad602a461d80fd003a008c02c81bd0292034407180cf18a2101c2018c53189e1e14443414980d2310c27b80a9187601a46218001189a0ffc0cb800f00f2015c35687070d561cd435286c3037a15ac07e802b00b20c2c17385ff0c02052430f85a9094a16e45d282a31b0e02ec62883b51d02313a0dec001189a0ffc0348c430ad602a461d819700f2015c00780fd003a008c02c82cf024e1aac3568e630d161c1c23c821103f2314c623800d1d220d541bb8c50824f000462680a9187603f400e802300b2034407180cf18a2101c2018c530ebe313a086c4070a3a1432034c029051220ec0ff40018002310c03484f2800301a45d28001059e00a4735886c80d30e3400a8070800f00740118ec8800302a461d8057001e03f4015800107da104420584050826314c6278c5118aa066c03e80e30d5a398c38a8477000e0da41b78387189618843df40078002104462980a918760fb40cd840518a2038c007840b189e01f402b86ab0e6a104c62a85630c4217fa000c01500d2001c62880011c7a2e92000c001188e001c628802b00d20d94231847706ce02a461d8059090e314c086813d187e3e4c2938453089a3b1c0de410d81ba02a461d800f041e310c05585730222315461e840117ad00060038c51005601a41b38365003a008c02c800101f21d7443e8e8906c5001e015806906ca001c2438c52800f038c015806906ce158c1b2846308ee02a461d800f01fa066c1f98e6300f2001c61e8c43022202aa034c38d174a01a4621886d00520164000827d073d01a61c684f2800309fc0548c3b001e03f400e802300b2033c3ae886301a203d46288ba5187e04f40c98127021a383c000869700d10e7e51c8c550ae6080213cc20f1bf62e92054c0a904f2311c13e8c430fee13ca13cc879015202e476b42738a76412a054c02304e602a41378c4284e702ec0548c4304262e9476c8c4884df01641088213188e218c5d24199988e043e1078ba4815f16ec32940ad803a008c02c80d101c6033c2048c50815320f405440ab8ae2194a054c02903fd003e007826f005207fc41d800e814f0de40ec8ba4806b15bc329400f84de00ac00a801d00460164621827304ee311c622800f10c62e9401a903905ee029c2cf820b1881029e621827918aa21946218277188a09e462a85bf189e16a401a82f7187a0b9c1398c470046003c00e8c23187e214c62880af015a03f428884a703321b24385873707420e7c27783131f2e11dc7888c4c806b310c1398c4700b2008c137800f10c62e9400e8c23187e214c6288277188a09e462a80af014e00ac014823f0b7a0c2c15b8d770d022ecc3098c53021e1ae461d88771899003e621827918aa103c6278413189a0c4c20a8c53003a214c6288277188a09cc62380af015a02ac054826f01fa00a430a8239047e095417382f7188230f40e484a70332))) (q (q (ReplayFast.packedGroup 6 0x145c0b783c68f7f2eec10d8cc48c471efc6a786231acd1efe31386211aa51eb63cc8e2b02b11e9e21e86388f47340454f479f834a3ab2352c6a5153d1e4650184ba89133d9c2448f031ed91e1630286fc8eeb194407046ef8a123e52290c6130ddd104e20984c0822304440af447b88ba11ec29045678a76159a345cedf0d151d8e1928bae8ebf13243cf46c5874a2efa127c5d5049d14862658fe283430684290454780521b1200fc547003d1d762fa8e3880d303e403447378bc6211a398c3950f211cae2f28ed48e1b178c81543d781da0f5a370c05d1ff91b6e32c8eba8c97196432542b7856e2af236ac5ef1e291b4e3f388348d93177438641238caa1dd2005c12300151b1600a886e878b13541e246c39afe203225bc4db1f410d460748350838312dc0e046ad809638fa102c28904091aae1fe90228d4b233c0d889308d2f115c32687d508d91a3626f87628d17379c03146698a061b4c0918f668c030ca461645fd84023efc29c855a8b9717ac84545078a0e3ba22ddc68710aa3d3c145879a8b6b07ec0ef45ab8cb23cf21efc4cd028e0f7a0e4c659039116a62708f4682ef0cc422c811902ed15ae27c86828a0b14143ed45678c263c2c2e585e910a1159632b865915991456820865289ff14ec29f823e87d31274221849e87ab0cec66c43a987520f542338121009a01141f44349809a0d2227dc0f5038513de1708289204d13d61cd87af0b5d05c6398872b0f021cec0b8851489e70aac33440078bca001a278c421005d13be281845f1e9506ae24481aa856b193c15b82b520223362252c4ff083b18643414419867640fa20bc91105f6247a20ac6591de5104e0ac815f034e12ea02cc3fb00b1102e61583bb1851101662e8d0e88071ccc1b24401802e00a409043fd85123b3a1a0c029005a2ca41a0834887e7047c08e822487db013476143eb87d613741da80048743100c1d6439f8096011c0c54391821238921bcc5e90cfd0d8e082815a86ab35841df8c8486a7011404f433f8e660da2189ceb90cd50c4623384651bd10c3627d87da818f00b411b823d050e031a169c7cd07fe1a32150c5ef0fe50a56014801503e109f6020807084f33ce42ae426f8bda376a12cc1ef1eb1089e2f18bc3009e3b52111c7ad181e08646b9420f841e1e9c111851111f1088e6b8821317f5083e3d18219041a30342888c0a8397047c0e541f99f9a15720ecc533067d075e1b08854839707ac7ac41c989ae046479e41c5886e07120e0c1a7135d06f60d381608333032410041518bde17d4227414982a20be412c8184824f116419884d508d9043e1c88e9b0c71039600a811d20b1038e4b984d709a62cea06ec0b51c8a03dc60283e6815f2d8c8268b3a813b03b404e40ad8cde02a632c87c0814f17d44d9406f8bb617ec29886e080db069478e4069850218b4150405986223e42021c0050bea384c26e83ea801f14a424e400d857a213a004c27b17f100060008ba50426086440240018012158c000800d0086311a006c0a7000200242b1800d189a01b462a801b00ba01641f8837710260a2c067840f001e313c38983131d5d00060048563001a31340368c550036017400080b901e203cc6238c5107e20ddc0348c43042e310462480410f360734169802f006a213c186832318960d54627870101c901a605d80b9003609ba004c01b00de310c00480b9017609ba004c00d189a01bc621856900da315400d8009187e017402c80a91026311c001828100d231440678c4f07e20ddc20a831318a60d546f7876481530034626806f188615a40218c470c4e029a021c00d189a01b462a801b001230fc02e805900060a040348c51019e313c07183f106ee10541898c5306aa14443808713084a3e5c0218dfa80df01b462a828b139e3edc00b8c411bf603c4434406d80da159462685671886158c03780b903ae0802037c06d0ac61594626856718860e340378f7b0f9501b603680a785063142036c80b188e16ac0068c4d1016311c1bb862101c6002461f8393189600744dd870118a61c4c20b87bf189d003603680bb080a102c6288c4f001a311c053835f1be616d462580051f2e417c3e4837d157d029e036838d10f63dec621400d80da0a3c05d80cd0422085c6218c41001a0d7c4ff406d80360174000806d188e084410b8c431882312402081cd005e0c7c1908eb880db006c02c80f11d0a1fdc6214069881e0a04431401d87e20dc4749400f801230fc1f8841518a60764288884c801b311c10081cd042e3102003c5350abd000e07c887c800300ac0008c4d014e30f4088811300060fb41ff83fd07ee31546298c4f096e02bc1da4003814e30f40548c3b001e03f400e802300b202b46298007001a037462a810f082a033c0018c511f263a5c0798c3f188e2e9409e84188007037462a8069188602b4629801d0046000c61f80091f760662001c00d01ba315408780ad18a6049c00380691886000462680a91876015c00780150326000c3538ba50e0201b206ec0ad18a600340938007014e30f40008c4d015230ec00a801d01ba311c74b8c51029230fc0018e171749052600680ad18a600740538c3d01ba311c74b8c51000e01a4621800f000231342b5802300123eac07a8849174a10346b782a3184e082c627861f0e0a310439a8255165e17f206ec0691025) (ReplayFast.packedGroup 6 0x1636142867f0bd240922b1c5d90bba2b822a5c045008e3d621d5c01105b20eac01745438ca6102e0088542826b102c18283010a960ab42b186251eb2393413e813508be163437e8bc717660be209ac77b026a2e4c1098b968c4b18942a5840b055a158c1808e79058640842c6877b172608645ca462588160c044ec8563055a0c142a582c70dae22fc2c68b99024a293a310c5a114b517fe27c90508b1b117c28186fd091e194c30a856c8af3184c41745638cda29621f8c1cb07e1152e3378a508967150465644778b16165c56f44298bc6212a206c49f1eda2f1c7b3440b8ce228621ffd02314590fee2f1863487eb1f6c75643f180221ec47a4822d05b10f7e790818c86b3004408f8a8086af03d46514131820604c2199c40b17610b4e32286d0859f11642d542c183da17cc80442b989d60bf41ef41c988b60722143c1191955031626d8f68816b30e40b787b480c3026c2fa826c80bf084c67f405d8a963d32008c05f0022031405a806100ba0a8c40c405f8582158c41c881f0cd60046143805f00210a1e143881b1afe1ef4420405f850e206c6bf88150572201c2878d25059e207c3c782e30fca04940fb805e859f0a1c40d8d7f10710b066bf881485730a1c40d87fd092a35fc4204287850e162c40a428790d6165c408427584ea2e0c2ce8ae884eb16442c28ae284e3193c328857905721d3a11ac5c30b920a1c8124197850a1dd20b3c6130f3904ae089905882030c0c31886330d060c14748407d80fa32c206bc0d702d6059c66640d780020594642407d98ea05bc0b28c6480f301e42cd858d0b4a2b8203cc07920522bb203cc5970b1901ae0c2806302c1016e395823480732a5c55084eb151500761e0803906e20c3c00e86fb06650166259840d19a9003e02081cd072620cc3be8f5d1bf602e47db82c105860e3474d805b001e396c12080d1017602cc0358e9f072a0dbc02c850f109a0b4c08080d70bf215d429e83af025601e403e86a11b323be464a407d87ea1c54310842880f30fd413a883b0e22015c03c819300fa355a03ccf170d4601e4699412b80ae366c13a8d591b6e36bc64f819307f63c2203ecd5518fa01f46ac410180ba14ec40282df02021fca06bc833039a0e4c0208dfb01723edc1618f5d00b21df4160838d1d36003c72d8e9f109a090405d80b300d60dbc02e80d70ade0b7c3f98301020320ac7d140d78ac615d429e83af1b7236d480286ff0d3636c46ce80d71941016602081cd072620cc3be8f5d1bf602e47db82c105860e3474d800f1cb63a7c02c826920de0c046194059808207341c988330efa3d746fd80b91f6e0b04161838d1d36016c0078e5b0482158c06880bb01660b3c74f839506de017412d85f50bd219ac1698d1d1f461fcc01783af0ade03f424e8477032e016408086b50d761a6c383812b1b4632a46df80d71b7504ae1ff835882030404405812a80b30fd402c83590e061c147078735020204ac13881931a3d016602c86bb020234c202cc70b0dee09c464b8d911b3e36841e0805884e30fd413a86250bfd065e02b819702561aec35b870706ae0fc41ac8da504e2365a1abcdc506ae36f2007c0b3072a017480c8533102e19f442886810cd6003a419c1cd1066010441a48339caa20ca212c39b1df9023632b8659167d01f601c83ef07761094737808c80f701ec03b807d19252126424895a8ebf234453e8ab3152e29b4499811907361d7a428d0811e8120ce0e6804100ba0b1c15581ff017e0a2c3a7835d13e513c622e8a7285bf194c16cc46708ca00ba02dc05b1eba0b7c16c80411bf602e47db80b3039a0174163810309e220ca02dcf5d1c96395402d483d86463c0220dc59b16251016326841a83233174202819118bd016e02d82d39eba0aac0208dfb01723edc059805d05a6089408282c685a701046fd8f5d016e02cc0e68653058e044c3f984650602058202dcf5d008237ec05c8fb701663a7c74a81cd00ba016c2b782ab006a0b1c0838391024238c424e41918782345202dc0411bf602e47db80f301a202ec74f8e9b1d2a0e4c1b782d30aea016c29d853d03220edc62e83af1a1e0f0462f42d39eba01046fd80b91f6e02cc0e6805d0ae20d744ef87f3058d06460208dfb01723edc07980bb1d3e3a6c1c986870aea396c29d853d032217d41f541918c6e299c2cb883c80b7318403b8cf51a2e342c6898ce91a2209d402d819105a521362fa81c490931a7c26c8af6908f250c4a789450d3e1b6a41fc05700b6341a1f8c3f107ea0fbc6e1483d8b362ada41dc3f50c4a10a241acf29040120ce081806b02610b6616c8f5c902f1a1c29987330fe50f9e6c380cd07cd204e1ee8f0e9017064c6944197832e064c695480584623a7225bc4b70a511fe60ab879988ce045217ac1a505ea1e623fbc0b70196114a3f9c05d007e41d23eacc1316b91a9e2338120825f06a4097427180f609c435343e781f2114a024c4e1087a18e41f380eb00910f86327857680930f9c02483e0834711740a384f482e706c40b9415f82be05740d181130056032c1b3848e834f069c0ae47cd862a1bbc1b347cb8c263c2a3e4c58f12811f062c78a7887af0f5c13646dd833e3ab228bc64f0c9a04b408a44ab89ae051c22d84ab1dd90a2614486dc8837045411243c785460992195ccc10e761964195841b082a)) (q (ReplayFast.packedGroup 6 0xaac23d82d5058e11cc773447b902a1f8479a867d0886006c2488d190c6e17bc6b785a90a5213a42f1857b069e15ac23d865d0b362a1223dc59b150a2a9c533847b1521207e333849e8a3719f428d8630903715ec2bb84111fed205e31880bb018520562d2801e9023408c3f0480d8c523622405c67d0c65201e3368ff08fc3166c3f0405d89ae116402e479982a61e623ffc61b0c32033a3fece3916c91fbe69f8224856f0adc62d47eba126135c4b547e58722194a3edc46108f91ebe08281208c7f18fc3d789388f7b250417f89a88f4f17b43d347af8c7e134c56544ad843e12b211dc6050bc608ea3b1c76320451eb62868eac8f1f181434181ad06160a14259474b843e1d2a3bdc14708ba1dea256c39b08ba051c75e84ac8ef71ebc7ed423b847612ca3b1c1ad20660c2a3a2c5291e4a3ab237bc0bb019606ea1dfc509019d0eee1df86f707760ee464d46f79b5a0f0464e433386662edc1dc83c117690efe64f8db7077e36ba20ec50908390f7e1ef818a8d6f18542a4468d8c2628022b2c06d1d59152639e8575019e03b4783434b86360d2a1fac0bd0192032c0d2819f0a921cf41ed8d1c85bf0694821412f88020b2a054c15b06c60a547ac401f949a1ffc52a86b7003e17b4346401f81521adc00f8a5507ea0b7c52984cf0aca04d452585dd06621bdc097898f1f161a2420a81e30e8a11aa37bc6b714aa1ffc2f7868d8d861bda16fc68b0d1a0b7c5b4468d949629440da858914b10b7e2f1868c8023004416f42d980220b62080c0110201101600884048e9f004442846ad80221ab213cc01104f10ad600882b486230044188434180220d021c8c01107211cf6008902c844b0044112447d802211f21f9c01107e51cd6008884e801b0044006472f80223012001c01100051ca60088f388e4b00447e1471b8022421a388c0111e5d1b2e00886ca8e17004454747078022388a382c011161913ce00884f2887f004421f4703802227ca19ac011066910d600884348d9f004441546bb8022404235ac01120391a6e0088f9a8b530044611458180223a1a2bac0111e5914560088ec8898700446f44489802237aa067c011019d10c60088430805f004401744778022374a1fac01f09450f0e2f786c2803f007c24980a90d6e295400f80110ffe1f1418182ad060a100c06785850892295c30585751c963d0a00fc6b70152295452e801f124622fc1e18a4f03721a6a1e1c58114ae408c27483011826276200fc4e301163da400f42dd8a8242020b8c2e51a1104be49182ff131d02a60b886b70152141c1fa84dd08ee117c28187850dfa408c1e184c30ec60c741d78515091e00ac16e812e88ef02a41fa84db09350fd60b886b70152122405486b702e21b3c24d80110a0e13e47f5902307860c342f6843d0b52308c31c43c3834a056423387ac861b13e472f87eb097d05c652686b701520f0c2b28a550d9e3b1c1868a5309be259c0b8845f0a061bf44f3902307ea280c7608f6682e305c435a84cf08ed0c3600884df0a0e13e47f580c5087e3aac35181a5061a40b435d84bf08ca3bda244c5032046122237fc2a90c951bee17d8ff08daf137c7b446d1863a130a367c6250d6d1a8e0088309087d11de09a86890e3611da31fc4d7099e24f22c6c2d71c6d158e75184be8a9300440658f25205911de5258127149d017602e85490a9a192a1ffcf4d0c7e3fc21e1c477145602a41e1849b0b0a140c1ff43c389f2408c36742db8bda38e2054c2db0d6e02a456680110bda209c4068562815316341e180a905b61adc2f686d11c961b5c52886a30def161452b46d78022426440646d1802217b43f78a2b101a1b3e2c28a2c8d771b742d446498c9e0abc71087368bcf14c47fd40a9815229322c6c2db1d8e1ada054c3c314321adc16d85e70c4a294405485d114b102a652e858d0bda379409a8923028e02a427490230d35179e5698add0bda3794324893e87871adc13782da82e3177c2e889aa82db179c841416989d605b46ba873d0e2e05a41e1416d82da05c482d46b794b6165c52a46a3927e2b74324c17311b1163635a82fd1bce248a254c5f5013609aa16dc2db14950e1600887c51e3e372a11dc285047616341c242db949a004425482db0aca135452a83310b121a8c35b882d15ae161456a880d0bde269c35d846d0c923f4235dc71d0e8e078c36746b7836a2962351ca29036a28ba259ced309661cda254c4a9157e166c563468f8b1e2b7a254ca5114320b6c52a868f149a132c22d86a3204613a452c87ff073612a439786c30ea617bc7ed898e8d47297434dc58114ad1a3e16d86258022178c302863108523b44798451380223cc216dc2db157e165c56242db94aa0b6c2cb8ad885b7295416d81b50b2e2b420dac39b09960cc422d81b50e3a1c5c3a987290a261c9425442db94aa0b6c2cb8aea88ef28ac2cb8a3085b70b6c326858d08ee159e30985670aed16ce01485b28b1b335402c8edc85b70b6c33e84770a76184c3e584ed9bda1a3a16dc4ed1bda1d541d6832508ee194c30982da88ef1a6c23b858515cd13b62c68ff309da2b042c28abe89db3fcc1bc86251fe6159435184ed0ac7161456744ed8996158c19886b7146213b44d646b7826a06d438d857f145a26a417d86888d6b0bec4c746a39fe61a6e23b8ae08c4b2b4c56c857f15a9) (ReplayFast.packedGroup 6 0x130c1ac89c28fd7275417d89868df7006c39286fa8f93228c45946fb8186199c17286fa8f7b09fc31b46fb826a030c00d860b20f60f842bd8577058a0b1c1ae853f052a012c017463f8c1615da310c2c5058e0a543f6412f855e04ba2d2d06b08ed0dfe84987eb166904d6310862b0c4218fc42e863f0b4a18844248063003e3fe426287bd06fe215c2c7865f026a26a437d8a2c8f7b13947fc801e8e970aa43a5463f8b1e1694433863f0c42215c3e4887910921ef426c865f105118fe40a85eb1bb6030c31088490b4a163c31f813513de21dc3de8dce9093030c333868f0e830b9416046978ce219b4520465d8cba197c4fc43ff94d217841ff463b810e21222f0c5e10ba627221ffc6970eda38ec31d83ff13e91a5e38c86550e821a5c3368b4090cf18842c78ae4900f197c40348298caa38ec414876c90bb138c7fc868e86a7136c1a9485390a6099a42bc0c30b1e27ba1bfc37f134a174c4d5437f8baa178456140db81b60dfa344c0ed1e09188634485a50c41212608c8000908b34140a784f91d59207e4d082fb14491e4623184c28edf19c43368a448d2f1a5c1ff46f189ae13544a646978c8a11b2344c81500361c92256c2a9095919de26d84128c8f0bec10f8f4d0c8e3f4a320c01b078515261128576891713447b2818c87af0f5c1a643a389f215ac26d82d91e3612ea1a9c64d09f21e442b543399d6600f40c643118d723b9434142c986724252061c2c901862512091c26b04ce03ac1a940c38d2e048c06184a5062217943e5906f0c261cac703856b06761bc2188c3010186048c34b86670cee0e8c00d9057059236a42458557136a0aac7ea83110cfe131427186408917030c29986970612048c82b83070036129416486670cee0e8c6d48431136a0aac7ea83110602207c2bb82b70d020b0c2a4848b0c83105c3ec86550d121dbc320481f8a660aac00782d506ba307a33bc67710f91f3642e8ebf0f8318541d647b7820e0482320c6551c76375c3208a8914363f444ca46978cce048c24e467785563f5482b893906021eda2fec58f1685122e34f848a89a3011c025818c8917168442443158d3e0ffa176c53310aa0c5481742c98246030c333801b0bd61c9431283070592183c155886105da07840f681e903de21a442883a306120c0430686810c720a3c73688630b5212741cb86a31f3214a42aa815d098a194c083848b0f821a5c38e86e309a2244448f824f1261134608c8cb30002084c422448b8b1e2332176c01b018617ac164860f0bf2189439281230cce27f46e083290a560e8c20c8309060218343408639107216a424e8529098a271c08b82ed08ea1f02176c71d0ea60bb42c78aad17a616c21d1c123103d0b2600d86310a2618ca091c7cd0246251215ac58f127e220a0efc2d503bd048e16480c30036219c4b980c3059217ac18387cd00360c2423d86390bfa18948468839019e03ac42b88670c6217e407882b50ab20e5c326852b088223e4248848b05860c042688115028a048c33b841712aa163c5498a79155a0e8c534412382460bb671a89910ba6267a091c1230dea0bb47f888d98ce219b451142ed8c82196c1768a2090cf17ac00d8307061211ec3188dc113fa219c326812d0d020e1c24747cd8592030c00d853306c2270442a81fb0d7613cc82f42c98186006c16488d9059225ac315801b0186199c4b9908d0bd61564326853706ce2632164c96b0c56030c333801b13fa37043e6812d05ae1ca402682c88f9b370432689fd0f9a263624784fd094525ce2aa84f292d7030c333801b0a662704220887c928b16842c78aae927b163c49e48578bd60f5419d853710ad24f649e8b8b0ba62c624a1c4fd0a5124fe2e785db139124f62e785d9162d24e6299801b20be0764165831b0022380a082c1051c35248e2f989bc8207193c32684f7020630ba47cc2ab00360b8446cc12d0881221e2d0858f1686133c5bd4883971617544e5487f81720334228462b8b4a199c315858f15cd003e007855c90fb14cc2ad905f0be226c44e3487b8dee14a243cc58f158121de57285d5135120a633687411e2617544c8437798de0dec1bb882917890f5e1eb856090df052c23d486d847209ec61b486580361aec394855889a321942c784d090cb219426a858f161521ae35c863090d308044e7901490cf17ac00d85611e321aea432c58f166d215e00283eb1ade36ca429cf0504d1214600d884f8e521cd466c4441898614dc279442f888210bc067484d954a29dc5428aa714ce2a4473984590a621aa2425ce29020d210622c8f8a89a3133c2688af4907738a44e04839803617bc41ac5810c71030e06188338b36163c5524417882e0bf417f898c905f00b400c81f08a0b117c282468f8b361694347482d8826041426048118996254a3dbc53f0f6d180e2f186030c611ede0fd8b2d1402077a306c309060e11ea007c00f072d11ee2198447019d02ae1ae84690155030e40a87e1003611ec06680bb0866183431b80c30d8511ee23d8667093a0aac40a83610fc2354441687b710221f8400d864d0a7a15bc31b82d5035a3b9c1638581052a1ab2416c8150f6e07f43f0801b088e20ae18480ce8f6f11ec333849d0fc220541b087b6897f0a441cb447b8fc2182c23d446588ca119c1d78963097d209e00c8fa288f71f8440a8f350bde))))) (q (q (q (ReplayFast.packedGroup 6 0x134c16646a389fa1a8a33ac67514c61334492476b8612136c18084f90ad6158c20783af061a00ac0ac4505a0a614123accf9907b600823a0c0830e7f01fc7ec4705810601fc135467589b2132c49545878cea161a37dc2b110890c962998010856b0bcc16c870f00220c940174247848e0ad2378c2f90f720d8a36dc4db12cd1b2602584548d8b06c44cc46bf9dea123a354c1e904991a7e149899486af01841ab84a88d2f09ac75a826c8d1f2bcc20f8b34844308841568e0d1a123ffc0f787ae8cf307dc69d46738bde02e414c877504cd10f6270843d09fa1b744a1465f9096048232ac04d1ee517f63bf865b08121bdc4a145e19eb21dd416543bf8a160efa2e9cfd70be6156c32790790e1516866458a9a8adb1bbc2b641439fd6050a1f8d00307e109d63478274802f009400b454789be3d5a18cc3191c05108e211872489eb137436241a181ee0682179c02b0a8d023632a808c832f0bcc0cb40dd812a03721d4c4dd07510d0615587f08577174c27a41498576052200bc0170681166e26586a88b271354364458f8e0a215a278c6a50ba2322c3d144d3809a3b1223fc361072d11d644682ff114911c644682fd1171106e32882f51cbd0ffe691857a865f0c6c148432d865e0cb446f439d866a14a2193cfc708be11f2168c2a905a10b2618283030d350ad62788a70826b13e436e8f9881e30b0c35d905e80cb0e74061866705ca0b0407880650836030c33382e5073a04d400d85a1103e0ab43a88d091c3641e4382811d02aa1ca44a282c9066e0ffc1ae82b5064d106e2d08758825719f432981070255003e218800e85a70b4c50f439d81e21f82175c8a905f622ea169c2fd12590ad6299907f0762003c207857a844307a409741cd83ae419458040658b4201920a1c4f9094a1a0c30d873c80cb073407881350186006c33382b50e822e3c34b86f10cbe19b403286fb099e37440a18ff10b9a0f442cd809b0e7e115c22c845b0b262d941b0895504e2194c23e83f303d60b2a032c0f1026a0194248859282871bc433680f10d2e197c36388090835019607887bb0d2e04d46e887730d7e1dac391876d0e32197c3338b8f01861164092847f069e09c4110843705ca0b1c08b847100ca050a110c6f10cda03c4363822108350a9612e82a4856b030c09a82b5039a006c33381d90d3e0e7215ac0f10bfa1784169865f0cda0ad417588871fe10bae169866d01e2178432f82b51fe2135412b82ea87ff044c18f84c2873b14cc329831f05ca1c14126431f805a0c7c23b42eb8b1e2c62169c0f10b1e2e2a0e6c475056a03c409a839d05d607344c086790cda36a41ff8ff0839b03c41ce82eb08ea0ad40e684d30bfa135c08c8e2d05a638ea269c1cd073a11d409a8da920ae03c41ff82eb026a38ec414876d168e124438c900b1515073623a82b501e204d4061890b11d619cc33684d70db623cc0eb8b01051607fc0e6812e873b11d415a80f10186134c1ce891b100e26021cec475056a03c4061839d141227dc50a88b50cda046473442b581e204d43cb893d056a07b420c47979b52415c4da439d8cbe03c4269839d0bfa19cc6e881191fe20b4e169876c873b197c07884d308ea04d46d490570f2e37444148ff10eda2d1c322871907391e5e32f80f11052242a2c9c59b16a9153601583ae88eb03c43cb85930e821eec07886970cbe04640788dd119c21db438c846f08ea19147f885cd0d8e15343fe479781e21e5a3ddc59b12051e5e2c984d70e83166c59e469f80361a7a0ecc1ef03b11bee2cd8b748de303c42cd8b848d3f09c41ae87028cf3168437d46738b1e241a2c9c59b12ed161e34f867309b2133457744d381e204d478684d30cba36a42c9837e89a719742c384d3099e135c4b644d3966e134c4ac46738ce619e434f8811108d0ffe37883fe8df7163c4be45e18186178234bc0c30b362832203c4071fb9197632e895b09a62ce232ec4cf09ae25c232dcf2b0efd17862c78a1083cf0d840f3853320ce075a1ffcaf709b2256a18ac2ad06290db62858682812307ac048826c81e303c406186670e8203c42f7801b0d8620ca18ac58104aa1ee2078c65d0bd603c4010865d0bd604d407884431cee39ec0618667003635ec7198f9905ca220c18a8d091c1a0d8c70d43158b1e030c09a80f1092219742f58e7b20d2110c37d88a31cee38cc7cc87d9082e199c172891f0f2e17843dd81ef03d22194015836d13260ca41ff83151f7103c632e85eb01e204d4061866700360b944419009058e41e40f4811d10a10ffe061865b0b1e1a5a078c1350cba17ac834891f0df6030c33382e5093a24fc05b84470b9603c41ff8e0d10f23fe21ffc667093a3c3409a80c3082e3ab424383970652163c1ff493f8bd6006c7c6834d0c663aa41c783890d023d8466c487990f2139a34bc6970bc23fc249ccc6f0ad224c66598c6718ee346a3a5c53107361d2a48fc5eb0872106419d83d517e6398429b83ea91f32a6c2678a768a0b14142818eac9167073c09748a3803618e473b8d7b10c5197637d88328cb7196c32e48838c9e0abc158887d8d76336243cc2ad03de07a470d815710c91fe615d87f88bc31784534487785ea06947b582c687cb141422f83e5202d219e198864a90bb0bec4524857858a0b3408f870290930d64165481586b21c0c16347ed83d2) (q (ReplayFast.packedGroup 6 0x17ac79984ac88cb12b47f584f906a6136c23287cf097a14a4413838f09861572256c0650959291629a82e50f8e0b1402587b6946316144e649d993b22d9c51f814712f128a65148aaa90cf078c5188866948325a40438b06947307dc1cd8087191928c62c28582945f04940fb8248945b14d44428006945712ac24c4a0d941a292450b8b4b055219642af4a0d93462ac45138a0d156928a62c28ab090fb1ca443e4a2380ca2886558858b156d247e30284290c6203e47c644ab8bd641a448f42b996e212ac81d8b7e848f25b454c8a7f126a2a345138aa3048e196415c44af895e1a0a50cc5851719068e0d18b488a9b15344824a158b1625fa508c39b0b162c6a143c1f7024a0a1a506c29300dd28260328a7f163a19643c046bf8efe13f435f49ef8d2206943c143f5804212441fa488983a61e063dd89df05f61e0438f8888937724d417e8a26935b184c8449051045627ba186c4a506191f8e5a587e30552240e332864b88b214bc32548f5935a09ca3cfc6650a5e3fea186c4f909b61e7c18641878dba21140c347d589c217f236cc7d5121d074e0e981348abf29244e98b7f16a22e42057c96d015e25c21dac827080226ea024c5ed00921b6477483b4862f0c5c2af48898e7a23d2438ce05050a1fea39ec93511a6046453f46298efe13f484686110c52426439e474ba0621d2a37dc4e3058e1bec82c48438cb229da195cfe1126a29bc5518a7f065629723fdc60513951f8e4818b2083472d1429881a28b9317242e186171f491f3e26d84f9141104fe44487cf0ff61f8c421813f10e1282636e874494030d4c7f580108f83171c3e085c893ff26a400f43e5863a0f924fcc40106c516f6326877f09fa16f4005848f092215b2296c96d161e2aac4f58ab114de29fc5138a99066214b433182a908b6192a4fac4631c551b46281845f1d5a123c0d286d08c7718ec469497383563ab2000cc6d196e00024b1c78b0ba6018a2a6c8b7117a0aa42a6474b92da268c4f58ab114de29fc513824715322ad433186590e9523d65468f6f14fd219e2a88bd90a5a2e322a6c8b711ce242447a88ed0cc614b422c8866897732bc70044b7886a12da1d0c3a10c610316062846507d23e62232c4f909b61bdc232830d097615344b1467580022eac09d8c56895b25cc4d1893513d629bc5468a270cea2a642568ab48dbb147c36e46ff8cc6116437f463b934624d4537863b14fd1f863f08b5693e7259c2f7818304d927be280830a93bf19c43368a4693b32ddc5b38b57120a200450749d5834a05724e5cecf0d05272643a8cc517c204ec67843cb82722f4218bc31b0795032e3288235062e106c1d6901f01963ab2416c10909b620b24e1c3e9072d26f662d8e29056d26ee2a28d78936732b434144f589ea15146c049af881600bc1de85c30b92185c11b43a39fd60e8a2b1c30909f215ac26d83071e36158a4d6c3fd20a108ee302823b0d050eae27c84db12fa0eaa455c6130a761dfc6bc45df8bbe22aa15dc45b057525ce4b989a286c73ffc4d6836292d7234c4b58934935b032411c87b8839307244e643ff98660ffa1c9c04d072d071672e8393038926ae3e9833302760642177c67b0dea0bbc51349a981b61f7c24f42fb85f6268a4d3cfa9199218c24d2c827069120b625e8f55105922a643d836a8bbf177c2eb88a88bbb1ccc70588608a9f0f7c0508541816e058217dc2fb144d11ae2a785dd17110e9e3b384151e9a1d1c23540c78a82031c1d349a184d6060c33f498d88ae16aa4c0cb3b1696107c57c45dd8bae1774590495da11e099a3ddc7bb166613344ae484196922c7c4208b5a8da3121c368497d89b63bea4bbc6570cb223a24b9c2ff126925ae0d88aa28a9f17642eb8b14803b153c00e48a1855a1c0c063896a8ef7243445088f511f622f448288e70ef622b24b8cf9f0b55092e30a824a92db19bc3388a3a92d7193c1d38702834725745998a3515f2068c59344ab9696285c4c28b71095629223eacb4b142e1f544c243a7874e3b820e4c97f12122d145b582ff0391240e1988b4a9157177c4554823930a2d2c5b88a49121e05cc5bf45df8bb6177c48143bba0420b2a042c08500fe0eec411481590ae07940f588148ae30aac3db87970ae1256e08e811f057e1ca4329495983da174a4aacf5b03da25363279054927f021c564407d80fa2ea23c8c65321021e4249ec77f0812196a495c53b0fad02d605a878c923707a429987d68fb7178c31c47d79aee1f6c01747d38fa61f5c66d490b9f0e1c22483c487204523ce24380da91bf1f7c40848bb8ada1f7a1fac1ad07e9040e2998102841715740fc85390a6e0d6203ec07d041624c245ac1ed00f1228e0c8894f146626e4583821f028e3392443cf5f0c6d092667b8cfd049231622e3c5c50b8e02142054885809a1eda43cc67d0d8518be3178d889097012c70486530d5a14dc0f84847809a1eba033c117057e019a419ce8d055a00422d6cc91194a16b465348299b120cd42fb481181b6007a404c25520c5201e1248bac8ffb2fdc5fe85ad17d9169632685a48edb1db41c1837d18411fc67bc8fa90d051f860928a0e8f77135c26489688f4700142fb45e797aa116432c86650552179a3cbc2c5058e012c6fc45718ae20b823bac2810c391dce26b867105fa16aa3b6cc25070236ba269c88503da) (ReplayFast.packedGroup 6 0xa7440c42358b2e2e420bdc17b167d08ae50c8b86828f1e4416540c7808e0a92051c5971492285c154855e80bb00a4172805d00ca028c0a38821018e408c3b1850b061602e40e186c3054205847c18afa818f0174014806501463b1c063852d028f00a405180210c52051c811860b0a020c2c13f8ddf093d051e02e802900ca028c763808b0e95031e01482e50146017403285eb004220842c7802d0056006443e84a28147017406380a3028e01940714147805213941728da904ae17c47e48146814700a4063805d00ca0b940518821039a215c40a8d0d053a2adc14f8a2681c7038c55b41cd8a7a0c7c329827106ba01e2051c029018e017403282e5014620840a3c58f093a00b40e684a2814700a402e80651f121f6427181471c8629fc051811705f60e644b840cb81962dfa063c05d1445028e1728029138e07bc37d405d80520174763878e80bb23d45c7802900ba028c41082e50a6a12242f282c10b1e031c11a802d00560064310414787ea1e0a02ec2e5005201747638ed10bc6181411d8815045600ac00c824d0b8e0954214405d91ea017424e40c788ca031c2c740a3971e00a417290910bca163c016802b00322194315405d805200842f28b8e805300a402e80a30dfa1844281878505ca0c2c43b81a91f5e1b42051c05d0052028c0dc860b028e3464251414780ba00a405181b92046142c185828511ee01942738967028e289a051c02900ba0b9417487d900ca26ec3dd8a7f014610f451381e7028e134c1018aab04f225a448e898308b60aa433185d1200d09e60df82e512d619e413c414780ca1eec17289d510e2051c49a40a385d2019417289d501460cac51340a385d20174014908d07620194172877f09fa1e0c72b80b70716028c26985ef081e214c3168491003e0d0c039876c881f22cc66b40a380ca275443880a30f8e268c10f8d931a5e323c6ca84a714810e2e5198a4313ae28ec52381f707363612174c0290ff609fc2144147837e25ac6908d411736051c1748b6f1fa226fa0edc1db19ad0cae49a81bf12d634840a38a9885fb41bc0b9c06502e507262c581c884f309e450541739046132c2cb817312f10ae614887c305950a3629d856682e72ddc5b38b3f02e6241213cca0502e622da0f3cb6b12122d144bf817316f9032e2c58b7c815b117c28186fd051a1874377840f20f900a601480ad0c922ada014c0cb0052038e2cb8aaa8053032c05680291b52168c52e40298196038c55a85cf126a20844ef89bb015a017453782b91546107c1958a7f039a079c0ec8659005207a44d1860104f10bc614989a28573032c07180ad00ba27bc82b89d51c0a0a74123c5c91345038e47a80ac81971924056c9451441017602e80cb015a408c3058967035a0c2c2f780b9052e0a14429826907b218d2056c0cb00ba0e2c056905709960bf44c2859712f102b61c5842501c602b4065805d20ae1d7412389df09960ae41788b89142e1f8c5ae42f18b2e11ac17842b990822e1a123c5e90c2611743e540ad884a0e2c065805d015a0ae417e824713090ae602e80cb0716109415c8247a0ae27642eb8246815b415c0564425819601746ee8405061a01740658ddd080a415c1c584cb095e165c5b8898516962e4459081470849132e5248597147d12be02e89d5019610142528ddd0762415c1c58b8712f22d9c58a8147073638dc48287e119cd12b625689690996253a256c4d9099a2c1a22ec4af0cfd104e256895108ba254a202cddd0a7617a430990510f963ccc02c84ec8717032c02e80650a7617a430985c503aa09ca178c0e3167e25e45ab890502320b3a128c64f080905ae27486d90b2e2cfc4bc8a0f16ae304c48240cb80ba032c811860b10e242640d683fd11ee1c94185827f02d61d8c40d8d19101618dc2bb857b07c20c741c5864d0e120a54209416ba04606b4185827f07fa182c6ef881a819701742f3864901962adc58e89df01c6105c3e78a7f0526196449a89eb144e2a3455a867b0552087c22c86e70dea0bc4128816b0ee5192647a80648bcf179c02e45c9852624d45138ab50b922a622f3c8f500ca2c7453f865911120c343c0429f93462ad4149829e8b93087c0a38d2c819723d402e40af9f122d145a585fb03450176057806513d6032c05780651376134c02e849889a70b94269420384061e4c83643e3941e1614509405d811a2aac338813f055229fc2c2897f00ba2d62057c0cb0c4a11945c740ad92da02344128921147628dc51f8a3d146a292427585d702d202bc1f18165015912b622d845912bd12665218585147d08ae32787fb04561cda232c1ed0f150b364b38b8e827f04fc4fd8661142504fe331866516b1032e065813f00ca28a209fc465019619245c740cb88ca032c09f81e103de095c166806514562832166d091114104fe2f8864f0ab5032e23280cb027e078416684ad0932426444144ad80ca2832166c13f08ca0ac4157864f0bca17243978558827f032c3c5813f022e179a09fc2e50599032e232841b0196019409f8a091106127a065c0cb03de119415882af0c9e179431085c88197119420d84ad0c9e17940658006949b162c5a245e780ca277c55189eb15622a345138a7f0bce2ad2522c1e910f91f3e03289a28f8f019455a462190ca3d8a232c49d08ca12f6172862088cb095c3e38a4508ca))) (q (q (ReplayFast.packedGroup 6 0x17fc3b541cb80b6072c6d4849e839700a40e289c680b712744e380290556072c02d81eb1bba127c5c787c50bde0fa4430834b1325016e014805b040208741378562843b271c0e58295105e11a4048420180b600a44e381cb052a20bc048876b08d1016e0e580910c9a016c39b8b8e8397271c01482ab1eb6095c0e2417f8c9a0aac15b82890401059674f81ca812305940bf8029093a0c2424f80910556194c6ee8437043a14ec80784a505960a540f88159008e397c6e68004843b377401482ab05961e24417828482cb12740488029138e05940e281cd81c6259c28c9022838b3cec061863a82cb00a44e38e09093a0aac3298353061202440e281650f8a0fa441c41cb9d3609a20e2c82f0a8a08ec5c740e38186038a0cac31b057105fe24e849f012205fc6ee833d1d62271a0bfc02905560c6c04882b882f302dc81e417190fe361a0b2c091171d041601a89ce8123127401482ab0ca614d47ea80910ed6158c255849e812300a415586530a6e3f544e385550aa6127c04883e91e6a1ae44c940918052271c15586530aa60c1c24f81ef0612057429b85351eb63f5402d829d01223a7c74a81c51bf60a0c1d980bb0c3a030c55b8ab5039a188c1788cd1032a0594635409180520aac4e386530aa6155424f81ef0612057429c8fd5058e16346c481150bba0e5a02dc029060200a415582cb039e335c01482ab00b63d6c1658255093a10142148b8e80b700a418089c7039e3882014c05b005202441568e8d06c6041417c824d05ca05fc0b881ed102a259c2108b8e82e300a404882ad020a09341b182f902fe0b9408e805b20a63a34425864d08c212240b880631ed2092c2908b8e82e300a408282e51d1a016c1b18091023a0ab4126884b09120c0c17c8179060a13f424884b700f10416082809100523a3402d822906c6047c1168391055a39f41ac8733091e13f4251831b210214dc2108305049a096c5c7847b1325024602d8029055a05c422f850301220be40ab82ad1d1a0b945e38e0d1a12123c39986ac82e300a4156817101230d8c014821d045208c402d8e8d03960c1484685ef0b02033c04882e51c1a07b4361865e839700a41b18e7d043a08b40ea81cb00b63a341728e0d03da07ac1c88b8f0e5a1a04215807885d312342be41478a6a051a15ac653046b14d45c7421d80520ab408282f905ca3834684804b0f5d041602d802905ca0ab47468e0d1a12012c0e7839108aa194c42585350209072e0e5805b00523a3415682e50f2e134c7068d0903ca07ac1c887af02421afc7a889f48397072c02d802909fa0ab426d845f0922194c25e85330819072e01482ad039605c63788170839700a402d82ad1d1a1dfc4a3865305ca122425e4195832a162c590808713a5065658d80871399016e01482ad1d1a016c0e5824d02aa137c17c81d1073e004416c81950e1e170434582b4839712740148e8d043a0c340f5805b03ca0b640e582ad0db613e44be847d171d0886750826b012e0a8a10ec1cb00520ab425e42038d82049a0e6ca151309072e0e5830d03da00a41728220839700a418681ef03d2016c74683ab093905ee1788ab682d70a74384405b893a05ac01482ad00b6093474681cb011605ea0e5c02900b6138c0b582ad049a3a3410181cb03ca3adc6e4802f039a2e3a101c02900b605ac156824d1d1a05ee417836306b2380c704416b80520ab402d824d03da05ac2f5891f026d05ae01482ad00b641e41018e8d06c604741ac872902d6127402d80210bca288a051c65913022e8a02dc05b014617d46ed849c82d70c7c32940a3814600a4156836306561bc2051c05b04ae127202dc029055a3a3402d80a306c61bc4114816b12ce408c18282e909cd05ae01482ad06c61bc4051830d0096016c2bc80650e420c5c0ea821d095a1edc090852b1f12045c0bd86df02d61a0a0bdc57b0bf205ec237871d0ea616c411a8b86862f17cc0f68533020e0c5a1b1c17100510cae364830d8ea200a2174c5ef0d020e12166c2a310a50b063c58b8e855319645d08b49166628445a542a5855a0be43dc80a884eb036c1cb801e83a729bc55a839b1531016e01482ad1d1a0b947068d090de2074c02d81ed0452096c12a8639060a11ec13a405b80520b9470682ad1a121bc40e7804b08aa0d8c2f586051772016c1e4863083a700a41728e0d014604fe0f68b8e814700a41728e0d055a342437881cf009611541b185350f6d01766fd8818805304fc02e802903a6279c1d284ef1f9e3b1c4f782e5102a163c046806514fe028c55542859c123bc20e9c13f00ba074c24e4153873e4162072c4df02a60392115c6170c2a033a101c2af0d5104fe02e8029027e08ac142820309390a86154833112050a7e0f281eb057a0042101c13f0456017418682030052017426f82cd027d08ae014805d0bd22da2101c02900ba137c721813f80ba00a409f82030a0641441424203827e0174115820284f3199470f422b91ea04fa101c30d093904fe014805d040609e414f82a113be0a1458784990a9a08ac1f1813f05520a945c1858316b2192c5a242a58b0a07dc298808d167e2d5c3f084590dd50a8614f802900ba1b5c5c7429f8052017426f867f0406179424e828593ce140c1f242798052017426f80651ed22e3c2f28b68840701744f782e5040604d424f84430506) (ReplayFast.packedGroup 6 0x1afc28182fc8207004c0058049012211cc056c0290462002a048c5330f6e22140f7905e8093002c01482d51c81002e02d8013015a002c01482ab0212002c02481eb0026016c01482ab02060d840488d810a063f3c3f7409180b6004c08183610052012400581e503d607b4139809105f9040e02488b5001502461558421061213f418384a51bba103c3b5809100fe02cc15181bb059a3fb4294849102a1012602d8013009202b60dc860b0856128a024c00b00b6004c0248295005202b41a08103020f117c28182d70e59040e1398172815b012402d801304e6002c686829500520c240ac86910451012601482ab0016004c02d81ef0036246a005c01300b600a4005812f015a0c24183908d0372408c30589670a0602bc273853b09fe3a8402486d4815b00a40058ee7138e004c02d8273020602b422f8503024502b6014805b0026002c4e380ad04e6040c083807882070874773812f05560c1c2078e790d7e0e44022826b04ca19f43a68d871285002e009805b0016182c215805b0372128a005c9c70802004c02d802904e608f4081845f0a063b9c00581239cf21cb2081c1030c9a016c00980ad04e6271c200823d0016068c083c36105f9002e014801300b60aac35f800b1dcd040e4e3801300b6262c0d140af85d22d3a056c0130a66271c442905e8027004c7248013138e100460e401380520aac057810900b602b48468029060e0c240578103080208fc00985ef04d608b4024c07f0b01004e0578401104e040c01480ad00b6012432f8545002600fc0268b4f020e128c3068cde820f016c01480ad06120c1c84680af0206012432f8013019e013401f8401104e15141558449092227fa024c0af020602b42f58107083238e425188270091041e05788270206016c01480ad06123dac84683af020e3fe47e084e6820f209c02d865513f9040e31280ad815a04fc5c780ad020602bc02d8107094610642f9840119ae048a0d1c29d028f408438440ad815e00a415580ad02130b0c3cb82e0815b2e3c081805b015a02bc081805b020e128c20c87d9136a01940e48822820f12443ea85fd1aca19f42b04103815e28b45c740af80b600a415580af1eb60b2c0f581e5020e040c4b3814713ea068c6c084f50211068e251908d0612139c21c8838828f0b747688785012300bc048874e820f02bc01482ab059607ac7ad805b0efe041c4b385ef0c0a103c0b28029055612440a38523003e3b0c39980da820f00a4720805b05560b2c7ad81eb00520aac248827d003e3b0c083865b127a1bbc06d4107892217a42de8d89135102be0148103138e016c1558107105e051c312828508be030c0574147a11a1dfc248827d003e3e141b3880d01b5041e4e38103005217ac0838e39038902be55580af144d041e08380288207040c5c741098a061bf41848a0302b2425a081c02900b60aac08180ad0052271c083c05b0036110404884f2820742440a340c583de00a415584fd09223bac395865b01821bbc69f84408123145c184815c80b700a4180805b00520aac04880c500960b0c09087b70f2e008c08481031d620f0c27b40c580520aac729849d0122041c0d185ef00b6024441380290f8a0aac1848131020e09bc0628e030ca60c1c27f88ab075a3dac57880a5104e0a44811860b018a127c1f4851f1bbe3b6c032877b15562ad445187ab027a0ccc3fe81e31371068e30590230a3619fa083c0290122016c155830904de03143e28307020e0ed4768842904760a640674107812200a402d82ab04de03144138e030ca614d41158ff90a5617ac06285870a321a0c2b085f9065201948188721156a068c236871d0ea6074c2d740e381b6025e28e85248123016c0148091012e012c3db853301c5025e048805b00520aac083809703fa08d461982470bea0882123c49d012e041c048805b00520c247b58247061207f420088270ad63fac72f86a7093e15bc2b987f3066a0e4a123c05b00520c247b581070556024411a8097186608a211ac8270a760ea46bc4097820e00a4048805b080209cc66b82350bea3a841358097060e0a8a11ac49d012200a402d8309020e3dac2708307080209cc66b82291fd613e41ce805b0efa05aa114c29d00ca08a2118c2d51dcd041e01482ab1ca6041a02cc53b00b2194a083c0290122016c1558273093a209c3b58e031faa038a048c05b00520aac048804b058604843cb810909ed0246014809100b6041c24e82ab0ac6376c2f883b4820f0244014805b104e0aac1d48e0305690246014809100b60aac083822b093908b613382650be6011432f422b88021dac66b83b50be6048a083c029043a016c41382ab0bd21274184867f1e6614647018683176608ac13380eb04d5024602d822d020e26d420b8827022e12744168090820f016c1168235020d08b65c7805b104e04840268007136a00a420b8117093a1dac0484229848e2ada048c7d90b0e01944b88090843b020c03f80b3017e0f1a003d0910986001a100c025004e15120f3c01b0e51016e014830100b50736011802708d1072e2f8855a815f16140f34091815e2d2202dc05b0939016682880591fe5016e02d8029055602447ad81cc812300a418389c70122072c41782950402127c23484371f3238cc74a8e4105aa030c39e878c8403271c0e58295105e016c048802908d2)) (q (ReplayFast.packedGroup 6 0x271c22082251cb600964c5807880471274007c029060200a415580251bba01740f581e514020094005802100ba138c75b8ddd001e004c2528029060e0c2415586cf11ca008c01380b31dde1df415c82c3006a124400f81510ed900d62348c5b006a147c341405d801600940458013094a00a4183830909c60aac165821d023a047c2ba86cf1f320c9c218849e804b003c00984a500520c1c184800b00ba01bc14a80250102058419a8142804b138c1cf8e2703e20094067406f8052002c010801305560b14165811d023e01bc7f58225015901be014800b06120aac165811d0026003c02e84a5060e3414713801b019d017601084e300ba024441782950bee408c0dc84f908d234141cf8eb080bb008427182ab058a0b2c08f805d0bee408c16a863f0a7e0fcc29e807f0a3e1c1a02ec3070a76184c02c86530efe15ac2d98236801f004c252800b0042138c01482ab20f214cc2f9842304ae04ac02e81e90aae0484161806f001e1f940598dfb0922113c3ef80db0109003e7ea83070612316c007849e80df3fac192400f8a660734055800e80bb002c01085e5005217cc7028257055641e4009853302563f5416282cb0b6a0174078905f1fd60c6416a81d680bb002c01482ab0596045c01085e50be6381400985330b6a095c83c812b1faa115c2e684e3093e0c9c3f287d9106e019417d85ab10b5004e014830100ba004c0058ec7171d017600987870015004e009808d0052002c155806f060e3edc061811d05860b8462d8309211a017405081e512ce335c0c18fed0b0208044f840a18186002c01482ab00ba02341838fb70586047462d82e1023e1214758405d805202341838fb701860b0c005811f023a07b405080b31b160172061c02900160234009806f018a032c061883b0939030e014800b011a004c03780c5060e042433e84df0186079466b849d0612423468281230b02200c067412380fe02cc42c40c38016042426f867d019600a4046801300de031418382ab105e0a1415c84690612030c251847b0906264a085ce9f1d6601aa084c0cb0052002c046801300de03141558967018220bc08482848197002c014808d002601bc062830703da3fe42f584df0ec2032c011830902162704096908d0aaa145c06781450302048c13e8e9b0b95048e29585eb094611ec31885f900ca048c4d58a6e824723b447d88e705762432085c029001602340378013018a1272065c00b00de3fe426f808d03da00a400980c5019602f406140cb80520234037800b03d20aac83c884e818b0c1c7db82ab09c60c240458ff9105e0a5414280c5023e0b0c0f889bd004a1a8a062c4e31dde054c06084b5087d01be0378b8e81470584793406f811a00a4005806f023a006c050c2c303d207b415584411096316c0cc812280df00a404681ed018a004c00582ab20f20784050867d098a137c06581311382145c096814502fa01bc6fd80f30146019417d40a38fb226d414e806502f6028c1778c17134501be032829d02f6272448488ad117a243c037890c819700a40098309001602340f681e9055641e406187290e6a1562061c07f0166070c03540a1801600a404681ed018a004c14e81e9055641e40a981210296042c01582f306720ecc06580a101d2030c0bd89c911a5032e4c487d9136a0a740c681af01860bec0bd82a901962adc21d8a6e82631274062c08d03d207b40058029055641e427180210612154c329812b02420b0c0628123826205fa090c0c11dde0122009c0290602023400580131d8e3da430284df0d0610a47d384b28027002c014808d00262e3a060c15307be011c2a7401381220aac83c81ed03d214d484880130022194c015811d022638841848f2709ca1f32048c2ab00421e242f485e5052a024408f82c31cb63ac4170848518b5024618484e31dde054c68284f90ad6185c35b408d80520c04005802905560b2c04680c101220c1c4f9881d12ce17bc4d0829909be335c0ed85b3211a20aa048c091171d0306046800b00520aac165811f023a17a40608ec7103a18145b4840b0207170c329832313650306005808d0bd2008401482ab0596047c08e821d081603046c0849c8183002c01482ab0596047408f808d043a102c2f48021093a0b743a7822f09521f02048c08d0ba6002a046c00b012203040818ec70242048c58789df05f602345554123801600a415582cb023e04746e088210e510486060806482072e3c014809100160aac16582c50206137c6ec895b0213117c24e41038052002c15582cb023e04740f381cb00520aac0488989018226d432984570fb20b2c08b806505f616ac5268b4a8183002c1608ec71ed2137c11d409180360244005802905560b2c0608ec7065e138c18387c506120474351843f0aea218427c81610312127c74f89c2818302445c740ad8ad600442db81de8123002c010802905560b2c3c385eb0bca0244248865b136203041054091803600a400580210bd6179415582cb023a0c1c08f8e05058a0b5481b83a312b61ca418c855c811b1c9c04687670e8e219c51840598a7605b402c405b9faa3ac2009c5e5002501263948010802742444d7400b80520c0401482ab0026002c02d82d50092040c2f782c503d6048401186c280b700a4155805b0026040c05681eb00920b0c04887b7024215c43cb864d1a7e) (ReplayFast.packedGroup 6 0x126c02982bd0016016c252840280b7126c02982bd04fa0784042800b0b4a194c704853d0a76016c00f8e37094a036c07880c30a3a1a0c7558105013e384418282c9066a20a4076835303d609440a280b50152104c4488899065a225c35e889c813f007c06d8d890a46147428787451d5a0edc1ed818f01521ed461c85990f19016e3058e4d0af5014e042800b00b6014c13882ca80b7002c04280e3093602fc13880e1010a02fc00582af020e016c14e890a80b7002c04280e3003e02fc08380f91eb20ac424d865104e2381c33b811102660abc6ee84a500b6335c1b2801912ba19f43a2851d0212099404f80b9021707fc384410984c239ac03e8109113e165444c410993561f42083cf590c16408c1fe83e081f33d6436e849a81e31bdc29380ef8806036a071c1f905da005c0ff828b019a3c4434340e186861ea4788820909c221ea062c69f151502fe04282ca81570ff4341408580160afc042811d0936008427180e103aa02fc329831f1c06050c2b584f90a4e182c3d887450eb202aa061c0c5018502fe32683f3017e1bb2070c0dd00360fca06ec653063e40ba055c8451a3a06dc0d08eac810b0b0c00580ab134a408409788270936007c04280c31215032e6ad837b17c5030e050836501b6030c6c440858936209c4d29021018a021428e9022810b221c04240c58c5e036c1b28f5f019a205a055c2c30156417a061c29d1b0e03e406540a1819a3a0a005c01b00160af4061800d1f3a0cfc13e849b01c2007a04bc62d0a2501c61de8ef68017126c00680c300163b1c05080c50042022c038836b1f52332472740718686038a005c0c5001a03c47ac800b00e603cc07780531d3e3dfc0388015016e056400085910b3a25d2005c49b01ba0314061800d04de0d0c005867f012e036c7bc88a8801719f4291800b01b5037606280c301ba126c06185ef12ce00346ee83430a46269c06d40f18936030c062800d134a209c1b4902101c3036c28e85251b1103762f78e9f00e60a6413640d78042149c06b82631e0d035e01085271e0e0f6c71740c989f603246f840cb819a0542050d0211d3e01cc0508f59059602dc07784df11c10316006801e81870034060c01f015f168c2c8859d170102b63798d8c8157359412b849a801b081400640a19d3e05040394069817202dc185400d80d21cac04c800d0936147429186831ff2102405040698132003424d851d0a461a0c72180690e12155c6c44099a04209f47bf81f8801b003424d8099058615844fe85f302d502663f880db0e5616340fc81ef03d207b415e82570132008427190590bd6154c14e8011208e292c45f89ab06a202a64e4878d1872086c10881391799026604c8f3b208e02a445888db11aa235c453888f14722372054c9ab13da24dc55c8ac1050e2aea006c00d093501366668be7027633d2006c58d0fe2013405586dd026a095c5948e1d1a0a00343c580ad19ae02a42f58fb5069a370473b80210bf239d46bd852b1d5a13a4057807d122e223c4a0893b145e244a057c377082616444b2897b0b36252a054c257015e013615f804d015102be5948e1d001a05ac056c94d1eb502ae12c82ad0153095c77540a7822a150a051c4d71c3d002e664836b1f52002a050cf2b0d0500060008c6f06e2026e06b8d2901ae31cc65e409986a6106c0084093808e3bfa048ce710e72360a046caa1099e29f203cc65700f102163d3834301b501e61d386430c8a3eb42a84061a09e0182037c4d514e9019627280991969018653984c714e901760d8892680b715e44d640358cb2191a014c66f02d1009605e87ec804702a40ae40139d1a0c52007c64f0a6e14e4424400b9ade18d2003c0290602003c005800709ca3764005800709ca3b1c00980290556008c04d8025023a047c23e805b06ae01842548035031209ec15183270a81016e08e82ab03ca0d6439a883d10bd00d604d84e506ae0184254818904f6361c5ed80a709720c62012c0070016008c04d85f509ca003c4e38f71031607940ce81c30172037407a811320263b7c07040238016001c763802900260aac0118421006a016c08f83f306b211f40fd805d0882009202ec029002607ec3ee868d0aed016e0118035002600a4005800709ca003c72081070612028a003c00700261904003800f0016016c0418dd90cfa1cfa02dc0230026002c02d83f30052001c82b82ab08420d640fd802480b7008c014800b0556004c00389c703d607943eb800f084200bc231812d0e5a142428b814b1256415c15c84a3090e0ffc02d83971d3e3a6c74a8fed0e0d016e0b88de308a21fd40498fec800f002c00380e50046002c26f800f002600a4155832708be140c08f872d05ae3902003c00700520aac41080130106016403240078026002c01482ab0046108401a80072046182c02d83f306b207ec057405b8026008c01a80070016271c43c80c0806b00a4009800b0556005408e846300b6271a003c02900260aac0118421001600d41f9835903f600940fd82ab0842130c0eb85b51362001c7024035801e00a400982ab004610840058e41138e11043e1841d1a0a0eb4146803506da042c18382d5019e15dc1128047030a03dc02e40358026008c014800b138e110415584211a0a1f0c30d8035008e06140cf87110082004c02ec47f00f100d600980230052)))) (q (q (q (ReplayFast.packedGroup 6 0x66c1fc817f1a960f346a1413b94c2264409f8873048a35146a4847919dd04d663f8c850772320a07dc5ef092a1a9446780fb16a627145888087027d03ee53d899f14d605dc54440cb830224b2051c007060601c40028589010200ac2f78f23004603cc17182db0a0e055c0b0882f075e125c0308495178e0af4161834f013e0e3481184e901f6028c0658895111609e444940a3a04613a430584970b12125409a88cf0b5a1f2446188c50cca028a09ac9ab027604b60d88a6481f7408c274849501f604b44d58a5f13b6304c530412d9186232c19888c081f7032c44c889306622242065c9ab124900ae003849501e60af436181428047001c24b858913aa0c140ad802b004619fc83483eb09cd008e2f585ef0045001600380f305c62f1c15e800b04fa05ec84687a10926032c2c480db0c7a007c00284e71ff1032e04089d506060c14217815b1baa139c00a89671ff23ac2038c0cb01f60c1400383031d1a10bc07982bd086a0b8c17c81d102fa002c2c48fff00e217bc4b38135025903ee07982bd060a001c18182e31d1a0be40e8817d0016423434d827d01f616242cf417d800e162423d886d00b2259a065c0f3057a001c17180cb092a05f404f83890c161ef44e5417d800e03cc17180cb02fa0a0c02080691a7905fe0bf8354830f16840c0c585125d05fe1e083b919320844646417d800e03cc17180cb01c20af4161839702fa001c06580f305c6038424b82c30036025c0bf85a1119627240c3818112ad061e49681190f7d05fe00380f30586032c17180e10872162400d8097092e018424a81e102fe27240c381810312287448c896112de252433882a083132494198813b1d1e086c48a812517a104ee6798be30276331a0c3c9270303086c5d4417f8872233c23888c10b26230a065c0f3057a001c171800b04fa124c0bd817f01e60af4161800705c603840be859d0b42032a0bec5eb03d207bc0be417f800e03cc15e82c305c6007c2f581e903de03840bec55901f221420bdc00701e60b8c005908d0e66241c1b341758bde0a5c308863282e71d541d7416d892a168c45f41698b0a23f2080c5ef0d0605544b3867d0201016633e847b20d220d201bc27303aa0162019c033006d00d6336803480531324014415f834e057a0b0c1ef1489057617184970926002a0aac681035a3e3c3194151979e085c1088bcb0f362f32093c495024e1062081c5350c0a040a0a6c21f1a05050e04f8992828334645f9828100d20a6a093c33b1b5210e40934037806e00ec5d84109880e1142078c109000e124c078413f990e320423c8c56826f084c10c88691ad904d634085150c6504ce11c9035186904c617f8087127e05d436686e4825b425c27341298a66156478885ba824f0d3474d85eb19b2264c19080e682471b0c102412189a23ac2084c497000d0236092891480df003c6e04061824201bc0848061011a17b45b4412180de04243c3859711f1044e7258006822305541569073106501be6d3806f14c9042678684c502123a9c1bf41098212165c32e41099e1a131476640f5844603d4384408381062342083c0cd119904163d982c3015103e6326864f022903de3ef809e81eb02843ba40f181e2001a079c66b000d03c6725800b0cd503be554829313350396072821b0422301a072cc1b042635f2071c5970b41033649781b11539020e49981b1154101b601c875e80973d641658271009601961c6806900e5012e165864f1eb20abc138804b0aee182c02d87088097081c055402592ee230c46588af11822314467812708b21e7a00cc01b0e0500363988edb0c7100260e78009001a17b421c806508aa0f5429a886c801b009422a8041009e006400481cf001a110c43686030bc61244073400d804a11540258047019a151c00480e3046600642f18041009e020c0728495001a1c34073806d08f5039e435839681cb009406680e501de0acc11984550082013c0048e330de61ad4223849d072e039c31b40ef819a0acc07185e30466009422a804b008e151c02780190012020c0c2800d029a1c3423d89930c621ae4073c9470fbd0396172802508aa012c68480cc804b17ac01080090106038c395833701ce38bc223843301ca08cc23d86b50049039607380090106073c071872b0d762a5407283c881cf038c00485eb0106073c39583371eea18c43038639018e16a41ac818481c7018c68640098012001a006c5e30b7e0e82004c083001217ac0668ec7026e14d439582271ea63ecc7b183450e1a0ab4840800d0cd503360e782371f4e343430485e30c65032e065837307022f92004c455008e012c06680e7001202e47918fa50fb603d40714009839e002407782371a1a18241fd40ef8fb6018a073c4e31ed23862066c4550096011c07380cd1e0e06dc6f140cd8012073c07782371a1a03342f1812881df018c76385e313c1039e22a804b008e02e407b8fa501c70bdc0c240e1835225ca06ec0f301ce001206bc5b31c11030e452829311a1027e3998310810b3a3c477405b9f1e014e13f80b70545002e172800b010a014c299809f01c5014e04280530016016c13e82bd1f3a126c06b801f094a03ba05fc25f0539016e042805305960ac47ac849b09c6061a029c2e50016014c04f853300b5027e15e831301ba16943cd80cd0805016e02982bd1f3a) (ReplayFast.packedGroup 6 0x8400682cb05ea006431c8e771b1635ec43187ab00fa061a00cc00505060e3c0288019004e025c384400d8042001c2c4800909ba004433e8133004603cc1718495040a05740df8005057e3d140068827065e039c04b87b2808b001c24a8009004200440028303055a0c147468f59054a027c23d800d104e0b6c25f4023801200840088005000e03cc171800b00460ab47ac82a502f639e43d04023800e03cc171867d004605547564023800e03cc17182050012001405b8d7b00e61c22004c0070b12004400280f305c617bc4b387050202183c30880230b020c14004812f0d2d00262f78007000a1c143618589004200440048045025e209c2a287b6801300440038967000a162407985ef0e0a0b8c01086c302021844011829910263a7c3078581060a03840cf809702461eac00488cd007b16142c885a1092e007a004c009003e125c2d085850199008e2f7863904da099c5b685e08043004400285eb00420f5c01080050bd61c1438d860f12ce370429c85611786004414c858110260c1434b4021800e03cc00285eb0ac21dc41718af1040a370429c864f0a56004407881bf178604cc010828f1b1635ec38d86cb0bf203ac01180e11d5a1ea43d586a5007a22e445285d5043e16c43ab86e7049e08347f2403d8f56033401e820d0ad2084c5fa403d804a00c63628910804b092409e8bff100e2faa011cf59108e0be2010c00701e60b8c00285eb0ac22bc410287710e110046008801b004100460788011000a001c07982e30cfa178c0318023004a0b2c016c0690ef100ae32b8842804b0044763803d01e203cc15f82b1208a0f7c0c6814f1d65008e002801100261c2400380f305c61aac1024013800e03cc17180128043008400380f305c6048c00280230f6618e2011c00505963d645b48011012e35ec73b8f83016239d40c24021800e03cc1718123004200440028589001a018c38480139af63e3a008cec7000a03cc2f789670e0a2da40378011057e060c19789a113e6025c76d829901e60afc00285ef0e0a001c36185890c621b2c18286d503b600b40ee8e0301ee12544084011800e00142f7870500de03cc17181230d862da4763817501163d6416587fb13960a9c15782b1032e19cc2fc86971cca099c6e38e9f012e00441b784950026411c30f86670f5612ec01185110eca29d4012802b0e261be4018839b036a04dc2d38a0703ee3022018cb730b0a2de2015cb0b0b0a2c22012cb5f0b0a2d82011c84d0b0a29a45568a93036a29e2009c4950fb20092008c00701e6371c17180050016007c1df8011041e00c2008c3430f56002625d838306fa0f2c5e04005800e03cc17182c3000a3b1c84d8013001642342498011012e11343bb80ed031a061433e80091eee09a2004c01100260014763800701e60b8c0058493211a11340768777048614141618009004620bc14a86d31da601aa011c005000e03cc161801100263b1c171800b0926423422680ed0eee063433e8505057a040c03180688023001c00280f305c6004c00584930a0a0af40bd827d00220b0c763805701b6031c45f801f0bd607b40818dab00c603844d58a4a8027004400380f30586001484d8ec7057a0b8c2c484970026008c015867d0bde018c4178153034a3ab425082850242182c27d86368047001c24b80051d8e03cc16184471b8e008c33e85ef0915008e002800716d2162476380130046233c46188c7119606d4460403182d223fa011c447000e03cc16180052136025c1718123092e371c1ca84951c6e0412009c00701e60b8c24a8e3700220b0c002909b0bd6156438d81610056184443780f88023001476380f3057a001c171831b00b212542c48497071e1f0c7da85eb03da0d343078b6900c635ec3d6400581e60af400382e3000a0c6c0088ecd07a6004c0058f8503da0d342aa8d8b0f21004e00380f3000a004476684dd079e0f4c2f68ddb037e018408783b70046013c15e831b06520b0c0f082e30c3e0dbc24a858917e6049c1c38d1920d239dc71b80d71cd62024305805503e201ec14282410532004c22b81cd019e27543ec818f035a017403a80710062013404d8c6f1262109c13b87131a8e3524677870112720d6a026c49506de187c02688cf1172226444a888b1126226c29786fe809b01c433a808f0d421c54213804c80bb162403085a10d4a13c429785510e921c7c2368a7500ba230a038c07101be03645d5407197ce034c64240319cfe01c45f38031190901d603a83ef1ab901d66af83f71ac101c673f87691909004602782bd0636016424b838f0f8607b40f485551ff219f431c84e71b16004202cc04f0689008e00280f3057a0c6c03f80231e0a3cec05c80b712ce07b402c8f8480470f74766400580460014038868907b23b32038c023000a3a7c730807f00ae2fcc01585ef1e75015e07982bd02f6036c1a6801e804703c40df4005800e03cc1718071010200140118447034a11ec36583030e36040414a8158804701c40d280710102001401585ef0bd60a540ac80710102001401585ef000e008c28384970b12125407982e3178e0b0c0f082e7060639340ab82db019e0584068882f1e460ebc051839700823a6c37081f100ea2e9c0e380cb01f6015c2d080870fa6064409c80850406230a043c12d0b0a238a02bc13b032204d402b8d63010e)) (q (ReplayFast.packedGroup 6 0xe2472a803f0002067c06481c31c2a0344074878d0f6a00cc044869d0d62046c4d589d100422c142758afe8043165c4e88b0309d62bf2008c00701e6044c15e800b092a000c04f803707120d7c16180010022007c0318015033e1eb47568b6909be265c0e087a2803f03cc000829d1caa004a008c00701e60af40058495013e000414a829d06ba395403f804708fa11a40088013837e004a008c047052a03cc72a807f0a92044c15e8037058600045b484df0bee411404a814f0ffd000e00380f30002000c14e800b072e008408984951c6e3954161836f020a1e3461c80c3002238bc3da80b50066035400f8bcf01fe064c0d9401f95b61a4c357811b01fe017a008c0f30002008414e8e5505860044023809d07b63792008cc3906ea0042001c00701e6002c1cb80211caa0b0c08984951c6e0dbc0008241003e009402285f51bee0f6401387410005009e02a802701c9011600380f30226002c24a8e3705860e5c010801f004a090402a8e5506de00040b880e5004e03b4084402798721e343da80b5006601dc34a875b179e306460086990d6603fc18781f50d09009600089c90036000e28980530005007e0058397003e00860cf8de2803f0a3c0798e55000e044c00584951c6e0004082801791a2165c465400b81e6044c000800b002e0a3c01082bd1caa09f445d8025003e3e7413a844b015a009c6f38050804f3954147800101860a547328104804b044c079800b00420af445d827d1caa005c00081ed008a009414780db089602b43c380051871009652d8293131d008600b828f022603cc01082bf0096081401280990e11009608980f300420afc025800101810086026801f0042005c14783bb01e6044c38480250409008600b828f022603cc00582ad1eb239f445d87a100421e2c4b189f9104e390c440892307ba3ef2010cf592042044c079800b055a22ec1818017051e000400f83ed01b601642254017822603cc0058001002e008401382ad06063d6445d902100ae09d422583e700b31a2c097810a804f008400b811301e6002c00080270ada22ec2ae82bf003e012c05740278226000402b801f004e09c405740578042013600b811300020264440905f053a0814384402780420eec00f8021002e044c079800b000209d401387f71d5a12046fa80b90dda1eca010c017022603cc0058001057a395413e804d003e22ec13a80210fee02b41f38ead1bea03b461c8015010616542d04021809a007c079827d1caa005c000802080a330e42d18082809b03cc13e8e55057a0b0c00b81130016001c0008f5b03d21cac14e804d1ffe018c5e381bf139230e40b68082809b03cc00082bd05863d6c14e801704fa044c00580e1009a19342b6848f0a160c2c05c8dc71bea272406d88be809b42643c84017822603cc0058017057a3e74022c5550f22194c05e8e8d09023ab200bc11301e6002c00b82050ee20004022831b05963ef41f687870f1606fc07a87ab01061a942fd8106808b044c079800b002e08143b880010c9e0304000905502d5005e00380170ada1f7c2418313057e012a00bc2710842011442a8fd51caa005c23b40459f0a0d24025403f807e00045508597153500fe00381131192278c022866b0a661e7430d806114ea00fc0f9879b03fe417c02580170802019c24a89630e2e2a0c50e86e9024a1994168403f808a14cc003866b022600fc42a804d001602643ef82bd0e110136003804510aa0004550905713320a4c3ce86190cd6059c29988c9101e044c01f84951b5207641c6838706ba0e2409487091c6e29940b9870309860b0c4d5812b01262722022c0011542162c54e403f800241740898001040a0a740f68a9d053a2a84440878b0ee22a7c2fd80f4805b1dc401681f903de01a46fd4015857a0b0c00382e3000206342b283750012061426f8195002a052c01e803f04ea121c20887ac807f112c24a810c807b09f46fd849502f100c6000805a804b001c171804b057e00041b7800b07da1074013870920ee01a422f84530049009e1b7800705c6000402983e711e63ab2012c64d000e0c7c701849511bd008606d844b015a0f9c3458013987200460718082801b067c7594009831a06142b284df037900160418293004500060108011000a001c07982e30b12057400481bf00c20004811860b009604bc0d58f87035a045c15f8fdf104e15ec2bb86c3082205ec243864d0cfa17b428687e7002630c41c684c110da18dc0a2828f0f561684352802303c61ff4006802704260092013c891078a230a006c131025a2302000c00701e60b8c10280090b120044002812f000200341568f591ffe152c3d74013814a40345f9400d9d3e002400280130e11000600380f305c60814008815d037e00242c48021000a003476680270016007c33483430062004c0af803d0e120a0c0328001030e006201ec005028d00c615689f91eb1009e003800d1d9a0044002812f001216240108495004e0c0c15683051d1a3d647ff847b013e06543d7803f072d009e00380f305c60814008815d037e002401080050026006401e8106804700c445240198032083410b8d38803334dc1088d34801b0044002800701e604bc004815d0b120b8c33e813300460114006814109cd003633e8009000e1624008800501e604bc099802305c641a4102815d037e) (ReplayFast.packedGroup 6 0x6400a80110ee207e407140198226000c009870904fe001c0058495007e06fc00280030226004c3d58e8f118611640008709053a01846c382a3041e13a40bc875d0032255400b4019822e11bc38c873b0f4a2302009c205009610047c340058006001c0058495022600fc00c81bf000a04bc0098021003a3e1c3d5401d8006044c74f801504ca075400840138032000c002812f037e044c0098e6b002a1eac2cb858b0b42415c06640138032000c00381130016125471b85970b160074313821b042e2f2c1418cfa800b001c00c81bf0006044c00584951c6e00fc000829d0026165c2c5801d000a085c675401d837e33c467c85a1019a086482f8771179d004e14e801f0042004c69b858b05061dc474f838d1a9e352c63d801d1a99008674781b1011900662cb8018803f03141498125130d006600c80070002007c14e80030226002c24a8e37007e266c54289e501de009c0928edf0d162a9c50f8e05029900660038001003e0a7400c80030226002c24a8e3700c21e2c4b1802d0e120814055804b20be17e41458117065200a40a880210c4e086467c402991b21d0c0148995143600d45384029824a27743f582ce80431c2410280ab20be0a2c1c78020804f0a745338a8513ca03bc20f812519f2342c10c8283179d007e003803f0006044c00584951c6e018400089591bce007c20f859714ee2a144f28459024a20c427484eb1d562a4426f83f11d5a01a402d82df02121de4010c1511a16085467d401f8b2e299a00cc5cd0bb2176c2eb8de5132225645334015800200c418185b8802734dc10c8be080231c240068018800700fc08980f3000e002c24a82bd000607b400987871c6e0b0c0f481ef2136007c00a80210022000414e8e551c6e02a40cf81c30de61eb40bc806302ce162c4e88a8709d62a4a010c8c71182231420f89b70b160e6c4668037119d0056003811301e6002c24a8e370586000c008800103da0a7472a8015035e02a44684015800e03cc00584950022000400181ed053a395461c819f0386044c71b82c3057a07a40f780132136007c0bc8014803f1e6402440158002004c008800701e6000c0f6829d1caa0b0c089800b092a3ab43f4803913a1004e00880f30002000c0f6829d1caa06fc00980831871004e00380f3037e0044000800303da0a7472a81130016125471b8c3903da0a740f781e90586078403080050046176c43a878d08ea230c32c80130e561a9433687670dc6094c0b7888c80270cec2ab867f1dc6139c23388648023000c0f781e901e6395415e82c3000e044c00584951c6e00043b8838d1bf61cac42a80b3017202dc05d830b068e1fe4024400381e60b0c0038113001612541b7803f00060a0c3b88e9f001a3a6c1c680410022004c75881f10b4a071c00a80e31c6e007c4ce857f1335007e149883f1a9a352c6628cf11a9e31ec187803b01fe107c2cb807720c10056000802480270044001877100160e3400380f300820a0c69e80b7017202cc74d800d1d3e0af41618113092a38dc00081e500261d7414f82d9003e005401087f9044a009655785851551008600089cb1406234453e8a6d004224ca00fc80506f2029c2588eac802b001c0058d3d017602dc05c80b30226125471b8061007e038c01580010d8e188c30e8251044a055c75688d909d240042cb82d280270044001877100160e3400380f300820a0c69e80bb016e3a6c74f82bd022612543d6803d100a1a0c22280dd002a004c2cb8a908027004400380030ee2002c1c680f300820a0c69e80b7092a00f434182bd088a037405d80b900020d1c01f8113001a3a6c71b80b30b4a11f41618115028a004c00a8e9f002e038c00f892914c2008608c87d2803f41243138872802b001c0058495000201b2009c013002a23aa009c013003e41242cb8b22803f165c34740138b2e2caa008c0030016001c0798041001a3a7c1618495022606140c6867d09be035c0f88f7702c9000e07982bd0586001c00584950226000c18d8195009e00446f384e50d160a54758904508d2053c25a8eac8023004c00380f3057a000c0ca801f0eba06fc089800b092a38dc16180111caa00fc00080a90142014c12a87ad05f2051400a8597164616840488b2a802b2cc44fb88011649004e001800701e60af40ca801f0eba06fc089800b092a38dc161801106523954030803f000202a405080530a1a004c2cb808300722fa2009cb4d08da1c5c39189e5152241c4542401181e606fc00183291caa0784030800100220a742ef84751872168403c88c28023001c07982bd0006065419481e100161254030803f00021d744bb88d111962314461888d118e175c01480788007000c00880150026005c00380f3037e07ac0f2800b057a125404f835d1caa0b0c0898e370002006c01787f900b602a2009c00701e600540088113057a002c24a8003013e00dc1c48e55000200840218e610025008600380f3002a06fc0088113057a002c24a8003013e00dc72a82c31c6e0004273867f1d6e02fc0548c39016a227444b88910b4206d44614015802207ac0f2800701e6044c15e800b092a000c04f835d1caa0b0c71b909b005e00840a4801504ba02a400bc001002d008607982bd0586001c089800b092a38dc00881e50006027c1ae81eb213600bc3cc80fd006e379c18e81630482))) (q (q (ReplayFast.packedGroup 3 0x11f418f8e03022229f4545876f14da2aa44f48ab305422892002c005003200244ac801680130064001811300020a74007804b1eb20b2c10282b10e123a7c0068008801f006400280030002047c00785cd0bb2177c6f287950e15003e07982bf022e001c00280190006002c24a80610036165c00e88b90ce2007c007865308ae230c42e85aa803f22e433888e911e20bac167401d800a162c2cb80190006044c0318963006e240200cc005007e000c003800b092a018408980010026006400a80111d1e230c22c801d022e007c06184750046176c2d58b9d041a2e7a00fc0190ee200140018881002d007600181130026) (ReplayFast.packedGroup 2 0x26d43b7881f0652105453e4009800200140018113037e004c04187ab002a0042003c001000e03cc00281130006012c15f8037022e002c24a8061023e0474004806307a21dbc40f8a7d001a13946ec898d08f90036031881f0ede0f4408b85f716d210b42d540098096047408f82bf006e000410e8de707e6)) (q (ReplayFast.packedGroup 1 0xe0898007040a0024000800500060a7400d87090ee2082c012400780120004002800301e6002c03081130096045c15f8037000e415c20c896320be) (ReplayFast.packedGroup 0 0x3c400080050012001c00189590049))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26608 : (runProg 6 (evenMask 217) (s26608,get4 s26608 0) p26608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h64 h76 h84 h90 h94 h95 h96 h106 h108 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26608 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4426 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5483,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6807,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4698,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5617 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2216 108),Z6939,(R u108 Z2216 108),(R u108 Z2216 108)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u1 Z398 1),(R Z4889 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5725,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 Z2437 127),Z7220,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3645⟩,⟨⟨Z687,Z5051,Z687,Z687⟩,⟨(R u52 Z1834 52),Z5854,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2668 52),Z7585,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4464 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R (R Z5516 u32 32) u96 96),Z1038,Z1038⟩,⟨Z2047,(R Z6840 u28 28),Z2047,Z2047⟩,(R u52 Z2884 52)⟩,⟨⟨Z296,(R Z4749 u76 76),Z296,Z296⟩,⟨(R Z1232 u96 96),(R (R Z5635 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z7000 u28 28),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,Z3380⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4977,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u65 Z1701 65),Z5750,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2489,(R Z7297 u28 28),Z2489,Z2489⟩,Z3715⟩,⟨⟨(R u71 Z740 71),(R (R Z5244 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1897,Z6509,Z1897,Z1897⟩,⟨(R u52 (R u20 Z2684 20) 52),Z7712,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4544,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5577,Z1076,Z1076⟩,⟨Z2072,Z6887,Z2072,Z2072⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4827 u32 32) u76 76) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1322 90),Z5658,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2346 u125 125),Z7069,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3439⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4997,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1757,(R Z5779 u106 106),Z1757,Z1757⟩,⟨(R u121 Z2550 121),(R Z7424 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨(R Z808 u96 96),Z5294,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1937,Z6740,Z1937,Z1937⟩,⟨Z2764,Z7820,Z2764,Z2764⟩,Z4094⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4622,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R (R Z5599 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6912,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z342 7),(R Z4852 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1391 u123 123),Z5695,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2388 126),Z7155,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3527⟩,⟨⟨Z651,Z5022,Z651,Z651⟩,⟨Z1799,Z5818,Z1799,Z1799⟩,⟨(R (R Z2612 u116 116) u122 122),Z7474,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3833⟩,⟨⟨Z864,(R (R Z5435 u32 32) u96 96),Z864,Z864⟩,⟨Z1971,Z6782,Z1971,Z1971⟩,(R u62 Z2792 62),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4438 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z971 20),Z5491,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2013 71),Z6812,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2855⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5621 u32 32) u96 96),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u108 Z2222 108),Z6960,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3321⟩,⟨⟨(R u65 Z422 65),(R Z4896 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5732,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2444 127),Z7242,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3663⟩,⟨⟨(R Z702 u94 94),Z5210,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u108 Z1849 108),Z5860,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u52 Z2672 52),Z7607,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4478,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,Z5524,Z1051,Z1051⟩,⟨Z2055,Z6857,Z2055,Z2055⟩,Z2907⟩,⟨⟨(R u7 Z309 7),(R Z4778 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R (R Z5640 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z7017,Z2316,Z2316⟩,Z3386⟩,⟨⟨Z515,(R (R Z4982 u32 32) u96 96),Z515,Z515⟩,⟨Z1712,(R Z5761 u106 106),Z1712,Z1712⟩,⟨(R Z2504 u128 128),Z7302,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3733⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5253,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1905,Z6715,Z1905,Z1905⟩,⟨Z2719,Z7724,Z2719,Z2719⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4560 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5584,Z1082,Z1082⟩,⟨Z2076,(R Z6891 u28 28),Z2076,Z2076⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4831 u32 32) u76 76) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5664 u106 106),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2354 62),Z7075,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3449⟩,⟨⟨Z625,Z5005,Z625,Z625⟩,⟨(R Z1762 u106 106),(R Z5784 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2561 52),Z7431,(R u52 Z2561 52),(R u52 Z2561 52)⟩,Z3782⟩,⟨⟨(R u1 Z814 1),Z5303,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z6749,Z1951,Z1951⟩,(R Z2770 u125 125),Z4104⟩⟩,⟨⟨⟨Z163,Z4636,Z163,Z163⟩,⟨(R Z1126 u94 94),(R (R Z5603 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2131 u106 106),Z6920,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4862 u76 76) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1464,Z5700,Z1464,Z1464⟩,⟨Z2401,Z7183,Z2401,Z2401⟩,Z3572⟩,⟨⟨Z655,Z5034,Z655,Z655⟩,⟨Z1815,Z5829,Z1815,Z1815⟩,⟨(R u52 Z2623 52),Z7490,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3854⟩,⟨⟨(R u90 Z899 90),(R (R Z5440 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1975,Z6790,Z1975,Z1975⟩,(R u126 Z2807 126),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4446 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5500,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u71 Z2021 71),(R Z6819 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z2860 127)⟩,⟨⟨Z285,(R Z4740 u76 76),Z285,Z285⟩,⟨(R u20 Z1194 20),(R (R Z5626 u32 32) u96 96),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u108 Z2273 108),Z6974,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R Z4924 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),Z5739,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z7267,Z2463,Z2463⟩,Z3689⟩,⟨⟨(R u7 Z707 7),(R (R Z5236 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1857,Z5869,Z1857,Z1857⟩,⟨(R u52 (R u20 Z2676 20) 52),Z7636,(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4502,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,Z5529,Z1058,Z1058⟩,⟨Z2061,Z6864,Z2061,Z2061⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z4801 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5645 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2325,Z7054,Z2325,Z2325⟩,Z3415⟩,⟨⟨(R Z541 u76 76),(R (R Z4987 u32 32) u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1729,(R Z5765 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z7355 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩,⟨⟨Z771,Z5261,Z771,Z771⟩,⟨Z1921,Z6723,Z1921,Z1921⟩,⟨Z2741,(R Z7747 u28 28),Z2741,Z2741⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4570 u106 106),Z87,Z87⟩,⟨Z1100,(R (R Z5590 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2080,Z6896,Z2080,Z2080⟩,(R u121 Z2963 121)⟩,⟨⟨Z334,(R (R (R Z4835 u32 32) u76 76) u96 96),Z334,Z334⟩,⟨(R Z1365 u28 28),(R Z5669 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2362 62),Z7107,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3471⟩,⟨⟨Z631,(R Z5012 u106 106),Z631,Z631⟩,⟨Z1773,Z5794,Z1773,Z1773⟩,⟨Z2585,Z7441,Z2585,Z2585⟩,Z3805⟩,⟨⟨(R u65 Z845 65),Z5308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1960,Z6756,Z1960,Z1960⟩,(R u62 Z2777 62),Z4194⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4644,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u44 44),Z6926,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z366 71),(R Z4870 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1472,(R Z5710 u106 106),Z1472,Z1472⟩,⟨(R Z2425 u63 63),Z7191,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3594⟩,⟨⟨Z664,Z5039,Z664,Z664⟩,⟨Z1819,Z5835,Z1819,Z1819⟩,⟨Z2655,Z7498,Z2655,Z2655⟩,Z3861⟩,⟨⟨(R Z913 u84 84),Z5457,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1984 7),(R Z6796 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2815 126),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4454 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R (R Z5509 u32 32) u96 96),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2035,Z6831,Z2035,Z2035⟩,(R u127 Z2868 127)⟩,⟨⟨Z291,(R Z4745 u76 76),Z291,Z291⟩,⟨Z1224,(R (R Z5630 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6986,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,Z3372⟩,⟨⟨Z453,Z4959,Z453,Z453⟩,⟨(R u65 Z1694 65),Z5744,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2481 108),Z7293,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3708⟩,⟨⟨(R u7 Z720 7),(R (R Z5240 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z6195 u28 28),Z1871,Z1871⟩,⟨(R u52 Z2680 52),(R Z7689 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4526,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,Z5562,Z1072,Z1072⟩,⟨Z2068,Z6875,Z2068,Z2068⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4813 u32 32) u76 76) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z5653 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z7061,Z2339,Z2339⟩,Z3427⟩,⟨⟨Z547,(R Z4992 u106 106),Z547,Z547⟩,⟨Z1744,(R Z5771 u106 106),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z7412,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩,⟨⟨Z799,Z5266,Z799,Z799⟩,⟨Z1925,Z6732,Z1925,Z1925⟩,⟨Z2755,(R Z7758 u28 28),Z2755,Z2755⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4582 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5594 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6904,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z338 7),(R Z4843 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z5684,Z1375,Z1375⟩,⟨(R u62 Z2368 62),Z7145,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩,⟨⟨Z646,(R Z5016 u106 106),Z646,Z646⟩,⟨Z1790,Z5809,Z1790,Z1790⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7448 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3823⟩,⟨⟨(R u65 Z853 65),(R (R Z5431 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1965,Z6764,Z1965,Z1965⟩,(R u62 Z2786 62),Z4232⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4664,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z6934,Z2207,Z2207⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z370 71),(R Z4880 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5715 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2430 127),Z7204,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3620⟩,⟨⟨Z679,Z5045,Z679,Z679⟩,⟨Z1825,Z5843,Z1825,Z1825⟩,⟨(R (R Z2663 u116 116) u123 123),Z7549,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3868⟩,⟨⟨Z943,Z5476,Z943,Z943⟩,⟨(R u7 Z1992 7),Z6801,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2825,Z4412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),Z5485,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6808 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2852⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4700,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5618 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2217 108),Z6940,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4891 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5726,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 Z2439 127),Z7227,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3647⟩,⟨⟨Z696,Z5052,Z696,Z696⟩,⟨(R u52 Z1837 52),Z5855,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2669 52),Z7587,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5517 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2051,(R Z6841 u28 28),Z2051,Z2051⟩,(R u52 Z2885 52)⟩,⟨⟨Z297,(R Z4769 u76 76),Z297,Z297⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5636 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z7009,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,Z3382⟩,⟨⟨Z500,(R (R Z4979 u32 32) u96 96),Z500,Z500⟩,⟨(R u65 Z1703 65),(R Z5755 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2491 108),Z7299,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3716⟩,⟨⟨(R u71 Z742 71),(R (R Z5245 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1899,Z6513,Z1899,Z1899⟩,⟨(R u52 (R u20 Z2685 20) 52),Z7713,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4548,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,Z5579,Z1078,Z1078⟩,⟨Z2073,Z6888,Z2073,Z2073⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4828 u32 32) u76 76) u96 96) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1328 90),Z5659,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2347 u125 125),Z7070,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3443⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5002 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1759 u106 106),(R Z5780 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2551 121),Z7426,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5295,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1945,Z6741,Z1945,Z1945⟩,⟨(R Z2766 u125 125),Z7822,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4096⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5600 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z6917,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z343 7),(R Z4854 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1424 90),Z5696,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2390 126),Z7158,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨Z652,Z5029,Z652,Z652⟩,⟨Z1805,Z5821,Z1805,Z1805⟩,⟨Z2613,Z7476,Z2613,Z2613⟩,Z3835⟩,⟨⟨(R u20 Z877 20),(R (R Z5436 u32 32) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1972,Z6785,Z1972,Z1972⟩,(R u126 Z2800 126),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4440 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),Z5492,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2016 71),Z6813,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2856 127)⟩,⟨⟨Z269,(R Z4736 u76 76),Z269,Z269⟩,⟨(R u71 Z1174 71),(R (R Z5622 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2224 108),Z6964,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R Z4898 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u95 Z1600 95) u96 96),Z5733,(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨(R u127 Z2446 127),Z7243,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3670⟩,⟨⟨(R Z703 u94 94),Z5218,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1851,Z5863,Z1851,Z1851⟩,⟨(R u52 (R u20 Z2673 20) 52),Z7613,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4482,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1053,Z5526,Z1053,Z1053⟩,⟨Z2057,Z6858,Z2057,Z2057⟩,Z2908⟩,⟨⟨(R u7 Z312 7),(R Z4781 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5641 u32 32) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2318,Z7040,Z2318,Z2318⟩,Z3388⟩,⟨⟨Z519,(R (R Z4983 u32 32) u96 96),Z519,Z519⟩,⟨Z1723,(R Z5762 u106 106),Z1723,Z1723⟩,⟨Z2507,Z7306,Z2507,Z2507⟩,Z3735⟩,⟨⟨(R u71 Z749 71),Z5254,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,Z6716,Z1914,Z1914⟩,⟨Z2729,(R Z7741 u28 28),Z2729,Z2729⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4562 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1084,(R (R Z5587 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2077,Z6893,Z2077,Z2077⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4832 u32 32) u76 76) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5665 u106 106),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),Z7076,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3454⟩,⟨⟨Z626,Z5007,Z626,Z626⟩,⟨(R Z1763 u106 106),(R Z5786 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u52 Z2563 52),Z7436,(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3795⟩,⟨⟨(R u1 Z823 1),Z5304,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1953,Z6750,Z1953,Z1953⟩,(R Z2771 u125 125),Z4108⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4638,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5604 u32 32) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,Z6921,Z2145,Z2145⟩,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z363 71),(R (R Z4865 u76 76) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u31 31),Z5702,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2402,Z7188,Z2402,Z2402⟩,Z3574⟩,⟨⟨Z657,Z5036,Z657,Z657⟩,⟨Z1816,Z5830,Z1816,Z1816⟩,⟨Z2632,(R Z7491 u28 28),Z2632,Z2632⟩,Z3858⟩,⟨⟨(R u90 Z907 90),(R (R Z5441 u32 32) u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1976,Z6793,Z1976,Z1976⟩,(R u126 Z2809 126),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4448 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z5501,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u71 Z2022 71),Z6822,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z2862 127)⟩,⟨⟨Z287,(R (R Z4741 u76 76) u106 106),Z287,Z287⟩,⟨(R u20 Z1195 20),(R (R Z5627 u32 32) u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u108 Z2274 108),Z6976,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),Z4925,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z5740,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7273,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3691⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u108 Z1859 108),Z5963,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u52 Z2677 52),(R Z7646 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4516 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,Z5540,Z1064,Z1064⟩,⟨Z2062,Z6866,Z2062,Z2062⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u71 Z318 71),(R Z4802 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R (R Z5647 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,Z7055,Z2332,Z2332⟩,Z3422⟩,⟨⟨(R Z543 u76 76),(R (R Z4988 u32 32) u96 96),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1735,(R Z5766 u106 106),Z1735,Z1735⟩,⟨(R u121 Z2535 121),(R Z7356 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R Z779 u32 32),Z5262,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1922,Z6724,Z1922,Z1922⟩,⟨Z2743,(R Z7751 u28 28),Z2743,Z2743⟩,Z4056⟩⟩,⟨⟨⟨Z88,(R Z4576 u106 106),Z88,Z88⟩,⟨Z1102,(R (R Z5591 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2081,Z6898,Z2081,Z2081⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4836 u32 32) u76 76) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,Z5681,Z1369,Z1369⟩,⟨(R u62 Z2364 62),Z7112,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3472⟩,⟨⟨Z632,(R Z5013 u106 106),Z632,Z632⟩,⟨Z1787,Z5803,Z1787,Z1787⟩,⟨Z2593,Z7443,Z2593,Z2593⟩,Z3806⟩,⟨⟨(R u65 Z847 65),Z5310,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1961,Z6757,Z1961,Z1961⟩,(R u62 Z2780 62),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4650,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,Z6927,Z2161,Z2161⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z367 71),(R Z4873 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 Z1484 95),(R Z5711 u106 106),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2426 u63 63),Z7194,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3595⟩,⟨⟨Z675,Z5040,Z675,Z675⟩,⟨(R u52 Z1821 52),Z5839,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2658,Z7500,Z2658,Z2658⟩,Z3863⟩,⟨⟨Z917,(R Z5467 u106 106),Z917,Z917⟩,⟨(R u7 Z1986 7),Z6798,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2816 126),(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4458 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R (R Z5512 u32 32) u96 96),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2041,Z6832,Z2041,Z2041⟩,(R u127 Z2869 127)⟩,⟨⟨Z293,(R Z4746 u76 76),Z293,Z293⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5632 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 (R (R Z2290 u76 76) u106 106) 108),(R Z6993 u28 28),(R u108 (R (R Z2290 u76 76) u106 106) 108),(R u108 (R (R Z2290 u76 76) u106 106) 108)⟩,Z3373⟩,⟨⟨(R Z461 u26 26),Z4963,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1695 65),Z5745,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z7294,Z2482,Z2482⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R (R Z5241 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1879,(R Z6309 u28 28),Z1879,Z1879⟩,⟨(R u52 (R u20 Z2681 20) 52),(R Z7692 u28 28),(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4532,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,Z5564,Z1073,Z1073⟩,⟨Z2069,Z6884,Z2069,Z2069⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z322 71),(R Z4820 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z5654,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u125 125),Z7062,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3430⟩,⟨⟨Z548,Z4993,Z548,Z548⟩,⟨Z1750,(R Z5772 u106 106),Z1750,Z1750⟩,⟨(R u121 Z2544 121),(R Z7413 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3759⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5274 u106 106),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1928,Z6733,Z1928,Z1928⟩,⟨Z2757,Z7798,Z2757,Z2757⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4584 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1109,(R (R Z5595 u32 32) u96 96),Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z6906,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z339 7),(R Z4844 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 Z1378 95),Z5685,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2377 126),Z7146,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨Z647,(R Z5018 u106 106),Z647,Z647⟩,⟨Z1791,Z5812,Z1791,Z1791⟩,⟨(R (R Z2608 u116 116) u122 122),Z7461,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3824⟩,⟨⟨(R u65 Z854 65),(R (R Z5432 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1966,Z6772,Z1966,Z1966⟩,(R u62 Z2787 62),Z4240⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4666,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2210 u44 44),Z6935,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z386,(R Z4881 u76 76),Z386,Z386⟩,⟨(R u62 Z1509 62),Z5718,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2431,Z7210,Z2431,Z2431⟩,Z3632⟩,⟨⟨Z680,Z5047,Z680,Z680⟩,⟨(R u52 Z1828 52),Z5844,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7578 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3873⟩,⟨⟨Z958,Z5479,Z958,Z958⟩,⟨(R u7 Z1993 7),Z6803,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2826,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),Z5486,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),Z6810,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z2853 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4710,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R Z5619 u32 32) u96 96),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u108 Z2219 108),Z6941,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3317⟩,⟨⟨(R u65 Z418 65),(R Z4892 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5729,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2440,Z7240,Z2440,Z2440⟩,Z3649⟩,⟨⟨(R Z699 u94 94),Z5054,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1845,Z5857,Z1845,Z1845⟩,⟨(R u52 (R u20 Z2670 20) 52),(R Z7591 u28 28),(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4474 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5518 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2052,(R Z6843 u28 28),Z2052,Z2052⟩,Z2888⟩,⟨⟨Z298,(R (R (R Z4771 u32 32) u76 76) u96 96),Z298,Z298⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5638 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2295,Z7010,Z2295,Z2295⟩,Z3384⟩,⟨⟨Z503,(R (R Z4980 u32 32) u96 96),Z503,Z503⟩,⟨(R u65 Z1704 65),(R Z5758 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2493 108),Z7300,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3718⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5247,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1902,Z6713,Z1902,Z1902⟩,⟨(R u52 (R u20 Z2686 20) 52),Z7717,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4554 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5581,Z1079,Z1079⟩,⟨Z2074,Z6889,Z2074,Z2074⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4829 u32 32) u76 76) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5660,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2348,Z7071,Z2348,Z2348⟩,Z3445⟩,⟨⟨Z599,Z5003,Z599,Z599⟩,⟨(R Z1760 u106 106),(R Z5781 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2556,Z7427,Z2556,Z2556⟩,Z3778⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5299,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1949,Z6743,Z1949,Z1949⟩,⟨(R Z2767 u125 125),Z7826,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4100⟩⟩,⟨⟨⟨Z141,Z4628,Z141,Z141⟩,⟨(R Z1123 u94 94),(R (R Z5601 u32 32) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z6918,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z344 7),(R Z4856 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5698,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 Z2394 126),Z7176,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3533⟩,⟨⟨Z653,Z5031,Z653,Z653⟩,⟨Z1813,Z5825,Z1813,Z1813⟩,⟨(R u52 Z2619 52),Z7480,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3837⟩,⟨⟨(R u90 Z895 90),(R (R Z5437 u32 32) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1973,Z6786,Z1973,Z1973⟩,(R u126 Z2803 126),(R (R Z4318 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4442 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z974 20) 52),Z5496,(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u71 Z2018 71),Z6815,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2857⟩,⟨⟨Z270,(R (R (R Z4738 u32 32) u76 76) u96 96),Z270,Z270⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5623 u32 32) u96 96),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2226,Z6965,Z2226,Z2226⟩,Z3328⟩,⟨⟨(R u65 Z427 65),(R Z4899 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z5734,Z1659,Z1659⟩,⟨Z2449,Z7247,Z2449,Z2449⟩,Z3675⟩,⟨⟨(R Z704 u94 94),(R (R Z5222 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u108 Z1853 108),Z5864,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u52 Z2674 52),Z7615,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4484,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1054,Z5527,Z1054,Z1054⟩,⟨Z2058,Z6860,Z2058,Z2058⟩,Z2914⟩,⟨⟨(R u7 Z314 7),(R Z4782 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5643 u32 32) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2320,Z7042,Z2320,Z2320⟩,Z3390⟩,⟨⟨Z535,(R (R Z4985 u32 32) u96 96),Z535,Z535⟩,⟨Z1724,(R Z5763 u106 106),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z7332,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5255,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1919,Z6718,Z1919,Z1919⟩,⟨Z2735,(R Z7742 u28 28),Z2735,Z2735⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4564 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1093,Z1093⟩,⟨Z2078,Z6894,Z2078,Z2078⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4833 u32 32) u76 76) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5666 u106 106),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2358 62),Z7077,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3456⟩,⟨⟨Z628,Z5009,Z628,Z628⟩,⟨(R Z1764 u106 106),Z5790,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u52 Z2572 52),Z7437,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3799⟩,⟨⟨(R u65 Z840 65),Z5305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z6751,Z1954,Z1954⟩,Z2772,Z4112⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4640,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),(R (R Z5605 u32 32) u96 96),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2157 u44 44),Z6924,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z364 71),(R (R Z4866 u76 76) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1470 u31 31),Z5705,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2405,Z7189,Z2405,Z2405⟩,Z3589⟩,⟨⟨Z658,Z5037,Z658,Z658⟩,⟨Z1817,Z5832,Z1817,Z1817⟩,⟨Z2651,Z7495,Z2651,Z2651⟩,Z3859⟩,⟨⟨(R u90 Z908 90),Z5443,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1977,Z6794,Z1977,Z1977⟩,(R u126 Z2812 126),(R (R Z4372 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4450 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z982 20),Z5503,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2023 71),Z6823,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z2865 127)⟩,⟨⟨Z288,(R Z4742 u76 76),Z288,Z288⟩,⟨(R u20 Z1201 20),(R (R Z5628 u32 32) u96 96),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 Z2276 108),(R Z6982 u28 28),(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3353⟩,⟨⟨Z436,(R (R Z4953 u32 32) u96 96),Z436,Z436⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7278,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3696⟩,⟨⟨(R u7 Z714 7),(R (R Z5238 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z1862 108),Z6179,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u52 Z2678 52),(R Z7649 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4518,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R Z5549 u106 106),Z1067,Z1067⟩,⟨Z2064,Z6868,Z2064,Z2064⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z4810 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5648 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,Z7056,Z2334,Z2334⟩,Z3424⟩,⟨⟨(R Z544 u76 76),(R (R Z4989 u32 32) u96 96),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1739,(R Z5768 u106 106),Z1739,Z1739⟩,⟨(R u121 Z2538 121),Z7398,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩,⟨⟨Z780,Z5264,Z780,Z780⟩,⟨Z1923,Z6725,Z1923,Z1923⟩,⟨Z2744,(R Z7753 u28 28),Z2744,Z2744⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4578 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5592 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2082,Z6900,Z2082,Z2082⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z336 7),(R Z4838 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u95 Z1372 95),Z5682,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u62 Z2365 62),Z7122,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3501⟩,⟨⟨Z635,(R Z5014 u106 106),Z635,Z635⟩,⟨Z1788,Z5804,Z1788,Z1788⟩,⟨Z2596,(R Z7445 u28 28),Z2596,Z2596⟩,Z3808⟩,⟨⟨(R u65 Z849 65),(R (R Z5418 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1962,Z6759,Z1962,Z1962⟩,(R u62 Z2781 62),Z4210⟩⟩,⟨⟨⟨Z194,Z4654,Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2162 u44 44),Z6932,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z368 71),(R Z4874 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u95 Z1485 95),(R Z5712 u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R Z2427 u63 63),Z7197,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3596⟩,⟨⟨Z677,Z5042,Z677,Z677⟩,⟨Z1822,Z5840,Z1822,Z1822⟩,⟨(R (R Z2660 u116 116) u123 123),Z7539,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3864⟩,⟨⟨(R u20 Z919 20),(R Z5468 u106 106),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1987 7),Z6799,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2818 126),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4460 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5514 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2042,Z6834,Z2042,Z2042⟩,Z2874⟩,⟨⟨Z294,(R Z4747 u76 76),Z294,Z294⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5633 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R Z6995 u28 28),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,Z3375⟩,⟨⟨(R u90 Z472 90),Z4964,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1698 65),Z5747,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2485 108),Z7295,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3712⟩,⟨⟨(R u71 Z733 71),(R (R Z5242 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,Z6359,Z1894,Z1894⟩,⟨(R u52 (R u20 Z2682 20) 52),(R Z7696 u28 28),(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,Z5570,Z1074,Z1074⟩,⟨Z2070,Z6885,Z2070,Z2070⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z324 71),(R Z4824 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1316 90),Z5655,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2344 u125 125),Z7063,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3434⟩,⟨⟨Z551,Z4995,Z551,Z551⟩,⟨Z1751,(R Z5776 u106 106),Z1751,Z1751⟩,⟨(R u121 Z2547 121),Z7416,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨(R Z806 u76 76),Z5282,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1930,Z6735,Z1930,Z1930⟩,⟨Z2758,Z7811,Z2758,Z2758⟩,Z4090⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4594,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R Z5596 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6909,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z340 7),(R Z4845 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1379 95),Z5687,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2382 126),Z7147,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨Z649,(R Z5019 u106 106),Z649,Z649⟩,⟨Z1794,Z5814,Z1794,Z1794⟩,⟨(R (R Z2610 u116 116) u122 122),Z7468,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3825⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1968,Z6779,Z1968,Z1968⟩,(R u62 Z2789 62),Z4242⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4676,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2212 u44 44),(R Z6936 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,(R Z4883 u76 76),Z387,Z387⟩,⟨(R u62 Z1510 62),Z5719,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u127 Z2433 127),Z7215,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3642⟩,⟨⟨Z682,Z5048,Z682,Z682⟩,⟨(R u52 Z1830 52),Z5845,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2665 u123 123),Z7581,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3874⟩,⟨⟨Z961,Z5481,Z961,Z961⟩,⟨(R u7 Z1995 7),Z6805,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2848,(R (R Z4422 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4434 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5488,Z969,Z969⟩,⟨(R u71 Z2012 71),Z6811,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2854⟩,⟨⟨Z267,Z4712,Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R Z5620 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2220 108),Z6943,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3319⟩,⟨⟨(R u65 Z421 65),(R Z4895 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5730,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2441 127),Z7241,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3651⟩,⟨⟨(R Z701 u94 94),(R (R Z5209 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u108 Z1846 108),Z5858,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2671 52),Z7605,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4476 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5519 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2053,Z6856,Z2053,Z2053⟩,(R u52 Z2897 52)⟩,⟨⟨(R u7 Z305 7),(R Z4772 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R (R Z5639 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2310,Z7015,Z2310,Z2310⟩,Z3385⟩,⟨⟨Z514,(R (R (R Z4981 u32 32) u96 96) u106 106),Z514,Z514⟩,⟨Z1706,(R Z5759 u106 106),Z1706,Z1706⟩,⟨(R u108 Z2498 108),Z7301,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3719⟩,⟨⟨(R u71 Z746 71),Z5250,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,Z6714,Z1903,Z1903⟩,⟨(R u52 Z2687 52),Z7718,(R u52 Z2687 52),(R u52 Z2687 52)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4558 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1081,Z5582,Z1081,Z1081⟩,⟨Z2075,Z6890,Z2075,Z2075⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4830 u32 32) u76 76) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5661,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),Z7074,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3446⟩,⟨⟨Z609,Z5004,Z609,Z609⟩,⟨Z1761,(R Z5783 u106 106),Z1761,Z1761⟩,⟨Z2560,Z7428,Z2560,Z2560⟩,Z3780⟩,⟨⟨Z811,Z5300,Z811,Z811⟩,⟨Z1950,Z6745,Z1950,Z1950⟩,⟨(R Z2769 u125 125),Z7834,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4102⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4632,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1124 u94 94),(R (R Z5602 u32 32) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z6919,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3071⟩,⟨⟨(R u71 Z361 71),(R Z4857 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1447,Z5699,Z1447,Z1447⟩,⟨(R Z2396 u106 106),Z7182,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3534⟩,⟨⟨Z654,Z5033,Z654,Z654⟩,⟨Z1814,Z5826,Z1814,Z1814⟩,⟨(R u52 Z2620 52),Z7482,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3840⟩,⟨⟨Z897,(R (R Z5439 u32 32) u96 96),Z897,Z897⟩,⟨Z1974,Z6788,Z1974,Z1974⟩,(R u126 Z2806 126),(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4444 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),Z5497,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2019 71),Z6817,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z2859 127)⟩,⟨⟨Z271,(R Z4739 u76 76),Z271,Z271⟩,⟨Z1182,(R (R Z5625 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2241 u123 123),(R Z6972 u28 28),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3337⟩,⟨⟨(R u65 Z428 65),(R Z4901 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),Z5736,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z7266,Z2454,Z2454⟩,Z3677⟩,⟨⟨Z705,(R (R Z5235 u32 32) u96 96),Z705,Z705⟩,⟨(R u108 Z1855 108),Z5866,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u52 (R u20 Z2675 20) 52),(R Z7633 u28 28),(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,(R (R (R Z3998 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4486,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,Z5528,Z1056,Z1056⟩,⟨Z2059,Z6863,Z2059,Z2059⟩,Z2920⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4800 u32 32) u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5644 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2323,Z7048,Z2323,Z2323⟩,Z3413⟩,⟨⟨(R Z540 u76 76),(R (R Z4986 u32 32) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1726,(R Z5764 u106 106),Z1726,Z1726⟩,⟨(R u57 Z2512 57),(R Z7333 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3738⟩,⟨⟨Z758,Z5256,Z758,Z758⟩,⟨Z1920,Z6720,Z1920,Z1920⟩,⟨Z2740,(R Z7743 u28 28),Z2740,Z2740⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4568 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R Z5589 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2079,Z6895,Z2079,Z2079⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4834 u32 32) u76 76) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,(R Z5667 u106 106),Z1341,Z1341⟩,⟨(R u62 Z2360 62),Z7096,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3470⟩,⟨⟨Z629,Z5010,Z629,Z629⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨(R u52 Z2576 52),Z7439,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3801⟩,⟨⟨(R u65 Z843 65),Z5307,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1955,Z6753,Z1955,Z1955⟩,(R u62 Z2774 62),Z4116⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4642,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,(R (R Z5606 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z2159 u44 44),Z6925,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z365 71),(R Z4869 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1471 u31 31),(R Z5709 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2423,Z7190,Z2423,Z2423⟩,Z3593⟩,⟨⟨Z663,Z5038,Z663,Z663⟩,⟨Z1818,Z5833,Z1818,Z1818⟩,⟨Z2652,Z7496,Z2652,Z2652⟩,Z3860⟩,⟨⟨(R u90 Z910 90),Z5449,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1981 7),Z6795,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2813 126),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4451 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z983 20) 52),Z5506,(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z2030,(R Z6829 u28 28),Z2030,Z2030⟩,(R u127 Z2866 127)⟩,⟨⟨Z289,(R Z4743 u76 76),Z289,Z289⟩,⟨Z1212,(R (R Z5629 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u108 Z2285 108),Z6985,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3355⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨(R u65 Z1692 65),Z5743,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7286,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3707⟩,⟨⟨(R u7 Z716 7),(R (R Z5239 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1867 u116 116),Z6183,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 (R u20 Z2679 20) 52),Z7672,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5557,Z1070,Z1070⟩,⟨Z2067,Z6869,Z2067,Z2067⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z4811 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5650 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z7060,Z2336,Z2336⟩,Z3425⟩,⟨⟨Z545,Z4991,Z545,Z545⟩,⟨Z1741,(R Z5769 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z7400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨Z788,Z5265,Z788,Z788⟩,⟨Z1924,Z6726,Z1924,Z1924⟩,⟨Z2749,(R Z7754 u28 28),Z2749,Z2749⟩,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4580 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5593 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2083,Z6902,Z2083,Z2083⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z337 7),(R Z4841 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 Z1373 95),Z5683,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u62 Z2367 62),Z7127,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3503⟩,⟨⟨Z644,(R Z5015 u106 106),Z644,Z644⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨Z2605,(R Z7447 u28 28),Z2605,Z2605⟩,Z3809⟩,⟨⟨(R u65 Z851 65),Z5429,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z6761,Z1963,Z1963⟩,(R u62 Z2783 62),Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4662,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6933,Z2189,Z2189⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z369 71),(R Z4878 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1487 95),(R Z5714 u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2428,Z7202,Z2428,Z2428⟩,Z3613⟩,⟨⟨Z678,Z5044,Z678,Z678⟩,⟨(R u52 Z1824 52),Z5841,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2661 u116 116) u123 123),Z7541,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3866⟩,⟨⟨(R u20 Z926 20),(R Z5470 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1990 7),Z6800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2821,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4462 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R (R Z5515 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2044,Z6836,Z2044,Z2044⟩,Z2878⟩,⟨⟨Z295,(R Z4748 u76 76),Z295,Z295⟩,⟨(R Z1231 u84 84),(R (R Z5634 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 (R (R Z2292 u76 76) u106 106) 108),(R Z6996 u28 28),(R u108 (R (R Z2292 u76 76) u106 106) 108),(R u108 (R (R Z2292 u76 76) u106 106) 108)⟩,Z3376⟩,⟨⟨(R u90 Z483 90),(R (R Z4966 u32 32) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1700 65),Z5748,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2487 108),Z7296,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3713⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5243 u32 32) u96 96),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1895,Z6407,Z1895,Z1895⟩,⟨(R u52 Z2683 52),Z7705,(R u52 Z2683 52),(R u52 Z2683 52)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4542,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,Z5575,Z1075,Z1075⟩,⟨Z2071,Z6886,Z2071,Z2071⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4826 u32 32) u76 76) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1317 90),Z5657,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2345 u125 125),Z7068,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3437⟩,⟨⟨Z557,Z4996,Z557,Z557⟩,⟨Z1754,(R Z5777 u106 106),Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z7420,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5290,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1931,Z6737,Z1931,Z1931⟩,⟨Z2761,Z7818,Z2761,Z2761⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1115,Z1115⟩,⟨(R u121 Z2121 121),Z6911,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z341 7),(R (R Z4849 u76 76) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,Z5693,Z1381,Z1381⟩,⟨(R u126 Z2384 126),Z7153,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3525⟩,⟨⟨Z650,Z5021,Z650,Z650⟩,⟨Z1797,Z5817,Z1797,Z1797⟩,⟨(R Z2611 u122 122),Z7469,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3830⟩,⟨⟨Z859,(R (R Z5434 u32 32) u96 96),Z859,Z859⟩,⟨Z1969,Z6780,Z1969,Z1969⟩,(R u62 Z2790 62),Z4244⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4680,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2213 u44 44),Z6938,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4884 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),Z5722,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u127 Z2435 127),Z7216,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3644⟩,⟨⟨Z685,Z5049,Z685,Z685⟩,⟨Z1831,Z5850,Z1831,Z1831⟩,⟨(R u52 Z2667 52),Z7583,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3875⟩,⟨⟨(R Z964 u84 84),Z5482,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z6806,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2850 u63 63),(R (R Z4424 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26608 ok26608)
