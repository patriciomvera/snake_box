import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s41480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 6510092319) (lf 123153758814219) (lf 6510092319) (lf 6510092319)) (node (lf 4765294659) (lf 9150449853951027707962) (lf 4765294659) (lf 4765294659)) (node (lf 14967070879) (lf 891813891356016662) (lf 14967070879) (lf 14967070879))) (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10994466657705893576714) (lf 1035951066443415576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874766020804) (lf 1035947769519194202) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 7315497005) (lf 909828291610361904) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 954848891969896476) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 837764092583575592) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 936849886690279432) (lf 1712209) (lf 1712209)) (lf 1153058409375531192)) (node (node (lf 48929945329673) (lf 1035927978913873974) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 837764097147093036) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 999900281742016524) (lf 53332287332377) (lf 53332287332377)) (lf 3375389))) (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 6644080675) (lf 1116978477548142616) (lf 6644080675) (lf 6644080675)) (node (lf 1459212463857246212) (lf 981886981804605498) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1153045214564942032) (lf 7674701303260138422298) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 85770363011100) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 114361558327376) (lf 14698537163) (lf 14698537163)) (node (lf 7449747505) (lf 8781695110963702595632) (lf 7449747505) (lf 7449747505))) (node (node (lf 1812111379) (lf 100064618266664) (lf 1812111379) (lf 1812111379)) (node (lf 450611) (lf 1116992771199516712) (lf 450611) (lf 450611)) (node (lf 1745107) (lf 7231790286609372577804) (lf 1745107) (lf 1745107)) (lf 17248821441)) (node (node (lf 120409073885339) (lf 102263037575179) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 8191029990041315360788) (lf 1794139) (lf 1794139)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 981879282806915096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468216364241534982) (lf 8265123235300205346880) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 108203214782563847118798886) (lf 7969786163542802956324) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980775231620) (lf 94560952975371) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 7084387479601361141788) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301387) (lf 5682272789415183171592) (lf 121510062301387) (lf 121510062301387)) (node (lf 13651140118577370775602) (lf 8191291225207982391364) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 5704425491) (lf 126452897726504) (lf 5704425491) (lf 5704425491)) (node (lf 34638307581975) (lf 105561572507688) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530389) (lf 7010456379322219577356) (lf 119311307530389) (lf 119311307530389)) (lf 3260681)) (node (node (lf 103914386186389) (lf 105561572507659) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823216672815) (lf 9150422830154240180278) (lf 69823216672815) (lf 69823216672815)) (node (lf 999920078253867210) (lf 828759098391920660) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211569))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 954868679756480536) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564335815) (lf 1008918475173527628) (lf 14564335815) (lf 14564335815)) (node (lf 8121032807) (lf 909828290939273254) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433745) (lf 136347495104523) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 9150503880653881835548) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8560027915313891016712) (lf 5302214727) (lf 5302214727)) (lf 16577781943)) (node (node (lf 84022336846697872777953286) (lf 1008900880973791243) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 1117015860944044072) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577667223) (lf 8781397853597086302220) (lf 16577667223) (lf 16577667223)) (lf 3195157)) (node (node (lf 2080595991) (lf 1117009264881107028) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 7674755343157132083220) (lf 1826911) (lf 1826911)) (lf 3440955)))) (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 6509797393) (lf 126452293746699) (lf 6509797393) (lf 6509797393)) (node (lf 6644359235) (lf 8265060181606887161914) (lf 6644359235) (lf 6644359235)) (node (lf 6510338137) (lf 1071957876451164182) (lf 6510338137) (lf 6510338137))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 126452293746712) (lf 11611234467) (lf 11611234467)) (node (lf 1044953874766020744) (lf 1117015861346893920) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 7449927727) (lf 1044936280431722544) (lf 7449927727) (lf 7449927727))) (node (node (lf 401425) (lf 981870486713761803) (lf 401425) (lf 401425)) (node (lf 4362477609) (lf 981879282806915112) (lf 4362477609) (lf 4362477609)) (node (lf 5436448785) (lf 7969849198544423469064) (lf 5436448785) (lf 5436448785)) (lf 25502367852)) (node (node (lf 32437539397651) (lf 100064618856502) (lf 32437539397651) (lf 32437539397651)) (node (lf 11585104751532957843482) (lf 8486367059599694495788) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691900407449987481624) (lf 7453376395475658784780) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3490077))) (node (node (node (lf 1335431) (lf 3260753) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 102258474024984) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 9150620990736868098106) (lf 117111747289283) (lf 117111747289283)) (node (lf 1900740) (lf 7969903251635556663322) (lf 1900740) (lf 1900740))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 8043555121041219354652) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921925) (lf 6493884492663606050824) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657385143260479536) (lf 936853188446388286) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 10403094675) (lf 105562176487464) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 954865381221548072) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 7969660049559096819724) (lf 1794259) (lf 1794259)) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 954868683447631936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12684992669) (lf 981879285223211052) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002698) (lf 7453178241490100633620) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3457321))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 864791188308672536) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106338197510) (lf 9150593972437638709312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288199) (lf 1044936279626416164) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 105557411430407) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 8264979100320919928860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 828744803935240200) (lf 114912724033677) (lf 114912724033677)) (lf 16510501042)) (node (node (lf 5704425477) (lf 136347495235595) (lf 5704425477) (lf 5704425477)) (node (lf 11437512780695877238806) (lf 1035940071326973992) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573217428) (lf 8191048000041778364428) (lf 990910679573217428) (lf 990910679573217428)) (lf 3195149)) (node (node (lf 121506572181645) (lf 1008918473160097803) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691405495) (lf 8043645207327418089526) (lf 106115691405495) (lf 106115691405495)) (node (lf 999919527894007962) (lf 891813891221798932) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375413))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 954875276826345496) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564253833) (lf 9150566961834990714964) (lf 14564253833) (lf 14564253833)) (node (lf 16712016103) (lf 1044936279760633894) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695883) (lf 85771235426332) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 8486457122796149047324) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 7453232278088559411208) (lf 7449731143) (lf 7449731143)) (lf 206716307161192)) (node (node (lf 100615985488019) (lf 1116987273641295883) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 136347898544168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 7969759128750899150860) (lf 16577716423) (lf 16577716423)) (lf 3162391)) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 981884782781349942) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364451407) (lf 7969687076654419230742) (lf 69825364451407) (lf 69825364451407)) (lf 3162431)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 6510092305) (lf 774704900767711256) (lf 6510092305) (lf 6510092305)) (node (lf 14161584323) (lf 8043735281518988918842) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 7969741122048971030554) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 614411) (lf 3391869) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 837755296490520604) (lf 12550758563) (lf 12550758563)) (node (lf 12175202411205714526218) (lf 666609718919331852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 7674737344151785357360) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1008892087766876188) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 94566456066088) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206735) (lf 5534689831825006821388) (lf 15101206735) (lf 15101206735)) (lf 17181671612)) (node (node (lf 85231410240267290920763402) (lf 954865384644313146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 8043699245025388494892) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777877) (lf 7969903243938975268876) (lf 1777877) (lf 1777877)) (lf 3244321))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 119852807553048) (lf 12013887651) (lf 12013887651)) (node (lf 1679557) (lf 8265060184905422045248) (lf 1679557) (lf 1679557)) (node (lf 15570862244) (lf 828753601907441700) (lf 15570862244) (lf 15570862244))) (node (node (lf 95118293049477) (lf 126452897726475) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 7084369465202851627036) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710733) (lf 7674476113383164837896) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007735) (lf 909834889216999492) (lf 1007735) (lf 1007735))) (node (node (lf 12013723795) (lf 112159514787880) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1116994970222805032) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 6051207673089068548108) (lf 14698569875) (lf 14698569875)) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 1008911878707740736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244511) (lf 1035922480751755308) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825607806998102042) (lf 828752501322055700) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260715))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 864793387331960856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1892551) (lf 1116998269160849472) (lf 1892551) (lf 1892551)) (node (lf 135805726941351) (lf 7305703377987562766374) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647179) (lf 116557561364504) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 7822284264148849655836) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769868) (lf 7969687068957837836296) (lf 990906280989769868) (lf 990906280989769868)) (lf 8121147447)) (node (node (lf 85771907383428) (lf 837764097751072812) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091751) (lf 1035944469373550632) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054547) (lf 7453223273088327909388) (lf 14967054547) (lf 14967054547)) (lf 3326221)) (node (node (lf 990895282651873420) (lf 112158642372619) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105015911309487) (lf 864791192469504054) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853149) (lf 999900282278887444) (lf 14832853149) (lf 14832853149)) (lf 3506485))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 981901273039798296) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027366537) (lf 1008922873220038740) (lf 14027366537) (lf 14027366537)) (node (lf 16040681643) (lf 909828291207708714) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433759) (lf 819740903148535836) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 828759097586614280) (lf 14966989007) (lf 14966989007)) (lf 141303956185305)) (node (node (lf 1677910037) (lf 864791193073483830) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8043600165833586163756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621060294) (lf 7453277316283856453644) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3293463)) (node (node (lf 14966579355) (lf 1117012562409111563) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 9150620988537844842550) (lf 106115557171377) (lf 106115557171377)) (node (lf 105785658228184424664121374) (lf 828753600967917590) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207314849808) (lf 954848888546885656) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1613893) (lf 954865384040333370) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 828759098794573850) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1663115) (lf 3506557) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 981870486713860124) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980291) (lf 101166076616740) (lf 13758980291) (lf 13758980291)) (node (lf 7449976913) (lf 7674755358550294872112) (lf 7449976913) (lf 7449976913))) (node (node (lf 14027202705) (lf 85770362912779) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 954863182198259752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 6272559594774731063308) (lf 15101206673) (lf 15101206673)) (lf 14093884496544902398014)) (node (node (lf 102815008792731) (lf 1008908577555300363) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 918828890439909420) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 2040025) (lf 8781695091172493295628) (lf 2040025) (lf 2040025)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773096719422698307588) (lf 8456044568) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14295867589) (lf 8265096213702441074752) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 828755800930730020) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6346382602072256233604) (lf 9060024344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 8264961085922410414108) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386380) (lf 6124985639985762959368) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007699) (lf 1071965575314260038) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 123151745089543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669939732) (lf 981890277923356712) (lf 20669939732) (lf 20669939732)) (node (lf 1531272257522516036) (lf 6051225687487578062860) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3383707)) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956079) (lf 7822257256844736544822) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 7969741118750436147220) (lf 122610245066955) (lf 122610245066955)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1008908577555300376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027382981) (lf 954875279644983372) (lf 14027382981) (lf 14027382981)) (node (lf 1071984270166769830) (lf 8781442903887011250214) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 81605370723245044590002182) (lf 123151744958475) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 864776898818342940) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 828752500516749320) (lf 5436465227) (lf 5436465227)) (lf 16712130791)) (node (node (lf 954848892909928580) (lf 954857684640038923) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 1035947767908483112) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716441) (lf 7305658327697637818380) (lf 16577716441) (lf 16577716441)) (lf 3260687)) (node (node (lf 253979) (lf 1008922873824018516) (lf 253979) (lf 253979)) (node (lf 864796144299327646) (lf 9150503894947532996662) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832804045) (lf 7969849205141493235732) (lf 14832804045) (lf 14832804045)) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 3424627) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940892388331913224) (lf 116556688949272) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 15638143185) (lf 8486511200076538052698) (lf 15638143185) (lf 15638143185)) (node (lf 1654954) (lf 1044936280029069354) (lf 1654954) (lf 1654954))) (node (node (lf 1187857) (lf 837755296490422283) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 1008892086894460956) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 8560081958509419560968) (lf 16040714443) (lf 16040714443)) (lf 1153058410315186392)) (node (node (lf 5972893719) (lf 954863182198259723) (lf 5972893719) (lf 5972893719)) (node (lf 136352328261814) (lf 7527109346167288709164) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568620961942) (lf 882806691430170636) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3244315)) (node (node (lf 999903581552459926) (lf 1035951066443415563) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151792) (lf 7822284280641524072506) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 123710025195679) (lf 7305703369191469744150) (lf 123710025195679) (lf 123710025195679)) (lf 3522881))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 90117) (lf 90117)) (node (lf 4362313753) (lf 1117019160485757030) (lf 4362313753) (lf 4362313753)) (node (lf 5033730115) (lf 864793391492759610) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708908190) (lf 936849887629803542) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 9740061028098951421958) (lf 3449251) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 10994520702001000833034) (lf 1117015860944044056) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 972891882010476680) (lf 1117012562812010586) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1957999) (lf 936849889374634032) (lf 1957999) (lf 1957999))) (node (node (lf 139273) (lf 954848888546885643) (lf 139273) (lf 139273)) (node (lf 3288703017) (lf 864785690750451752) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 972878683709308936) (lf 5436465229) (lf 5436465229)) (lf 1040507)) (node (node (lf 5972893705) (lf 1035927976698888203) (lf 5972893705) (lf 5972893705)) (node (lf 34638576050203) (lf 7527136367765052981292) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 1044936278015803404) (lf 66526426865689) (lf 66526426865689)) (lf 3391773))) (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 2886000675) (lf 85770362912792) (lf 2886000675) (lf 2886000675)) (node (lf 13758931139) (lf 8486511182484352008250) (lf 13758931139) (lf 13758931139)) (node (lf 1153045214564909264) (lf 7969849208440028119066) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416805) (lf 7084324429206577840156) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698504387) (lf 5460866824533992112136) (lf 14698504387) (lf 14698504387)) (node (lf 7315726385) (lf 882809992917844030) (lf 7315726385) (lf 7315726385))) (node (node (lf 1812127763) (lf 100059182333963) (lf 1812127763) (lf 1812127763)) (node (lf 483379) (lf 100064014286888) (lf 483379) (lf 483379)) (node (lf 14698586323) (lf 7305577262904345001996) (lf 14698586323) (lf 14698586323)) (lf 141303889002688)) (node (node (lf 120407194820755) (lf 918839882200645643) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107357) (lf 954857687458938924) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905995) (lf 6051225691885624573972) (lf 52232909905995) (lf 52232909905995)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 1008900880973791256) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106338197510) (lf 9150566950839874437184) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726957799) (lf 8560081973902582349860) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 139275) (lf 100064618266648) (lf 139275) (lf 139275)) (node (lf 846773498580123812) (lf 7527109337371195686940) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082829) (lf 6051207670890045292552) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 8560262142076933308496) (lf 2023635) (lf 2023635))) (node (node (lf 1946361877) (lf 126450682626059) (lf 1946361877) (lf 1946361877)) (node (lf 65425170161687) (lf 954875276826345512) (lf 65425170161687) (lf 65425170161687)) (node (lf 117112149942421) (lf 7305604284502109274124) (lf 117112149942421) (lf 117112149942421)) (lf 3293449)) (node (node (lf 103914386186381) (lf 954875280248963148) (lf 103914386186381) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 837769594705231926) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867162) (lf 7969786154746709934100) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244337))) (node (node (node (lf 13221798021) (lf 3424615) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 981890277923356696) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638077639) (lf 9150621000632472748108) (lf 15638077639) (lf 15638077639)) (node (lf 7047274537) (lf 936849888703545382) (lf 7047274537) (lf 7047274537))) (node (node (lf 1695889) (lf 136348770959384) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 918820094346887196) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 6494001586253917896712) (lf 6375989323) (lf 6375989323)) (lf 2023607)) (node (node (lf 10256524826167014998022) (lf 1035922481355735084) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505322663) (lf 123153758814248) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967005383) (lf 828755799320117260) (lf 14967005383) (lf 14967005383)) (lf 3227925)) (node (node (lf 4228112411) (lf 1117009263874179083) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 954863185017077814) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701915) (lf 7969903248337021779988) (lf 69825498701915) (lf 69825498701915)) (lf 3473723)))) (node (node (node (node (lf 155655) (lf 3227975) (lf 155655) (lf 155655)) (node (lf 6510092317) (lf 136348502573176) (lf 6510092317) (lf 6510092317)) (node (lf 6644392003) (lf 8486421110491804434490) (lf 6644392003) (lf 6644392003)) (node (lf 6510338129) (lf 7969849206241004863510) (lf 6510338129) (lf 6510338129))) (node (node (lf 106507) (lf 3187075) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 136347898544152) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 1117019159881777254) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1071957878195994672) (lf 8523735087) (lf 8523735087))) (node (node (lf 663569) (lf 981870490002604060) (lf 663569) (lf 663569)) (node (lf 4362477585) (lf 1008900880973791272) (lf 4362477585) (lf 4362477585)) (node (lf 12396644407632502292496) (lf 7453367386077380771848) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105565)) (node (node (lf 50029725442067) (lf 100064014286859) (lf 50029725442067) (lf 50029725442067)) (node (lf 11585104749883086422042) (lf 9150449846254446313516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1549304248486494232) (lf 8560181039900245147660) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3522845))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 105557411561496) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 1035930177333149754) (lf 13758931139) (lf 13758931139)) (node (lf 1900708) (lf 8560226083593100328986) (lf 1900708) (lf 1900708))) (node (node (lf 95118293082253) (lf 85771235328007) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532859376786292748) (lf 9150359765465805717532) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162635) (lf 828739306377019400) (lf 59928820162635) (lf 59928820162635)) (node (lf 1657385143260282928) (lf 972881985465417790) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12013707411) (lf 105557411561483) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 981886979388424232) (lf 12550856883) (lf 12550856883)) (node (lf 1728707) (lf 8191020978444014092300) (lf 1728707) (lf 1728707)) (lf 3260675)) (node (node (lf 8043492070650799079562) (lf 981890277923356683) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002650) (lf 7969687075554907602964) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1008906378532012056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1008911878103760960) (lf 1630403) (lf 1630403)) (node (lf 135805324288167) (lf 7674755351953225105444) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 90119) (lf 105557411430411) (lf 90119) (lf 90119)) (node (lf 846773498580074636) (lf 9150422815860589019164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510062301325) (lf 7969669054559328321544) (lf 121510062301325) (lf 121510062301325)) (lf 2023543)) (node (node (lf 83418980732527781374738436) (lf 9060728872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091763) (lf 1117004865827602472) (lf 105015777091763) (lf 105015777091763)) (node (lf 972894631594852500) (lf 8559982881516640485388) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244301)) (node (node (lf 846763051944411276) (lf 1035940071326973963) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691405487) (lf 8265006136212335362102) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305051) (lf 909828289731313684) (lf 15101305051) (lf 15101305051)) (lf 3391797))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 981896874993221656) (lf 57727112241161) (lf 57727112241161)) (node (lf 15637995657) (lf 981901275455766612) (lf 15637995657) (lf 15637995657)) (node (lf 1908967) (lf 1071957877524906022) (lf 1908967) (lf 1908967))) (node (node (lf 1302663) (lf 774704906874748956) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 9150539909450900865052) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 7969741112153366380552) (lf 7449862223) (lf 7449862223)) (lf 206716307161176)) (node (node (lf 12282159251) (lf 1116987274916986924) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 6863008545114027376684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 8191120057635816423436) (lf 14966907031) (lf 14966907031)) (lf 3211543)) (node (node (lf 6375858207) (lf 1008926172627337306) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 8486511180285328752694) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451359) (lf 6272631657866327261206) (lf 69825364451359) (lf 69825364451359)) (lf 3244351)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 10625612833327407104016) (lf 819740897712504856) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 13624729795) (lf 8265096210403906191418) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 7453250302382673575962) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 864776894657396764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 101164466003980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 7969885249331675054128) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 837769590141796392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206733) (lf 5682263784414951669772) (lf 15101206733) (lf 15101206733)) (lf 69826438225983)) (node (node (lf 85232590831888008332066826) (lf 954865381221548043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 8265060173910305767468) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 8191264172823892541452) (lf 16711885013) (lf 16711885013)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 801734203301724323) (lf 123151745089560) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1745093) (lf 9150503900445091135552) (lf 1745093) (lf 1745093)) (node (lf 1892455) (lf 7305658340891777351716) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 85770966892568) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 7527091322972686172188) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 5534689829625983565832) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 936856486981271620) (lf 974947) (lf 974947))) (node (node (lf 14161207443) (lf 116557292929064) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 102263037575208) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 6272568601973985820684) (lf 1744981) (lf 1744981)) (lf 3482023)) (node (node (lf 1286173) (lf 1008911876090232843) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 1116987274044571692) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 7969732111551181389844) (lf 122610379350219) (lf 122610379350219)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 100617059360931) (lf 918836583665713176) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893165251) (lf 8043735291414593568844) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 7453277330577507614758) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 119855827861528) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 8043645193033766928412) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 6125057697579801018376) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523800679)) (node (node (lf 954848892909928580) (lf 837764092583575563) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1117009263874179112) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352199) (lf 6272640659568023879692) (lf 14564352199) (lf 14564352199)) (lf 3162383)) (node (node (lf 8117414155484147122316) (lf 981901276059746388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309471) (lf 7822338321638029361206) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 1044936278552674324) (lf 15101305045) (lf 15101305045)) (lf 3522869))) (node (node (node (lf 1368199) (lf 3539313) (lf 1368199) (lf 1368199)) (node (lf 57727649128457) (lf 1008922871206674456) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638143173) (lf 9150621005030519259220) (lf 15638143173) (lf 15638143173)) (node (lf 1949898) (lf 936849888971980842) (lf 1949898) (lf 1949898))) (node (node (lf 1695903) (lf 819740897712504843) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 981870489130188828) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 7305703361494888349704) (lf 16040730831) (lf 16040730831)) (lf 141303956185273)) (node (node (lf 13745439023113) (lf 864791188308672523) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 9150404810258172526636) (lf 136902151184567) (lf 136902151184567)) (node (lf 999917878626533526) (lf 7674638245168773726220) (lf 999917878626533526) (lf 999917878626533526)) (lf 3326231)) (node (node (lf 12819095703) (lf 1117012563684425818) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 1035927978309894198) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913288357932668928030) (lf 7453232285785140805654) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 981870486713761816) (lf 1335331) (lf 1335331)) (node (lf 11953868503918561476612) (lf 8265123232001670463546) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746397716005191888) (lf 7674638252865355120666) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 1008892084880736284) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698520779) (lf 936838890701586468) (lf 14698520779) (lf 14698520779)) (node (lf 7449976881) (lf 7969930285327948841008) (lf 7449976881) (lf 7449976881))) (node (node (lf 936845489248239752) (lf 94560953106439) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105564995960976) (lf 981884780365135912) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322190992) (lf 6493920523659648335884) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884496544365527102)) (node (node (lf 120407194837147) (lf 1035930175722176523) (lf 120407194837147) (lf 120407194837147)) (node (lf 846779546229620890) (lf 8043735273822407524396) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272277) (lf 6124994653782087483412) (lf 15101272277) (lf 15101272277)) (lf 3162407))) (node (node (node (lf 1089541) (lf 3227993) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 837764092583575576) (lf 11611185315) (lf 11611185315)) (node (lf 13758931077) (lf 8486457142587358347328) (lf 13758931077) (lf 13758931077)) (node (lf 56631493189671) (lf 828759099465662500) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7526974222789667537028) (lf 2684551179) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 8486322014807327686684) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 828743704423596040) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007667) (lf 936859785516154954) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 123154362794024) (lf 1220629) (lf 1220629)) (node (lf 169328146415636) (lf 1008911876090232872) (lf 169328146415636) (lf 169328146415636)) (node (lf 1531272257522515988) (lf 6125012663782550487052) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178761)) (node (node (lf 1946329101) (lf 1116998269764829248) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956063) (lf 8043618185729653817398) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066907) (lf 8191102047635353419796) (lf 122610245066907) (lf 122610245066907)) (lf 3506477))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1035930175722176536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564253893) (lf 9150566957436944203852) (lf 14564253893) (lf 14564253893)) (node (lf 1108013067185733798) (lf 855785095410728998) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1187979) (lf 126452897726488) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 7822338307344378200092) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 7305649318299359805448) (lf 5436465223) (lf 5436465223)) (lf 2040055)) (node (node (lf 116558702747780) (lf 981879282806915079) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015642841255) (lf 1117012562409111592) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967054487) (lf 7453232280287582666764) (lf 14967054487) (lf 14967054487)) (lf 3293455)) (node (node (lf 253975) (lf 1008922874092453972) (lf 253975) (lf 253975)) (node (lf 864796144299262110) (lf 918834387998048310) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832803997) (lf 7969876226739257507860) (lf 14832803997) (lf 14832803997)) (lf 3522871))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 1008926169741606936) (lf 1400875) (lf 1400875)) (node (lf 14564335753) (lf 9150593986731289870426) (lf 14564335753) (lf 14564335753)) (node (lf 15973564586) (lf 855785096081817648) (lf 15973564586) (lf 15973564586))) (node (node (lf 1140957193) (lf 837755301926486044) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622121) (lf 9150620974244193681436) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 8781442887394336833544) (lf 14966972615) (lf 14966972615)) (lf 1153058410315186360)) (node (node (lf 48929945346057) (lf 981884780365135883) (lf 48929945346057) (lf 48929945346057)) (node (lf 16644513974) (lf 8043618180232095678508) (lf 16644513974) (lf 16644513974)) (node (lf 1108007568218308758) (lf 909828289194442764) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277083)) (node (node (lf 2080612377) (lf 1117015861950873696) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231119024) (lf 8043645209526441345082) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321423) (lf 7969786155846221561878) (lf 15101321423) (lf 15101321423)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 6509797401) (lf 1117019159478976523) (lf 6509797401) (lf 6509797401)) (node (lf 5033746499) (lf 7822338323837052616762) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 972878684648833046) (lf 1843297) (lf 1843297))) (node (node (lf 9731907717) (lf 3473785) (lf 9731907717) (lf 9731907717)) (node (lf 10994520702000933650442) (lf 123153758814232) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044949476048404616) (lf 9150621011627589025888) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8523735143) (lf 972878686393663536) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473609) (lf 954848892238331932) (lf 3288473609) (lf 3288473609)) (node (lf 4362477613) (lf 918828887084204072) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 1044936277747367944) (lf 6510223439) (lf 6510223439)) (lf 1007707)) (node (node (lf 1269787) (lf 1116992772206690358) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 7822284272944942678060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769369) (lf 7453340366678639755276) (lf 66526963769369) (lf 66526963769369)) (lf 3440925))) (node (node (node (lf 1138823) (lf 3211601) (lf 1138823) (lf 1138823)) (node (lf 3422904355) (lf 94560953106456) (lf 3422904355) (lf 3422904355)) (node (lf 14295802051) (lf 9150593969139103825978) (lf 14295802051) (lf 14295802051)) (node (lf 1153045214430691536) (lf 7969885237237047148570) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 81000834017453136398098442) (lf 3473791) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11068262641749675245580) (lf 7527046286976412385308) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 6051162634893771505672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7047094321) (lf 891817192172601406) (lf 7047094321) (lf 7047094321))) (node (node (lf 5570256915) (lf 102263641554984) (lf 5570256915) (lf 5570256915)) (node (lf 417827) (lf 864793387331960872) (lf 417827) (lf 417827)) (node (lf 14295916739) (lf 7453151215494289850380) (lf 14295916739) (lf 14295916739)) (lf 3187075)) (node (node (lf 120409073901723) (lf 954868679756480519) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559213) (lf 8265123224305089069100) (lf 12953559213) (lf 12953559213)) (node (lf 52232909905947) (lf 6125012668180596998164) (lf 52232909905947) (lf 52232909905947)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 1116987273641295896) (lf 56628540153895) (lf 56628540153895)) (node (lf 1468229558381068294) (lf 981890280339488832) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 131407277777095) (lf 855785095276511268) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 102263641554968) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 7822257242551085383708) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 6124994647185017716744) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 8781623070961850581072) (lf 2023603) (lf 2023603))) (node (node (lf 5704458261) (lf 126453166161960) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544503578662) (lf 981896874993221672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 7453178237092054122508) (lf 119311307415701) (lf 119311307415701)) (lf 3326217)) (node (node (lf 121506572230797) (lf 954875276826345483) (lf 121506572230797) (lf 121506572230797)) (node (lf 96114251527134608588390430) (lf 7527136373262611120182) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999920078253801626) (lf 855785094202769428) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260721))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 1116998268757737496) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027382921) (lf 1117004866230616140) (lf 14027382921) (lf 14027382921)) (node (lf 66527500754985) (lf 972878685722574886) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302667) (lf 9060728856) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 8043735265026314502172) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 828753600028393480) (lf 7449731147) (lf 7449731147)) (lf 2039929)) (node (node (lf 10256632915856673923078) (lf 1035922479140667403) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505322647) (lf 1117019159478976552) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005335) (lf 7305676342096147333132) (lf 14967005335) (lf 14967005335)) (lf 3277077)) (node (node (lf 6375596059) (lf 116557293273172) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 8265123229802647207990) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701903) (lf 8191291198819703324692) (lf 69825498701903) (lf 69825498701903)) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 4362280977) (lf 136347898544139) (lf 4362280977) (lf 4362280977)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 6510288977) (lf 7969732114849716273178) (lf 6510288977) (lf 6510288977))) (node (node (lf 221195) (lf 3219847) (lf 221195) (lf 221195)) (node (lf 102816082649251) (lf 774704900767809564) (lf 102816082649251) (lf 102816082649251)) (node (lf 50032947060803) (lf 101164197568520) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 7305793455477668479024) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 1008892084880637959) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1035922479140667432) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448525) (lf 7674728314962298044424) (lf 14027448525) (lf 14027448525)) (lf 2105533)) (node (node (lf 50031738724379) (lf 864793387331960843) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 864785694911365164) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248956297240) (lf 8781541968785162420236) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3178785))) (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 112155286634520) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 1116994970625966138) (lf 14295802051) (lf 14295802051)) (node (lf 15570862244) (lf 8781587012478017601562) (lf 15570862244) (lf 15570862244))) (node (node (lf 112710479126669) (lf 9060024331) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532857727317475340) (lf 774704906270769180) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921869) (lf 7231754255613330292744) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385142991847472) (lf 1044939579503476798) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14161191059) (lf 112155286634503) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1008908577555300392) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 8559955859918876213260) (lf 1728659) (lf 1728659)) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 981890281211904064) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244535) (lf 1008900882987483180) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844702937114) (lf 6125057704176870785044) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1116992771199516696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695943) (lf 9150620994035402981440) (lf 1695943) (lf 1695943)) (node (lf 128108608413863) (lf 828755801064947750) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253963) (lf 112159246352408) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 837755301054070812) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 8191029983444245594120) (lf 990906280989769924) (lf 990906280989769924)) (lf 8523817079)) (node (node (lf 117108525670547) (lf 8456044555) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 112158642372648) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 8781343810401557757964) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260685)) (node (node (lf 990878240020267148) (lf 1117004866834595916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691405471) (lf 8486367065097252634678) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853205) (lf 936849887495585812) (lf 14832853205) (lf 14832853205)) (lf 3424565))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 1008918473160097816) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564335813) (lf 8486511196778003169364) (lf 14564335813) (lf 14564335813)) (node (lf 16712016103) (lf 7674755353052736733222) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433735) (lf 774704900767711243) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 954848891365916700) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 8560036922513145774088) (lf 14027448523) (lf 14027448523)) (lf 206716307046488)) (node (node (lf 12282224791) (lf 94566456066059) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716375) (lf 8560054939110678544396) (lf 16577716375) (lf 16577716375)) (lf 3227927)) (node (node (lf 10671579287) (lf 1035947767908483083) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 9150593966940080570422) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913288357932669026382) (lf 6493992586751244533782) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3277119)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 10625756948515482959888) (lf 837755296490422296) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 14161633475) (lf 8486457139288823463994) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 7674611231267590848538) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1269899) (lf 3441021) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 918820090991149084) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 909804098797781004) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 8560181059691454447664) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456905) (lf 1116978478555529244) (lf 11879456905) (lf 11879456905)) (node (lf 105564995961004) (lf 864791188308672552) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027432081) (lf 6051198665889813790732) (lf 14027432081) (lf 14027432081)) (lf 14093884496544902529118)) (node (node (lf 85232590957989897410068490) (lf 981886979388424203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 8486421102795223040044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1843417) (lf 8560199054298754662412) (lf 1843417) (lf 1843417)) (lf 3326241))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 126450682626072) (lf 1351717) (lf 1351717)) (node (lf 14295801989) (lf 918839885556187200) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 7969741127546529169444) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552835717) (lf 85763786211339) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059301) (lf 7822239228152575868956) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386436) (lf 5682263782215928414216) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974931) (lf 1071964475802632260) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 116553870016523) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 918839882200645672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369429) (lf 6493929530858903093260) (lf 48933972369429) (lf 48933972369429)) (lf 3514795)) (node (node (lf 1946378261) (lf 1008911878976176192) (lf 1946378261) (lf 1946378261)) (node (lf 35738356211759) (lf 7084387493895012302902) (lf 35738356211759) (lf 35738356211759)) (node (lf 121510733439131) (lf 828753600833699860) (lf 121510733439131) (lf 121510733439131)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 127005875298467) (lf 954865381221548056) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503777987) (lf 8265096220299510841420) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365787996358) (lf 7969786164642314584102) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 647199) (lf 123151744958471) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 8265006121918684200988) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989720716) (lf 6272631650169745866760) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523800631)) (node (node (lf 116558702747794) (lf 864785690750451723) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802505339063) (lf 116556688949288) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352151) (lf 828753600296828940) (lf 14564352151) (lf 14564352151)) (lf 3211535)) (node (node (lf 990895282651824268) (lf 981901273039798283) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 7084410014100092207262) (lf 8043699250522946633782) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101305037) (lf 1071957876316946452) (lf 15101305037) (lf 15101305037)) (lf 3359031))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929636) (lf 1035944469373550616) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14564237449) (lf 1035944470984310868) (lf 14564237449) (lf 14564237449)) (node (lf 1949866) (lf 972878685991010346) (lf 1949866) (lf 1949866))) (node (node (lf 1695919) (lf 837755296490422279) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 8486511165991677591580) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 7453277314084833198088) (lf 13893198023) (lf 13893198023)) (lf 141303956054201)) (node (node (lf 48929945346069) (lf 918834384642424843) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886417590) (lf 819749698637578284) (lf 12886417590) (lf 12886417590)) (node (lf 1108007568621060246) (lf 7969786150348663422988) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162395)) (node (node (lf 14966579351) (lf 119855223881739) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 1116992771602710582) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12913288357382577569822) (lf 6494019608349008805910) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 1008892084880637976) (lf 2617548835) (lf 2617548835)) (node (lf 1459208065340948484) (lf 8486484160886587736122) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1013431976714764496) (lf 7969786158045244817434) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1035913683047612444) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439491) (lf 101166210834470) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449944145) (lf 8560262124484747264048) (lf 7449944145) (lf 7449944145))) (node (node (lf 1204243) (lf 94567060045864) (lf 1204243) (lf 1204243)) (node (lf 105564995944592) (lf 1008906378532012072) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (lf 17249018081)) (node (node (lf 102814874558611) (lf 1116994971229945914) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 8265096202707324796972) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930389) (lf 828744804740546580) (lf 136904298930389) (lf 136904298930389)) (lf 3211559))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 918828887084204056) (lf 11611185285) (lf 11611185285)) (node (lf 14295801989) (lf 9150539929242110165056) (lf 14295801989) (lf 14295801989)) (node (lf 65428391780423) (lf 7305703376888051138596) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 7527046280383705464964) (lf 9328459800) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 9150404801462079504412) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 7969660047360073564168) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811059) (lf 972891881070067792) (lf 811059) (lf 811059))) (node (node (lf 15944596496403) (lf 123151745089547) (lf 15944596496403) (lf 15944596496403)) (node (lf 20669825044) (lf 1035933474257109032) (lf 20669825044) (lf 20669825044)) (node (lf 1531270608053633044) (lf 6272586616372495335436) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529)) (node (node (lf 1279038238836817932) (lf 1116998268757737483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 8264979114614571089974) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 828755799856988180) (lf 122610245001371) (lf 122610245001371)) (lf 3522861))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 1116994970222805016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15637995717) (lf 981896877409255500) (lf 15637995717) (lf 15637995717)) (node (lf 1108016365720617126) (lf 882806693175001126) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187975) (lf 126450682494987) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 8043699236229295472668) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 7453223270889304653832) (lf 6376005711) (lf 6376005711)) (lf 16712130743)) (node (node (lf 1237015) (lf 981879282806915083) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 119855223881768) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577667271) (lf 7674593209172499939340) (lf 16577667271) (lf 16577667271)) (lf 3326223)) (node (node (lf 516127) (lf 1035944471588290644) (lf 516127) (lf 516127)) (node (lf 864796144030826654) (lf 8265096208204882935862) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832738461) (lf 7969885233938512265236) (lf 14832738461) (lf 14832738461)) (lf 3359035))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747504683) (lf 1117012562409111576) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638077577) (lf 1008926171754922074) (lf 15638077577) (lf 15638077577)) (node (lf 893005) (lf 882806693846089776) (lf 893005) (lf 893005))) (node (node (lf 139277) (lf 864776894657298443) (lf 139277) (lf 139277)) (node (lf 3288719401) (lf 1116978477951549468) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 855785093397463048) (lf 16040714439) (lf 16040714439)) (lf 1153058410315055288)) (node (node (lf 1677893641) (lf 1008906381149601846) (lf 1677893641) (lf 1677893641)) (node (lf 136352328261814) (lf 8264979109117012951084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 936849886958714892) (lf 1777753) (lf 1777753)) (lf 3293467)) (node (node (lf 4362330141) (lf 1117015860944044043) (lf 4362330141) (lf 4362330141)) (node (lf 1153027620096901296) (lf 8265006138411358617658) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321375) (lf 8781442895090918227990) (lf 15101321375) (lf 15101321375)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 4362313745) (lf 1117019160754192486) (lf 4362313745) (lf 4362313745)) (node (lf 5570617411) (lf 8043699252721969889338) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 1044936278686892054) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 79174032212100) (lf 3506553) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745468587) (lf 1117019159478976536) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874094915720) (lf 1035951068054077536) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449927759) (lf 999900284157935664) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 981870486713761799) (lf 5435957257) (lf 5435957257)) (node (lf 3288702993) (lf 954857684640038952) (lf 3288702993) (lf 3288702993)) (node (lf 6510223437) (lf 1071957875511640072) (lf 6510223437) (lf 6510223437)) (lf 1007675)) (node (node (lf 32437673631771) (lf 1116992771199516683) (lf 32437673631771) (lf 32437673631771)) (node (lf 11585104751532957909018) (lf 8043645201829859950636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1549291054346960920) (lf 7969849200743446724620) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3473693))) (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 100059182333976) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 1008908579568877626) (lf 1614019) (lf 1614019)) (node (lf 15637979301) (lf 7674755346455666966554) (lf 15637979301) (lf 15637979301))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532859376786292772) (lf 7822194192156302082076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 6272523563778688778248) (lf 1679437) (lf 1679437)) (node (lf 1657385143260479568) (lf 909831590682116158) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10134659219) (lf 102258474024971) (lf 10134659219) (lf 10134659219)) (node (lf 417811) (lf 918836583665713192) (lf 417811) (lf 417811)) (node (lf 14295916691) (lf 7674512144379207122956) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 120409073868947) (lf 954868679756480523) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559197) (lf 9150566939844758159404) (lf 12953559197) (lf 12953559197)) (node (lf 52232909840411) (lf 828747003763834900) (lf 52232909840411) (lf 52232909840411)) (lf 3424553))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 837769590141796376) (lf 56628540203047) (lf 56628540203047)) (node (lf 1468229558850871302) (lf 8486511185782886891584) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 131407277777063) (lf 972878685588357156) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 102258473893899) (lf 385041) (lf 385041)) (node (lf 846773498580123788) (lf 8043618171436002656284) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 112713566560397) (lf 6493929528659879837704) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 8781695132953935151192) (lf 1728691) (lf 1728691))) (node (node (lf 5704491029) (lf 136348502523944) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578646) (lf 1008918473160097832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990910679573217476) (lf 7969687071156861091852) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178765)) (node (node (lf 103914386137229) (lf 981896874993221643) (lf 103914386137229) (lf 103914386137229)) (node (lf 96114251522628260181950494) (lf 7822284278442500816950) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 990912328639266970) (lf 882806691967041556) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309873))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 105561572507672) (lf 26940786663433) (lf 26940786663433)) (node (lf 15638143175) (lf 8265123246295321624660) (lf 15638143175) (lf 15638143175)) (node (lf 8121032745) (lf 999900283486847014) (lf 8121032745) (lf 8121032745))) (node (node (lf 1433739) (lf 8455913483) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 8265096193911231774748) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 7305658325498614562824) (lf 6375989319) (lf 6375989319)) (lf 1693419988264484952)) (node (node (lf 10256632915856606773254) (lf 1116987274648551468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 126452293746728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 7453250294686092181516) (lf 14161600663) (lf 14161600663)) (lf 3326229)) (node (node (lf 4228112407) (lf 116556688949259) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 9150566945342316298294) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701855) (lf 7010456384819777716246) (lf 69825498701855) (lf 69825498701855)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 6510092313) (lf 85764591550488) (lf 6510092313) (lf 6510092313)) (node (lf 13624713411) (lf 918836587021303866) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 828753601236353050) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 352267) (lf 3375485) (lf 352267) (lf 352267)) (node (lf 12550791339) (lf 819740897712603164) (lf 12550791339) (lf 12550791339)) (node (lf 99739700883462732043010058) (lf 936823497538797576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 8781532981377116962864) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9731940489) (lf 1008892084880637963) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 1116987273641295912) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573325) (lf 7674755336560062316552) (lf 123709085573325) (lf 123709085573325)) (lf 1810621)) (node (node (lf 50031738740763) (lf 918836583665713163) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 7822338316140471222316) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272277) (lf 7674755338759085572108) (lf 15101272277) (lf 15101272277)) (lf 3211553))) (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 116553870016536) (lf 12013854883) (lf 12013854883)) (node (lf 14295867589) (lf 7822338327135587500096) (lf 14295867589) (lf 14295867589)) (node (lf 1605796) (lf 6494001601647080685604) (lf 1605796) (lf 1605796))) (node (node (lf 112711552868493) (lf 123154362793995) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068532859376786243596) (lf 6863008536317934354460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 42336231399437) (lf 7453115184498247565320) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657384043480219696) (lf 1071961177267748926) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10403111059) (lf 112159246352424) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1035930175722176552) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 1008911876090232839) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244527) (lf 9150620983040286703660) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696388194831515674) (lf 6493992585651732906004) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 100064014286872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503843527) (lf 1035933475868033088) (lf 15503843527) (lf 15503843527)) (node (lf 135805726941383) (lf 828759099599880230) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385035) (lf 116557292929048) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 7527136358968959959068) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 7453178234893030866952) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147495)) (node (node (lf 117108525670533) (lf 819749693805658123) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 1008922871206674472) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679573102740) (lf 828752500785184780) (lf 990910679573102740) (lf 990910679573102740)) (lf 3293453)) (node (node (lf 990895282651873428) (lf 1117004865827602443) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691372703) (lf 9150449851752004452406) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853197) (lf 972878684514615316) (lf 14832853197) (lf 14832853197)) (lf 3473717))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 1117004865827602456) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638077637) (lf 9150593983432754987092) (lf 15638077637) (lf 15638077637)) (node (lf 2040041) (lf 828759099868315690) (lf 2040041) (lf 2040041))) (node (node (lf 1695879) (lf 819740897712504839) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 8265123215508996046876) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 6494019600652427411464) (lf 14027448519) (lf 14027448519)) (lf 141303956299961)) (node (node (lf 819742003734659206) (lf 837769590141796363) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 7527091331768779194412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577519767) (lf 828759097855049740) (lf 16577519767) (lf 16577519767)) (lf 3277079)) (node (node (lf 12819095707) (lf 1117012563415990362) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 1008906380545622070) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913153249393756454942) (lf 7969732112650693017622) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309887)))) (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (node (lf 10625756967207314882576) (lf 864776894657298456) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 945866985711370435) (lf 9150539925943575281722) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709890961617) (lf 7969759136447480545306) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1400971) (lf 3473789) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 954848888546983964) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 101165002874900) (lf 13893214411) (lf 13893214411)) (node (lf 7449976937) (lf 8781541988576371720240) (lf 7449976937) (lf 7449976937))) (node (node (lf 14026940553) (lf 1116978477548142603) (lf 14026940553) (lf 14026940553)) (node (lf 97318457409680) (lf 918834384642424872) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556881) (lf 6124985642184786214924) (lf 123709085556881) (lf 123709085556881)) (lf 14093884496544902529086)) (node (node (lf 87421711769747) (lf 1008908580172857402) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221082) (lf 9150503889449974857772) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16711950553) (lf 8781559983183671934988) (lf 16711950553) (lf 16711950553)) (lf 3195173))) (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (node (lf 3020234789) (lf 136347495235608) (lf 3020234789) (lf 3020234789)) (node (lf 1613957) (lf 8043735284817523802176) (lf 1613957) (lf 1613957)) (node (lf 61029942616103) (lf 8560036937906308562980) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112711552966797) (lf 85771235328024) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 8043600157037493141532) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 6051198663690790535176) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974899) (lf 1044943977549987910) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 119852807553035) (lf 14161240211) (lf 14161240211)) (node (lf 20669939748) (lf 954868679756480552) (lf 20669939748) (lf 20669939748)) (node (lf 48933972254741) (lf 7453160222693544607756) (lf 48933972254741) (lf 48933972254741)) (lf 3547567)) (node (node (lf 1946378253) (lf 1035933476472012864) (lf 1946378253) (lf 1946378253)) (node (lf 69823350956087) (lf 7527109351664846848054) (lf 69823350956087) (lf 69823350956087)) (node (lf 121510733373595) (lf 7010510426915794632724) (lf 121510733373595) (lf 121510733373595)) (lf 3440941))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 981886979388424216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503843527) (lf 9150539935839179931724) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365787996326) (lf 8560081975002093977638) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 647215) (lf 123154362794008) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 9150449837458353291292) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (lf 7986798647)) (node (node (lf 116558232961156) (lf 918828887084204043) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054535) (lf 7010510422517748121612) (lf 14967054535) (lf 14967054535)) (lf 3244303)) (node (node (lf 1302559) (lf 981901276328181844) (lf 1302559) (lf 1302559)) (node (lf 864796144299327662) (lf 8265060179407863906358) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101304989) (lf 7305766418486741418004) (lf 15101304989) (lf 15101304989)) (lf 3408183))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929608) (lf 1117009263874179096) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15637979273) (lf 1117009264277127252) (lf 15637979273) (lf 15637979273)) (node (lf 15973564586) (lf 999900283755282474) (lf 15973564586) (lf 15973564586))) (node (node (lf 7600842271574581133446) (lf 837755301658050588) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 9150593952646429409308) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7969786148149640167432) (lf 14966972619) (lf 14966972619)) (lf 136904835801273)) (node (node (lf 1677910025) (lf 954863185621057590) (lf 1677910025) (lf 1677910025)) (node (lf 136352328261814) (lf 7084387488397454164012) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108004269683425430) (lf 855785093665898508) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195163)) (node (node (lf 14966841503) (lf 1035951068658057312) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231151800) (lf 7527136375461634375738) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321435) (lf 828759098526138390) (lf 15101321435) (lf 15101321435)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1035913683047514136) (lf 2885984291) (lf 2885984291)) (node (lf 1459212463387459588) (lf 9150566947541339553850) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1153045214564942040) (lf 936849887898239002) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 1116978477548240924) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198019) (lf 101166881923120) (lf 13893198019) (lf 13893198019)) (node (lf 7449944113) (lf 8781623053369664536624) (lf 7449944113) (lf 7449944113))) (node (node (lf 1543675923) (lf 94560953106443) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 1035927976698888232) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 17249018049)) (node (node (lf 120407060603027) (lf 1116994970222805003) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 8486457131592242069548) (lf 12953559227) (lf 12953559227)) (node (lf 16711950553) (lf 7969669061156398088212) (lf 16711950553) (lf 16711950553)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3342681) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 954857684640038936) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 954868682575216704) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 7453277329477995986980) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046286980976582794) (lf 94567060045848) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511117) (lf 819740902544556060) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 8191020976244990836744) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 1071984267011932264) (lf 679987) (lf 679987))) (node (node (lf 1946329107) (lf 123154631229480) (lf 1946329107) (lf 1946329107)) (node (lf 1499191) (lf 1116998268757737512) (lf 1499191) (lf 1499191)) (node (lf 1531272257522401300) (lf 828747003226963980) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227913)) (node (node (lf 86322065875085) (lf 105562176995392) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 8486340043499488362550) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410684874907) (lf 7969759133148945661972) (lf 120410684874907) (lf 120410684874907)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 102263037575192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277897) (lf 9150593979034708475980) (lf 13356277897) (lf 13356277897)) (node (lf 1908841) (lf 891813892429758502) (lf 1908841) (lf 1908841))) (node (node (lf 1302673) (lf 136348502523928) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 8486421093999130017820) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 7969732104954111623176) (lf 7449747535) (lf 7449747535)) (lf 2023655)) (node (node (lf 30238650343447) (lf 1008900883591462956) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 1035951066443415592) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564253847) (lf 8560036924712169029644) (lf 14564253847) (lf 14564253847)) (lf 3178773)) (node (node (lf 778271) (lf 1035944469373550603) (lf 778271) (lf 778271)) (node (lf 860289795624386718) (lf 8486457137089800208438) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8265136760400524181660) (lf 8191246162823429537812) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3391803))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 119855223881752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15638143113) (lf 9150621008329054142554) (lf 15638143113) (lf 15638143113)) (node (lf 892973) (lf 891813893100847152) (lf 892973) (lf 892973))) (node (node (lf 3288473613) (lf 954848888546885639) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 819749693805658152) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 891813890416492552) (lf 16040845519) (lf 16040845519)) (lf 1121531562716496056)) (node (node (lf 5972893717) (lf 1008906378532012043) (lf 5972893717) (lf 5972893717)) (node (lf 16644571321) (lf 9150422824656682041388) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769429) (lf 972878683977744396) (lf 66526963769429) (lf 66526963769429)) (lf 3326235)) (node (node (lf 4362330137) (lf 123154363039840) (lf 4362330137) (lf 4362330137)) (node (lf 1597507) (lf 8486367067296275890234) (lf 1597507) (lf 1597507)) (node (lf 14967070927) (lf 855785094336987158) (lf 14967070927) (lf 14967070927)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p41480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c3fe841ca08f00f4051504581c60c6a819c10509c240ca821c4d900ce3e9a221c067088540fe81f80d8a083019c223503f8eae1cfc03f475d8eba03622fac7130be940f638983c6a0770a5418b416380ce05dc0b1503981be03c418b5037867e095a81ac73f104d40ce139872980ce1ca2818c42b0c5d40be3a980d89ebf3d7c1254877912621dc360502d87662c4a815c06704c6010403d502987060f0a3e1c73f0f85409e0bb810304ce0b443d1502580ce010c03e4f6d83ae037c0788713078a0f8418d47a380ce3e9442a87a30492004c0038f6c9f4b019c3a187711f493e6e7cd824ea047019c0bb81648fdb219c3f64f7781b23ddc10c502181be03c418d501f852a0c4a80ecf9f0ef13df600c80d91efa1c9a3d9c8550f65200643d880090231fc4408501b87d60c6a397c72f01b1406602d82b7202f08a411f47558eaa036280ac3831eff03647bf81909f17089c7c5501380ce03ec04f807d20231cfc3a5427f870609fa7aac0731ea9403e17383daa01b023c13f500b84ea1ea4442500987660f92803c8a10fbf224c3ef50059f3e1e423d8c8670f611efe03787be9fff04447ff500390561fc43a8474f8f6621543a7500185ca0c6a7ddc09302220af47dd4fff857a0c5a7fec2e504ad3fee3748ff98e1221fc44988909fef1f3c3d4c8710f513d6e06c8f5b00f93fd606f80eb1f453fce228857a9e97147c2c18f4a9eab0b947aa4ff18cbe08d43154fef8d9a1ba27f6c8a11087224c4214feb8cd218aa7f4c6d10dd20d1413483e49fcf0c241f24881910622023adc75b01b120be449882e9fcb0c8c19c47bf822a3e8a3d5c7ab0f7e0c327f1c58f0a911fce1f287dd8fe61f727f0c323066d3f7e0f783de9fbb0ca41df8386913b227c44e8f468ec31d84446873c9fb713cc07b4fd989fe180a7b0c07103e63d827e3c3231f8d1a3603587590f42036434682509faf0a0406c8f7d0f593f5644587aa9fa7184c2bb4fd1844618fc1284fcf90f61e7a7e6c7910e7f21ec39f4fcb80d2058a7e4c17704253e5e0348f969f8f0cdc79c83869f8b227c3ee4fc381e60f7a7e0c3371f7f3d143744749911a1d2238cced90e313ef676c8f468e731ce444e8f3c9f77016c05c4fb98f3a3eae44687ac9f373e6c3cf4f9580d63eaa3cdc1d9036e0364050872f8ea6222c3a3472d90220364397875c8e4b1e6c3d187250e5a1cec4078f949f6f1d5c06c472981b21d4c3ab87250e521cec4058f959f2a01fa7dac4011f67036422187571f6321ec4054faf8c0615c27d6c7a310aa203a7d5c22304953ea631f8fa7880a11227d2c07b000a05823e0c88d0f813e8e02980869f43026427680f69f3b3e7406c4f999f3203627cfc87b0ed93e763b68f9b90f61d5a7ccc7591e1605827cbc0d90eae1ca43b681668f8f1cb43e34f958012110a7c9c05b047d1da644587689eeb01a47ba4f9180d2010408181771f1f01ec7c6c0d91eb73d6c39d4f8b85e201cc1a882569f13219c3bd4f699ed21e6a7c3c1e102c13e16445879a8eef22343bb4f839116201a7c0c0d90eae1ca440584409eff1ddc7bec88d0ea93dee3c682149ef3042410980d91eef3d6c3c641ad812a06b27bac1231ee703643ab87290eda058a7b8c10f010d3dbe093816e8edf1dbc43387a09edb058403d8f6b8ed23da6445873a9ecf1e3c7b2c88d0ec13d8e39687a29ec30d4c0b74f5f8f460364396875a836302540d84f5d844609220d8c12f03613d6e44587529eb3037c07083de9eaf01cc1788f55844e095a437c6a90e671ccc4374f53804600dc11f4f518e2e3b6644e8739111f223c38447db812a06c21ecc6cd1db10f5e1ec80f107ad10be21785d90a8d1cde39b87da9e733ce43ee4f4f845e1b227a6c66d0df13d2e29d873590661bac39a88869e9302b426a4f478d9a3cf2797cf2f0fb93d1643f87cb91261f2a398c8810e621fdc1f24f439e0a00e23f9c7390fe53d0636a87188fab227c3ea4f3f8c1e20bc449885a9e7b1c0c38c4f3b913a3ce644f87c89e0f0ce43e6c7091e0e1f3279bc455082d21e643c86c09063220c4184f35826a1b22799c84910c21f92420c89f10813cc64208f2f913e21f2796c7310fb20d1a795c8830f993ca617682929e4f173c24d84cc9e4b183c440888310b93c8e36a83b706893c86115822907350ad611482b505253c7e2b5856302713c760378115010d3c6e09581508af3104c2bc4f19824e05423dfc88b0f7d3c5e1d0839a9e2b037c07186029e271b6c37f47e991161fa2788c3a50e213c3e00480050002136c22081631e1b2034785c8670edd192632486c89e1303a407780389e0f220c44a4f0584561b22781c6db0df13c0627f80f69dff17542684efd80de021a426c88b10993bee09381529df3175426a4ef797160e846004ef58a16201c44588228c2b0ba434a4579813213d425245738af21b0c2b946118c2a18443884ef388b215ca778c099081e12fc27684a49ddf1c241f2889111261fd2776c3a90e213bae2ee87109dd316a4773c7091082227c4474ee5845a0a4a771c2a71dc31c243dc8871112d3b7e2ea87109dbb194c7654edb8a22146407b4ed98dd21c5c76bc87d1dab227c44e4ed3826e06aa768c6d10dd5149e292852700713b3e33f83050d5d3b363838329075a0e12765c22d05d6097a25ac67d09693b26182867f054d) (ReplayFast.packedGroup 6 0x3dea879c3db07ba0e8c87950fd85d20c4a87dc2e9062d43e616d8fb6a1ef191433b50f58e7a1e5c11c50f386560e6a878c3eb05ce0c6a877c3cd01ed43b617381f720f143ae0fb8f00803308543c98018a1d31644873c521085d4396306850aa1c71004220509383e601c484950e1842a028486fc7490f1d437627f90b49e030bd478050db8ec61d2a86cd0350a15435e30680831f9a08523a7c29d0e9d435636d86c8a1a70c8c1c250d189660282867c1171df936566c486391b29433639d90cb8ed24292864c3370f961fd41f250c78c1a0852862c2c10e21132e08981c9099602ea861cfc5111d42fe409875d0e76204485f50c187da1c4285fc07f217b002422050058c1208548028fcaa1771e944088444a173204c7bd50b78a6e052a790cf21047d42d617a8694a1673f2c80e8192a16300a411f50af87020f5282cd059010542b602a8efca15718e4854c4010891429e0f98f6ea14b07840918fcaa14713f407b50a185ea0f6a84fc8230a153e1e3b48f86a13b044c26480bc8e9f011c10f809f0e9e0a023d5c08f052e087c3d5509b9f3e3f2a3ccc21f0f320a0284cc4110d91425e0f28812a0f701ec7b58f86a0df0bd41ee506980f6416639d87691f95413e3ea87c8a08f3b6438a503780a63bf2819c89510be183a817c8211129409e3d08f0b02cd404e0bb8f869fbb1b8c1b4436f9f3e059a1b3c3670d8a0dba7d6cfad08913f4609181668eaf01cc3ab4fc780ce41623d5c2cf0f553ef604590369ebf01ac7af4f9b80d63e6a38cc7030e311a3616f868c8f3703f43cd4fa7812240ca7d1c4e120dd1c9603687249f23076c7c8477b85b21dea3cfc06b0f3d09fe047827e9e83041c285489f812241a22fac4eb0be9226e16e904e913301b47e8489789c63e9a449c7031f792246045901287b31c0c1ec488d80ea41ea0b1c1db02c5222e0ed90268887136c22148838116411a43dc7071f8d21e63838fdc90e31c0c7a0407f80ce01fa03dc06700f50206033808080fb019c03e408380ce020a2d8c7050b6116b638285ac8b531c142d44191811a0642124c06b0491028e04580a28503023c1404193811a064a0cac08d032911160368444813f022c04f449181221242220c06d088111260368448888f01b4223424d80d60932128c06b04a1092e035824a849f01ac127416780d2059a0b2c06902c905860348160891f024424740a181160282052c08b014912d628384b4850b023c14244938122124a38ac7030e290e1638383848b5f1c142d745ab8e0a16aa1c5c70707150e263838388870f1c1c1c347178e061c5a38dc7030e350a0e047828290d301c47d14867910621e2431c88310c51f6644187d88f4f220c3d348619126224240ec89310391ed644987b48f07224c3c1483b90f620ea3b1c87b0ec5204e445902e8ff7222c40947f98ff61fe23f3c7fb0fcd1f4e3fd87d28f7b1fec3de478b8ff61e2a42fc86110bd2126430884890672184419482190c220823c4c8610f1121964388864903f21c440f46c1913e1b023f8c7f110d1215e3f88856907f1fc441f482b8fe220aa402c7f11009214e4338852907b219c41e479390ce1e4a393c88d0e4d1ffe44687fe8f2f22343cb470991361c2244ac8990e112246448870890eb225c384472b912a1c22360c8750d81006639580188e4f1c9c00c50958706078c16c83c2a0cf01ac8334f87824601a47c3508b83b2422a7fec0731ff93ca604b8f289e37017c78d42b5812e0ad2252c0990949030604980c0817b024c05e4edd80e63b7212bc07304ad097e039825e84b701cc12d425980e6096212ec07304b90a4e04b82929dcb025c772416f80e205ba05dc093017502e604980b8817f024c05f4ed3812a3b4a0d5c095035506a604a81a8835f02540d74ecb80e63b2a849c2f51fb51eae3d58280a12315b4364508f83060852846c545082e00e27b7c0711edd422e0468121036a064282cc60d20b142263e787b990e21ee2814c3a5058507363908ede8397073438781ca9e07166478147998f321eba3e0c2d302120f8c186477b811e078c1c1877b03211eb63e087ac9ebb1c841d28ede90ab038434a477b8ef60a123f7c6030f6314a42e3477b8f621dea3f5c8550fdd0fee16e806b03c640a41fd8f5c8f3f0b740f183831eba0f1c1fdc79f10f61faa1fac3fb0e1a0fd240cc7f110311dd64458774a10f022c07f82a1008e027a3ccc87b0f3208e2842c2c92107044418d5081812a07c483c475985ca0c5a06cc0d90eb2219c42985eea0ff015478e507d8eb203627b8c05100de3dc283dc11909de03da83cc11920ef13c407b40878052008404350378e5e028a3b6c2e906351d9643387648eaf019c06c80670eae21ec3b6903702c141d61f18212a0932c0c58083b31621201e8248806a0e7023c7cb480b81b21d5c43d880b208141c67c1873aa0df019c048872d208541b63bb8808a0d7401410c5069880a124a7cdcf9b01b1419e16b8f5ca0cb04648305063901220564468814a0c3025c17180f68ea7019c06c875311161cec03f80071ebd417e06c87530eae222c43d873b101601f40048440a0bb01cc17280f6a0b71cf444687ff0839416604190579f9a0862827c1e3011a413a82ac0e320a703d418b505186821e8a827c123209b0d047cb4fa981b21d5c43d880b1f51412e06c87532093)) (q (ReplayFast.packedGroup 6 0x1c4438f89b90e3a27e4045808f1336259433f830505561eec410866f22d2384e31484311395266e25b8a050ba2461c388871f13722824709813b011a023c8ef899b0766464c1c451df834212dc50285d1230e1c4438e89f91c260234045808f23be0a2c69e51e985da0f728f3c5230a8d461e046808f07520e8c4b2899b06460e2c3f187b90cfe461a8f2c2ef0569384e2e887111c2607528e8c59d22dd384e2e884b7140a2824046808f0e3a1c7c4fc89b923ca259405b89cb0cfa45a440d8fc51c2606848e851e5896e281438f89b914121c0c8f1c08b011e478633f83051dc20aaa8efc5d1037e384e0468091011e477c24d85c51c2619cc17784ff0d29477e50487030122022c4e5867d0a0e40bc25c51dd8226146a8edc78b0379476643a87330d5d475e08980bca3ab0c843e98336a35320cc44a516f8b9a148c2a44fe38e0621824a1c5211fc512de25b8a09128621fc43e88431daa45bc4fc91812352272c8ea89ed0a52472a8eac08d012245842d789df0a3a47228e9c5230a9947464cd91cd87660e228d4c94311022824381918f8cfa1caa8b7c94310fe20748b789cb22f719f48b4516f928621fc504870310c245ec048894310fe210c04684b72352277c8b089ed0b9e20bc3ef8783011e45bc8e78913016e47348c791a51335473e046808b230547362e780b70342074a8e5c5cf0d9a126c2e091bfa37e19ca8d4ca09011a02448d491ab13da1734219854ca39310e42a651c78dc615ea8e2c6e306d5470e21991c18a42152a4a1ca090d9a250c37451bf8d06178438a51bd86420edc1a351bb8a4215228dbc4390c5d260e24d9132916317dc2e144b78276023404584b713f246dc4c181bd122622c44cd91b990ba464e3f08f2b1fc922c62eb88b101120234045808f07461c4433e867f1396464c4b251b3883218c24c1c98313da04ec04680910f0a46cc3c051b7930627b409d8a090e060234048888f0e5646ce4208f2b0b5e466635f8338930714a48cc84b713f204ec4c151ad85163c5a4c1ca090e0622543c485cb14121c0c046808b111e06f47e2891310ba266c4c181a1112646862f085c2a33314a425b89f90b9617dc2e0867d0936272a4c1c3ab0b9628241d181a1072e0cac38889830e420edc4dc485d811a023c8b644b7896e277c2bf813b10ba04ec8cc84b713be15fc8d091a713da183c2f091b310fe1e0c3ef882f0a761afc8d651b58b9e126c2e051ad811a022c04781bd0716244c4cd85d1235946ce50484b713be15fc8cf51a1a34e14a44f644b78a4212da3c3c85b0c1d12de8cc813b011a024404591b3122606f43c287870f02220440f8841234215f430485ad085e27b44e585cd096e10642a351b3a33204ec50486cd0bb623742c286eb10fe221c3e5885f1fca183c4cd85e10bc627b48d6c1a10b8546668cc89df235a15f4290842f0a0e272a8d8c4330c5146b609d8a090d9a023404891b10dce21fc43e87830f96210c76a860b0b5a3cf48d689ed0756244c7f2899b074606841cb831f067146c63058a090d9a1bac43e8ed5235f1a7438a51ad8276023404581bca357178c2d651a9811a024428e85230b5e27b28ccc13b0afe469c4f68a090d9a023404591991226250c373887f0f0606f28d3c08d0122458428f91a3908a20c429d51998276468c4cd857f14121b348cc808d011e1f7c417853b234b1afc1c551a38ba2182c2bf8a090d9a0e8c0d081d100b21bac09d8a090d9a22c4044887f10fa20bc76a853b1e7a14741d585c7072e04ac19884a300714686504919f8d9a1baa8cec43109a9466e17683daa33321fc375485d90b621744179197910214ec35a86eaa32b141c33e84b8a32702dc386828b0cf20b2469e8499047a08ec0ce8038a323126401c518f8afe14ec09d81d4a31b06848c5c5290b8545be046808f074245ba8c4c3a10e21461e045808f074e0ea44dc8965230b0c141555183828e06f24a1c6671285460604680910b96174c4f6916113bd45fe33e89caa2fb0a2c33a517b8cfe25928bcc7090d621baa8bbc88f06463f141c551759ff21b9a8b9c84122c145c61458394a2df266c8b6c323071545a6048808b22d145ae7fc86eaa2d3141c25c5167908a459644086eaa2c71c8438851618a3e16ba7efc2ed07223f7a8afc06b101e3ec47b18fb7001e092a8aec09109ca204a8adc01f047d45662e785c6a2af017405d5155880a454e2249151a0e201fa8a7c069112e3c340b3514d8376027a8a5c2d307c60f0a8a4c043020a09cc03f514785a60f8c3ad87eb0785451625780491f79450e2eb81d4a283010c224913fa0e201f289ec051017544ee2ff85290b8144e60f6812f0351188e2dd8ed28c3b188c385861ca1bf027c86f8214a26f07b40b7513583ce0d040b051338a52172c2fb85c0a263040402484b3014544be0d481ad026e1702896c0df062d44ae08c8316a2530d741b291268c9f193c36451278aaa1b22892c5db0e21448e38e8710a24320442205015811e0b6480a511f9ed2092a88ec341023e419c3b78160a2370b9c1f59110a23314842a3511780a23eec15e80bd0bba073c1d3831ca22b147c2d45113843a40ac7b48248a223046418d510f87020f7a886c4dd1025442e03881f301ed44261f88710a20f00f4259910580fa440e80880a0a20307d40b750ff9ec2007c77e4f7b8ed2) (q (ReplayFast.packedGroup 6 0x4c8a99cc04320b601f2997c07100de4cba37dc73b1f0611021b9c6dd06e61bea8a0c1450a7d432619090c89ca310048a04ce780ea01cc0378ce71c6738cc1368e50a66b0c244b84d9b84c2098c67b4cc581de03ac03a8071266932e6039807100de32e466281811b3532e6039806f02f605d465c533780ea01c42908576a66b15dc2948602a63b22e498e88c2a667166490280ef01d601d403886030db614a42bb53319a0605e4664532fa65632ec038806f265b05c4664532b82ee05f46ce5027a04e0942666c0270036055a65fc07100de33340b88cbe90b31b4c30788591daa4ca63428714a64f0edc438932587ca1fe44544cf984c233e24efc3a913bd4c8e2e881a1039d4c863e58338a63f4c444a0531d848a236a969c0ed01ba0c6a968d2d125a54c6e4c8814511894c662e88710a62f49c47f2531584ce098c71d53139ebe005c224531180ea01cc32d530f9dfa008412b530d8e822034220800900f94c2e3388654a29707748a553099ed60592983c2d11ebd1c96392824aa60b04d4981c12b039d4c0610e92ff85be092a97ec15702a2176c2a352fb9002205a97cc64d24714bde3488654a5eb131c979c40f09494bc616a80ff1f6d16ee2dd87daa5df3d3c12b4eeb87463baa976c5a7032940f60f582e120793f460f08fd0a5d701a40f4875aa5d314ac36452e781ba036c207806100714b962de8578a5c70b5c12852e1837e056a96fc1e702cd4b762e7849522754b6e0f08123036a05c485952d9887a4b5e02f862ea5ab0ea40e8914302521f6a4fcc39f13f14b4e4598147119d4b460a18145120100be0398259005e03da967c39f0e214b3636786e6a5971484964c6e30d914b1e3908f10a4eb1ad435b9274a58b1b3437352c383a2073c02c80bca3cb19e48f28672a583126c26952bf850e19d225ec681013a21d440f84bca57b1b8c2b852bb8bc616a2817d02f09694ae61d480b7058d4ade213843700714ad602e80c0a5671c7c78152b188a2196a37dc71f0df54abe39592ad9e560cda88fd11f00fd4aae6fb8e4f068239ea6c1ce791b060a6474452a98cd618a2929c59924a54a9e2028f7ca54b165c92952a39fe21ba2950c65f0c554a7e2898624a53b1774268529b8d2a19ea94cc6830e2d4a5e6d381b71a394a5643f87cb1fc94a4e19c92918fa62224375528f8b36151a946c32102860ce2945c321067149e61d38093012a49e293fc237064249fc19b49438ba6250a944c1b71a294a1e1df83d8a3b7476c38452858f9a3f82941c87f25031f2c7f0527f8fa6222493d527d9ff249ee33386e8a4f3175c0e851978afe22543958833232d49de2c088d18a3e14ea45bc8b70286051c46848b7916e051448252758a7649ce19c92718fa620d2937c01d005e08fa936c8750e661a9a935c86f10e949a616380e701b60c6a8aac4e122a9499e43a87330d5549963838860a4c31b449304f2d9e5a228a931c67d112949861a386eb24bf1cdc444525d8132025c33c525b86463c1a92cc5e30b55495e04c80950f61413e36883290672413c1a35255805a03940b752538db61bf2928c2f70d55493e3998874a49b46a429c524b8e1e0ff26bfc1b71afd492644486e8a48f0bac1168258a48b4094921cf6b02c149061729238a47f017405e523d84621b2291dc08f059e1d6a91cc22704b148de8eb83a90175418e27084050892418c24952358232146a919c4e5080a48c631f8448a45f18fc223522d8122138c409522b84e639a2914c2dd03d63eda913c059244148960bd8164a447181c2f9522182220acc05e521f83de0e440d4521d8da61c5a90dc2e3062d486617182b1242f08a4149489d913a21f290ac51f0b55484e2258038a40b01c49025211895a12a4690520f860a3bba906c6a924171ccc442513fa27e1102904cd2902f63442903c71d0db6165c1ba86fca40b01d42b9520389b645468a88446a40300f425680a0a3ff017c0ab51fd8ca6097a0c8c1e102460642808d011013d42de02690b6a3f7025c17680f6a3f33bc469251f78a6e161a3b0c5370ec201f28fac38f07ad47ce08f81231a251d863b0814aa3e304d43ed51ef8e4e1cf27b9c0691ee547b60318038a3d7087c14e900ca3bf1b84364518786220e9405782c68f5b0b3c18687ad20194606167821f052e0a028bfc4e90c6a11227cec1db1f3a05928b4c1ef07220bb41ea4e1387223ca2504c3ab04f60e5218ec11101790c5618e80e10629281679587f693f30f24195839493db0efc7688ed71e79277e2ee80b703a9272e17383de9227244c1fe49b989fe1852489d0ed0c49237638f8710896f174c2a3415b825206a20aac15b003e0552155c4b7140a384c489871d11ba0aac4fc49139c26244c42488dd055627e48c086250a2645fa489ce1310922084048808b13720aac4fc91810c4a140428984b913950aae3c4808d01160aac48981bd02762124504809122d246ac4ef916f13d923763c4808b0556244c04681bd230e23744fc51878556244c25b8a050b3a051c4ef4e1394121c0c44a91870cfa384a8e7c4310c51461e25b866f140945a615591cf1225237610288dc937312dc2cc8a0485570aac4fc84b7140a211e38e899a85570aac4f684b7140a282404680912356211c40f866f0c52106421884b51395266e3378f0292cb10cc3378628855712dc50285d1230e) (ReplayFast.packedGroup 6 0xe540f781aaa6770c8499d5481811602346a68d43288a023404582ab248e18fc69d547f8dbe1b22a3ed34d0dd53cf635a8f3c9e633cc42d751658fc21b348b248dd874a2372a3dc18d22d91e1e4218786a8f300d40118156a8ef0c8419d54758a2a03daa39c145067151c63668f4aa8df14ac01c4f4b828a3d2aa36c6d5076e1c5a32ec6df0cb93ce679c90d2a8d71c1c92d546987663fbc79790d2a8cf3f947a28feea8cb3b9c8b051678d9a15fc8b3943aa8c719849949421a842228a966c6612599518679d8716a8bf10c4954545d883218a2a2dc1ed025e06aaa2cc6eb281721fc3e5882f2815515e35f853aa8ab08d4a29c4190c5d514699d86eca89f1c0ca0c544d90c21cac43f8f2b26a61ba2a22c6692889512e0a3833ca89319a431451a9a35214f2994c6d32651511e36d85990ae1511636c86549bab37543508dcca8873cac19e4e879d06182c74354419dfa120aa1fc147028a288aa1ec415006a1b6c2bd92e9065605ba9a6d34d10fd50ee28f92baa85f147c95d86cd285d50e601c8333286f14b43645413a82614f2a1ac16b286714b409c54319e562112a17cf310dd150b62bf853ea8570c441655429a2da3ce47f0489d913a1baaa13c4310c5d509621d9423847a18ba6e8cdc51baa1c4c6e8542191023fbaa0fc7e11e560ce2a0ec6852439506e21d84d4a833218443f8fee9f3b01a47ce5417876621ea962c70310c221fc96254158e061b3493e51d986124762a09d271067950460948158a81f1b4c12286bca81b401c38b540ba33214ea8bbc70722ed50260a391da9ff31c0c366916a9d833fe43764de58c1a37943048ec09bcb14dc3048de4a5ab175c96a49ed8daa27b286fc0fd21bd40160ef9004a02b078c80a50d7820e435a88bc111222d3f1e0838fc6a77f040c9df53a989ce4ea271ec1091c79438607e90e0a61b041c98652f181164bc2914c06b2451423e081908ea44713749115203820e480a8a7c1e9229d44760f3911c9f47041c7d14f0181263c029c3c06b270d4bb60f292eca583173c960522f89d248ba868c10121a14536022914ca20f0404883427f85b209faa03c4e509255016270889e8beb07ac2fa489985b6226244bc06d112d224601e8890a51f174c94753fb8ba24fea9e1c4d927854d460f89350a80707c49cc539392864e4a9c2c04527091d6608a8758a3fb0bcc8fe5401876e21c29ffc1f720dd48de0899236a31b17448c65137825e44da87fc11521fd220e07d88828b7707c42dd52a58e3a4a92311c1f10c45132e02c84ca9dcb0bac77253fd8c7e1c929fdc1a10b894fe60d091198b861b1c1cd4e3f8b22446267ac4ff05de03da66eccf519ba099c71f4cf584c2098c67a53f78a0e183a9fac70310e94fce381870513e94fc63838874a7df04ec19e53ed844e095a9f5c32b06d14fa6172825ca0bf417c0018011227d4f9e113825aa7cb204c0088440a7c7129433c5153a2a609329f0c177269d4f7e357920b0dd94f760828724a7b71b1c1b653d98e7601f29ebcf6b00f94f562008444817f044c05f53d3852e1f02392d1530e494f4627f81f70c054b8e11192e2a79f017c0ac53cd823218729e5c6e10ca94f2608a831aa02300f480845bb826e16ea780c06f021e3c029e3c21d05ba092289ec10f22794f1629185c282b707c40ad53c3880612a424753c187be0f741cf839aa02303ec808807a9c6704dc2df87da8c3338cc1338618a77f07840bb8f7b20254d4627b9350a77b04bc7b053bb893219ca9dcc127069e05ba9dbc6df0ca94ed60f983dc90c70a2c16146bd8d0a1c5c45187d910c60d1435e8640a7670b9412c53b1a03a06529d7c05d01714eb625980490202136c20090e310123ec43ff88270836160428553ab811a048c0f08f7ca753023403681e50e5b1cb487153a78802136c898874b274b3ec422053a391ae15fc99988dea5ff18fc97f53a18bba075271ec1bb1c794e7e28f8538a73b1c5476b86eaa1c301148705307843a4c1a9cdc13b12854e662de81aaa723076c9c8523ba01a1ecc91d5397867e45a29cac1bb036a351a9c9c07100ea15cc07780eb22de180a9c8c1091ee54e3e0ed938d823e3f2a9c5c1e91f9538f6150809e85770aec858461984c638f230bc6170c3142c600d90b0a70b06ec9c25389856e02e29c3c08f04461c9a9c2c0fd014143860dd90e0a70712bc05050db808a03f486d53818d0a27fa9bfc0ef01da1a5230cc6190e214df619f8164a6f70d0444553798dbe15ea9bbc5ef10ae1dca9bac3a30e214dce40a8490a6e34b4c884c3f322114dbe42b85eea6db1a141db921ca6d71f4c19e53698d8e1b142bd53678dd23d1419c5365820a099c168936390263dcc39d800500f54d861118f5ea6bb009c00d935c9f2b0b5c7ca511384c6444a9afc89d1fdd4d761d48150a60f0984983535b8a4212da9acc17903b60862687c2930cf132c668784af19614d5e0d0935586560e5a948d2911fc94d4e35b833899f320347d88f0b1f6e00347e54ced99f233b29a8c5bd0c051e6e046879aa69f0b74828534d8f960cf286dc1bb21b54d2e3b48160a69314842ec91c8a68f1b7c98853458d9a1c529a1c49b0ce54d061d98f46a67f0e8c1ed533d880a123a7bac1e11ee94cee43f87cb066d4a5694a86ec996b06dc65a50db8142436c0a55153802e001c8a953238746)))) (q (q (ReplayFast.packedGroup 6 0x327c73f8e6f1c9e39ec70c822304fe1dec3d78327024204947d8833b27aa1f2431dc63b0d811a9e2eb94410a02073c09d88dd0e0a0cf43e787c90fa61ccc76a88890d4e1ba433e94f1281e51b461948dd9cea4d3437446f18cfa49f22c4c3a9051619d446e85890342174488c839905ea07dc8794589851619d433c84f92b0212942078629005602642c4866b07521a5485a80e12ae60e622c4c58911ba0a2c33a867909f256042528415081e18a48ef857907521c4475587230d8a5124378869501e23eba2c4c28b0cea19e427c9581094a105420791df0c5e08d401a957511ba122c1d485d722463aac18f8589057a0ba418d914303a204ec0c2957b1cea4f342f085ad108a3cac19d458991ba5604aba828b0cf219d427c84a5081e105431491df0752175c8918eab0d8a00ac2bc809909160a5416380ab0b2a1622a07cc6518a22da433e8ee7861249aa73ad4cd18862d6c5f38309219116261bb85d70c0a197c34185472afa0e640c2819901ee0b34349940f1dce560c1cc81bf070239d473e8e6f1b820a0c29b817f0f5e20ec2c45583a9e21b542b885e10e2a3fb42d64ee78e0a31dc63291610cfa3b9aa07d4cd18fe2d6c5f3940f1905560646e828b0cf2026433a83a9016e1774a1292b909320b24174823b0636037401c819d03a155ee2c791fea84350849a25575851619d433c84f9094a1054207862923be0ea4aba80350af21654abd4eab87523c5c1ca819920dd39d61c08e851cea3aac141957f9faa1e32abec66b216955ee33590b5072a1b14ab84eab83663aac1f1810903ba085a8efc28b07520cac8ef90b5072955d614586790cea13e4252840f0c52105401585792aea0384abcc66b0d2955d637288dd051619d433c84f901321c8c8c495731e2e1b1437283a90e464624ab9839905ea43ac9da857aaae70ea40cc81c501ee0ba416348dd851619d433c84f9013255ccaba86c52af655e414586790cea13e4ab983a913f20264252802b21de0e640cc80f7061e0b1c0e288dd06f60fd2abcc28b0cf219d427c95732aea1b1404c942525721264a7995790c2955eeab983a90342174488c839921d64374abcc66b262143be1e590eeaaef175c963557581320ea478b8395033206841e580f70056129477583ef257155ce1d480ab06220b1aab8c577220215c2a43c489290e3bf2808c2a1202155be07080df07b955b62f09400aad70edc1f2529f8b2a4a7aab4c5f723193cde36c871d0b3e3d3276cc3b71db25072287c5170a1e03da214c4291e6d559e8748b90a9cb0eaca725565905a14eaab1c6bf0b552276366889caac316448dd555f88a21202aaec52b28fd556e2f192591fda21c2801d0030a1548ee167923aaab309ec7645557a4e214f2a9ad5350f9155565f283b718f9554e05993a0a8e70c84a395551830a073aaa7c5932375553635a85aaa8af1cac783883128ad1bfe2cc86feaa975004aa4cf3b2949551e38c86b71e0d51d62869474a14701d4851525386ea494aaa2c1cf03a201640ab554385e64bbaaa0c62900c608fa76bc6eb1dae1c5aa82c67f0cc21a14a82553f8a56112c20b553d860a0c0c59c47878f0e16a2959c66f256554ee18186a8aa733d944045537860a49aa933c30524cd54d642085aaaa673cfc9cf5531828a29faa97c309161154b602e81d2aa5710649cf5529846e2d72a93d2b70c51549618f948caa470d441ca51e9873647a41cb5521860a1aa2a8fc86111421c6aa8ec5010bc2183a93bc14524ed4ac636f92b0aa374edca8cc2f304ad545e2288488aa2b0c8478355138b0652c2a88c451276d1cd63688735273d3c9679286eaaa1f1ad49265179a2f21f4c19b86bb0d6e45aa92cc51f24b1543636886cf17bd506e2ee80b32835542e36a8716aa13199c3308b5eaa0f31c42c28a78aa0b0c0ca6f42a786060a9a35ec6d50d79540e19086d1068954063918eeaa9ff0c041f24025812a0094a7b54fda9e60e52a7dc6cd0da21b3c5f954f98a0e1a9aa7bc3970732025ca7954f5812a025c1cc54f386620ccc01c5179911245e2a78cb2106122f3aa77c30507c953b60a58f67042940ce2839032a9d71ad42d754e98cd21bfaa72d4e50b55539e18f8336a9cb06141cb54e3a64a1c5aa70c237066d537e9068feea99f1484a6754dd8d0a198435354dba8da0edc99254d982764d22a6bc237294952d638294b48973141c04e84b8a9ab4d3437654d38afa45ba3c2c7850f163cac38494d18d760ce2a67c5930a8d53365f38c43076e320aa65c6d5076e1c62a64c32b2595531e09d81bca98b04ec94554c3841e2882a60c32b07a20e52a5fc3b71ddd52f619586dd0d911cc639886e8a9770edc8644f498bba3d228cbc147232d52e60a2853aa96f0514a3e54b38fa652caa5ac51f249952ce35b8336a9630514a2c54af8afa1222939d2730a7d52b62df86c8a6774cec76854ab8dbe11442b854a980b60302a53c57f22d552961908336a7f317441d193f8a6d74dac38444bb813a12ea8ead1d50e11528e1cf832b07920e5aa50cee10559527e04e8895104212eaa4ec57f2937051ca2c549980b602eaa4bc3212919525617b82c2a92715fca2cd27528b152462be92bca91f1afc29e4f459e8a1b9aa46c235066d522e3e887d310661c2435c853ca913466429e54878902015c244548586560f4c1ca54839e2e) (q (ReplayFast.packedGroup 6 0x3a54038806f0c7e1aa474f86ad1bfa33ec33e8473020e3a3c0bb840126713a5603a80731d423a5431f8e56ac4b10cc95456238ca6561271ec0451c794c3626d930ca71f05c49c756218db6586a46ec0b711b93c060fb8f0090c70e84431514d81fa4532996c5cb26593ebe2e88faeabc71c0caf151e78b9a479a84dc17521353db61708f6c9f3301a47cc514783ba451a67cc06919f13eb631f8fad25fd587e3d0874100f6001c125513f82ee4c347858163002a001489f561d86220c3c07b561b8b2e1be2b0cc3091ddd585e0a38fe4ac2b050c94951198cc24462b09cdcf1a0605cc70256118bc621c2a15c0ab2855583eae48316ac1b0ecca71560b812602642695609812a02642e35591ab0e5642b03c6c72389581636186c5027100961d18095012e039407390f30049580e08780bc8a57174429556018eee1cf2affc3a7228557f628f853cabf7178430f4a478766291aafcc1f707b514ae29585c7227607c407b55f78dc2196aafad19b03de0742af9c23b0c5557c60ea81d1025247faad8d5b118a157be01c819d29ed57b637192e8abd70ecca308fe0abd3161462a532d8bee462a995d32b265a32eaaf3c3232ba556be11b95aeabcb17dc30f55e38e0a1c1c61055e184f6434aa1bc6df286d577e04a80970735577638681d4abb70ecca7f55c181325702aecc60326a2575e0fb8396abab0edc1d98b6aaba70ecc1c355d186fe0da2ae7d5872b993ebe0cf8faeab9b14a496455cb8fde1712189c0f50625572617182e90ce9563e315958f2b8f018c314431381c60c4a868c04921a155061159540ab8b528c1bd55c383de1f6a8adc03322b557062078038ab7f129427b85729997332c65e81771b3d56f65a7824518d956ee7e595b9801a204a665c17102fa332a20ac415094916963ef88770b4a0e1aadbccc5240956d61788258ab671b548de55b1985a0eb45fa55afa9fe28147f055ad894619caad5c123272156a60cd85c2ab4f1b84ac1d5870d9146768ce9582ab4b1a0415755a396462ccc1d68b40a62b08dca14502d964a40b458a5305a60a336498a8e30ab430c04152559f846e09d2acec2371fc1566e61e83b3182d56661b681330d91565e0fb8572ab2b038406f83daab270d3c2bb45518aa2156478255918dc650daac7c679202e18aaac6d39f1749562ea7d916aab0f0cb4ac354cd80e603b4a66509d80ba4272ac4c34f0d91449e2b09126ab0314a42954f2f9e5e1bb2982d581260904960928674ab0f0cbc01c4b25876e0efc592558585e6096276bc6cd1dad4e76366939ca6cb01ac9b250d78306435aac1cc01077e2f3aac0c26d04c23392abecd051d12099c734557ba56e55e6371852d065e1b22abac5db0a4e00e40a68548aae71784a10554b9fc23062aa4c0b7253950361d9940d071153c633e9176a92315fc5dc50c5a8da431438b545187660e12a17c3ad14bd4c16727931519e14c0e083905f80da417a96ac06102ad477e5fc83bf178d46761db90c587662f02755c3b3070a401c38d4e879886178c6244e7d8bae448a73ac67d180939be095812d0d9138662ee919c9bcb3864727826b19e123762ee84d28a5717442e044178a56105a458cfe107663ce23bdc32306422ef2353d2831fdd0726aa4946c824b0724315823b0c52018c33c840f024a13e404c83a90d4e174446e87110e461dec34a80ed0072067c36d93030d911dee2e886d926221b2498280388d4f103c27c80990752129497a85dd25720ba418d80dd0072277c09481d083931dec31392a90cf213e434a81250cf213e434183a901c203c417482f303921744388866f0e4507261d482c72572146c33c848b0b1212943018035082a1a9c33c92b90af20ea416386270cbe122c2c4866f03911e1e2f18786839308d439190c50bb6072445891df1cde3f8419b8c25183e305c60686bf0bc6379428387869cdf1c0c3e487d310821c2433e8c5f18b650ec62b48b191620c7c96448b1a9225142353c23b0cbe0cd436486cb0db64ae411a872306ee43142ed86a71cea477c73e88b11d0e393c7378b61048a3212458c30929e22d842f1954a8d4f1ba443f87cb1fc252945de8bbb178650bc5dc41258cf213e404c85890ef608ec11e8eab024a22c4314840f094a1a9c370869326224b52353c629081e13e425288dd0bae1a9a458c67909f21dec31388b125521a52a66c07101d60f6c1b354418cfa1c2296ac5d7075200e496a819f281f02ac0e852d58bae03dc0cd85f900723ebe29885c2916319e427c83a90ef6189c2c48eab047a08ec07680f111623eba8efcc830e0a503a88cc67d22e93ebe2528035082a1f6c9478fae9163175c04c84a30072067c29888b09f5f175caa24eab816e4ae424d82e90636037c96a477b87520b2416180ab0ed904962c483a90bae448c33c84f9052a08ec11e81250c52103c25288dd0ef539be5fa8bd91cde2f0273ecc3318a2300433e8703250939be38383b30cfa3bba46ec4f901321b0c298803901da4c4434a477b8ef61b7c46e4e1984d209cc67248dd8bae2372092c4f9013204942518e190a6200e407695789c33128c2eb877b0c862376364930506691dee2eb84f90d4f026434a80ed0072067c45841258c4e197c1bb823507ae13e434181b30af2129401a8415066a1b24365864327ce1a5430a859501c203c43ed86a71cfa) (ReplayFast.packedGroup 6 0x1f2b4dcf83106d5a660d094a2a0e341c488c5697851627e22b8c5e10ae15a568388080ad27181428d56919f061ff2b47c4c922ad5a360839024ad172bdc0a38c6ead1331b42c28a74950315fc2c18a80ad0f05145755685828a2a1aacfc11103a93a560268e949fef3fdcacf46238726188c3645495875a3b341f2827b2929575e3838eeea2b345640ad85c0a7f71c14395525fab2200e272bc49b27f527ee1df86d10cca27ec92f8fee9c8713fc27b86729c6f07c4aeb4ced8a5210524fdc24513f5338671b8ced19c138de71b826704c6390a71bce3704da395a192c32506715a0e3058216ad03019c082967f859e41f2b3ec55525dd1f0e702826d0f8559ee2f19344a9db047c0ed94ecacf3172c2eb81aaacef1c3c16353c58bb64f1297dc40309224bec20e560380a2580a78cc5212376151c0308f188e6b15fc39a56759286174c2c780610a8d59ce1df8329070952b6a56839aace31b4493d566f825204b42e14d3f8bb61532627c1bb1a7d2ffe6278bff077e2f329fec4e927f9416e0218403095e416cb36c0fb00fd59660ee810b0eb91fce76683ad0fe538ee71d8e491d1209847344e3b9c7609bc1328e4e9c7738ec1348e30aa9b178c76a88412a9a1c52998cd29036e36aa6d2c1b71b493eb66908d171a4613a410e84011f5934fe0da8d3e92fb25f43574e05808259626fdc273010537be020807c8f8b1e4c3e24cf7a662060c0bb8e04998f331c0c181771bf5331e67b8cc69987330c0c18dee99ef05e467b4cc399be05e4661561f84ce587ab35c25d04b20d647a75669807a027ab33c3a703a148f691e8292accb13dc2de92f2acc713dc9795661845a191c12c565f8b4206aab2ec299059e0c323e1c7c3061933066608cd102ee37a2b2dc2d31eed379e0ee8de6acb309b403d56578f260862b2ac741107a161ab29c03d00f933060c18179198159462be916aac9f0ca41c3564d83e206a2aa3c7032a8d592e047808d1a791eb610f82970f591eae68d8d150f563462835c1db20d559260ed964720d741ac0b0564782e23472b22c21d0495590e4028750ac830ea473e563f8e3a1892863c10b218d58f611682eb04ad3fd60938ff502dd58ee9f6805501c23bf2b1cc115200158de0298156ac6b457c2248011002e3d7a992d41d06124c92b19d6331896299c1028ad8ac6758cc57c8203150958ce107820b144558c617490450c2958be27584df0c1d58b624d9158ac570bcc12e562994162a92b10c71d2c411bfe36d86feac4f115432d561b84f619daa58c4f70949290ea588a430afe28fab00cba11756160452254b18b0a160c5ce484f8bde064c3bb884ea7bb1a143309286a78b149c2a3486590ca22929c0c4a30b814dfe2968576a66f194c24351dd80c657028d7c4c323b9216e42d88a1235e183a988c71d2c353dfe0468001000a3dfa75bc63f0c6e3ada981c2d127b93cb636a8f2d10e148760df81aaa07f019c81f520b807e04840da81030326580403e51ef83d24e328c6c4e721c545c626d90e2a0ef045c03781f720ed44662709105880a1102817c4af22093d6e30481df211d3a8609794028ec300fc3b04e9783d2059a74ac4011d2714dc20d4e91822613b426180bb00461292747c5cd278937be0bb8dee9d1b041403f43af875e0f9272cc74100f93686400841c997f01c465f817d02ee36826fec67d205d37e616e83c29bbf3cec7f24dd78db626ea6ddc157265d36de1d68a0299ff0e8c1cb4ccd891619ca505c1472515280e191838693ff1614b0a49fb86520d124fbcfcd00f927760758027259e1c441d381a88c7718ec4d8c0ef01d6164490286030866479a31dc63b0dbe01944d889dd11b648142f088cf11ca15fc342939c93bb01944d8863b00e201bc013801b0b0a055c66549b18c761b6c032807100de278466688df0b02332a31dc6df0dc61b6c36585591362280c4c2832100ca282c4f0807500e6009c00d88df02ae05144ee863b13de463410289148c77051438185e324ee147c6dd8ddf0c7620b24eec985141603b4075807500e626741ef8fe5077e1f246db8dd71daa18fc90e49b18afa1b8c4d889772962230a4d8c6cb0dbe26c42be86eb10fe1f2c4ee947311b526c619086cb0afa0194375887d1daa21fc3e585590cc226c44f2868526524a1c2f1899113a64634968928a93630194365857d0dd621fc3e58339028a1b2c375887d1daa1b0c4728703265244642f188cd2396234a4cbc591266d25f690586e892bf339431f8cfe927747bc03f406580ca24ea46bc329075a0d12343c07500e657da032c68700ca19ac4d8406591ae27ec333868700ca1a0c36286e112fa27fc94383d9115e265c1d5895f13b30e848b849b1a6221a1a46bc68700ea01cc36c866d0cb51a1e9bf806580ca1a1c95989fa8d0f1a1c4fb89ff0d9e49ec43f87cb0d0a22bc4d888d71fca3f840a2823513b233ee219862e9363257c8be8996915f199c181867f29bd0196032868780e601d432e406593620c2406e80ed063622bc4fb86630d0e090c99989fb0d9e49ec442887d0e663b5403289ff00ea01c403793290d0a507474b8dfd19f61ab40f384e702f64c0a343c9f713620c2406e80ed063601cc9c08e5880cb0c243318e9500ea01c4037806504863a3c7498cf31bf23a5c23c84730d0e3a44746810703b605dc0218f5a9d1f))) (q (ReplayFast.packedGroup 6 0x1b8468883610076015c68e83511a3e5d746908d2d1a4e042c03481152e1a11a469184db080245fc4048fb10ffe5cb420e8d1926163782b86cd271a5a1204329970caebb015c6908633067e11ec694817908ca348cb658f0d27a95d6e172924104ba5cac68a5759ae1e09c468a8d1d06ae3d52babc4db104e3ec487157558ce23462ba9c69d1a4d5d4634f8d1aae9f1e9440893d4ae9b1194693574b88ca5d263528d26ae8f079c0348341204e3edc7cb8fcf00260942813c00d001e409aba1c2cd05ca0b9c68b8d1f04460d04128876f1fa15bbe13d86930ce959161319644a4075cec10c436183b6077468883611a3d08e63238d2d01c6037c07080db0472328c08b97370f2f5c446934239843e191c69680f9008209c403f873b0e7a480c3cb8d1b052e08e2901c1191a4e480c26d84df1a46194c69752038232349c02086332dde480c69156ef81f2019c04786531a5e0b6c7c888131a22077cb7757418232349c26d84dd2dde348a7b4cf6900fd5cfe08a8ca30232349c07c80e12e7e345cba1974104b15d167b59022ae8703e408a8ca30232349cb9f8d1701c25d14691974304b15d1608a8ca30232349c07c913eae8703e408a8ca30232349cb9f8d17045e05dc0ed80670aa634a46f7860d0e761d0439f87690f265cb40b293591a3e0cfc1f0956eae83136c26e8d2314ce34aab9fc08f02ee076c16b826322263e449a7833f09ba137c68e8d1f1a5634bcb9ec3eb27fd5cee0bb816f1a215ce62ab8d28ab77209c4118f9f2b755cde037811501ed5cd61c09733836606a2b98c1dd05a6204ab97cd13070206a2b96c08f05b23eda832c2d105ae346c8328d18ae57098cb94cd1d06ae345a8f6d09923d95c9e68e83571a2145fe224917f0c6618e46978d17010e5612b92c6a51a595c8e23b92110216136423f8d2921ca06244135661859a0b3c16882d51a32345cb308d2eae431a8468d571f852e3462b8ec0412e1d5c6e138804122a958e611682272c725c661d282c8ae2f0fac68e5639845a089cb1c82c4ae2b137c6975713844e11ac22f862ca0ef139c83b8d2aae231a9468d570f820e01fab86c69d1a5d5c2e1ab8d1cae1313a4223570786a23472b82c4050806348c22f8d20a6c3023c9b05703867e45a668c91691a255c062ad8d10adff04bc90f56fd88fa1a7c69656fb84d2099c6968ca30d425be623e8d26adef18fc2748fb11f9e5bd6224801725fd5bce08682df04ce4ff283bc4e109b63494693809920ed5b1631b911f2d895bc668896ef8ad634aab76d3bd1a395bae08d81dd21d6347a88fc003001e447a828cd1124124142b74c1d703b607646888d13025e16f475087db2dcf0e8c9d056e584da3452b71c3e31a3d5b867d88446adbf1a8469756dd83b244dc68950ffa1fe34b4b6dc26520fe345287fc46b1a4611dc690808f05be01ac31f84e90802347487f8d1f08fa112466a8d26abab497434e869f1a4e346c173888ca9ff18fc20084e90891464e8c98a02a03b0af484e41919fa240740c8542f8c861b2294bc3a901560752627d4ff140a53825ffca19143a15fc5104bf3989e4a5a5dfcbff18560eb45f9455d97fe0edc1d98bbe8aa715742a986c896ef50bc5b68b77077e2e32a17d5d516ea0eb45c04a678ac615a47a74a4f948e50bc5334a47948e293aad8d19d2b6152468ce96db07665af41db9490adb7477c2bf8fc997960efc5fe4f1782063f2269ac3a11e2d34c6698829d052e34d2698cd31053237b2b6cc57f028e2b52b6bcc3d028e2b5ab00ca432c015b56a1f8a78ada715bc3644aa7ab0e471251fc6e30ae928465088143028a2a9a508ca3f028e2842ad4c5d12b515b462ee84cc9bc35b446f084af1a4d5b4625984a91a495b3e1c18284ad9b10048bf56cb83b60592b64c05902b14dce9b98824ad8f01840ac56c585be09ac3a956c3945e051c50756c1a48e490416456bf86fe4712ae5c4eb1f2155f67b98cf91c9300542204cd999b2392473482631a093366abe826b04ca3362abece3104e2339278bcf1703de0e5250fca1f028a2ba2524cde52af9291e5238a489457572c51551a38a3e468c2d456bd87660edc5de55cbab96083c1028a92ab972cec1018a9a945728cc515820b141d38be0b9911c99c7180cae580f699c304d40d44cd399c2338c7178cd319c2338c7178cd6ad772f8c60c83ad187d338e670826f04e209946714cd384d2334ab5cc6810559131626285b32cc5523e0a3948f1e0d575e1d995d6ad6f1484a3f56b588b218a2b59c099012e02541cc839d0e1e1b1c2e356b1828e3c1a998d39526615abe2c19458ac17176421c960aad5b1b347a855df886638faae5c0e901ca026404a95caa54f024c04b870d05914a261cf95dea41f3ccc2d74f7d8cfe483a6d1d2891b4538be135827304e238ba654c4e1254d06267d89118830f061c0c48f7c994f025c04a832b1e2d329665396ad194a0a5c65456ad85320a7466b529b81d2039c04c809725355aae290858f0aed41b60db821499df3ec42244cd59022596244bc89720da4bb2653cca719aa0a8467741a78072069ca7b56a9806a0a2c199917d0cf23c5c27c81a70949508e21e942290c70a2c1d088632d4f0b2408880baad4b08ec8db526b8cc249aab51c2f50ce95a8627c90b4849b0874131824cad3f15ac241569d8da23efca525655acaa) (q (ReplayFast.packedGroup 6 0xfc468880df01e25cac6518efd00425c2c12b572b87e2344407895cb1a5e3474bbf835727d90fc61f8972b194605dc32543f181be03c412b8021044e0fc477e8ca32b965dfc69743f181e2097432583f108d6194c2328d2d2ea634ba1f8c0f104ae192cb1e8d19011e089c68a825d0c66075c691976b0c8e34b41378d1d1a360fc4693810b09b6111cabe880d05b23c2c68f87599f9607bc8f943f181e2095cb1e822722221d641f882c8aed7348c078864b2c7a3464047825d03ae34bc27482db2ed55caeb9586332ef2191c3268d2f1a465decbc2c1792f0711fc694577b88ee348419f96f909d2100408595910892347c40681ef03ee3c2c8f98e971a555de612a815d1a5a45fc68d862908e25d22b95c0df01e2021c12c562389d234ba7cec47708d611f46908d231a4e5b2c78691708c9703c4651864b2472097468a972b1a2234741a88f9c8c97588c6968ca300ce075c06f80f10c66191c326864b1a5e348c27497791a2207cc0f68d1f1a260b8404681031ca21d546908fab2ef6095cb1e821b1a3209fc14a83032f030c5c68d577b81d6039412a972b06be05a48f68d14aef3588c69686471a5e193469184e92ef2328c06f80f104ae089c68a826d1a360c6c6518d1d04da346c1f58f9caef3348c31981d7067e5de2b11cca301e209c468a8d1d27da0d5c1a89782ab7303c412c86471a5a588c6918257067e18cc0eb80df2b725decbc08d2b09ce5c2cbbc8d10af0307d40fb9782aef73bf423a80550c5956e6b118d2301e209643238d2d04ae0cfc31980df2b2e56e469581f51a2207e4b658efd0ee6015c40893d51a4156e6b118d2301e2095c273977b02da3442acbc1f32b2d41a665181d7044e3454020977f2b72347c0f981ef1a2247cc0819068ab7308b468c82d90756328c113977f011e3454020806703ae040c03d8f8f0e821d0c3c987c727a6346cbc095b91a5634b40fa978383f23442bc0c1d70c12139c69182190ca60f84b18577f9a2a09c4136977d9a5a56e468d577b83ae03c412c82572c4618cc19f8d232ef305943b98811088d5dce69480df01e25dc46518efd02f200846888d1d2ee6345c1ab8256aee734a4bb88ca302f234440f68d1301be3bf402a805705ba5dcc3165777a31a17ccbbac85310195dce0c18ca308ee3484235847d1a46349c08593a8ab97572cbb8c1831a51572eae58d2d01e205dc6888d1d2ee2345c1ab825d04ae192c2aa8f4eaee35dc40bb8d110abe348c08181d700ce07cc68f82e103da344c0468fb71f6248baae5c1831a3a572c694577189d65db469581f52411572ebb6865f0d0603c4ae58d1702ee34441ab825d0abe4edabb6c4e909d6348c2ab8d2aab9709ac16f81d702065b127c8c33f01be03c412b963d044e346468a808f05b63e44ae5808719453e4619f963d1a320b6c04780f104ae089c68a825d0d06075c7c897131a4613a4bb5d57d0216349c23e93b69f23328c0fc8f911a5a13a43268d229f3b07e46968ca30206347c0eb80f100ce3e7419f93ed2c7a097468a8d190c9a191c6918d2f09d25cb439f8dee9f3b07e46968ca30206347c07891f91a2a09b468d95b91a5e0b84ac88d230c9a09649238d1914ce023c69584eb1f3956e606f80f10c8e43ec18d92472e3156460eb82e109d233e47ce808f248b004468c84490c66491a8fcc1f91a5a328c08180f125f248e469186330c8e34bc2748e510f57189c69041f99946040c68f81d701e203ac07281f91a5e1eacadc82711a2a347411393ed24825dac1ac834d067e18cc69186c92b2234ac0f88d1323e6404c92287731e163484408874123da01f429880090886112469384e123f156e63d581f91a5e328c0818d1f03ae03c403395b9067e3d5468a80412c56095cb1e807b0ca6086c68c873b0e7e348c16c972d1faa139c69581f12d9e344aadccca30206075cadc8d1500825d1403d55b983f234bc65181031a3e5dac6919591010634ac39d81f10ed23e968098d128f5707e46978ca30206347c0eb80f301e2346c1f182731eda0cfc7d287eb0f8e452c3e08381052a3b9434a8d190ca60e0c69187ab1a2656440f88d2a9edb328c1398d1f07c60b4c08193ed1a2a01043e182971a323b747658d230c6619c48aa8d2483f35d44651810303f2344c0f88d2b09d65db40eb80f101d603940338f6d04e2345468e822727da0cfc1ac834d0d9204dc8f68d21204a4914adc873a9edb34ac2758f6d067e3d5468a8f912edf58f40478d189edb347c695810303ae3e943f58f6caed703c43299238ab23040c0eb80df01e2139c82f82d305b2346c68c875785620c5a0fcd76d03ae328c04681f91a4618d427487290eae09c41138d1483f305740c281f914ce048cbb680f119461d5c2728d252ed6104c0eb80f101d6497465193ed067e491469080632b2257023abc123011a075c0788756aedb03c465180c705b60b8416a8d191a3e346c11681f303de344468981772ece5dae68a804104e241ecbb4c33f04ad5d9e7aa83d324315d9603a925d01ee0b9cba857638c6a5a54223573f820e40faae5c1f72b9634aa11cc2db1a5e0b3c68d82392e7d5c6eb8d86332c555c6e06397631a363d54b8d8d14aec70b3cbae576185a60b8468d8d2f023213cc82e515384d618e48a9575f8c664102baed63d1a315c3627b8d2aa2ff045417282591dfa) (ReplayFast.packedGroup 6 0x5dc9eb91348ea70f14693810b02d2021c68b81d71f3a34b413596cf0ea53e761e28d27021607e469180871a2e3e74697845d1a423e9416e82d71a3e34640fb967d0ce234ac8128de10c1643627d2c1f91a46117469083c51a4e042c0438d1700d6075c7db873f204a119cbb84f9d878a349c0858169010e345c03581d72b960b7c7db87530e7e098c81287ab1a2905a60fc8d23078a349c0438d1702d2328c235845f08d234b46908d290c6e1834697868d03f2348c1e28d27010e345c03581d71f3a3e9483e881310a6208c28584a70af2168430085ef1a553e9604393d31a2d3e761e28d271a4a37842018f91a6e6142a0b4cf91010e345c16e82470486347cb3e91f902d13e460fc8d23010e345c7c897711f3a348422e8d2d04d641a40018fa49f3b5dc40438d1700d6075c02190251f4a1cec1228769102602340068d1302c207b46884f9183f2348c0438d1703ae119c22d8d2d1a4209ac98780431a5e40fc346c08f01221d6468c464b808634820fcc3c51a4e136c0fc8d1103da344c04681d7010e345c035810b03e6347c16e8fb71f6203cc0788447245e18cc34a8d2e87e311fc23a8d2d215634820fcc3c51a4e042c26d80871a2e01ac0eb864b1a3e07bc689808d07e207e4b708fb683f30fc41e28d270c96347c0fb8d2b0c16136c085913f194607e469480871a2e0b7c16b8d2f1a3211d42238d211f62209c28586711bc10fc61e28d2709b6042c89f8ca303f234a404383f11a2d192e1e28d2709b6042c89f8ca303f234a40438d1705ba5d1c1f8c63908fe34b20fcc3c51a4e136c0438d1700d6075c648810b0c1a05e40fc87731f3e2044415883f0882111c917850b0b1a004433e8fb705a249aa1e2c0871a2e0f1465183f11a5a1a3468d96db2e5634a47ce87730c9634440fcc179010e345cb6581f91f21192e3468d1b078a328c9ea83f11a5a021c68b81f320fe347c68a82dd043a192c125572b878a11ec65153d58f4a3e7640883f11a5a0f1465180871a2e11942388d231a4218e49ea468d87e234b41e28ca3010e345c0eb826905a2042423284711a46348431c84012c6a42ec7ce464b8c72119469143f1878a11f465143c58c9634b41e28d1f03ee34acb3e81f31a2207bc8f9810308de348402193d727150f163258d2d010e345c0eb80f105ba0f1468881ed03ea344c695808d02061a341f88d1b2e925de43c6972aaef3021c68b806b03ae204cbb5c4e72ecf118c691574987c244421f8c68d078a344408181f51a56192c69680871a2e075c13383e307e25cae10c8609207711e469443f1878a344408181ed1a2602340fa8d2b010e345c16e806b03ae1e3c3c68fab102640ec2738d2f07e2348a346c64b0d1a34b29e3c67f24d90f163258d2d078a1a3623c9770878b021c68b834103ae05940438d1706820b740eb80f301e21dc478587eb1ec64f1c13182671a2a346c895911105620f8468c83c50206023c11192e30d1a18ccb89c6151a5d4f1e0438d170682075c078934f278e419c0828d151a32346c9f0c2b12255192e081864b010e345c13581d727c2348c31c96352d9f0b7468f967d23f207e2b3ec1f32b2305dc6885069810e345c13590692b2234aa9f0d3e11a4a02440438d1704d641a4695864b08c25dc4ac8c0830e761cfc3b4922903f2347a9f0c0871a2e09ac32581d708c211646908043261e34bc7d293d385ae5d527d2d771010e345c03581d71f1e023468981ed03de3e92987c26b05be5b12325c0871a2e09ac81d8d2f019241a469584e71a46192c39d808308c25dc2834c0871a2e075c0fa81f71a224f8468f503b8192035c0438d1703ae13acbb68d2b03ea07dc7d2d0511a3d3e7606b80871a2e18e4273824f1a5607d40fb8d111f230d0468f47598ce23492325c7691faa03240438d1703ae192c68f83f11a5607d49f08d108c9707cc0f78d1123e6058a1f8c0c901ae021c68b81d709c63494230905103da344c3388d1904465b3a0fcc1d703e607bcb958d1082d307cc0f78fa51a21021e043816919465c2c3254169810e03c40b495cb2ee234bc68e835704ba1944b3e416982d2021c08181ed1a2607cc68f83f101be03c403d873b0e863f543e381f904ae58f410d82271a3234549e9827f2076346a0fcd70b010d05a604380f101d6039402080431a2a3484113825904ae1b841af816923d9021e1f88d110eb234bc0438ca303f2572c7c840879a22021cbc28f9c810f192c9878d23010e41a4ac8530f9a5a192c3ac8d2f2e264c3aac8cf9d0c960cfc3ac8d2f1a22021c8bf8d1b02125644b838d1e810f037c0434f9d8c960cfc7ce8d10ab73193412c41f98eb234bc68883f103ae328cae5810303f234a491291f99e161d0404147599a2203c43ac825904ae56e4323906902ee328a834cd2d1a2245fc68d81791a5211ecba4475981be008477e8ca31a2205dc0fc90691a5107e665183f1020605dc8fc8d2f2b72089c1168d151a32010403d873b0e861da43e387591a3e07e49e9977c8eb3075c3ac572ba3e63f2a8fccca302ee040c1f881d72eda3e44b958003000a01047cc8d1505aa0b6c8fc8d1b2ece3462b95c17707e23e4408181d72e5601ec0069242ae57572c03383f103ae040c7c8907b1f1e344c17081ef1a3d4c3e8bf97508c97037c078930e87e3037c078972b0c964c3c1f89726ae57))))) (q (q (q (ReplayFast.packedGroup 6 0x11f432c4b599a2e042c69384ef1a4618fc5ac53b5adf6346c44fd11b1a3920669118d1f103234741a996dc9033135c07192231a3e0f5468b806b025e344c04681390eb63edc3ae8f631f62206444f8d2f276a13d4691863f2b32005c97f96fb1a365c5c18d559989ae11229dac12f1a26023409c84d707aa345c035875d103219cc44fc4d709fa13fc27c8d231a56227c692522387aa345c035812f1a26023409c81e324464dbc9da84d709fa13fc27c875d1a4634ac6928819113f169c44f53b5826604c4a3f93b4a8eb3eac14253bd810e09a41358d1b2e6e328a9dac69524454dbe013802d010e03e408580f709e6349a911c12f1a260f5468b8027005a021c697922301f2042c07b8d2709de13c42768d231a5634942d392332eea17d2911cd2f025e344c0f183d51a2e01ac046813925da41f47db88531f62488c9178d22a44704bc68981e3004e00b4043856b0abe34ac69487130bea488c2d085a71a4e3494a3a8578a5db04c409784eb09d234ac78f8d2287ab5c2c1ea51fd9a4e046408b8d1b194605dc6fd477f806655e48fe4139aaf204e416683d58066095a188d14f1a2104e668b82d71a320b7468f8311072200d40168027003e53cc01983d51a5614b4a1c856d02710f5668b82d71a320b7c69786711a4a0b7468f83110722344c1c0802720ca349c06b80d3023a182c2d392ed26de1dfa188cd1705a2346c043802d059a4ed416e8d1f004e03dc16b8d1900663ca4188957907a94ed60138d1720ca349c1688d1b05ba347c16f8d2f018e0b3408e808709fe34ac9da83df07b60cfc19783e107d6182cacc83652c9234429dac2df1a5e13e469284fd1a46101427f8d2b05ae346416e8d1f01ae04741c083911a26169c976877f1032124a832c2df1a5e021c2799064a21f0b3404393bd06a63d84689811d0abe348c9da8d25223220243bb910f25d94ed61a982cd2e92346c1f593b4ae930b541679748ae7307acb6e83531a3d5c4e651860709ba042cb9c8d1b2e2634b422e8d21204a5bb439d8745109a20ac2f78f410b42129c2bc571389ea1a74b895739ae723484badc45d2e495ce6651806709ba042c81297390e7e347cb7686a12e5a5d26baa8d2eaddb07a40f281eb1a22344cb768d1eae7313d435090b51a5d5cce033860709ba042c40988231e82572c25385790b4203629b9c22d0ce9378626f85011a4a3784ae5840326e55cae26f84e909ca349c6918d25013222328bfc1e70e7e01a4085972d1a321cec7c1815d001a005440982dd05a6345c68d917f1946491c31986530886348a8bfc22d248e58f4323917eadd7079c0bb96db2e8a5b8e085807cadb7079c034810b00060024002804102c234543b98f9f2482204431984431a46194c69793e189be0b847db53a980d63464047873b10264e1e0ee8d1ea4631cec7c1873d2236118c23784791a3e348c6908d2905ba10049d48d1904464e1c08e93e105d234bc2749230a7c34ea468c911b1a3e1d043c9873b1faa021c888912b07c20a54806827f030607741c08d132e66084a9d4c2e327c13a361338e8c9f6b182c0ef8d2309b63ed434297769f6b182c0ef85e11a46100426d810b010e112440688530d3a34b423f97770bde1a2c38985a11f6a4ea468f808f1a2634642b98391036133be6908d230802136c03680990216021c27b96e31a5e5b6c03781152e6e417483082e71a2e346468f863f03ba33bcb9656db81325b8c6978d231a42140465184832db618cc31f8d17248e19d2b6dc4db02165b6ab71c4f71a463484280808705d25cdc241808709ee0ba4b9b8ca309b6042cb7186332db75b6c72856e389b601b4085867121ba346468f808f03ba0b647db873f204a5b6e0bb9700ad9f215c4088d212cfa45c4691567d8c1a042cb3e8d2b09ba077cb65c50b094e4f542bc567dae4a5b7c306810b0a0201d417b846b08ba328c08d8d21030640943a087450f2620acae580992dd643acb718218ab97042c2808d251bc2136428553d789fa021c174925d2e6d4f562d085eea7a70bd48fcc11520353f6e1748fdaa1b309a423e8d2ca0d3040c0c1807c9017077c08584e900da0b6c047907d10261d74785873b102241a4405863f1a2e49049f48d15067e010403f975b1a22392474b480b811e0b6c274806d0216202a834c06d02161d74408975e9f6b042c03684771a42077c7da4f9d85b60a024dcc6331372345c172831b062e33e61d296c0937318cc31f89b91a5d1d4e34f8d2e878b33e422041f9810e0b3416a97371a35075e7b192e282d340946904087878a349c0b484dd1a5607e46919739010e345c1e28d2702d2137469581f71a3e07d4688834103e247cc085860d02f243648354169878a349c08580871a2e075c64881690ea6328c7ce90691a3e07cc0f781f71a2247cc695860b23f24f4c6948f731f960b7c3b9882b107e215c285858d244619f4b5653d38ea6328c0fc84691a4547e60fc8d23215705e42348d28a0d30f14693810b02d23e740fc8d23010e345c03581d705ba41f43c990691a2207d4695860b21b208642af90aaa1b3037c07883e107c60c6c68d50ab83ea5dcc6955069810e345c1e28d2702163e9616e97469f3b0f14693810b010e345c04680cf1a2607b40f78d112e8e347a3a9c3c51a4e042c0438d170ea60234001800d1a2607b40f78d111a3e) (q (ReplayFast.packedGroup 6 0x346c1a084f109da347c68e8d2b1a4a0fac85788969fa3001c69184e906ca345c31f80791a220784046806902721d6c3ae8f6310223f4468d96fb2de93f4603c8d1106ca345c7b58d1d0682347c2e480870c913e6e8218d249ed7001c7b58d228b93001c69184e906ca345c31f80791a2207840468139023a0cfc7cb839d800e348c03c8d11023a009c016808701f2042c07b8d2709e213b4695914f1a490d9601985c906ca04249d98d1a86cb06142e4836500660e7472c4365800e348c03c803309d234bc179836504bd172601985c905e21956b8382568b93172469686550216349c23e95988cab172469686470caa001c6918d2f1ed713a472cc0791a2202340f08b59823a04e47cb4655867e09fa2e4c185000e348c03c8d11004e00b4043865f0caa0bcc9b785c909ae136c07b8d2723fa046408b873b1a36328c3b4901302ee0cfc7b645c980f2001c0c2865f0caa0bcc9b78d1103c20234034813920fa3c2c2e48fd08cab581432a477f89de349a324c3eb07b90dbe17382ed1a363464084826726c1001e228800684ff58f433a416980f23444013802d010e2d62003c0791a2204743248d2708c211946519209000e03540648fcb1ed605a2003c27f0c92349c2328ca308b23484021846100f248242318d2d1a220474013802d010e001c69581e91f960dbc78580f9020a1d0407b8d1b01020b941358d16800f1924693827f000e01e46888027005a021c3bf8d1b16b343b408c8d1f20ba0d0468b477f8c92349c2328ca300f2344408481db06dd192603c8d1103b61922325c6a121ba34ba324c64b1a56155c03c8b59194648240858d11023a3f2c1b78f0b0e82192481280831a2e3484135877e96b3192c69585571a5201e4688811d08d6117c8558d2d1a42076c306869d1f9634bc3b993d71056215c68d967d2b95192e08585010a5a01e46888139023a17840f484dd06de328c2358469215634b469485750c3a3dcc30486db055619844fe436f80f2344409c811d06de3f2c3258f7286df01e4ac8427f800e0cfc03c8d110272047401980f509ae13ec27a84ef09fa097c6958d251a4e34bc68b81e90122042c7b98d112156328c904930f08ce34b2003c0791a2204e408e800709ae13ec27a84ef1a56349469381e90122042c7cb400780f22d6478587411cb2328c0038d1706de346c78f920908b6119c13f8d209e3f04248128dfb22bd1dfe22e8d2c82d3118422c81688c93137c3bf8d2e86df00cc043836f05ca1922003ce5919462d6478587410ee23d8c09c8c2b000e346c064836e9cb32d643b9882b08ca117c2348d271a4234a430695cb2d9e346c1b793d72e29001e03c8139000e09ac696846708ba05a69048168800f001c03f4c2b84ce3a34003c00704912d6603c8d1103b601e4688811d02cd1df6135911f1f350dbe03c8d1100d204e408e877d05d20b9417382e31a5e345c68f8d1903ce023c1b78fb70216349c23084631a5a18dc9718f6308ca1dc465192092269296e3b792e28efb01e46888139023a009c016808701ee5cdc07c8ca302ee076c0b08f990c973c2c0018e588c935cac697865304b11726019976887ab04e408e80331f2e0e7619f825a86cb0cbca19427fa29234b2099c77d0fd61ecc3bc8fcf04460d0413f82490602425203cc131026601e4b698d2280f30d9403c8d2f05e6345c1778d1902720ba468d806b025e344c17a8d1f0706042409883d5011a04cc08e839d032a3e2483e84e7212234aa1cec01f06ca038403c8d2f05e6345c1748d1b02723bf4651806b02120f540978d13011a16841ce873d0eaa138426d8d251a4e3a34778864a873b0d9403c8d2f05ea04bc1778d131a3e34641c182f316b101e61ea8365025e344c0468133026204e42e48d1b05c60b9468c8d1724461e7403c86331f2a43fc651826b1a5a0e743248d22873b345c03584e902061d5203cd2230f3a0d942e48d1b05ca345c035812f1a260b9c68f82e31a320e0c1118131073a0f54046813925da1d546158d230c7e4bfc87f8ca300f2296a615c3650b92346c1728d1700d60f540978d13011a04e491192ed0eaa042c69382e71a3e0b8c68c838302620e7478f84631a5634b438986371855488e0978d1306ca172468d82e71a3e0b8c68c838305ca2d6668b8223027251d22e4c5c91a2e3474098813300660d5ca3f825a8b935bec08485c91a5613ac5ac83d500d604bc689808d02723edc7d8875b1ec6488c691863f2de9488e1ea812f1a26023409c903f261e010c8afcd2d08ba34822e4d2ed021217225accca30c9f1a7c35096f91a5917261ea806b025e344c04681391f6e15acb7b8d2287ab04bc0ec8d1286cb0d94691813302625b4a1b2c3651a5e2d640168027010e172407b80f907aa345c0978d13011a04e431f84e903b2457c98943658b921a54043812f026204cc9118d1f06ca3494319864f276a348a1b2c67106ca1b229dacb59005a009c04385c901ee03e41ea8d17025e344c09c84e103b258d25acc02d004e021c2e480f72446347c1ea8d1716b234bcb7d8d1b1a3a0d4c1f5956e96b300b41ea8d170b924ef46968133026250bc34a481986a634721b2c3652781172640c92231a3e0f5468b812f0266042c9b78d271a5e13c427685c9276a2d64accc10319452d66689810b1a4e13b469284f11a56169c2778d2f16b2) (ReplayFast.packedGroup 6 0x13cc043839d1a2e099c86c8ca2873b0bcc323802e86df34b41b786471a2e11f4651863308f211bc6948d210086347488d8d1f020641a416e873b24623e14b228d1486df13cc30a436380ee56620b4c007010e05bc2b5833f1a561c4c81e85f50f3e0e042d0816885770b9432a41959f0644620b4c7db1a25059e0ef922c8273118c696925d010e2234ba8413380f234ac2738d2308c2328c0bb8d290c1228ca062c1191fb501e66518177018a01e468d852d00ea348c2708d250192035c0398d171a3a037426b83412226345415d93710c22130428d40c5a4ba021c09982e920f101e603c817701920354003808700e601d468b8d2311164dec13384e1067e347c692808327fe1d041f080c507be1e4c8f98d130702480c30281388267328c68d8177019203540998d1702ce347c1f18169067e0654302861320d60864694800503af1e4439f9068832b135c04386032b9a0d3468e41699a3e0f8c651807902ee032406b8f6d27da34b468a86470f863b2cb8f4167994604cc68b807902ce05a49a88d2509c2348c3298a6704b105a6043807923e6344c09c83812e0e0f7a0b3c15d09ae021c309850f21ba194c3288d2309c234946768576826701e40bb80c901aa035c003808711164dec19f8d1f27fe0f7c1f08381026647cc68981390c0a480c86e87930c66587a09cc0d527a216849d881628267001c1c780c51a4a138469185630ad21b22062d3512bfe500a03cc2f305ea345c9bd8d1e800f00d40038d230266344c03c84d709ce138426d8d2b1a4a349c2de84a50a264d4203cc1331a2601e46888139023a009c0168087032a34ac06281671a5e1a3427f80f702d2349c84081171a36328c0bb939082d303140b38d2f0d1a0654695836306de345c0038d2300f234440348139023a076c89f8f731f6e328c0bc8fb107e1059e0ca8d2b018a0d8c0998d13000e348c03c8d11003e009c0b38d1b2102349c89f8f1d1945059e0038d2306de345c31f81951a5603141b180791a2204e4b7d81db2c6903161b78d17000e348c03c8d1102720e7406283d51a5e18fcba38d1f05ce0bb468d8d192df61a847ca8d270f4a204491994ff1a4a3bc469040c581ea0dbc68b81951a56001c69180791a220474062810b0212349c68d816905d20b8c0b38d2f1a321dc431f81d687ab0dbc68b80791a2204e408e82f505de347c68c81e7068241ca1cec36f1a2e065469581331a2601e46888139023a16f46928091073a0f5469782f51a3e079c82643d58266344c0ca8d2b0b7a34942d0836f1a2e001c691863f20c50e7607a81951a5601e4688811d018a042c0848d271a3605a40b3876b102a0e721b7c36f0266344c09b813528fd0e760998d13000e348c2d085bd280a34921b7c36f05ca346c08480791a220bc468f81e705d6346404783d486df04cc6898137006a007c013802d0066095cad3825886c7009c016808701f2042c07b84f11a4d065601981951a2e0dbc1789769032a345c1b782f100f234440f480071a4604cc6898137026a04e408e80331d2e1dcc408839d1f2e0044224863304be0d8c364439d80660e721b7c1951a2e00cc1b785c90212346c172839d873a18cc12c45c99a3e17240038d23023a01e4688836f1d2e1dcc4088f9f032a345c0f481331a2604d4034813900663e5cb9680111a3211241758633238a097a2e4c0071a46047403c8d1106de3a5c3b988111f3e065468b81e900d204e42e48f972e5a49122e4c1331a2604dc0848d1b05ca59ac319839c86df065468b833f00f2001c2f081331a2604dc019937904b5065603c8d11032a0d043248d1e832b065468d80071a460dbc697863f0b9201e468881e9027204741ce90271f2d19260ca8d1b000e348c1b78d2f0c7e1724043833f0c9234722e4c0791a22047417182e71a32347c1a08a5b1d2d14b644f8d1e86df1a340ca8d1b05d24dbc03c8d1103d204e408e8f731f2e05dcb23834119464f4c68f419580f234440f480071a4601a409c811d02120654651836f1a5e1a347b9875d02f220441f8c3f11a510dbe08480791a2207a40038d2302720d9631f96fb2c69065608480791a2207a40038d230272099cb1a863f1a5e1a3403c8d11027207a408e81771ee504ce0ca8d1f005a172468d8133004e021c1b78d2f06ca345c03c8185000e348c6888035003e225c27090771a4a328c445833f0ce214b244bc1951a3e00b42e48d1b0266009c0438079030a00d400f8897067e0f7ca799432912f023403c8d1103c2172468d810916b106562e481951a3517261b78d2f00f2344404680071a4604e4013802d010e0ba49b785c901ee5cdc08c8ca31a4e05dc26d8f748b930dbc69780791a22078404680071a4601a409c84d709f21d746928811220914b61ef94f327810656099810906ca345c03c8d111136001c69180791a22009c016808709ae136c07b8d27022e4dec651413382120dbc69783651a2e01e40c296051a2207840038d230272047404382f505de347c68c8341070604cc72c819509ce136c2d08d2b1a4e3f642968fd286df0d9468b80791a2207840038d23027218fc27485c9112e346c084864f1ed6328c1a0836f1a3d225e2e480071a460d9468b863f00f2344417197431a3117260038d2306ca345c31f80791a220474013802d010e17247e880f9021604241ce80f71a4e))) (q (ReplayFast.packedGroup 6 0x328c0398d1704d601c41b18d110cbe001c0438d1f0d0e079cb9d934e82d349740fc8ca3000e021c0b4826b04e2099468b8d151a3a41747aa822706b2135c1a6836323da34842278d230f8239420b4c24f1a5e497432f81f91946021c18884571a2e196416f82c520c203dc68c959905ce3e5468f87a11f0a1fb4429873b010605a4688920903ce0d04bb6877c88af0c44127925d0cbe021c82e8457276d0c4692e81f91946021c1888d170f860b949208d1504a21e74691888d1116349a3cfcf4f04b11e760fc8ca30082135c8a84311849e34bc92e81f91946021c16f82c520c203dc68c959905ce3e5468f87a11f0a1fb4429873b0622348c2748724862307e4651808300fe010c0b48d2108b64822162c2df24ba07e4651808701ea135c12887251a462234ba9425183f25662127d25d03f2328c04380c505d2349c07b810b09ae13f427c8d231a4a410c40788111ec61d14128826522aa010468a9241049e345a132c1f9194609ac1388d1724823452128c08724ba031469381f9194613e469284fd1a46410c4088745101e3d8c27f8d2b09ae042c1278d170ca20944bac959100f909460fc8ca3000e001402180411a4234547aa822723da0cfc1af8310849f07e46518007010e09ac8a98083067e5cea0fcc2510c6609940fc879d1a3507e613282510c66093c69181f91a5e30ac696925d00de021c1628d2709e611c407b8d2105e60bbc2008d171a3209a485d8f94858b30acb924251985634b4128824f1a4630ac69682c51a2e18e40fc8d2f24ba01bc043879d1a361a941348d2709e611c407b8d2105de3464ba78f948f3b093c69181f91a5e49740378087018a0ba474b8d2701ee349408584db09fe101469584490c163ec4413850b24221e5e02b8efc858b07e46978c2b1a5a4974037808705e6561413280f709e6349cb1c86a52f0109966158d2d04a3045408b8796849f07e469793d71a3630acba58d2c83f330ac69681f90c6a348c232975283f330ac69681f904a2349c23882c51a2e093c68a82651f59093e1288d2703f2348c27484711a421004224880f1ec60b1468b82df049e045cb7e8d1b06c234647ca90ff1a3a34441a08d1f05ce47e2127c117185634b412792e304d2099468c87579a3634541b0c2e30ead0b163ce82ab03f2348c2748c2b04a2349c2388d2108021124408811700da491c68c82db058a0d843ae81091a360b9412c95f3062d0b169238d19185634b49f493e71a360b1468a826f052e2c323cec1f918561a0c9db464f88e218b21fdc317052a3e721e3d70d1a4907e60fc84ef1a4e0946615889a83f330ac696925d00de001c1e381f91a3609a41378d171a2a01541138039081a18a20fcc3c724ba07e40378087022a4184b9b905d1a320b9c68b808f044643fc68f806b1a22077423283411a4e09440858fcf27c10f1e92e8087078e345c3278d1b022a41721e3cc2b1a5a5d441e38d2b03be13ac92e81f900de021c08a90611a324d84085974c878f30ac6968087078e0774aea8d1e878f30ac696975124ba07e40378087022a4184b9b8d1905ce3e5468f87a10fda214c1e3834102d234421e3cf950f421fb43ce8815000e021c1fd8e590f3e33bc1e34e5987c23e543ce8fab04460ecc806829506290fee003808707f60f0c677cd1307021f6c2d085bd1a4a1394b828492985739646778d1b2cc211f4693810b18563444bc18b5989b6076c0bc8b59002255f25acc17916b133be92e8f1d19de34ba78ec47d1a4e021c9eb8e971a465c8c6924cef88ee348423e8d2708d6348c7da97231a5633bc6924c2badf2001c0438c2b03be07740ec8d2b1a3e344c2b5856d1a465c8c69284f72dd216f425287db071e4ba2615cc2b1a3611dc78f8f1d1a5615ac6774f1f9a4a5c8c72c4f1d9856346c92e80871d2e34bc23584771f6a348274bc4f905d25cda615cc2b1cb311ac6914c2b985611dc6904c2b89b6598408584011cb2156c695860b1855396620084db2cc2042c694860d185734740368007010e05bc7b0833f1a3e11041f1880d1f621e4c3f68fb7042e452c04681b32e5d2d660ed83c494cf136c854489f9a46345c168806d0216135c3508d2f09f213fc6928d2b0122101444f4a5b9a5e13e469284ff1a561014048806d0216135c1168d19059e227e0ef8f809117222c27e8d2f112e226e34e8d2c912f4dccadc488b8d1a021c0174855810e13ec42a82e50d1a00ba42ac5571a3615ac5338d1124123c7c39d876904b6096419f82f102ca079c68f47c3810e1a3482e47c182ee5c9a346c68d27d11dc68808d2a8d1b046469386559a3a0cfc1ab83511a225bac68f4649808241a22fac57d2ee1172613382d10212001c043873f1f9e020c6159209067e05ba260cd1103ce41421f8c4ed0ce50f560b785550ac256221b7c3d5022e328c1b78d1b1a5a13cc1f88d1704ce0b4408485c90c66191469184c11a521c94bb58d2b00f25c02260cd2d0c8a348c31983d5022e328c1b78d1b09e60fc468b826705a2042434185011922060c04193030e761d0cbb58f850f8e1304695824f07c20f8c19f93ff1a3d17261ea84f310a90fc607086470d290f56696903b1a5a0dbc68d83d508fa328c08485010306020c3a187c707e222e427980870a5b497407b44c1a78e0c321f8c68319220bd41778d1f1a321f0414d926c87ab) (q (ReplayFast.packedGroup 6 0x4241b786391f4e34943388d191f2a3e1439d8083229248242368d20832b10fc0b4802f1a2e0b440fc8ca304ce042404396f3113e136c69787250c66065468c809705de03dc0388d1104a222b410e425183ce0b7c68f4195805e345c0fc8ca302d2099c16884db02121c9431996f31a5e10fc44f8223032a347c17a825105be344488580950132344c69281e5080a34ac2ad85c90f5e205c142818f09250b7e0f490dd1a5509460178d17011e136c0fc8ca302d20b441338109043b019c85f4195805e345c111808f09b607e4651816905a2099c0848067217e136c0fc8ca302d200bc68b82d104ce065412487a51f0a1cec7468009224106560f383f0805f00bc17582f30ce900be0398169021207e46518067010e00bc6938fa11a4a024410e8d23032a1384202827304da0dbc68a8d1d1a5e48e47c593ed06ae0b543198d1f1a22079c7d9421d805e349c039808709de14b20cac02f1a4e01cc04381951a5613c4296419589c202440178d2700e605a408481f9194606541b78d2f05aa077c394903f0c66010491c8d14832b05a40fc8ca3010e497407b84f31a5e18d416a96ed1f4d00be0b482f7005e5c44696402f82d200bc32396de805f0654691816905ee021cb90825914b600ba0cac8970c9a021c27e802e82d307e46518d1b02d234b4128830f1a4e065468b82e50c9a222a0cac30f1a4e346c1288075010e0d8c0ca84df09b234bc69282e9013203da0cac3631a36094403a8087032a34bc174852c832b346c0ca821d1a320b5c1878d27021607e46518067073a023c7db8fcf25c61d6c3d9875d0fe2088c16f82e70d1e0a141df8d1e873b347468d90f1270d0d8e10e8d1904460b5c0fc8ca31a3a0c3c693810b1a36094403380f509ae13ec27e8d2b1a5e0b7cb9c81e91a210b7e047875b0f660fea10ec1f9194608741318756843b0c3c693810b1a36094403a8195010e34741ce906106c6135c27d84f509fa34546958d251a5e0874048930105be3d8c2278f5e873b34741878d270216346c1288075032a05a469681f91946019c0438d19011e0b5c7ca8fcf1ec60e741e380f709ae13ec3ad8d2b089f5ce49758d10878f026487b8944873b3464047810b03f2328c03382e905ce34bc68f938727c10d8e1b08d1a861f346c043816904a213bc03a906106de19d2128c19502d234b4691825106de34bc2378d21080207e4651846f1a42010c23c8d2909d21124171c8110e8a41a2128c2511a4606540438d2705c634941878d19012e418482e8d1706c601c468881f91946076c7d182dd089d0c3e691819503f2328c69382e31a4a410c4078f63078e0e7468b82d725c60c3c7d183f1867e5b74688439d84f60b8c12881691a5a021c1ce867a878f0b8c6928d231a4e0f1c8008d16878f06540fc8ca3208620247d5822305ae3e8c3b68d2f270e3e74173901e85c7348c69384db03f2328c0858251032a019c17183631a320c6c1738d1f270e5b84b964363810e4b4c83042e384a2021c04c905d1a2e348c0ca82e31a5e0ba407b80711a225d54187c4db03f2328c08580671a3a0fac68f938706825cb47e792e285c7136c0fc8ca3021606540338007010e0b7c1b182631a2a34741f58d1f03ba0d8468c93a92e5a3ec47e784491132002419f973b00f9094669180f504a20c6c82984d7032a05a40fc8ca305c6345c08183f11a4e0f1c69784ff09f20c3c6958d251f620244914844fae2e347a1e3c1f919460b7c1b182631a2a347415883eb1a324e1c4058fa3078d0fc60fc8ca30206135c07a80ef01d2019c043836f20f213b48328d2f1a5634940ef80911f510d8e0fc8ca302164ff2187c1f919460dbc27c8f9b1a4d0b8e829870f02d234b4b6086471a5e0b8c1f88d2685c707e46518e431a56202c68c86552c79094607a831b221234720cac1951a2e09443b68d2f0c7e348c0ca8d1702d234b4128876d1a5e0b7c043807508c6119c22e8d271a420b8c830830f1a3234ac0478456861f021c03a906103f2328c0218d27021634a40ca8d1709be0c3c04c80f70ad60b9c90493a900f90c3e693860d1bc10b8e27d84f51a563494048845684a3065468b81691a5a07e4651825121f60c5c69782cd05ce0b8c31f8d2308ba348402181691a5a07e4651846308ce349c694810b09be4ea48344251832a345c0b48d2d03f2328c0338087061e0944693810b06c6348c03a845d1a42010c2278d19011e0b5c11184571a5613ec07b80950132344c692856b09b2100c9d58d1088af117469084671a5207e465196ed2e65113e03a8087089a41821b1c169032a345c1288d2702160a540fc8ca30c7e136c4dc8d2f06c6346433882b11a4a3454131804120e201fa1b1cd2b021607e46518067011e0b5c11197171a3e07ac7eb431189f219e2162c263043a010487a970e84cb1a0c33942519a5a0dbc697863f2ecd065631982e52482491c0ca8d2722225c6418b41958c66491c68c8087032a34bc172802f0622348c0fc8ca3101626e4695419585ca43ec67c831a82d307e4651925d02d218cc13282c51a2e1f0c92082511a2a01041888d230c6a34bc03f84f90e760654692431185ca07e4651888b0efd0b160b4925d010e18dc31c8d2f1a46093e17490a282d307e4651816900e6345c135824f1281093612680411ed1093e68e8169049e03b480d424f83f2) (ReplayFast.packedGroup 6 0x3e1412493ed1a2d09261a08248850b00bc07081f91946099c12b8d1684d700bc07c81f91946001c043973b00f509060b480171a22347c0fc8ca304da090468b834112450906bb781699a3e05a41208d1684a307e4651826d005e03e403f424184820034001833f002e34440f3802f01f207e46518177248601f2120c33f002e34440f3802f01f203840fc8ca300ce204c7db873b0f1a3ec47cf826b0482094468d8d2105be45241368d2d1a2a4be491c8d230c66299a135c0171a22079c01780f903f2328c0338007010e349c08c8d1b20260f8c8a38d132e6a3c5a128c0171a22079c0fc8ca3005e03e406e80db000e090468d8d1d069a0d641218d15008209b481f4243844e47b2120c1f90caa328a0b4c33f002e344468f81e7005e03e40fc8ca300ce05a40cad34f222609ac68a8d2d02c2204c7cc873b000a01f20b0c02f002e344407c81f9194600340b086271e1634843a0902482d307e465180172b21059e2cc837e802f00bc07c81f91946019c0038087032a3e0c14280172e76060c3e08d1d1a52345c1a9855f1a3e348c0ee82dd27c9005e1208d1702ce0a140ca802f002e03e40fc8ca300ce05a41318d151a3a0d4c68f81dd05ba204c0478d19243209441f08242850b00bcba0801684a3090468b81f9194605a41318d15002e092e158831482d3090468b8167067e06547c2802f002e046469380f903f2328c03381691176419c39f8d191032347c0ee82dd27c2204c69784d90eb1091e30585f28487090468b8167067e06543f483810792347c0ee8df884835c2c0b3c017005e07e465181671a2e1a3436f824a82cf00bc00b82511a4615ac69581df0232349c26e855f1a5218340fc8ca3279a065407c806702ce11445af8beb055609044094167805e005c08c8d2704a2348c2af8d290c1a15ac9e68d2b032a03e40fc8ca300ce18ccb898d2502ce090c1238b1c84a306547c1802f002e046469380f903f2328c00384db245e44646978d250ce2346416b905f03be1dc2125c1951f0600bc00b80e103f2328c346863325de159c691974120810656017801703f2328c0ca8d170d1a1b7c1258d290aaa3d3c7fe81952e51092e01781f91946005c0ca8d170d1a1b7c39d80f901ba036c00381830c92409468a8d211eaa089c1af91ec832b1cec01780f903f2328c0b4826b04c634b468a8d1d032a34a40c1821da04a1eaa0cac007010e0f520b4c02f002e046469380f903f2328c0ca8d290abe156c6918d2b09b6077c0b482dd1a3a443c68f41958306020a00bc0171a46157c0fc8ca31a36065468b85c90f22005c691856b1a56157c6948d1b03f2328c01780f90306077c30482191a3a0f841f18d1f06a655ba00bcd1b032a345c16881f91946099c10e873b1f063e1414282510496005c222428583f2046c017421d800e021c0b781f91946346c0ca8d1704ce00bc07c80dd01b6001c371821d1a5615942ad8d290c9201fc68a804305d63c148f68d20843b0b440fc8ca304ce139c0ef8169805e03e40fc8ca300ce58d412881691a4d065600380872e1605ba0b4d0bf00065c3a017c1951a460d8c01784fb2dda34aa017c1951a4601d40fc8ca302d200bc68b82670212021c1878d1f23f6346410e86331f2a3e1439d82850abe34a42fa8082850b021c0ca8d2300ea0c3c68f91fb1a3208741b18d1103c2344c04a96ef01ed08761878d1f06c608746938169050a34440f4864b1a550a1610e8d27050a0654691802f1a2e05a408481f91946157c2b58d291a5617d430397130b923494413850b2eb64842187c363032a0c3c691436386c6346404b821d1a4e0654691807502d2021c1b280f705de5b7a1b2c169032a348c10e8d2709fa5b7a1b1c28502d200bc68b82d103f2328c0848067011e3edc0fc8ca302d200bc68b8267043a349c39f82df1a420654691845b0b910b7e021970e843b0a140ca8d2300ea05a40178d1705a207e4651810900ce021c27782df06de497407b82ef1a32023c1b18fb70e7e08721b1c2df032a348c03a84ef010e497407b82f51a3e0c3e0f381eb2de10b7e6978285032a348c0b4802f1a2e0b440fc8ca304ce042416f8d1f08c6118469684c12d8a15ac0f58d2a85d7001c043816f069e347216fc1951a4613bc043976508c634b2142c087032a348c03a82eb09ae05a40178d1705a204240fc8ca304ce0a1416f84c11a3e47ec33a42eb85d634ac0b4802f1a2e0b4408481f91946099c14282df0982347c0ca8d2300ea497487542eb82d200bc68b82d1021207e46518267050a0b7c2608d1f032a348c03a808709ba13ac2718d271a5e349417a8fa085bf065469182df1a5613742308d2685bf06542ab8d22850b0654691807503f2328c0b4802f1a2e099c003808702de0cfc2b58d2b09ba13ac2718d271a5e34941b78fa105de34648338f850e7608768a484591a4106560ca80d5043906560ca8d2703f2328c0b48109005e345c16882670e4a094631f8284843b087403882df09c2094469242df832a349c0b4802f1a2e0b440fc8ca304ce0424b1a8365050b18e41b78d2e84a3065469380871f4206546938169005e345c16881f91946099c08493fd1a5e0dbc17786391a323e543d28f8510221cec22280091d1908760b4802f1a2e0b44084821d1a5e13a41b2421d832a349c0b4802f1a2e0b440fc8ca304ce)))) (q (q (ReplayFast.packedGroup 6 0x367c65e937b1b7106be0d481af03e217023becd0d095a342a3b8c09b1a6237ac1508df48ebb287c0a3814314e91d6639092ce8eaf018c80b40c98b0e20dc41d8f830f22110406a80c904291d4e273860908825a6c2c347298af21a3c241472582120f8c1c187ac8d1f13b425241d783ae3d6a346c17f218e3d9c85b468782421d8233dc1d100b2073a32cc05f00b6074a32ac09119511946096946e8c9b0e8414596a90b12520a325c1290355192602c80ba8beb46745fa45f398b61a045d345c98cf20b24296c4f925e913be2fc95a8898300dc14982ef2775124e14583a10591115ea5189f9079204bc9238370889f0ea40e744458d9a31f41f8c6cd07e215f42228c6b0a4210cc25b44458d9a0fee2c18a7e87e31b345ae86670da22fa4376887f0f960fc4635953126a50fc64a194c902763f9461043eb806a008c0a843d5828a050c57243c79756141c5cb439d95025a221b7c5131df10d967018dcd02e634021b1c39f07ed0d66b0983591b3a0604664435982f605d465d434194d229b42bf8a6e8623561433a430f8e420e9c1fb424380e6090a175c147262e14fa16fc681293d0aee340809d29410a161528273a1120cda135c6830ce9097679d887084af1f34a6b42518cfe1c22125c2912a4d092609190b284830a2c33c423986aa0fb41ee421d893619e20fcc0b902263c9a0cac113017105a61d1912482c318ecadb413989ba07ac40941338252487206bca47149e0edc1df8a50810f0e9c1fc40798e16577201dc10b221900be02e95c0802f0c4434a400f898e48fa003c007067e04e468b80171a22003c017803b1eaa345411c975c8077001c19f81391a2e07e4651800f005e346c08d82d5059e01e46978d191a460dbc765971b0cbe19449858d24800f04e468b80171a2207e46518177001e00bc07c8007010e00ec68d811b05aa0b3c1698d2f1a32347c1b7822d1bf6058439d8f871a2500ee09c8d17001e005c688802f01ae347c01d8d190472345411382ba8077035c68f81391a2e04cc00b8d1103f2328c0bb802f01f2001c043822d02c2344c83d803b00823454158823e81af00bc08c8d270272345c09980171a2207e46518177001e035c06980f905c25b6c697807b0e7645fc9a541618722487c70987db0ba24a5a09ccd1d005e003c1688d1b05ba347c1f5956f002e34440fc8ca302ee00bc07c81391a2a40ac39d8769001e034c9be4139801e0b7468f82d11a360fac16b824b1a3104ce00781f9194604cc68b82d105ba0b5c1318d1b1a3e346468a8d1d07d6092a099c00f01ae00bc06d81f91946021c0998d1f05a65d8468d8d270caa0902099c00f01ae065203cc00f05a6347c1678d1905aa34bc1688d172e0e3b72007c00f02c2346c0fc8ca304ce05a468b400f801e07e40b0802f023601e469180171a22038428c8139026634ba0b4c1611a36003c0fc8ca302d25b920b0c161001e01e469180d5002e344401780f901c6038406d81f91946021c08c972b1a4e34bc26e821d02ee34ac68b8d1d2e7a347c9a793bd1a5a191430a4161801e01e469180d5002e344401780f901c6038406d81f919460cfc0b08d1702ee1e8c9de8d2d08ba3484ba2902482c30cfc06a80171a2200bc07c81f91946058468a821d1a4e046468d81772612381210ec0791a4607e465184dd09be34ac697865310a9058601780e100f2348c97c8d2d044e09640b08d1b0ca61d4a03cc0171a2207e426d84e909ce349c69780791a5505a6113802f01c207e4651825902c2346c1398d2d25f2191cb118d2282c300bc070808702325cac6938d2f09b6194c691400f801e058468b8169032b5c1c00b8d11005e03e407081f9194609747ab8d1504da09c468d8d2d02321934693913f1a4505a600b8d1103f2328c0bb80171a22076c00781611a2e05a400b8d11005e03e40fc8ca300ce3e3c00280411f32345419f825082d300bc0038087011e02440468d191a4a344c1168391243e384c3ed85b7252d058600b8d1103f2328c0bb8161002e344401780f903f2328c0338c9102d2346c0ca83e1043a1cec3a087430f261f1c18681db1e2e19fc409808d23b508760b08248832b058400780171a2206540ed821c849300bc07c81f90106328a10ec1691a36005c68881f926ca328a0cac0171a2200bc07c81f91946023c04680cd1a32344c9cb87a282d3058400780171a2200bc07c81f91946076c3d18d1d067e0fac0b4808f011a45a20b4c0171a2200bc0ed80f903f2328c033936282c3003c00b8d11005e03e407180e101b607e4651806704ce4ef41318d1b1a5a345468e83eb02ee076c0b088130e7605a20b0c0171a22076c0fc8ca302ee023c046970302c105a601780f903f20874651400f802e344401780f903f2328c0338d1f03ce05dc0078d1706820652007c00f1a3605a468f824183f2328c7aa8d15008200bc00b8d1102ee046469381e701f2019cb1e8d192e5a1cfcb71400f82d207e4651800f04da099c1428d15044e345a007c02f01f207e46518067002e344468f81e7001e3edc7e78f9f0482345c1a0824900264b7a120c16903f2328c12080411a2a0946113802f01c2095a120c169002e344468f81e703f2328c033802f01f2003c409873b01c24fb41288d14801f05a468f80171a2200bc070808f0006003c68c82411a2a08a4142826b0e76) (q (ReplayFast.packedGroup 6 0x82c1078f69140606142e185e10fda284a7b4c3a9181e284c6e8c7df0fea1f9c4548cc99a1a51b2525c3230b42292c3f685e103be462c0c28db70fc21f9c79587d911520ce4ad9946d02e213ac7014a4b9572080c5254c0f852a0e941d083a91f0e09741a1857d0a521c3c60783a519922f3c2cc825c99930a541d283a107523e1c12e83431f2e37442cb8c51233a33226e8c70f1f2e462c0c283a91f0e0a541d283a104ba0d0c1eb8f6d2c660ea41d283bf0daa21e43f388a90e2e1a0c0aa83751f163da46e84f9787523e1c0aa8295074a0e8412e834307ae1c3c7b685f706ea58cc1df8f8b1b8a3da65308147142d33261d28f8707525b5c5e783230e1e462c0c2941f2c9d303e6078ab129362f1a607c6d10dd64a4443f887d197a1f7c76a83bf10f23da443843438e1e3db4386834318062ed436a8ac1064215f452896150b323bda1a1c343181d30d65668c19293a30b2607c155178a303c9298378981f0f5c6e2963301ae083cb5e434387ae15f42cb837906862ee45e08bf7978a51621a1c15506422f146ce8dc506860edc9498c2c978b2f14562814514292f160a3814314a9097633e83a907420e94387870d04ba2f145fb8ac3041657946044bf7a5ba14a424d962d1502479489c8f9919912f162948bf725ba126c8da962d15021804670947e84bb2f141d083a50e1e0ea47c3867d181e30d47cb83bf185e2b3c7d381470bc209747f24f9787523e5a61ac5291f4630d2607c3a1075219f47c3870f178a16841d68fa70bc21fb47cd8c0e8fdb0eb419487ed28013e9e8c58185227221ec2b982351f3318bc22e862a978b0e941d083a90cfa3e645e285291f4746d47cdd2dd0a52180424d962d0ce647945408ce1285e18aa5e2cbc504162aca7ccc70f0e1a3e5caf28bd69f2f10c40fc4c0f98b22b8c6078bdb028e0c8419c87c91f8a36dc0c2820b265a31827cac3a506fd3e2e6e281711bfd3c6636d8f190aed0b765708c330416317a16cc2dd05b239327c3c70f2bbd377e6ef93409f0b08d4a0b4f75876622727b6c55b1ed744e48c54debacde37aa7b4c18523411dbeb278385214a1dbc7ca4f67835e171a7b1c3bf10e137d60ec8df49ec319fca904457865e115a3e0c1d90f813d7e02181d696b3042c5ac4f5783b6408a7aac0ff2cb93d3e04796809bf704146fd4f4d874e50aa721c5d71c853d0e133922a9e77138499e45498ba6152268ac7211a293a5e04c8e969e5b046487e4f2981f6594a78fc03d2cd93c7627691ae9e2f05d48f74ef98b22470a00ec03100393b86045964a9dbb1484b3a41b183da06c276cc1132d1d169638385a49d331c0c8ea411f823e426a746c4f72bb139b61d195ee8a5714a42954e598cfe499a725c4132879390e38695e4804b060c7e3401d803a0092704c5d5253d38162e893749c074ddc9c64df980be3d0a6fac0fd20d937ae0a8815500c2479a6f0c2992cd1373603880970452049c02f80391e5207cc1c695ed1edd09c602082712e1d22360f791fa87d30fa44464d3182f24012697c6c327b534b621884cc9a571734aef4d298bb638fa36cc6d9288a196c693c62b05e64fb2692c7b9055d348e34194209a43491c1ca4d1f8cfa53e2489c255046515262ce8548861f1c842eb83a712260c3a68ed20d0dd1346e09d95509a231b3493d8d1111113466af882ca9a2f19fca274d158bae187a689c6d91e9934463fc956a9a1b1a6c1f24d0b8cfe1caa153c67f054d34060a3853e99f3320c0c68afc99df38240bb8d0699931b7c2bb4cbd987e051c56c4ca98a56128407b8ca38c0256a2648c09d1dc20aba615c6db19da1b22540c67914eb19cc534c2ef0d29296e0478fd68ee31dc46988d32949f456c9e748658aee049cab846418d0a50744328640948f0a441194a1f86460cea1b5c36b06da0bc43cf49b99be205dc67243839c9a0e0c72d49458dae0d1244fc5292369226e3818ed8913319bc3029600912f224c3048ff88e731b347f083df0f92182439c48558092106cb2180a0901f1acc94c8674901716147fc47ed9e5a22843e587df0fda3f923f8c6d5076e0c8438188610e121c6478387d70fce178c8de87eda5b6574a1efd283233d0d6e74c8e4b04c239b208dc2f503ee1fc4405880f02360f7c0d0875927a1046e17a81f70fe2202c40783a703aa04a41e495c310aa0254371811b21ba57341ad96272b9e017c315411b8dc60bd40fb87f11016203c1d381d502520f24ae185bd0b7621543f6809521ba1914a17835d065a15dc445963708f2046c446c3ef0e21222e0a7908c90ab0bd40fb87f11016203c1d381d50252006c42a8fd903420f7c3718cc50b22055a42ac2f503ee1fc4405880f0e422772407c2f503ee1fc440593ff07b60e8c0d0819d03aa4f44371880f003601c403a96ab02ad203e17a81f70fe2202c1ed81a127a24ffc27f83a303aa0e440ce832b012a4b2c33c880f0a1e4b5426a481989b644fa40bc1db0429203ea3c84a490170744b33933e8fe317442eb93d08fdb07dc17a84ff21d647ec04a90f32cce49e42e88fd88fd305fc86347c382fe42da3e0c17d24151ece0a1814515a11ebe7f0833d0286051456247ad8a46126c8ac854c8f575094ae741f9843a18bc960805b056e07e23d2c6472c551e8e51f92bd02d6484a3d0cf470f3b22843ef88432ac60e1a3bfcdd91b86) (ReplayFast.packedGroup 6 0x49c66043278742063c1d28c030406297a106c4d91f7907fe23e9620831f165412e83a907420e94387870d1016285c61885e1031e0eac1eb862503fe2274565820d064d07fe2ca870f0e1a30c41d483a50742097450b818f0c4a0f5c2f0880b03fe3dd410689430f5e0c9eb1092a506a611f4665420d986217f41d483a50742063c1ed80ed01ce0f5c371815507d6148476e958283ff1654387870d07520e941d0825d031e0f5c4058bf703233b744a1957902a1063e1d0825d075230c42fe85e10e1a1c3c1d28595142e202c30282950c4a063c29084b71dba250c238813b26ba05440168127025606447f287c90fa63b547e28889233e07fc56b86db1cdd07fe1d994012bce34249df8e0a83232b040c88d0902ee382a0c8c3e3076e331c55790790dc60b941b8418f8bfa06b42f08155031e2b1c56088f5158a2f140c881ff041a147c29d8dd91b56468c2b58835077237743e984e106720c947bf83270ca9063e0aa8bf70766063c6ec87af02fa588423e8d0898631c3438785950c3d2fde5698ad10f661fb20c8cac1178a367c6ec8dab076e064250bcaf3159a0c8c50b8aed0a423b744a1813b02a20ce409587d311121b2436586db0dd62bf250cc5211de612da50bd43f0fd9202e50d8a151446285c405962114321484a67845d1e31286619183b30c3e178450c87f520120c245074a199432147c3ef8843070a16a447fc27b112f122c33c480b942e2884afd8f748033042400c47af95e2186c57587ed1595063e36686eb10fe1f2c3d7818f17ee2b120c7c6cd0dd622243fc887f0fbe1f2c19183b31fca0d0c7ba9009070a3b5c0a283d5031e08342f482d5043e23fc52d47f18d3640223f6d31711a100661c38385031e087c00c477b95a62b4456b9471142d17d6387870d0c3d097612e85950be9186e30d81432d0d186e53b8147144117d6386870f074209741d4932d227217dc294861b0ae63bcc231862884bb1c3caef880b0dc61b7c36582dd074a0e841d4825d052a1dec3f685f50fe230c444b47f195ae2b2c3f88abc8beb1c0c387888f1f8a082c61887190bc2462c0c285f51406562c2bf8bf898631c0c8ce94912b151dee40586e3074a0b741d083a904ba1b2c3f687030ef630c456496b1182530c640586e307421dec1d282dd0752097436586df0fda1c0c61896b115ee2bd455c89fb153530c640586e3074a0b741d083a904ba1b2c36f87ed18de31b45ee89fb169d1fb63f68af9184e31c43bd87072d611fb63f68c310e0e30d2618cc3115b2465c61f4c318416529c576480b9f52202c7c3870305ba0e941d4825d052a1cac7958c311f463bda618c3a10752097416e8c31041e082c5104c318e061cac7958c6f184a585c57b485b9e563e8a405c7030e1e14a461885c30bc209743668f6d10c2216c1d2880b1f663db42c2857f14c13ece7b6880b0e1e14a461885c30bc20e941d0825d1f663ed42c28a509f6b1c0c43086cd10b53ece12e8fb3027645bc2be8ff89f670c8c381825d1e0d216e42d92c49edb0e9440583a117fa0c8c1d48ad50e061c3c12e95df2d6230e2405c70f0a5230c42e185e107420974449944f0766202c3338b2c901714a438783a11862170c12e85e10e06224c366880b294e0eccaef8a5498630e841d4825d0a52061489c8c310bc2056c7b68fa91f663e6c7fc857d289e15dc8b784511f6a15fc3308c229f6b198460a4fb384ba3db41d283a107523ea4618815b1f662b547fc857d0afe45bc5684fb39f523db412e87030d9a59441d283a104ba0ea4618815b1eda3ea40c285e10b7a3ecc381886111424d14366916f22d61a0c2bf8bf92c3645da7d9c70317fa0c8cb588ff929a630e27d6d341200e579a7d4c3a91f4f0e94b194f6d87520b741d28f6d15fa32241058c509edb0e841d4818505ba0e9412e82951ed93e6e1d98703111e1c647e286b72ba53db67b683231f353db67b68c249f475b5c7f24c3187520e8489c818505ba0e9412e85290aea15f42c88fa30fda1c0c7cd83231862305a3f6cafd185a31dc38387ec9f4714a41d483a1227215d41d2857d04ba3fe4b194f9b8e06223c7e28f9b15ae579c5654f9b8e06223c7e28f0702862994af38a5c9f2f03f40514f8b84062a0a2facf8b178217d45014f8b9eda21e46db8c509edb3bdc1058aca9ed31a1468f4dff846a3faa618cbc528ad303e0a196d48fdb051c92d42dd8e1a266a12ec70d13361fb42fb85e107420ea47c3867d074a09747b482dc868337fc1a04a4b980a15fc60442dd85ba292c6078c2f04162b6a525cc3114963022607d49d181d3da61a082dd1bff160caf44a4b9eea284a12ec70f07420ea4525825c9ba30ecc9924c0f95862b3c5718ae106461b347ba9293180a051c5614a4b8a52126cabc8f6694273184571949d18b11fb6294870f04ba0ea41d0918b2272471c51f84670a521c3c2e083a90742462c89c91c7082601d4b0492c90c5608f4ac34343a2ca579a12ec25d0afa3e1c1d483a1074a0a541a18c0f0fda0eb41d98abf2d76051ca2c85f50b2e58ca3f6c295074a0e841d4867d1f0e09741a18c0f07ae1c3c7b6857d0e1a1fb4302932d226617dc2cb8621030a0de40aa8a031f1637fc6e287e12daa076c87088811aee467c6e884c317b11fb61d283a92c66303c14a83a507420ea47c3825d068614a42d0870f1496))) (q (ReplayFast.packedGroup 6 0x27fc62542bf9de219ca0c5c18d2c2a298a0bacad123922b3a09ec3290da20a541d6813d1da2498443f887d271e1f7c3ea876b02ea3b3209ec13b00320ea4387857d237604f20bac3451f56050616b8223050104f61d6813d0fbe593c372817f036a2ffa09ec3ad06521c1c36887d70fea21fc7f48345068e0f9437481750cc21a8c861876e803309741d483a1027a195440595e3003205040c58379057e15f41d682c10e1e1c34430861f0bc21e8499342bf8276250c1bc82bf287e2bb215fc13b12860eb419482bf028e1f5c3fa887f1fd22d52205c4f909490de609d89430c35062e00c865502820eb419483a1027a062c405825d07520de419c87c90f963b543ea8fc50fea3b34b27885d19f21b5486294012b66402427582db02f256aa1bcc0190caa05040fd813c85831c3c38688a12bf64d020fdc6d1075a0ca4827833926ce1f243e987cb0faa3f1444487f52a063fa40bc86610edd050638795df0caa0064386870f07420ea409e857d10160e940c5814106f20974160815503f50de6616928b0f92187c76a956c85831b441db96bb18420c8428f928b26ce1f4432f883328ba14f20fdc80b074205041d2818b07ae0ddc6e241418742195409e880b00320974af183a90276250c19283b70daa05040fd871707b2228445488610ff21a8cab541fb876e0b042f093270d3e4d7a0a0c37915950066405818b0caa04f412e83a907420e9400c81410276250c1934141827a1c34387857d0c3e19540c583a1074a0ea412e813d101600645e08bbb178617840a09345081621fc3e5919903f5102e1d08bc30d9a49ec58941fb8d0617844218ccd0b51050645088a30f96220419e8ff11fdd0066af181fb07660b042f080191bbe2af45f3818d0f8a579a00cc6050276250c00c814717c206d47d6401986460ecc55b88f311de2af455a86cd2682160c28f81410292228445188a910ce1f2c3ef88430ff20cdc2d49009081600620fdcbe9157e07ec0c683231fca1f247e283870406035a0fdc13b128607ea15fc3290f961f7c19c964f027606344a182be9017062c1d292068f8b1f943f3884911523cf42d547af82f232ca3d0c6a326bd14ee1848a9e857f051c63541918d3e40220c5c18b0caa04f42be825d07521c3c38682dd03220afc3d0861f0bc214ec5118aed0b062bf229dc20314fe14ec53c47a1875217d6a1f96d502862bb215fc3a90caa062c16e8191057e186c2fa85e107663d1c45487f920124d7c35188928beb04f4160c57d0be90afe0c58655027a15f4387870d2bf60ecc7f287c90f963b543fa871b20121a6caa342b984f619d20c5c2dd0315081e192833c83173e5409e857d0e1e1c340c585fd0c3d062e1d481910e1a1c3c1d4813d0afa0e8412e81ad0caa05543d08bc51b4e1ebc65d862500ce02341d083a90f422f140aa8207040606dc52b800703163a4415c82c1057e3b646e58dbd1b6237046e38403043e013c136893a8f5f0ea40aa83a104ba06b45e28da70f5e01440db80068f5f04f42be870f0e1a433c31247a1942a2b142c18aca8cab1c3caef813d0afa19542fa477f8d2619ca3bdd5f32a4d1c9623196b48cab04f412e83a907420e9438682950bc219545318c370b0619de4cd8c428cab578c386865517f22b44530818d0646050c19c8f070f921f4470488410f1230bc2d684b103791956386865515b2266c3bd46558e1a1954528858313363bda32ac51f031a16ac4228f2b2c2d14ee0c6851f2a6a3f9209fc13f0f2112de0c687a0891b051c8d143db8af210542bb4379828e305a193caaf028e2ee2192cacd028e30620fdcabf028e2f8a0c7cc45187e32f43f6418782120c343e28218827f3e7c852413d8c0a09741d483a10e1e1c3414a8595064e1c0c09e8edd12864d6c0a8813b023a049c094813f1bd201a43128a191de211c476c85e11c5233446a3809102ee040c01e816303b61dac7cf87490f223e5c10c84b11f361c2452b87d3091a0c94393413f827a0ea42ca818f074a250c76e81510e1e1c3430f813f0ad239ba09fd35b0c4a3b644a18edd02a2049c2908f192d561b8c1bc8d7e827b063c2ca825d07520e84387870d052a055461885fd0bf606b41ed80710ad604f46d58ddd011a01b431293311d220ae416082bf1db207646f18dbf1b66370c6ed84e1080a0b3c10f804f0212061c91d413d87420ea40d68bc5096e0634712806d07420ea45e284b7031a22dc0d68155074a1c3c386862526623a4415c82c1057e044c07b82cd1c52387470b8e0d0212012c10f813f03f604f432a413f80da051c09f8a6103fa195225bc3d5028e29c21edc3a104ba0ea461885fd035a05540c78595074a1c3c38684b707b6466c17a862526623a4433b44b7986217f42fd818f0b2a1c3c38684b70c490836256820c896f0e8412e83a9035a055499880931d220ae416082bf022612dc07b853b05e619da29dc53b036a37a47118e171c1a3874708817104c2447229dcdab1bb236cc6df8dc31b72098439244b782aa01bc03992d10efd0c9e2ca870f0e1a187c0c7859504ba0ea41d083a50e1e1c3414a85fd035a18941938323096e29fc0c6853b26b605546078daa8a77578c77884711db238a466893952662351c0308151023a049c6f481630ed61d2444184b11e0d12de1018143188a06346d581550a4212dc76e847102a2) (q (ReplayFast.packedGroup 6 0x299a1e2d57d00220f12557c08b012235122dcc5b909ee105253cc3a1072929c637185770d8e285a530c08f011602446b34a198a4e153250bd5ed24bd284e29b8752883f14dc026841e93d706cca0149b58d92219e298852f00710bce02a8efd01c248e417988670c8e18a2433c86708d626d2433d63b00aa3bf40708867247126d631482f388ee0bca4d7cb0f060a2cfa179c2f300aa036c77e42f3935e0bcc9f6822700de55ea4d7c22700de26d44d7825901ce55ea4dad3e708be4eda4d7c45f279524ee33791ce9223172c38e95e48eff1dfc540490da79e5b1c3174907848213e48be49058e061c1c61648fb851219d2477c17b20b122de0ed81d91bcd224e1d0828b058d220e0a3936a90ef19bc37f48678cd64f2a42dc09719e920d60469096901f07bc1c78ce090173c9ca8e91b48f8b14a42ba47b39d8a1a7c74d47a198ee1604644476f87ae53cc8f4476b9e1a429239cc03f020605f403d46a3811e0b3c7db467791322e7232acb1d164215fc58c461fa1c6010cb4a45a9811e022c6b244d18e420ff41aa8086896f13449d784cc85bb08d47f0425d89f24bca119c67d111d04f6144823280330ea400c813d04ba0b7425b94c315ed12de00c813d05ba09747c5820b04bb12dc12e83a50e1a04f433b44b78e1e0e9409e84b705ba577c61e45a584f609aa25bc70d133614cc09e801904ba0ea41d282951dee2b5c0c684b7242a216c422453da4e2234229ac40d2b2512de7438c5089631f843f28831109223443049214870f3ccc8d543858da24d9a108cf451fc905d60c6916d11fe16ba09ec70f2bbe05d41c3820b027a0e1c0ba83a929260e142588fe50fa622244828901156a08445748379152d12c67f287d3111207ec76843bd8a0e1aba0bac25d074a0ea41c38385027a1c3caef94931fca1f247e28841064630dc568818d02e90e1e1c28323027a006412e83a9074a1c3c14a84b118822b544d795df031a30e428f84b717963f943e487d110823f143c4883322c216ac1c381bd0a7a138c0f583bd01fa451225bc3a500320e144da8065027a084462386cf06460e949b38665167512c600c8065070a0c8c09e825d1fca1f4c44484b1096e06344f58445252607ec5f2821118f20de45ab44b7827a0e147f287d31112006403283a90e1e2444aef8ae728b207ec55c821115ea0de454d44b1827a0e147f287c91f8a00641d495e7096e12c457c44b7827a0e147f287c91f8a0c8c6db801900ca09744f5844517ca4d9c1089508896304f41c28fe50f923f1419195e70fa21e24420870700321c3c78381bd0136577c25b84b122c231c225bc13d070a3f943e48fc50646579c420801907521c3caef8a130e1e10c431484d30cbe122ca759366870b3e1c1d08019070a097460d870507522b2409e8c13096e0e843358c23165a1b3c1bc927d10fe19f43e58c09067a062e218818a896f12dc33e91cf181112de3958f2b10620cf4a47823523650e161d083a9027a3e1c1c285350afe12da29ac3a90742516425bc20b15890e167c383a1027a0e94a498bf8868f1adc99043298d6e49ea09ec70f2bbe04f2100d587259505d61c588ff040216b209ec3a5027a05d41d487b314c10b0613d86788403178c61f4175874a09741d4813d028e2b4c00c96d902ea08d4315865f0dda0b0443f4175874a0ea409e814700325b640ba83df15b104f6100814700321c3c09d956102ea04f4194926510fe0d1c1c28bdc868f082c10043298402051c00c870f027655840ba813d065208d47f087d311120d1c1058385803201944ed8b4f042231b41bcc6cf0cca1ba21a3c14704162f721a1c66b0c550ca6100814702761c3cab080190cfa082ca138c54842319ac1944201827600641d4870f040215f48dd821104432be42bf8aec842304ec387857d237605d412e83a9076608442bf8739152e08842f18ae484430ecc9a0935f11521fe4137900884231b340ba83b300320ea409d870f0afa46ec191813d00ca2ae44888ae70a6a2a6c1088fef0cbe19941948af484231c1c43f887d0fbe21dc76a838504f6203a100c1750646006412e83a9052a0804108890d15f20ecc3668f75233e17a41ef834303b221fc44487df0b4a1fe41c2822120120b3c0848a5a865357ccabd92a884230ea40ba825d0032080419483a900323e9a100c323120e24245778af307663dd48cf85e506860804108887f111204840c987df0ff23e241c2967f20110ca62f18f74841b040410642c1905e54ac317417582761c3cab08174831f050c52c417587420ea409e8327031e09740ba8147158e23dc47d87050a3e2a4433386ed1d8221fc33e882f158614e420c95790c5e509411d919123c905d61d083a9074a05d41d083a9158a00641058c12831f0e841d4813b0e1e15f48dd8bc4827b0e941d083a9027a05d400c818f1592083c50a418f874a0e841d4813d02ea00640a1820b14b105d6560814314a104f6368801904ba0ea41d2813d02ea5b64375887f105e051c1d483a515a64e7ca2a933a831708d43174175803209741d283a9027a0ca438386d102760e84387834722d619f40c78521031605d20c7c33f187230dc56882c1031d0d1e38783a50afa46ec1a3887f2ce22cda1a3c7cb10c20cdc33e8235284e30ba160d1df0bc612da0c5c6d10dd621fc3ef8329067e062cb27887901ae) (ReplayFast.packedGroup 6 0x1d403786e90dd6197ca574087928e00ae077802b0c76021c03288df132e098446788d32746526c45985dd119a23942f186cd22ce3fe42558f2481df00ac31d835b06f609841f6801b004e265c0ab806501de03ac1f789d313ca180c2f18cbe87df16040a29493133a1fb44f74261932e021c01585d104c10fb60b3807300e20cac1e4837086b700ac31d802700360d6c4cb8dba86b700ac31d80870e1e1c2c0328167132e233c46f857f293622cc2e883f707560d6c4618ed110fa1f54a81931d0cd64d1a1adc0ef01d6180c4b84087810e00ac4d84087810e00ac130c06504c2245410288de84c34b44a498901040a233a076ced51ec5037612286630d79021e0158065004e006c043815706f64cbc46f88cf11864e8c4728ed110fe210c0b383a700ea01c40e7818524b2234c9918529118a27ec4f688db0bc24de2043c02b004e006c0ab808702c211e407780ed01ba01cc037801b0052146c4ef8317108d021e0b383a70036009c0ab81d50056551431d80eb00ea01c40438261056e27e43ed8529238e4d4433c426182ce0e9c388816700e601c413083f307de0d9a130c16701de03ac03a807300e201bc61a861907da0dc4363832b23e2471c2d09351150218cc8318cdd06b637cc7298ce9021a2062043c167074e006c013815703aa551431d80ed01ba01d4039807100de00a418b823f017a334c04383710d8e471c2bb935108e65b42043c16701d601d4038802707921f6c29491c726a234b2015c1670e42181407680dd00e201bc00d80290cba00ac45b88f711e20c5c11f8261117e22cc1818237010e37b466b83ab07924efc43d88c484c322dc0b3802b11ee23c407680dd062e23ac1308915028a0e9c268896313c10986475813b196e04ec039806f0052006c11f80ed01ba0c5c669865f02ce1c841d38087039e09841d583c9030a05fc2cd931b1e5e280a475c01b01da037418b8167004e23ac1d384d112c6055c4a8496380ea01c4b55495182ce0e9c39089dd039d23ae014801b047e009c4758151046e32d247bc16701d6009cb3c85d30bae528c459891511ee240496886670b064a52478d2c702cd09860378071198e330c6658261197122de32e802b11e2059c3b8c5d7074e458a015c77106f600ac45b801b004e06cc0a8816701d60374039806f12864b1c96896790baa02ec5608006916f006c0b380270366054401580eb046a250c96392d12cf21754a5188b712a226744c885832935254638392850cfa27344e186670b06535245bc8c5119e2334383867d11051dc60b3807300e21dc411a88b706ce0f244a888df118a239433386a692a306cc00d807100de009c0a8932a916f197445b4771836619743b888b7930a230c0d9807100de009c00d815106b215f42cd949b12ed1dc6037807319b2197c0b38071004e006c1b383c902a24cac46f88c511ca32dca33402b81da0374039806f062e42c4982807300de03b406e83172162334c32f801b036602e432e81670e4218140388029068600ac38892cf13ba0f9c14988b70ee225444b3477182ce0f84038806f194a1dc44db810320d6086400289f692a3258c4a886cf064622fc0a19366805703b40b380ef01d600ac01380290b9659e42ea84a506f6528c6874cb792864b4265ac07300de36b465b82671b5d2b0665a8da504c62b0230cc07500e601bc30c8ce719e6098466d465d8cba0cfc1bd465d8b2a3344662920511ca1784a31865d11b5334646f8cc580e201bc67b4cc18b9a474a4dbc07100de1dc40bb8ca4908f08fc6694167908e059c999837e908f211c4db4cbd87464d5a659c4db0881311e2d084a4937f16840c9465da40a178432e49418cd625024dbc37f02cd26260a29488870b0c841c24981875202dc16546ffa19a3ca20b3c98102ce233c37f87358ba6577a37fc98102ce26c4467416793021bfc0b389b70c76019446f93a30e6a17844c486cd11c92626375887d1daa2624472473580ea01c44b8857b118614a499d88d3046a514c39a49b78b2a26da4ddc1df042926260398071113a50041d58988936f01cc03888df240a1784472865d11b619849af83ab076e26261b388c2930301c403789810b2233da4c0c07100de009c00d8157265525c603a807300e234bc8e349298a8a4b5237fc07300e21bfc69794bd29991bfe07680dd0636059c075807300e20f744b886ff0cda03b4077869501ba0c6c494898112421a1499a8e8a9253059c37f866d01da03ac1ee80ef0d2a037418d83b7125125c64c4894b06124aaa494c07500e601bc73d8eaf1d4a33f472d830905fe0c2c9fe416782ce24a443b89ba9253311c4db816701da0374039807100de24a418d8379260a21fc43e82350f963b54a52897106ce0eaca0e89be988f19ac0b380ed01ba01cc03789290636292261ac07300de4c120b3c9bf188e059c90285e1198a30d46eb4c478b2a311a63cc26d19d5311e90285e1186a211c4dd4c358cba518c4db465d80ea01cc9a3865d0cbe348a618c6c710ce303e148839a98070184a964bf7851646b41cc832b03ee41bc8be4bcb8d920e4c91e4af98d9e1b4458f4af58d8a1b1c32d9543276d2ba621c862895b3522c19c86bb0d7e46a256acf53085a18ba567c2270c552b065608da2958b1a743528e9e958306ec0da8d38956b1c1c33e9284900f12cc0248401100e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ecb394cdb8cd6336a480c19d12021dba6a3c2671cf53516085894a91b703ec46d45f98b9617e269cc3a5281d24462cb89109a5f03ec6f04d1581863452123c4dd048d34260858d0899f3042c67c4819820620625fbc66b2a212abe33592b08a87150c5fb402b83de00aa445c08d155d15062a0888a8b93172433a4d2d80ce3e3a691c0692b753486274976291b70124817484f83ca213a36cc6690db11a1e29488da8497025c125418183021a1a3d6c5cf0f593456067911e9a1f0424b98403b83be00ea123c1df048d0936131824c834f5acc0d34d0989b6439267cc1df2d051d860c0876099eb1c1c94244b98d0212e2679d4811dc122cea7a88b2958b115420b486588a21b7c290886523811ece56287b299db2344845925899c316546704ceba5625464a884ce98bb6577a673c19f26590c7615e831c99c72c1c1828b36953b19843338a9c992f051c64b96b099c314a42fb94aa99bb04ec6604cdb88a257cca8d92b098eb07bc837454f886a017c2a74bbf834a2efc2e286c71c6d2efe0d285c68abb15745df4a8998ea160c5444c87990e16145444beb97d615fc5ef4cd797de15fc5f14cd38b062b9a4a8c39f12a127be4f782c299a3051c9394cc7830a06f2662c1132931330e366871684c332dc1304cbf828e001a65cd33b164532de35c8538996b40b438b49d38da20c840a285832525096692382588cb7274c32d4cb19cde054a656c8ad074a0fe2654c05b00be075259ec66716792e5633f867d1729005e00b867497ef04b496a4b5f8cbe46c2172c03705c926de3338661136e2d7a59ec66116792b06950925d0cbe18a421b8427086218ec56042e5806a2fda12cc25905ca0b0a652c6cf16cd328e07080f50a353246abc852687cf0f9c8604c358856258a2fcc5f90c4130c632f86288623491c1884bf7a4ba197c293862895831b8c92e865f0c5255e43bd86c9086e563c80b8ced154f13e433a4a7184b2561495f4a198e1a348250bc707183128160f790a093df526416349ed887a08024f2cd0302fa373a4f0d5410c55277609d932293a70bcc24349cd884a19724e1c5cb0e2126de2bf8b508f3f581c3cf49b58a52328a4d8c0370525152e29085910a950f4e29186c8864b1c1c19243d187a20f4c07b499d8d9a178c79242afa1c20aba4cbc1f701ed23c60b588f093231a04648436387920d8a4c4cfe1140a40224c2c67d27f5095612a95f692ef1a7c1f249718e063d424b3c12706d9258e31d88e4897b141c25e49518efa22ca4a5c17129d91e761df96110bc606343ce49478a3e555c7f249418b1e4d6a499c5d50c4924be1d48925816e17740e8430fa4f20c3c68a46918d221a4c07b49218d224bdc27a8672923b247449084ad095235e2490ceb1096635ea014c029196212a42598cae923b35f475d84af1d65057e1d4815e922b4214161490183de073a00dc01b186123de00d8a1890b7006c42d48f1803629c2475c01b1369219e00d886691cb006c50b42018036080246fc01b1bf11dbe00d876e8ef7006c3bd48db803632a2446c01b11190c3e00d830e9117006c445424b8036092a328c01b0ca11e8e00d87a28f57006c3d548d380363e82017c01b005d233e00d91ec919b006c8ee40c580360312462c01b154d230e00d95a6834f006c0d348bf8036338a45cc01b287122de00d93c49167006ca7e48ad80365872423c01b1cd914ae00d852a8fdf006cae7477d803643ba32ec01b2ae9143e00d850e8c77006cac34619803653ca29fc01b29ed149e00d92b689a3006c83044ab803647ea242c01b21d50fce00d90ec81ef006c07b43ef80363b6a01cc01b00710fb600d852686b744bc2e242d187ca09ec17b92b884c3493435a916a82cf09eca1441618f9e08dc3dc82a682bf02dc164410d874a0ff2077c6cf1ff503ae1d08bf6818310f496c854c810f030495a807580b618ba039c4ff0fdd01c600d8867270200e2037c33302a101963828ee880570e440d640298efa32b200dc01b2566059a013c4010835006e0158029004e006c4d88156805700ac0328735126501960148027003614cc0ab4029805622e49978065005600a44a1893300de00ac4a38533010d01be0b385d7221101960158947117201942c2806f0b2224cc032802b1172251c0a2949280df01c40378cca805300a40158947117201cc2c88933028a1654a49806480e701d40378487086622e4038806f004e006c0ab89330b06332a014c02908f201cc32f81610056251c0b383a70e4234541fc85e107564d7c4a540738056251c0158073010f4b4449996af117101ce013801b02a24e4a014c087005601d40378029091212142c889330afa098441988870dd64b34365931e805301cc0158087124200a40b380eb004e250436780ef10fe1f2c086892507da528c31d9679258d04367f08fe5046a22e43178145086624ca014c01b005208fc48e810d0afa057ca13892e82bf1a047fc894a821b01d4037848309121064219894112661b3c077887f11721f2c417898880e7021c015807500de1b44077887f0f9620bc0398483083210cc4998989117101ce2c8802b010e1b44077887f105e1f2c19f807500e601c40378027003622b449982611172055c1bd814506ca37246ce8dc71b8232ec6da947709b6057c027810d05a240fa130c57d083214fc0a288b881df) (q (ReplayFast.packedGroup 6 0x1b442e886e910fe1f2c3ef882f29ae25f420c8b8f17262de45cc942d0276554443c497d8da21ba443f87cb29ae09b4723897c864b1b9406b8a150c5e10643158dc72542290c55c8a850649290e368927f14852ae636886e71d7a21fc4178ab904da3a6c5c74ab9ab1a2e72559cdc908e611dc82a8c78950b0e8c2e88e230342300c29f83e707d211dc9824a158ee20c924bed44f17590c961bb862b1b8e3b1a136c8850e6621fc40e8a848443051c93a940b0dcd035e67d82210c5618bc239866b08ee11bc20c8dc72542035c1368325151e2ae4559857f0a0e19f46d88c78864b051ca4e8a150cfa2f5a136d50d16322f4c5ee867d0a0e2fac4be8c9b04da323a06bccfb044218ac335862f0832035c9508325157e0e942498aed15b6051c55d8ab30d9e2b8a56dca150cfa2f544a38bb6957f274ca278a15028e2afa50ad44d291653424e9c67f0cfa2dba192cbd30cfa2f8a130c1472aae282a110ccfb254218bc315866b086e035c11083a50926383413d83250c5e124c95086d10dd221fc3ef87cb0cfa2b6c62c42218da24a843748cfb10fe1f2c7978cfb13a64a8436886e910fe20bc3e5862f0832513c6ce8a0b044209824e9d2a10da21ba443f87cb0c5618bc335843719f6035c4e983a509263834576827b142a2b7c5058ae38cfa1ba44408ffb130a2be256fc67d0dd222047fd89851d3d285643f87df0f96285456dca0b15862b7c9ee8ae2942b314c602947b15b5274e95086d10dd221fc3e58cfb01ae3cbc36886e910fe1f2c7fd944f0e0a1c1c6ce89d314163ccc2e5875914293cce55494d715313cbe73c867f0cfa58a2192c6d10dd221fc3e5928b1ff6513c1924c5998b259cc6024ee98cfa0ef2316c66b0c593496341917c8f9f34943e74ebd8da23d14a6b4e859f7e535a723c67d0cfe2e4a681ce471a0609b47424d01a89e3b045dcc70716652be63838ac681af18bc21880d686b7126c9a185cf04822a0427f80f306b5218e1d0828b0b91061e16983e3030d035e57c82950c5618bc372849307ae218c67d83771b8e11bc23b8e451772160c06b486395f21b94668449390c601742494cd1852a18ac317847308de11dc1bb8dc71c8e399475e82c51a0522e636f88b895f318ac3358af899271bb443f8881105e38446498d010cfe2c1a650c3311dd132669fd8b5c99272a649cf8a96991b323429c86bf19a22a543408a8c991b2c1c3408b4295f318bc218862f256a18ac95086e508de11dc1bb8dc7062a3b1c5828af91ff6327c64c8c93193a32347978ca0896f126c9a18a811c3a13cc25b4f2f85420b1265bccb710c12a1625a8d1f04cb122c13249158afe2a12129d24704a62452793c2890249391667e8e5b1d520b147224f258cfa586278cc8890ff221fc3ef8b23166652545a04ef7851a2542779ca470a4d3ba63158dc7148d3b7692395229db7491c00b44679ed6119a76bc62b08e611dc18a8c791da3491c1888ecd84a6005a576c7211385288e576858314453b1e315862f08ee0c549824e0383d2380a762c67f0cfa2de2717c2890b9126be71789ae81df19fc077839c9d87191c99b4141a0ce3ee40a04ebf953e2d2c04e8b0e9c5f0c2471742a986060aa268ec67f1a390c7602d831c9cf319fc33e8b8e97d73b045f58ffa99a7317c62b858114dd2ffe5ff858519a538be1818b8a84b7096c6e38ace9c0f1b9c8ba887f0e0e1ae441785391651374e382870716f534761818d1c9a0b39e46e98e071cd234147178eac9d7719fc33e8b96960b19fc33e8b049d7319fca9b4eb38a1e3bfa758c43b0c5d226644c8baa9d5f13fc5404beb8d9e1b445f54e9f8e0e3042625cc4b2d7a3f22745d5551881382e7058e8b041e2bda74ec7030e0a320a74dd39f1721384639582611c213a2e5328e0b15ad3a1e96e849b150139b6215803887bb0e541ee839503de0e6a72ad09d2285394e7be8a649c133824510462588de1892720c8670b8538d62fb80709c4b2a1c3428a8a9c4706842e8852f0946171a260c4c11bb5312e6138c4b075a2fba70ec0e101c61a5270bc703208d3846381870518d53836b5382c297735aec8ef83b3076e2ee266fc67919be19ca705c20504063122704ca83041629926fcc0350b9a128c7b34df38e0a1c1c60f4ded8526005a6f4d29b11c92a162c18a849bcf2a1c639858119091e863d08a8a9bc7128489d449d936a12742954de18e16599a6efd4fb0dd515d636286c71fe5119e2ba84670af53776a7d86e88bf717ec30e4ddb893219e26ecd25d1b952bd622a8af49baf07c42b94dcf813a56926e5d4372aba00e26e4d2f31501371eb1e87a50ce9127624e80f69b8b174c963417b9cca05ec6f84d9b9b3618dc31c8eb89b37397c31a8e6a99bf0bbc1494c7998f2366c66f82671c8131e672a8c791c69370e07e8f76853b38c46aa829d1c9936fe08182188f671ecc7638e9d0d423b0a4e5c0f51f850ff675c8e6b0c723afa1b6d5b506d90fde1fe83f713960b9c8964dbb887a053c6604db9abce06d47f24db78cfe3fea6d9c235055936c617b93de9b5f04ec77c4dad812e024c9344dab846a46da6d2c5070cfa347c9fb86af2c5e0b540ef8f7891ef46dc21c96a5047a23da6d1c2352d3933ae3358cea9b3f0adc2674901908e240401c4d9d9746535c5aa4d7f8a4e18ba6bcc69b289d2f8ea278be29acb) (ReplayFast.packedGroup 6 0xdac11695cd01dd08b6116801a86d7035c37285fb0e461064043801b25421bb476b8b051a023814284425982d60daa129c25304b1177e33f867d170508b619595791bd218bc92e832b1de608b476640878036021c29ad25d064a18ba233c46710fe1b9c358950e88cf20bc65b4087810e035c00d86e50bbe006cabc862f010e124c92e862b003214d437185cb0bee14a423345dfaaf218bc92e80190e461c442ef95cd065a149a29ace2f0a4d021e37280d70bf60554317808724ba18ac00d88c50b92117421b842708e60c541bf87ef2b2e55e429a81ab0c4923160aa80d70bf618bc043925d0c56006c37285c9086e109c239831506fe23143f7853528b6189233bc5b90ce517ee92e862f086e006c213863b0c5611bc23995cd0bf6372232ecfef0d9e321a2e4c62f08ee18aa277c62f08e618aa1f4ce6f12190da619689128693372c01c86c708aa15ea06bc01b24ba18bc06b8325885a27b206bc369074e035c1a4862f24ba006c9508343086e109c31d85c90cee0c940774369869218bc92e801b09de57241a18437084e18ec2e485df22120fa43718edb06d113be317862b0b9213bc1d282cb22ae038c3358dc889df172400d834901ae18bc9508343086e109c92e863b09de03beaf180ee8c4b2fcc5ff40ef8dca03bcb0044ef93f20a4447240d789de035c1d2862f0686189432e843724ba006c213876f8c7619de71788e48cbb57241d2925d2632005c14482b30a4e067c6f044ef81ae0e94317843724ba006c213863b09de0b0a312c0d7074a18bc21b925d0036109c31d8e0d09df0a2447240d78c5e006c1a180d7064a172431784190c564a846e480f5002e491c5598b0509de4b146524325a4ba0f244fc82910d79035e31784370036109c1a180d720aa0c946e440d781ae18bc315847708e6172429a4325a4ba1fba06bc62f086e497400d84270692035c88487ef0bbd035e2e480d7073e0c9206bc5c9068618ac31784192542035c01983110dda2acc28445c9a4ba18bc213801b086e1fba06bc62f0c5611dc1a184730832497400d92a10a4e172406b8c791dca3b322e4c62f086e4974213863b06863b7477945358c5e10649508d030a121bb2208cdd70fb50d8e208853486930d0c1a4862f0c560d8c6e4846f0afa17ea1b1c7210b9617221a4c62f0692006c21e925d085a08021a4c01b06920e943178aed1c5e4974648434986921c3c390862f0b9218aa1a4c3490ee21c8400d8aed06c60c921a4c7210c5e18ac1a4870f0b9311cc31243498ee22bb41a483258c5618bc1a184192542372407a80171dca0c921a4caed2542006c3178771083218ac19583431dba0c965598c9281af1bb4680887f105e323200dccfb2542006c3178419069219dc06b865d0b12578c2e48fef0d9a21fc417832517a62f545eb857f273d1af621b8427108d19de1a480d70dca174433b865d0e463bb232ec01b069218bc20c92a10cb919de06b801b069218bc20c925d254225f432ec9d3289e172666b8bef17b609b437643498c5e006c06b92a10dca1dc433b83490cba0ea42e48a8504f61af21a4c01b01ae4a84372858906911af658a8b1328d22c8a33bc6770cbb4a8406b801b0dca0d2650a89d3289e2c8a192c67d1ff5006e06b865d25421b44374862f0832162400d83250691197695086d100361ba43178419064a2c14a2786bc8a132c14284434990fe1f7c32e83490d7b2d8c1368b4c8cbb2cb41368b268037006c06b83a90bae0c9436892a10dca162496386e90cba21f476a83d70c5e18ac14a83771b8e3c645928cb50d0619cc77884771c891976950801b01ae175c9638f270b1218bc92e83250da21ba443e8ed50752175c78c8b25196a4d7c34185e10ce63ebc038802f00c2450a00dd2a100360c9436886e911022c14a278c988037035c00d857d1c864a8436880d70dd221fc31787cb251604ec00d8e550afa17ae2fb861c8037006c06b86e50ee2334200dc01b01ae1dc495086d10dce22042eb83250bd61974af18b050e551976317843d085a49741d18ca11202151432e45eb803618bc20c8325160a4a8436886e70a13220443f882f1c21006e95086d10dce21fc3e5928b0276250c06b92a10da24974317801b08320c94277cb051c0d0d2694385a52ce5006e3b885d7074606847118c030a7e006c277876e864b33ec521832501ae0ea4372862f0b1238bc2e4827b150a2ae4368927b10fe1f7caf183492ce649f433e8c590afe31821a4c6d124f621f43ea8ed5110a1ccc317841924ba0c849508a4b04da19f41a18527183626646098c271b92308c08e8f4b09ae091499486bd29ba0d242f583c10a123dca55cd2a10da21b9c43f882f0fbe290c37280d7064a2a141d4862f0b9209ec20c8589157259cc36895e324fa19f462e939f18b12ae643f882f157209b4603939f18092ae660d939f18252a161d4862f0b920a1c3158dc70bae4b1c1bb834308ee3724822930492fb26d44be4a4381ae0c9495086d107524c64374867710fe1f2c2e886e50e46290ca62844e94874a9c0cd897d9e9a17441d48de30d0e22b414382c28cef035c1d49319254e17449638f270c5e339c29343f78e420e9c372837b07ed0c96372862b1b8e0c941bb8ec6864b0c9437280d7142a18bc20c862b0da24a844be8ab91d0a374c33b857f1c8e49f24bec3a70832))) (q (ReplayFast.packedGroup 6 0x32146f39277297245047838c7f0a3a106433e880b18c5058628680a718523f943e888330a9a31cc5438161074e1dfc6429277263231fa3bfc77102c1153667481608a1b322c09d968518e605842ed91bb0afa14842a68167190a143463f85e30efe10e4631477f814e30a4383877e8a1b04ecb428c731982281c192416782765a144a18c7282c30584631867d014e30a41918afb0e0e35e20b0cafb014e30a450381612af2143431781f9046a395463f8ddb031a059a286ca07083210e42158c7317fe1eac4a38c7e82c32bec5b280a718522ebcace87c9108208dc2608a0702c209ec33c821d091631fc0c6850d0b5e31cc28e85d9018208020b0cb65014e30a40b0959c9d6b08dc1534d799e0e050c5434cad8e0652fa5fbccd51fde22243fc8d7907c927e655e814717c1265e5a58237172d23962de94b08d7b13c44cb4647811e43e22dad0e3088e3ad431f8e5c8a87318c9948c6488af2e3c2e043c9995208fa053c39f13f20a4419580a7195a115c38894a307921b8c1b88c6128b64a2436488e519520fb403c85430c5d0fb602e862e814f1b8422b89f905220cac94494a3073e1b2405385430b6a06fc1f695f10c5d0fb60a783ec8b6b4b2c0aa40a7a9460cac37085b50ce63184b4b83c9014e516c1b886472b1d029ea51832b0b6a19cc22b89f905224a241cf81990d22075405388e48b6b27e43388bf688af115ca5185b506564b2222bc39f07925a5c38589f905220cac944845707f241543858eeb0d7a3d4c11f84a500c64aa454046bd8d7a18ba22bc39f0792528cb4b870b1d7a0cac94481ab1da6007c01a88c30dc6115a75ed03907f12bd681880ee806300c457a8dca9a6b07dc2554a478cfe54ea2d8c6830e2619cc24585b094331c24a598ffa942b3ce47f24863a84a0e84525828b22fa09046ed88b30c325a848d68a471a6a285476988c28dfb1bf4a748a1889271624145862f10c608742494d1d8cc60c0c1228ff729ad0dae33f8d1d06d654ea504cf7d14123b8a74fc6671a393a6e333969c9d0b0c24a5d4e578fa61f9c6dc4e55847a08ec01c4e4986ea1b741bf47a1922a1e82722c7ef02dd38be031923f293208ec03848cd8d923c1409a88cc9c47040c0414e11967e2cc41d98b689c1b01b404884e11f6d381e093909911bd37e62bb85730a523c526f5cc7f17ce09145ad4de98e065ab25c9cb9300e512de2e7835b096d316662c8de18b4a3b8a1c5c323031a1434258848b05820e2a5dfc30913112e4e1d185d10936395c5df86111725375e33c8625242d2b7e7678ff11d9114360a3818d143e50c48b044cf886218bca2f8a810cf219cc071850d15be133c02d938887bb0e848be828b284a376c459861905ea0f726eac23519e9374e33f8ee31fe23ae22c2cdd30b0a160c5a74dd3945e15fc5194dc78aca15b47824db18ad2158c7824da580b648dc3084a6789663bd45334a8590fe21f44218ed5150903fe07f86a29b3b46dc0774d8b89b212a47a0438f871e47c26afc7691f06139c724938a9997010c081807c8f5f332c0bf81830f5d34fe81695a29a374ba42524d19882a2a02681cdd51b81259e1f581510c76259a279c4f30d293406385924a99af397c2738e6699ab2b041ec422380d6088a668d19b201e0b1a65bcca519424a3a16bc4f70c05088e11182d714b532d61d48d18995b491cada839486e719bc1b942598dc618ec12c8038994b08ec3174ca1a8460fb264dc5e31e7e2342320c6d30c81324e24d958e99230cbca1a4c8f8b1e439a646c5cf09363d9a643c07303f131e64828e9d18c30cacae648c58cfe198c34288c498b319fc462d24f2a750c46113831087a7148c2e683d3118a030431d4c538c5218ac03188e4983710ac21d863a9807128c5c7807097ff31cc0a38afa97df051c5a94bb99742051c5554a038e061c1c5c0479f8e062ee21b3c6dd0f3e0d9a46ec18d140510d62c888b7029e10d469f44998932237250bc703142d2f8e19589d8832b016c0ca4319ab3e0c625ebd691004d2f4e1448070939b0adc26948b7939a22da211c49908465b425d6c7cb0fbe2b6a5ccc6912a212e4e77f86730cf202b442d4b8f9d5e19ca5c1c49900712c9605b83a90bba057c4c089df03a20a1c144911102520c6c94e92e709a901ce1d1807280e317447d7807095f31264211953e922b2454a834a438a52290a28ac5151e912b8e24b867315bf125c27996d080e7177424d93431cae06845df807286831b941a04adb9fca346c5014abf910e217c442873310fe20748bd8da495732ae44234abb9abe18fc6c543dd85160f7255cc29111652ace3fd909e950b59ec13292ba9497126c1204a478516276448391870ef9290e9a191b50d0655ca50ac28b22fa1a4c1ee49ed8e061c145ae45fb8b1e17ea4ccc331148d244e43f87cb0fbe36e22fdc5f70bf52436381872a9203513435886bb26cd1276018849c918b148c6fc45f98e4217e23bfc67d206515060a685408dcf036c656465b8cd6196a038c13d00e1189607a877e8963051c25845fb8b9a37ac8b7450986420c8c58943bd8482241c252436b8d6e21ac3e594e084a70c0c1de422d99aa110209ec09501321712077c343010d035e33e8b98810f18bc21b842701ae021c07783a90036497431d8253027a2392077c08719d218bc2fd8437084e006c950925d0c76) (q (ReplayFast.packedGroup 6 0x1d043c9873d0e921cec3ba807f022e33940898d550232393c07c80e101fe36d40dd8e3d229a084c6978e31052a0f8c72692170452396c1c08e132116383a07fc0ff0e7a1d2439d8f8303fa39ac08b8ce50226355408c8e4f01f2037c2b085191cbe24942378e5d231a399c4be8d2f0e8525f60d981b71c1e04a49cc49258e7a1d2439f8ce500ce121c77886711c9a1a8c6978cd7036e16f470747c785321d0e3388e4c8a331d0c3e3873d0e9207f4735811719ca044c6aa81191c9e118c28c8a490ce239346978f5503660f845154561822e33940898d55023239848388e5f08c61164524905b1cb903fe4be84611cbe1cec3b4807f03fa39ac08b8ce500ce044c6aa81191c9e03fc2708cd71cc2184c2ad8df1214a15569a88e0e81ff1cec7c1873f01fe3934186d119054319c4730407f822e339403381131aaa00f404581191c9e037c0c189b902fa23dc7328db5024e157c2ad85550ac2397c66b8e6703be01fc39d8d0f2252396a03fc067022e046407c80db00fe4c1446f83ff05fa3e020fec11719ca044c6aa803d01f20c3473281fd1cce0a8403e85b58ab626e2150c5b51cbe13a40fe8e670232393c16a811719ca019c0898d55011603e439d82a11026076470745b5861a39940fe85571ccd07f61868e6503fa04647278683022e339403381131aaa13ac0ef92f11f621cfc287cce51e5226e42af85b51cbd0c3608c8e4f05aa045c67280670226355401e808b01f241a439d830d1cce13ac0ef8812861b046408b81131aaa339401e90690e7e019c72782a11c1e076497884e90e4a397a150c73d0e921cec0fe8e5d0232393c16a811719ca019c0898d55007a022c07c82a11a1e204c72d81db1be204bc05184af1cc216f475081b1036634bc1c88e4c8147028c05082990366487c72642a181be038406d84e909ca397c73092e50b7a143c78a41fd8232393c16a811719ca019c0898d55007a022c07c84591cbe13a44928e6520d21cec39e87431a1e204c3a487c71cb6077c0ec81db1cce383c6f888cf1c62421c15081fd260a0c32467c12f01b64404371835d1b8e233a492c92512fb077c0ed8e670ab637c2492c4591cbe13a408c8e4f05aa045c67280670226355401e808b01f2037c978873f124a34b439c89b911ee36d40b58928924b045c67281191c9e3d0c313930491ef33944dc817d1ede36d2439c78d020a1834184821890c71fd4aed46d78dae0edc34294e28f57126c6eb40eb83420a2c07543ad875a0a7a2ecc23b047a23aa165c3a905960b0c0588bd28b5707e410e8289239610ec433454d952e050c51744998c763f720afc5dd016e0ea42a6942524ba0ea44ef8925025212640af862f051239b224cd25d0c4e126472a454d95d257c4315450d8b12218a1add6170f9221047e2916111fe45b2168d5c913dd0a6e33f816795b25154441416182c231340b387aa81d703ac9fc416782c2059c642829b18520e8c6268589175e19fc18282d10cf219d4245868306b6318c28386ab10d621cc3e5881d0ff212d41f28419075618bca92839486b70a6c614816702c25402168c27b19160a6c6148589175e19fc0b08c4d02ce32143918eeb18c64fd428387b90e662b7a0b3c29b1852059c33f82d082cf0a6c614835b07560e8c0b08c4d19160edc5f8832b072e06142868c7f0e0a1c2444788610fa62104435854d0b561c4c0b3833d046a16243158baf0cbe3d822a6c6bf0a3e0ce49cd8c728a1b0eac14d8c2902c2313465e8bf1076e322a1adc54d053630a40b08c4d1efa0b462c48bae85471c1c33e82330e123f14286429f93be04ec7f287c90f963f143fa82d121a50a6e6458161189a0ecc14f82f705463f84458887b0fa61f2c795827b030a1fd414d8c8506b6318c47b92b90bb10a8e14f8161189a23dc15185d9860a2eba151c161189a0ecc15190d3053e3f1411a82f70e0e26041198c62854708d414f82f704f60a5c5d788f707520b0a14fc161189a0ecc1f287f902c231341d9870707ca26243fa82350fbe434c13d8709053e2ebc4be815f11ed0a6e0b08c4d0e0e40241058afb0e120a6c45882a3175e0ea42ec897d8cfa318a14dc161189a402417b827b05362ebc1d482c305ba058462683b30e0e1f243e987cb1f8a1fd4869900904f61c2414d8125175d0d6e33e93fb06b523de0b08c4d0f572bec1018a868bb3402417b8925130206147c2450d8fa62b6a1add32d18fd05861ad81608797176447b435b87960d6c614850d140e50944ec828b1bb618620b0c54d18c619f43e6897d15f605843d58bf092fb14341ad858918510f2e1ad8c290a1a0f2c3cec28b002d0d6e383816117e2322c36a83bf06b63d4438486830fce359433a435b991625f457d850d074a05845f8867d18c60d6c63f879d039a32124becc8b12fa33a4639497d8a1a2d9463f816117e20efc36a8707140e2ffc631867d0e323d442f086831f5e25f4ad68e5497ff126caa493430c4a13ca5b2c16117e20efc5b28c852c2222843ef88432ce623fca1d4b65aaee14323e7c67f0606535c11b87ce8f574a34543477f8bc650ec1328e168a9b1c0c645450d975e1434631868102c22fc464587030e563caca6b8b648a1b2ebc33f816117e2322c381872b1e562a1ca39951529b231ca0b0c54d18e6143454380a718521c1c1918fe50fa220cc42f81610e42) (ReplayFast.packedGroup 6 0x3c9471142a183b600ac03f8e6301f23d5c0b190a5067e001470791f507c2010210bc35d0262440206cce5b01b2339408a805707ea085c116c4751cc9085e06c8ce5022a393c1f182d303ba00946aa808b005601fc73180df01b6183410b817f02f236d46f8856b1ede397c31d806d07fe08b210bc08b1192370a06cc1dd004a3554045802b00fe398c07c8067007a034c732860d03060104834873b0e821da4409879305b20ed46fa908f244a383c0d98df1072644e2012c07f1cc603e4087811119ca393c1f181dd01a63994012804100060a82069c557059e397a020c60d0306415c834402b80fe398c07c80d31cca085c672864b1aaa0444727860d0306010401590691cb61d041f181dd2cad00ae3258d5500fe398c0888e4f00561a843528e6b1cd219ac86e404181b2397410b8ce5005601fc73180db000a00fc0208db51c6221cc72f88191be215b42b28e0690e7036472e864b1aaa044410b8ce501a6399401580f90ad611746f88a4903b623ba150c18300ce0774687887281b3034c732821719ca192c6aa81830222393c06c82a090a31364730464b842e339401e80d31cca00ac03f8e630c1a41a40c1873d0e821d143a48793105637d4707864b1cba233c25384ad10a1233e03f8e6301f2037c9c280a10a1636d426c88ce8c97085c67280d31cca00f4834874510561cf43a4807f1cc6183401580df096643446c593851249085e0698e65005601fc73180f901be043c6aa860d130239742598217036606ec0db8db51c1e25f432587519cc2168426c8ab32785085e0878d5500fe398c4c08e5d0966085c72f80d31cca183401580f921a21d343a887931056142c06a90c702f22a1e2b58df09303085c2dcc45f1cbd085e0878d550116045472780d31cca00ac03f8e6301f2260472e8a87094e12b4730840f0b72598c47285a11c1e06dc0ec82170326048c364856d1be1085e26d806d0c1a3e243ba907d0f1a0bfc10b4a8780fe398c26d80d31cca00ac6848827104a3ec440a8749217a0c360878d55270a36d407c80df01420c340d981b70b42299e3258e0e9303043c6aa807f1cc612ccbab8d0881a726040694a2baeae142a4c0c1151c9e01fc73186a508fe39a2069c0d31cbe26040154a078e963ec48b8498199ca01fc1678e629273383c428d6651cc10c3607c80df270a028479d8924859f156c40c8df08543043c6728e5f01f2010c03e873b00fe398c08dcf8322e1034e2ab802b80fe398c733860b0055028e3528e688057399c0158e5f01a6355408d808b00da01fc73184dd01f2077c150803b1f6e1d54411850f1f56142c67284ad096604547308e5d1c9e1a940518e688543046c03f8e6309ba1d0c67281151c9e0b3c72682a1104e3ec418642a180fe398c07c850b095a0a823a1c1df00fe398c26e80f901c6143c41388510a16129c25684b31cc239749ea92f28a1f00f403b807f1cc63ec439f8f2920d226e40be8e651b6a049c8b882d59252397208dc07f1cc6137407c811b1cc210142568f90823739ac08d8e4f022a01b416a81df00fe398c26e80f901c61a243458a671cba143c41388510a1617c425385678b424bca287cfb12e110b56672803d03be39ac045807f1cc6137407c803b1f6e1a7439d8fb11cd241a473284730a1d034e0158e5f1cce034c7308405021e339403f8e631cce159c16a8e5c8acf010c6c584a91b42209a16ace61080a077c0888e4f00da01fc73184dd01f20b5472693a50d450b567308111021e01fc73182d50ace0adc313958e8acf3394982971d1c610b56202807f1cc6137437d42718ce239aa069c1df0222393c036807f1cc6137407c86a50d4239a473586711c9a0b3c35182711f62034a138c1111c9e01b407c801108021d5472e8fab0145034e03f8e6309ba1102015c9811cce281c0158e6101a6339408a8e4f05aa0b3c3a18e6a81a700ac73080d300fe398c26e80f904e21cec3a2884d10565b2a20ec1b71c1d09c601e807704e100ae03f8e6309ba159c41388250e7e200440a87490056393c08881151aaa339401e82719e5241a449c402b80fe398c16982cf1cb639341388d550056397422e841d0e73117c672402ba78643442d085a7036600ac707441d9e863c7a138ce4d05ee01fc731810f19ca10747348a491bf609c439c89b91c6236d415b8dcc883b01fc731845d1cba010c25484030839159e03f8e6301f2142c25684a91aaa397408885671c9d281e04289819aaa044406c8e4e927326e42af8e6491ab019c41388230e7e00ec001807c81b301fc73186a10d4a39ac73486451c39021603f8e631cce137407c808b010a37c403481e901b1159e352851988ba39a212cc45d1cb9021673381df011601fc73184dd01f2021406cc81301b2208c2d0850b094e12b428c408580fe036c0338ce5022a11ac234845f010a399430e88d5127205fc71d955f089615bc2b38db51e0a09647fa49259b6a233e4be8e608ac304543528e4e8a3315e473041fd83763dec9c7411b80fe1a8473141138d42393a051c6711c9a189c8c08e3080ff03e408981171aaa339401e807f014601f207fc6271c61028e39e87490e763f540fe8e6b022e33940898d55007a046472780f901fe034c0ef81dd03b2076c7338e5b1c1e37c408d91392dfe04bc75083811c9a028c73091eb095e38c44678e5c81ff)))) (q (q (ReplayFast.packedGroup 6 0x163c0aa40a59cbe44642238e610a5a366a042c627149101fe09389288057046c3fe402580020094672802b1be205c481b8db480df000477e404789662152015c02519ca00040158e6908fe01ba015c02b004a339403f804708f6398a03fc02519ca0004037ce6502fe21a46da4047821607b42af84750ab6397c72e8e6719ae45c43058fb1104e1a942858e4f0d3a12a47358e971cc100ae0128ce5005636d40bf8e6508ea39747078db5036a156c733847b08d2398c66b810b0c16085c7b88d5480570094672800110d1009603b81831cca009489389b8804b01dc0c18e650b6a399c0ef817d1b6a26e4093810300ce000436386c5004a3554045803d008e0d74195832d1cb624a472e855f1cbe335c03f802b1c1e02540d8913903da56040d9849d11a601bc46f8e63053a4e9a015ce6703be040c015407f859a1cb2037c08b052619c414a8e6b013e0b843974047804a355403b81831cca16d473381df02fa36d44dc8127020623dc85391370abe03c47078e5f19ae00ae0db82d51cb600f404580670002438c4048fb10e923edc04f82d3052a0c5c72740258d8a01dc0c18e650b6a399c0ef817d1b6a26e4093810300ce000402c802503e607b4707855f005602ec78d91b7196100ae66b8e5f011a396c02c8093036600ac118803907fe11047d88fb705a6393c57c92268057397c72690152e5a00549d2402580b2024c2da89b9024e23dc1ae832b065a12642af8e5b25c205440ab83ff1cbe335c7078541011a11047d8972d1f6e393417082708003036c06f802b0d8a00046aa810f19ca011c0d9802502fa23dc6da805912cd00960008d55021e339403381111c9e009473381df00fe398c305806f09ba00ac07c80df014a39340428295056e4c1471181870e761d0472d8793071e086470782ff1069029603381df0c1613747a786a30f261cfc10c83091c4502160008d55021e339403381111c9e009473381df00fe398c30584dd00561b1436380f901c208c41498bcb071a383c72d808d07c6596a023c0011aaa0444727810f19ca01fc73180f9008e1e4439f86a51cd202146658def01fe3972042c02b000235540878ce50222393c03f8e63004a399c26e81df008e1e4c7a78e4d0462036409880df01c205f447b8db50656016414980ab02a1011e0008d5501b20444727810f004a399c0ef807f1cc6182c01580f901be33e410a83e31cb60d7447b4001804a399c03f8e630c16137407c808b010a142c412882310521d243c9811519f202840008047007a00ec7188ce520fe393c17c80a4822b04546da806f01be06cc0db8a66810b01fc73184b3010a397208ac07f1cc60094733860b09ba03e402281bb042e3974042900301410216037807f1cc6038c25384ad25e63982037c5a102b601bc7078085036e3552042c025005616840378e8f1c1e056c0d981b51b6a04acb64406f82b606cc03f8e63004a399c26e802b01be04d440781a91cb60e4c19581eb1c9a01bc6aa810f022233947278f4f0c160f8c3c988f71b7d01be015815b0366203c72d813501be06a41c982d91c9a009473381eb00fe398c26e80f900de393c08a8ce50c16019c042972d0a1e397a037c02b02b606cc09a80df03520e4c726808f101e396c16c80251cce07ac17b829902f233940dd8db500a601ba0bcc07f1cc6009473384dd00561b1436380f900ee019c01e973f041a3ef49828e610966233472e415b82f6355403f8e63004a399c26e802b01f2037c30581df03fa396c0ad8df1042e39742f788570f2a08544dc81790459085e259900321a107f60128e6703be01fc731860b02f6355407c81fd042a33e41f18e4f022a33944dc8f5b1cca157c3a18e5e83fb009473381df00fe398c305808b09ba03e43c68795109a20ac2f8850b0e2612b47358e610ce20b64042881303cf01b472f417b80fe398c0128e6709ba00ac06f81111c9e182c0ef80d902b6396c1f18cf90f1a21342f7415b82620d740b740d980fe398c0128e670c16043c67280f91be226e440b87910f1a1cfc6af8ccb01b2096472f411d824637c202bc7c11c1d0096015807f1cc6015c72e8025023a3394b46873b0e821d147c187690f2620ac8b88e5f0aae15ac7328df10542429472d8e0f03ce04d4306908f1b1606cca018e60823b009402b8e5d00fe398c07c8115021e04747278d551cbe155c2b58e651be218340ed81fd1b6a014c0ad874b0e9a3e7c41d8793214a161c40b8e0f0a6606cca08415b80561b1403f8e6321a244c40d981b70532383c726862302b50096012811d1cbe155c2b58e6502f237c208ec0571cba043c6aa804900fe398c2599171101220543a4830c804b015c72e802b00fe398c672811d1cbe136c4dc81310ab64404732835d275a396c0128d54823b155c2b5817a80af01fc731805701aa136c26c8e5f1cc211742ab856b1cd239946f8821719ca05ec08e421780fe1584731411d99ca01fc731860d01b21cec3a087690f26058c852908f023a27ac70740d999ca3ca47118d550222292202bc07f1cc6015c732847501a6339202bc0d900ae33940c1821680af15f401586c50d8e036c02b82cf0aee103430c863b1eb10b3e01586c50d8e0d74098856b2ae1085e06c802b19ca0b3c10b8df0859f01fc731860d075603e464e81db05421dcc7cf8f0b10561e443a0850b0432) (q (ReplayFast.packedGroup 6 0x357c85285551ccd04560028081004e130c07e8d5481a73ca407d9102810300140ad802780fe3974002802700023984040812710d233940698e6508f204540a9805900be048c6aa411580fe3974000808110d233940218e61004a06cc08a8d551e5203ec2579102822b02040698e650ab6399c730800508c2397c27084791cd200044348ce500fe397401284cb037e383c2e281030b4e39443318a3081a704546aa8027010204fc0698001010221a403f857d090e339472e81b31ebe15ac733413f824e5b2208ac001010221a403f8ce51cba3984201802501f612bc99c40d3800202044348ce51cc2001401284631cbe034c730800508c6397c270807f1cba0004040886919ca010c0338091012604540d981bf1c1e040c8348f5f03b21cec733881309e207d4095c2cd01ed045602c80271df60206730807f1cba0014040847908c611f47328e5f19ca010c1719118810337c4730807f1cba0454732808100b2014c02f8d5519ca048e66c905a822b01fc72e8005004a11ec2308ce51cbe138408a91190c3e35544068a4919b23c2c0958fba810337c4730807f1cba0014012808108ca397c88c8809101a1d2478590a51c1e048c0d981bf1aaa012407e93828247009400284651cbe44644068f0b214a383c0139410810337c4730807f1cba009c0128ce50086048c040873b0ed242940bc408199ca00940408f29149233647dd8d54824701fc72e8043004a06cc46d8d55037e383c866906880ff0014012847108b2339472f807f1be2048c7308115223235544068ed91e1604ae0df811a8247339472f812b02b5034e08a8d5480ff009c06940059cc601fc732860d0009034e030812702ad00160698e5d00fe399473180250002042c002845f08ee21a472f8e691be2136c5ac81db059a03fc3c693590d4a0f849e48e4e81ff3e0c3b48441002a3f2a002ce6301a63974030807f1cca339400280ff0246355207fc10b0002192425384c71cc213642858827104a1cfc40a906900130024248400599ca398c0028e6701a6397403f8e65004a06cc01e8d55037e383c0ec90c70f223e7c07f8186807b042c012803d1e521cf43a087490f2602849008df5094e24e207fc1b319ca0014733807f1cca398c01281bf1c1e076486387930ad64c3472f4005804e00146f8812701a603fa020c607004a077c7ad90d70f221e4c41d930d0b1a397c3338518800b01040d98e6300fe39940698e5d004a07a409f8ce502ca1da47e5800503ad04fe03f815d0bc2034c09f8e5c82cb00940b281ab0a32397a0d5c1070c0e1cec41b80830cce16320b2c10703d23c3c6af93d88083398c26e807f1cca181c2f080d31cba018401380250216077c0208df100d22364a0885731c1e117422f820d214904fe22f85728247009c0129411083a2872020c1df1cc6042c26e807f1cca181c0698e5d004a00044348ce500ce048c28584a722ae3554045803d1e52010439d83e1036e00ea091c1df02160094413882911aa1cfc3c98f29010637bc6df8d5505f638c47dd8e4e81a701fc7328e63004a000409f8e670c0e13740918df110d23394b468f5f0e8a06cc41580d31e81048e0ef810b09ba181c012822d048e17bc2d081651c1e048c8528d310ee606cc41580d30a15059601281290526034c0d5850b03de209c6918e5b1f3e0f040b24293836606fc10b8d54845b042c012885310ae20a43ca850b0526205a09fc41900fe000409f8df110d25a7a09fce6300fe3994306810b027e034c1168e0f025207c4a018751035508b673182a119ca01fc732860d004e0094852822d0ee6397c41f846b08a216344db8e68827f076c731807f1cca00940d990c70f1e1d248688d55037e04fc70742a183b6398c03f8e650c1a042c012800100865a3402087410e8a0f843c9882b102e06cc0698f411466137c1848e6b0eda393a149c1b301a50966734843f19ca00947d8873f1e5201f40418d550012292466c84431b360ba47ff407f9cc6000403f8130845b1dac8b8407f80fe07ca069c001094e12cc3248d5480ff009403f8e5d2d1a1d043c9810b0366441c6aa81bf1c1e076410a860b01a6399a03fc22d00fe37c2116c45b1cbe11d440c8ce4841b33940128f9f1e163edc3a082cd1e52020c6aa8a4903fb3ffc66c41f3804e05520dbc2cd05fe0c6c727417b99ae438a0bcd4111c1d04ae01284c9097e355408a8e60804f05e42c88e65004e398c29980250256397c0bd81b71a5105ee013859102f204ac72f90e91cca398c2998025000219246aa817b1cba06de23b8ce5261a20f43068586830f42946f8417ba2e201242598bd6825743a47318533004a0004235845d19ca39748f38d2900865a342bc86490e7a398448e87ff025505e62c8802721d210cc7328e63004a39748f384810af23984254860d14d904c681b8ce4804f04c40138e611cba100c29980251c7e132c6aa8049095e106c3fe88051f061d1488c8f291cbe05c62328ce4804f009c0adc00102b504c601380010262056e276851a8263009c00084591cbe151473285331cc204c473384f10a3504c620280250ea504b6b4d858a804f009c873412b8806106a08dd0a51c1d009e25385330a8a397423d802719c9045620284e10df63ca2013c10300860094230807d1cbe1cf43ff802681ff4b5472e40f982aa0544096854681b3) (ReplayFast.packedGroup 6 0x10600081591cc6399426391570366021c2e884c504ba399c020867519ca40642e4408780020174263840f10ee2abc0ac8e631cca02648ab802502b6399c30384dd02ba097473586752032021c712415d9cce00246da80250b4226d47d78e031c8a37c20adc001098e48fc2079157001223942274159898e13b4778846f0c56146c6d28e2e814b397c263800122ae48fc0048db5004a11d4236847319ca398c734803f020e136caf9807d005e1cec7c18819014a37c42ad8fae807b116c23a846d1cbe339473188191be2156c73380091b6a06ec305803c82a7516cb7381b0827f4e3c6f8411f823e11ec672411f823e397c0048db5020604fc39d87411f061e4c0a981b3037635547488ed90b7a05ec72e415389da000428d80250c0a184c10a81df1ccd04fe08180091b6a00fc012807c823f00246da802508f6339401f810313ee397c23d8ce5020600246da803f1c1e06d4012846d00fa397439d873f1f061da409890a521c637c40fa8cd681ab00246da81b502420094732811f216e035467241318002234c27680091b6a1de484581311c9e134417383828263076400088d30246009408a8e5b05da19d2091c02505d20bd472781151cb5047e0048db503b21fa4731810303023974778811d8b421f0208dc1d9001236d40908df102363394081811f03021de472e81930b423bc208dc0091be236d4090802508e2397485b90cb0ebd0456084907481b3181404584e700da00246da80250002077c07e81bb21720854166879111a63e7c0f6938d1be102160048db5008a022c273806d0c0a009409081e5037203f46fa90df21721e3c14a82cd0eee064c84585a1070209f434789b11c99020e0048db50242139c012884f0b423bc472e8081a31a54e485b4077a3de37c202cd25d00021a9434e8e4f049e39aa027c0091b6a00940fa81f11be2383c0da8816804f5a3481a8d8a80130024013800512820552021c04320d100260048e6308e233940138ed91aaa01840128f290e761d043b4883d009e14cc0ac81270252046c6f8404f809e39940028605004a161a004c0091cbe009c012800100b2209c39f81891cc201dc6aa8f29026101de263864880b3002472f804f1cca136c28080050c0a009402c8ce5020e01dc2858d55094e3ca43a08489107a189c077858c80b3000481b40098e72002422c8e62801300246aa8059000a020425384ad1cc2026427a8579010639ac34e851881071404000845d1cd21a9472782e901ee17e48104081804a3ca43a2882b0e821e4c07d8027000a181428584dd09b2399c73094031bea383a004c027004a00043248ed9098e129c7318e6109b2117c672810700ee209c412873f102a002403e4059804e00143028001024e04a46f88e0f00d202340f080591aaa192476c806f1cc501de0138ed91cc6000432480050c0a041c03f406f898e398426c802508be11746728e69020e01fc41388230e7e204c04182cd03fa379202cc1271be204a4707802508be1bfc672404f800a0364013c0050c0a00940d980271aaa01640df8e0f03b201dc72e804f1cc6042c10a87910e7e5a340378ce4809f01dc72e80271aaa06fc70781d9000a06cc3028025009e3394021810313ee0852027c465000a397c28980771cba100403680271aaa06fc70781d9011a071c02c81b3000a000405e8081057a48843088e311c9a399c027821f231a202439388690239020630280251c9e042410a87911f6246340404077804e35540df8e0f03b206cc002807708b20214050c47119c902163028025020608543c887930e7e02146f78e30810b4274264901d056e36947278e4d19ae3d3a03bc0271aaa06fc70781d9011a06cc0028605004a398c08582150f221e5439f882b00ee397c03684db217202146728e231bde01fc17e8e31063a393a042ce6300ee397c26d80050c0a00940d9810b0002048a03bc739004e35540df8e0f03b2001430280250366398c08582150f2a20ac3c8873f00ee388c6f78e3100fe0c74042407f894e131c428850a804f00140d98605004e397403f8ce50142398c01ec0fb004a3ca401e87411cce1e4c4dd40a18142383c0e0807f19ca001408a86171cc9045604a80fb0366181401280011e521cf43a087490f2608547ad81dd1cce396c278888d07e639346978e4e814301fc0508ce480ff04547318005004e397403f800103661814012845f1cbe136c091c0ff10d237c207fc1db102e03fc3c64115804e03562388e5c80ff0404024c4711cc5009e07e81b3000a18140138e6500fe37c4024847b08d2398c72f84db042d01260d98605004a3394024881680ff009c73280050366181401280010ab6399c4348ce503be0854024c7910e7e3ca2013c001004e37c4024807f1c1e02860028605004a3ca43a087931be901260138df10366001400081c1009212cc731886919ca3d7c040c6111ccd012602480250002034c03fc86919c9009e002857d061e01240d9802500fe20343a6802721a2028472f8e63094e12bc73085790b42020470781e1049102060d992e51cce3d7c0b8407f8366001430280250f26205a013c4010092181401291710882446473180d509d2398473590df052a3cb43e38e4e800b0094000800500fe397401381f30366020425384c31aaa01240698ce508ca21a472f8df1022a02843a587471f3e))) (q (ReplayFast.packedGroup 6 0x9c416c408589b61004036810b009a412a041c07700ae011c2618e6309b6042c0158099004a00040f880f7059a156c6f881db078901de02384c31cc600ec72e84db0216129c733860b1455015e02384c31cc6136c08584a7001236d401284f7092a399c02b81df0c16085428581b3036a208c7078d5f28b637c2023c0471cc600ec72e802b001236d403b85570ab6397c6f884db21c60206786938e80ef011c731810b007639740128e6703be182c02b8215036644f4672968d00821cea02bc0410f19011e0158461023d010601d8e5d00563e0c3b49171008e397a01ec01508c200aa01dc02b008200f46aa402b80ae00ac01d845f1cb900ee04081b30056104c27a803b1c1e021473381e5001236d409080771aaa399401290b70ebe1dd40c985a1094a130c3468e62810301dc6aa805700a20214733803b1c1e39940048db5004a000405d84c3098e398c72e86070a6e161c0048db50242009441c8f65036a42da015c0771aaa015c0288e65001236d40008e5f010202ec25384c3098e398c0158e5c810302147338e651cbe00246da803b1c1e048403b8d55004a06cc04080411cb9015e0428e670076383c03b8d551cca122c0008ce500ae026c0828e631c9e13b42618725063a397c04381b32d26020a043c0091b6a009476c80ef1cba14dc096918c810b00246da803b1c1e048403b8d551cca021426184c71cc639740438ce5020e06d43b04087810a01dc6aa84c71cba130c73184a71cca00246da80870056397a043c08500ee3554263808708d618c2043c08500ee355404380b70986398c7dd846b0146393a043c0091b6a399403b8d55010a131c72e8537009a130c73184a70076383c09080250002021c05c81b3216e1d9c4028420810f00246da8e650a6e0134012805119ca5a3439e87ff084102160048db509ee00ec70780771aaa02140118051094a04746724085810e397403b8d55000202ec0d980091b6a399401d8e0f0242009485b876303b21a34731808503ea046a043c07700823552015c02b1d2900ee03b8d550132000401d8e6709ee16f40f880f7010e06cca0181ad003e04d405c89d9090a4afa043c0871cc6399403b8d550076399c27b85bd25ea39740048db50a6e01340528df10c1a3512052c03b1cce16f427b8099000204bc0d8910106560f447ee40599002209c684403b810e398c03b8d551cca122c0048db5004a181c04d80bf03be029408582150f221e347cf883b1e2e37c40f6812f0076397426380c909ea079c02c40c98132000406480f68077042c303802503be08543c8883b0ec61e3404c848b001236d400087c30016003402c812b007502fe03b8d550916021c731809b1cca181c26e80091b6a06cc89e84a7098e39740268537017e142c4138801084102fe043810b1cc5026e672810700ad021e03b8d550916000426180871cce026c0d9913d01a9026e04d85bf000201dc6aa80871cce130c73280bf2b5244f476c8ce51ebe397205fc09b0b6e00248b7800100ee35540438e67098613b4732848b1b6a234c06c913d017602fc76c949919ca015c00f8e5d01de04140d4853715d6393c1d091232469036604d800100ee35540438e670986399404c848b1f5e077c05280c901ab3394081805681930b34028960300720a54143821b11f63934140957f0245029630480091b6a00941ff840f0826397472f85370191026e00080771aaa021c73384c309da39940048db5004a4bd42bc84a51cba397c1ff8a12810f130c2de81f111ca3a4401a802303861f6c05e917d0c223f6203bce65001236d4000809b008a03f40dd8077002a399c0438e0f0b7a07c477888d31cba14dc0528df1129618149a840a58b7a3a840a981b10746450c651408780ee399c0048db503760054732812103b2046c0fa80850ec61f0c06a8e5d0f1e3bc43bb89be810b1e440984077891601dc0048db51cca009407e81df0376182400a821508e21e4472e8fb1231a01ee2328e5e80ef339407d80579cca39840048db519ca00fc033802500ee398c303807d0e761d0441e805900ae021a02cc84d1f0613743038e61004a13d427c8e5f1cd61a74b84863d0d0a32cc2c686890dd217b420388351e61015e73280771cc6181c67284dd004a00246da803f00fa1d14415850b094e4bcc2d08ce51cca398c0048db5004a00fc03e873b0ed23c5c6f88057109a3e0c30384dd00b2397c244865f1966111c2f785ed081207ac320405980b2146202bc0091b6a07b402b407799ca000427680770a3600246da803f004a129c2618d550376034a03bc5130c0a39940048db519ca00fc012807700f61cec3a08769109a20f478b8df1010a021e8fb8e5c810b18146728ef10b42178404c80091b6a00fc012800108de39a422c8e5f19ae34842f78e6b03d6424c72d407799ca01dc2378a4919b2116418e8e5f1aaa03640428e0e80ef181473280091b6a00fc0128e5d0a6e595200ac025002a01dc6728891052a021c03180a51c9e0a6480b8e4c814b0004b074087852a026c000808724360a7203bce63002a11dc73486a51c9e41fc31540478aae01dc73340159cc63974012910719ca00246da80151cca011c2348e5e808f281c8684015a1a21d2c3b181010a6e42dc00a804680ef00246da80250abe01da043cce51c620094727930520210106020845b0149) (q (ReplayFast.packedGroup 6 0x3462012cbc506790056005859909122abcb1084870862328c27986db0026511c29482be8027121c218848909e2146c06d8df90a4e1594782862a80171664781870b0db6002c00987c5231644dc00580130db616643e28f13069e5732009c44d08a218a449d8dc8801718ac2b1844b0db616647898f030e1a1c7c3148009886e1b24aa083751b5a18ea000c00b0076398c305810b0056398427180091b6a00940098e5f0002397402684030952009c2858ce5104e11a44008e931cc900060098e5f007600546aa800b1cc6182c0ef802b1cc202440048db50002116c22f8e6519ca019c01e806f007d004e01d80151aaa002c731860b0216077c0158e61004a000420280431cba01047328cb3101a3ec43c988270026431a021c02b1cc21014005803b1cc6182c08584e30952142c4138fb11965010601d80151aaa002c731860b0216077c012800108ea11cc12c8791104e004c10a403f8366455a01dc00b03be00ac73080091b6a009401d8e5d009a00fc020847b08c2339472f810300fa1cfc70640419cca00ac73080910076397400584e303be00fc0208ce5001236d429b8403004a11943a98e5e807f031c01f8ce5001236d401d8e5d009a00ac730800b09c6009403e873b0e823e0c41e90e31cbe1184732860923ed00fe0158e6100763974201800b001236d4012846508f6397c5098e64807700ec2368e64807700ec00581df001236d430480a1007b00fc8348fcd211d00ee0048db5036606ec76c8d54801700ac73080091b6a399c01d8e650016138472f803d19ca00fc834873b0ed215ac09f403d8056398400584e11cbe136402b400b801639ac01e8e5b03ba00ec7328e670056398404880091b6a00040218ce5007e040c83480490e7a1d0416982d90e921e4c727885b008a013c0f88d550c1a383c1598e63036a060484e8e5c8087002c735803d1cb600ec7328e67005639840048db50002011c028804305b2216c0f88e0f024206d402c84711cba100c3e1841f100a1d9a02cc0091b6a399c0058e6b000200f472d804700a2010c16c885b03e2383c0da812103ea37c40ee803b1cca0094731860d0d1a03fc2dc8e5c80a3399c0368e5f00d22a1a023ce670012042c07e81091cc635547278093018a11f40f891170c9d010e733800b1cd613fc01e8e5b03ba00ec732802b1cc202440048db5004a00047db8755102620043a4878d008a35540498051008606cc0da80bb1c1e129c0f880f705d2393c1f182190c1a398c23284711cbe3a5472e404383ba00ac730809110261e347db8801004a431c731847100863972022c1dd001236d401281bb002a453408a8213052a393c1f08f2c801700f472d81dd007639940158e61012200246da82e1001639740238d55008a03f400a80a10093019c0244047807a396c17081dd007639940158e61012200246da804719ca019c01f810300933e3483440478016397401e8e5b05c200ec732845f1cbe01b402481dd0056398404880250002042c3069659217220ac009c1b300fe455a005c03d1cb60b840ee803b1cca00ac7308091001236d429b804119ca004c034800b00da37c472f80470952015e2328e62808f00ac7308403001236d4026802508361ff440187fb0eca123c0a585a1036606d4a2d8e0e802700ac73080910076399401e8e5b03ba0b840208ce50026042c731847d1cd2010c3fe8f832d9a01ea021c02b1cc2100c004841f1b69004e0158e6101220774170804119ca100c0048db50a6e01340128fb70eaa45743b188011f561e3420d84a7095e3554028913d2c0606cc14a8115216e393c00992211f3a3932020c06702063e34021403d80763994733802b1cc200246da800103ee00f427884ab1c9a010472e804d0a6e100c0238ce500ce040c021873b0e7a1cfc3fd87ff083612bc6aa8093090a39ac323940703b2076c2d08e0f1be206c409783d12201011e0048db5007639940208e5d0a6e399c0158e61004a00040238e6b1e0212146aa8095095e436c0908e0e808f00246da80411cba013473381f7000200f427884ab1c9a00ac73082db008e0fcc04a80931c1e072c5f98d55115612bc3cd404788fa393c34f8e68808300f40508103001236d401f8e6703ee000401e84f10956393401d8e6520d21cf43a480411aaa06ec04f8d2f052a393c173912a80831cec7ea873f0206019c0fb800109e212ac72683ab0126427424286bd07e60a5473582cd1c9e191c141918103b221ea01ec03b1cca399c0158e61001236d401280011cc60054085860d1aaa024c2428e6b007a339401f802720d2397439d87450d4201747ea882b1c9e01fc05e9221063a0a547268e31043e3e7201ec0151aaa00ec7328e631cce00ac73080091b6a00f472f80471cba12a402c8040808f398c0008e67002a355404984851cd61a7423b8e68808312a474a403d8002024c2428e6b03ee13ec07b82e7022500ee01d8e66802b00246da81bb002900ee2ab8e5f005639840048db50ab644640408df0805700f40208d55001236d40dd801500763974026802b004a047c253847b01a6339201ec0411aaa00246da81bb0079010602384c31cc6015c733860b09ba042c2538041213d015e02b8e5f0aae00aa02bc0091b6a020c70781d9011a01dc02b80470986398c253803b1cba02640008085059a03dc0fb8e5b05c2) (ReplayFast.packedGroup 6 0x199c0944025804a294c33e812d10fe3f8c52f412d94be3fbc52e4025808643a452a8a5f14ba3fbc012810100a2290c52b402594ba43a40908a5f14ba3fbc43f87cb004a297452f86cd02be1dc451d812d14a1085e56086e8842b1b44106421386123ba2106cf2b11024a8ca5241fd894e26140778f2b292d07ce795888106520cda0f7c23719e907b633f825683d33bbc67a870905ee08d43f395e10585079e334803083cb178ca8f41e1877e542a0edc1450a99052e381886111421cac3ec8cad0616052a094c1290e6a28bc0048a3703b6078407782351472513c74c81e483c304a4517800903b6260c518870510c221fc51b8a3900863fba0edc129117a19f433f81db145a289450789831462020c2868a288253002409441db8cfa19fc516815f144904a65198a3703b607842be852121ce03bc2198b5f1df2577c69582351a52017c3878a311472178c51b92fd07d61a9c9af812914520eac29f41e1946e076c6ce823503c228b433e917883c328dc0ed81e710fe1f2c0f041e78dd61bb436881e59582289a0f0d3ef2691076e51b858503b628b407782350cfa45e451b41db947228dc2c28a3328be10c451a919f110e217ca3185e3146214a440541ad8cfe327c39540fd8b9606b200fd25d01f9005600f801483b31e9469341d7886632da0e1c6810975060639081808377582c1e541b98dbe0d220dbc0e71ded06b692b8e34835719f412941938682334a0c7c34d1db9062633f9184830f1644432418181be1b9a0bdc65b0c5900c6af9809f1172372c195803082f31f243e58ed50fea33220b8d5590ce905be33e8a1882cb0cac02b864c82bb1b44a5d83b7046a4a84398415b87460e520accd0b046e510a0a9cac11fdd052e190946d28023a6479184eb03be4c1a09fd17d09260904286805704ba4aa2098c18d241e4732097cd2528d904b6374887f110a04ae3da873302473b242d28f60824308d402c411f857623fc16f411d884e4aa208dc52319824b043d681bf2c59045e290843481eb03d425241158e0a1c243f38f9b2ba647342f4822514b5044e386870b0631041e33f8894820b08d424940fd80ae124a022c303060a2d0200dcb2d17fa0c240828bbd0036309407e80448203041c0808105820a041e0048c24820b04140838ac9031e2b048748c090cfa2402083cce9020b009ca898a588203006c59640ff846a3672022c0ff1845006e3728a59177a3094b38887f0f96535c5be810118464a34564815f003608d4a3b81452c4a0112080cc250cca2ef46d1805881ff1b5c61340fd977a2ff43348309184e18ac11a94ba81f71a1433094de81b32aec6cc40d586fe0db2069d51517d9032618495d6801319bc00440c78baa4622062d5c9210502fe21985d31286166c02f80f88173395c38440a597422ee456c40a3864e0cf2050c14715b1027eae3862a81372f7c5a894d7173d025636994e28127006438840878d021caa042cf53202e4f8a041c18d06b502067a984a480ff351c67e407d96fe2ecc1d98b8a80f71b8cae84077851a5302037c5751b9501b6348917c80d3141c5ed4059a84e03ba02bc241047608f4b5484a30071014628f8a84809f145c7a4404195820102024c71d1dbd00ae4af8d06804f009c5ce8b4f008e30e4539802b18261c1c024830904063bbc573867d053e3152024c02b1826011c61c83b318e100ee43793f0805700ac636804718722d3c01d83ab264a31c201dc027173a2f8c022402b808a011c0158feb046a00ea023c04506e600aa022c02b25662f745a78c390612011401590c9064208d41f28feb0fee31b4ade87d9128901161db8c70807730e40228c71169e00ac0138b9d13b62efc609832b0cd200ea022c04518da00ac6388b4f0e3e30e40138b9d008e4c941d583b317c6304a023cbdd27ce56f41ba8000808b266c015cc6f169e199c637804501de08d4015969d17b90116637802b17ba009c5ce8c710da2276c0af804315ce1ba443f887d2d3a1f7c76a8235092616ac6098c67031a21e2021c65f239d00ee11d8c52805731bc0158c3918e22b0401d8c1307662fda020ccd51fde22243fc8d0c8077009c5ce8be318e200b61d58d2519a900ae0138b9d00565a5c609402b804e2e741d28c6f1582276c015867d18aa057ca128c711fde1a9c43e82351daa18bc57a85ab0edd009e01d802d1872029c0138c1280772f7401d8040805b00ec0168bdd008319fc12b8b4e805b2d3c016803b8e0631c2016c02d060a00ec01fc67f046e316201dc65f001100b633f8c6f00572b04a278c70804f19fc67a8237169d004e2ea80ee801718ac314800b00aa3bf406d80e105e62abc2938229002d002e1798aaf00aa0024314845f086210cc23a80150026009c77e837d1c3a002a013c47508e2058402a8efd20fe038c70e8dc90f6617ac1ce401380aa18a422f8475002a10cc23882f3155e002477e907f1c3a004c0b0837b07ea34047ac8759073a1eca00ac02d006623c2009c0551dfa3874179957906f6002e0008eb707f900262cc8f031e261b6c38f800b00124dfc0b583748013002c36d85991e2658840048acf0c560bcc24380130a4e15cc1ab92548013002cb1086db0b3200540048df90f2e18a2004c5991e261b6c781800b002a2abc386871f0c56015477e80df01c6045c0b78481069e10c421380092b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x22c02985dd2bea033c6a48d4d03a63504389813b0009033e1d493bb11f601c40448197274200e402f8b2480a700442c480030af2071c0388cf28023000c03886db002203cc0f881f5111624bc2cc83da8023000c2c4807105ae1b6c44591f10b761b22001c0eb000500168dc89a08007057c2e8807107520744048800500e2022c0cd808f1ace466c6c283a9022e0f8c0cf896500e2024404580051af64c643778002800b4d4400240038a5217441d481d50122022c2e08d710f7e32bc048808b0112023c6b382870a560a2429485d107520a54001801111be32d46a881191b1e014cb6082c51ab5014e0618091011618cc3648335067e09346bd834d1ab500460118ac51805000e008800d0006034404480910116018401c8b8f081a18cc6c48449101a2044785874502c634dc2ad90691b2100160cf89650ba201c404480050d0e0a1c06740058ba20ea4038819b19a2067c4b280cf05124a5c2e88de32b0230ac2518089033e00e429480e11dda066c02f8053030e0cd408c81150c6615d404593b906be00146558d4f04c6345208ac08b1da204549dc8d81000a32ac6be8d4f04c6182c49e4115947e1bd41b340cf87520b248ff81d4819b12843388615058d032e16c917a816f207c9fa40b1934227d44f3916110961f9c42e40ab90ba2632038c0b7052a030c06580cd019e023403880ab0b1202c44d98115139102c604680910116023c115881b232a09c44d140ab811a024450089f513a245ec4b2881b22e6279a038c0710ba202c40e080ab016e023404780eb022e07fc16f8e151c420adc15982ed2bf20b2a16fc089011a023c28389d1131e47343f388a9283a0aac4da866d173107fe05b81ff0a0e27441d9898e83ff0ea40468091011e389c70a82b30ce24c6470d8e2d0d3e387c3798e2a83833c743d84117811a023c4d194f1131902c605b89c90cfa03ac500870313660234047801b21864732038c1170382066c05580b10ce619e4144885b00e1070605b8295011a0244045808f038207fc115881b232a268c4e88271931e271c1c391cc845702340478fc5045626ac4fa91cd132908ae7e28841011a024404791ab0b5e46944d041ff8186032c06680cf011a26cc4e48a01022b27a400d867d02290706120811783824d4405880b7022e01c4250822b1855045e9a880b7022e4d440e3c1b10af21b6c9b4857b1a3603cc7194117816e045c0588089033206747258038838319bc3154173ac82011c0b9859f1cfa0e8c16f81c703820b8c0ff827085c70e8c72181b0838f167c1d18f370c0a06cc17181c72c0642748eb802305ce390c39442e7819a02340488e291b5200f466742718f5e09c2171c2ab011a022c0478d3d11163b943388d3b1a9a18fc31b8d4308c6352a16fc5d72c7d05ce38e859f02e50b6e045808f031109c6045808f11962304463885d0fc6046e3dc8188808f011c08d81c38b2e09c208dc11b122e0b6c4b4808d0116023c16f839f133e21743f187e50f72207c3c4918313c6070c317867f1b650b7e08d8917008e1c84046809101161c4457685d313e20b544f142db8236011c39083a51b8a278c4e18917011a024404589f105ab4584425878b2305046e3b88047a566283408d8047256627c404680912356178c422884b10923cac3f388a710ba267c05389870daa1c54341917d12d2535c4a44047823627f44f482710afa164c02388d9028a469a08dd2b302350366155808b011e036416d8d531ab219c431a8d6081b30aac16a808b011e35b433880d885b7022c31b86391b1a19c42d442d58122022c6ca8d5a8237046c48b808d011e0b540af8589139e53c44cf42d58236245c4b482d512910b66410926285ab0234045808f046e1f3c4c396992852267a08dca0d0e060234045811b12d20b54384889528121e2c41089e3037a070c66e42d58cfe25a208dc2d913c6046c16a881a85b3023404591830f020b567e2885d133e0b46525801e823727f4048808b232a273c52584390235070e20c8091038610e44e742cd846e24f20c3c3a90ba20b2c654807081671774b6884d501660b3a0b9c513126505ae6e08df702e633c20a8c4330a9618bc02f859123ce34a487480970a420fac97e812702a205ac2bc95be82d7061c2c8816b09061134540416b830e42b40718a8082a334a42a5859107d6479c874868f1c7e05442a584cb2cee025c0c38673050e13ca0a8cd290a9616448f3862f056241fc87483eb0e5219e208bc03705120afa04bd2cb065a0cbc0b582cd012e026408b8150812f19e404b8325059a4b2c196832f0cf2025c01c841708a6115453a42cf81322e0a166d2d902d7508c0b542bf8cea102c33c416ba5960cb492e8963084a152a06ac16b065e00cc37180d52d7d0af67058e08856b49bc31542a18e123c1c3e98323067a2cc411b8b7e853b186c7834299ac020dac2c24293a24e4712146c437084e18ec228866b04aa372a141c6e308a205ec335945f002a109c21b825500163c24293951701b6146a140c77d072d09f638196b084e31c7c36d866f0df103761df80dc84b30ad400b42538e062312127d34d24f509267f28100848f0d2c1bd422d8cea005c70e82d0844b376c4598c750ce9087e31495790dc6314c1b18038843700943379621004908662cf871d0cde1be47248700825b0024012ca5d004a) (q (ReplayFast.packedGroup 6 0x460c04b8992805b057c3b8898f22f60402008c0a71341001e045808f0551001600289550cfe022c047800710fe1ed407582ac800b001400189c1002200b45f14011800e21fc3ef80aa800f000c0028153138100164b980030116023c00289550cfe08543db82ad046a4a846ce838501a2269a002c9730006022410a87e101560f744d1801f03fa26aa001c0470006001c46581430006023404581bd008e001c4e087030f12011c0028007020e2552003c0070006001410188c0800f000c10188bb046e0c14045808f000d00363ee9008800f0a1435d91e28007000c48c87030006011c47e800523c623b2002c00d00060234048808b000e27d448c800505aa279a002c0050022001c500871d00b9001e008802f000e011c4d9820311b100be003800d008e0234048808b009226ac16a802e80930014003800d27e60234048808b011e018402480710766473409887e50fbe14743c487f5037a04ec2a48fe7126901c6002871d0006022400c87111dbe174c4c9828b092645f4b10822d02ca191436c404980c202340489161109621043c5801904660122030c0050e3a0034046808b126e01844ea80710baa271c33e940880e300348c48995028e46e2030c00d000a1c742e9859d2312344c4ca8dd105550126046808b2306001438e87110092174c4e2402f800a1c74023805d134d001e0018011121e0184424802f000d0186002871d001a000c484808d01224584481805d8ba6024a003c00311e6011c47e87e5114e04bc003402f801a000c484805d109200ba02ec08d0122458404b8902805f001400687e5000e0e8419580490c9900460018047005e004447e402f8416011c10288ca801b00bc0068005008e270402e871d0416280202ec99b000900be0068003123100360028003001a173c525849b0db614a43d88f35191900360178047001a1c0c06589a2805f0034105802e80a7007c4c7402f80060034008c20f116900360028003008e0234045800d11fa26cc38e85cb2312263442e87e50f12460c4d394c723a100361688005001a2444080400d811a023c8e687df0fea0ecc00289111fce24f2003c003008e023404788f9239a23f2002c047137a000c48b820311c1000e00387b9000600144b48a0d0e0619fc43a4007800600144b4804705b626f2002c5890006267c383885d23723f1409d89df0466273a001c04702e6001405b8003000e28044b0897f076e0c84627893c800f000c05b80cf000a001c9f9800c800f25744bd80070642313c49b400d8116023c008800d23c225b2008c08d0122262c058894e801b0edc046809123563fb4b08400792f60edc4fa400580a60cac36e800500ba0e4400393eb05261bf2003c07100a60cac36e806125d2001414880890072001c0178074800f014c1d18003000a01741c8806100e20cac36e92e9019e003414880890072554c68d80d906264fcc05b808b000e01e437c80c30cbe2304008803f1175036619586dd224e1bdc1b88921031d030e0bf8d8707c635d2030c00500a601741c880b70006024404580c31b0a0244045806081870014029805d0722003414780b700060e8c04881c50e22044c0618ea707c63a02061c6f32b1d017600681cb00e2014c19586dd25d2001414880890072017403a4071801a014c0ce8c9080c30f8c18a8d70801b014c002829101120cac36e92e91cde00e403092d6800b014c19586dd019e000c1d181b301860034045808f073652141ca800506a20d4c038813314c234cc7468d6b1a6235a437a86f71dd6346c2bc92f701b101c600180cf00e23d4c49d82be80e3014c1d1832b072a000c067800506a20e6c0ce86dd0112266403892e9007101c602983a30656033c36e83ed14c2554c5538d1a800b0cac1d1839b0122022c0478e711ac63a340e281bf1cee03cc1f6808f1c720244738808b1ac6001403882cd12c103ce0478dbd012239c40458d6300b60014038954f11b2051401340cf80a6033c36e80f2819f014c0018b93016e033c500896112fe391c1828cac819f033c4b689570e06032a067c0910116023c067867f03121eec410919527ea2742067c08b011e046a05bc00300a625544d980cf13562e4c4d18681138202dc8bd40cf9366000c067895481e70cac1d180890ba206841cd82910cf623aa067c705011a02444e080b1820e21248d54053800602c402980ce8163000c4aa898d011a023c079405380a6023404780b1003647343ef8863127902c602980b1041e231a08ac08f0f6a0622079d42901d708dc49540d1828a232a058c3b30161033e4b08955041e2302058c08d011e0e243f187b901160622038c60b1ce5014e001896d1342023404793151299004646083051195001626191d68007014c03880051116022c048808f1ace16240018d852b2a2232001c091000a022c03880b11b2e057c00185890022364c64a87131402274411582328163014c001858900e2001444581b1002202440458a051b0a02c42cc857281630244045888b036234dc0478d6714d2030c0688091011618cc3298fa51ab5014e001858900e2001444580f30fb604dc8f890d4800b001403880111dc21624001815f038d001636d8589000619c4002919b00a647c471986c880a700442c4800300e20234048808b1a9235346a0871312ca02c2002c0110b1219c403883a9011a) (ReplayFast.packedGroup 6 0x1745418061008e00ec09683230e0e0a72033c01114ca1c840238a21007604b41d28dc5138629dc0418a7c80c30044532867d0cfe29bc7ae8a4480bb00ec0968707007a509c5374047808e29bca13803b025a011c537815f148a19fc545890d1e560b72023c01114ca1dc4541803b025a0c8c383867d0e563caca46803d8a0e19f4317862b0832197c6fe826524d900ee545803b14de19f40088a65014e2934190890d1e5604a4a6b8337020a291201dc01114ca029c5268a8b0e06238c2868a450cfe00f2017cfe1025900460088a7d0e0a0f840178a6f0076009433e89850e123cac3de80470c5608d419b831f0c9a29141828e531d9226441d5827b02b62882023c65f146e00440178a7d0e0a29bc33e886110d600ec0128309007e1aa46928a44807b095c51b403b802200bc5378a7d0e0a0f8402e8a770106011c11a862f0c56106432f89470cfa21d438494b50e661fe41a184270b923e64094837f02c20afc1848fe70426491c01d83b1007a257a02ec02f14de33ec02bc2351569011e0178ab514dd00be017812d15160ecc02b829f008d015e1d9801114fa28840c69417232608d48db861a808f2914ad78a36805f00bc1d1801114fa011c53b805700ba057c522405d8e0a3df408383ab10920e640c2889722c1015e0088a7d005e0e8c38288e304f60a2c522867f060a3b8c7be8235075618bc758842b157100be0178a77008f004453e870511c6143457491b7148a197c11a867f060a378475c402f9442051c0088a7d0e0a238c286829b14890046545802f004a0f8400880470e463812023c011005e55a40124011805e009451087030022011c2fd8a770c36059a029d45515b1011e1f082bc805f28dc1d98323189e29140178a6f053e28845df8fe7046a1fd43e591b72c2e29da017c67d01910046471867f0cfa29142868a6e800b01ac0338276800700bc001801110fe001410b86cf05561adc0a9945f01de274411a8273016100be001801110fe001410b86cf0556054c044808d011e00bca2f80ef046a0594055402f8006004443f800502a625b2002c005008e2532002c00500a6004402b8047005e2284a36868322fa247a02bc003000a014c045808f031208543db40539246011e001801110fe199cb388fef131500be008887f000600bc023896f0da249ec4934047802221fc3eb8003000a023c4c586d111ae1fcc3748269129900be008887f000600bc7f7808d011e001400186cd281a00443fa8190805f004443f8003000a25bc7f788a128da1fd434f956a80231f7c3da80050116023c42e802f002206244a94011808e00bc0088dab094e1f7c42e85330f960cf409d8060808f00bc3ef885d00221f2c4c7805312a6011ca52809712dd014e3da800301fe02c2017c02f00ae000c00880ef0f961ed411a94a5299225d4058894e805f004421c80110f9600140178235067a04ec19b86bf00ae1ed4045808f1982014c4ae95a1126d014e421808d012216ba024c4c70c5d00be8db8010803f007c32640118fbe0224017805d0022271442e850d132500460178091011a210c8b0805d0fbe014c0af801109260122029c9c710ba014a008c15f047608f4044850d002201d443381f918364b2202ec05d046a030c04980b681871ed4002808b011e25641528301126902de4ab8091011a210c8b0895d0fbe1e0c045885d2306254c5c988ec80bb210c3ef878300060234048808b01de0174049c08b022a0012017c003094e02dc01780ef0122023442191610fbe1f2c3da8783011608d4058895d10ba460c19e895313ba23b2017c4a7005e08d43ef87cb0f06030ca52885d012616244b740c380062b043e583370d7605ba05bc4a70fbe1f2c3da8003011203bc11a80b112b2529442e897902ca264a058c08b011e5ae2003c1b1002a1042002c003000e02c493d86e90cc20aac32f8005011a023c31582352852197c04f862b05ca249ca2f82bf077a405a058c0030d9a1b444c580b100061b3c15586cd000e2b0437680b70656239c2c196b713cd02de00186cd134102c6046808f10ba1f944249429046a000c3668005011a02446ce89f522c2279a002c0030162001436886cd131500160018005000e0234047927b0dd61ba4950823516be50a449a89270afe0e7c576893c81633184001800702a60234047894d134250a41bc823506860aaa055d429134101263ef8783011a022c42e80488023210c3ef808d012202ac42e801081571f7c42e89928127023404588f3230625e2008d1611329001e0028007002101e62c4813f00e100b624996a9023a3952008c01110fe20743ef885d00f21624016407990fe01d402bc7cb011214342498057046a539c32640758fbe21743e5878300060234045896f11f252948c182351b3a264a038c28b0a1a08b2030c98f0376264a024d18311f10046046800310fe210c3ef87830122022c008894f009203bc6ce805d92b221748c1916112a623b45c9895c809321fc3e59496802319fc43f87b50116023c15682350021011e11a802f81de000a008c0590005001e002887f0fbe217400880a70fbe21743da8927005e254c33f8237000d00be017868505561b843ef885d108620743c18089011a0244045802d11f2460c4c98dc507a604048d58994805f1f7c42e8927000620743c1808d011622bc4a9802d11f2))) (q (ReplayFast.packedGroup 6 0x199c5a28b1b041a463a115c24d0456022402186cd24ba1434061c059046a030a126c0890d9a1c0c5af90e9046703bc11a8ffb0cfa5a745ea422b846619fc0448703121a3cac1268c31254210c42138235057e09eca52822a849b022438182330cfe5062119c2331736544c52042438cfe19f45c8423381122d7c07f86cd0e0636dc5b840f98ba6250c219859b1b3a153c07c422f877e0d12107caef041e286a115cab716e20aec5ea42218672087e3e487cb1daa1fd44bb8716842f262434f95ea80971b341ec94670d4e1cc4345804b052e1e62103c39d0d0a1e820ffc2872b920b1a0fcc3ab030a556a0facc5715c20bac60641f183921a6ca5d41efa4ba0e842c4807080c3497403041eb863e5382096c10302fa04b20f2c3052c19071ea3e8145157d03fe07f969c838b291c2d282a6826308dc09840039136000a0e0c67d1baa00f20dfc331181d06f686981008337183c0cd9114830f001c43f87cb158203bc11a8187025d06d6286801e8363058c59e969d15622f3458a81470d9e093a0cfc2350245066e28292fa832f051cab2419182aa32ec015875c831f055409481db1a05062680b82be830f3f84762417f8cfa04ba0bdc2af26d504f609e8e4082eb0c7c03d4173800e377200dcfe1003505c692e83dc82a73f84103413f9fc22cba08bd6a90ef50416a36940109d60edc19087f90fa61cdc1f294a51e4604240ef811681230cac00f40139352058c0098c3b005e024461e800710fe1f2c09f80ef002a08d411d8fe117f20cac082413f805e057c5688163002630ec0488c3d052a509456089a9187e14345fc86a7027e08d457a4091805e004c61d81631352024433e8c2f284a19a4a2495f318690246048801318762fe46ff8cf48123004c61d802f1352079a017cb8502c600bc61e8007158221fc44287b50e662cdc5238683012100be5c28b37005e058c0098c3b0cd226a45c28c3f0e0619fc370832b0c5618a4ac7809f22b6090c80b86572bee1a0c2a98d130e1a1c741ca94ad004e0eac0f28c368027004c3428c3e805f056c5fc4013966e054c5fc8013187a30fc381802f0cde05c2017c027005e24ec617417182c61b749884153987e054c5c28253166d054e0b1832b002630f436e89a902a5004e61f8163067e26940038cd5110a0eac399817107020cac00989d91709004ea3181eb0cfe03eca6e82d3060e137400983c282e32fe461f8163158205b609086a682cf0e8c55c416382c6002461e416380b208d45e38e9b166d056e33f81ee82a70e84145890704821434a568d1a82970514096413f800e21f476a813f170a30fc46185ab0a3a03cc61b413f90fe1f2c7f287df10fa36e40da916d118609ec28e821d01e631aa06bc67f01ad044e003887f15822184a2787050115001e003873502262b04376857d0505044e56086ed0cba085a003c2170d9e2b043768fef000e2a22037d5791ca9005611e942501dd001e228806f0032001c56086ed0afa016400a811d1b5a3952037c2170d9e2b047f7806f176204e402c406fa4ba018e14692a880271fac0894007800e2b043768fef1229001e56086ed0afa085c36786cb1fde004c5448451000e19ac0bd8437056a095410f400795823fbc10b86cf0dda2a24670808908a215f4053830f027e288c0c6857d02aa17d40038da6802749745608fef0dda085c3678a890cd62b047f782170d9e1bb4544872115821bb42be806300263c42031d5110d264ac4228825505e6545c76183ef00c617f40b6806e827f1b9460c8583004904e611a867f02672b04097413195820dac0f986830f6e0242097ca190d621aec7e040038006052a096c0032171046e0018138822f000c9834115800641f2089c0030eb501160228b8d06122c42048c0910ce90416aae88b8805f19f4283802e81e73f14420817481d7141c33f8e5910ea00f434187b9046a05c206cc25f1d9608bc9e040d1828e14f419d40cf8916563a065c0cb040a080c62040cb94c6082c53d40c38dd221fc3e58fe1158e01d460840b7807a31ea058c62b046a3b8a055c3051ba5024e31491cf25e5024613d8eb4811f198c523408daa7a54bc5c3408b80ce320c04592b31889022e0338c830dba19bc53f9311041e31f2044c0670012320a033c08b15e6019c044807518d636bc03380892d3a2fa4a6a833d0afa1f4c44486e90d9e0fc41418c808117019c044808a80cf019ca948ba88117019c5d4808b07e21ba443f87cb110219fc19b86bb0e55022e0338ba90cfe31f40458ce918d5022e2bf846728aa45e2033c0670113199c5ae406782a231ac033815f15e60fec110406782a231ac077823500ce2bcc03ac147293a0cf42228fbe80cf03bc11a8c5d0b122ad46104061803201c202ed0b505ea1e744e5404797ce2d6c68e8ba680772c843308b1e805f33d4932926d10d609bc3554011807604b4023805d046a004430d8a1f0fa600bc541806700c100be01d812d00ba08d402380110c36287c7958a2114ee1c1c1c5872b1a1629f433e8a450a5229bc11e823b2c5a323474381351bb1004602e8235007604b419192ad002229bc33e803b025a1c1c3954011808e288401d812d0022299421c81f914fa063401787c90fa621047e2916d04f6018433c8dc509162a0c8d58a8a80c300ec096870704a22912017c05d046a00ec017405d99f6) (q (ReplayFast.packedGroup 6 0x2dc33a809f03de405a05bc0b705ea1c2c6f18694816f38743148433016e1c34385862b0622032c22d845f09fa14a45408615149204142e18e2f119a03342b7915b25aa03d2082c62908be116c315925d1b6215ac2b485271cde03d61ac8128819702dc38580cb01ea1c8408284a109fe1712082c62b0622387430a8a690a3618a4315925d215a521c52481292316156c2a885590a4e39bc0b583650d4a341207ac0cb10ee4cb439140cb8c5638743148433084e02dc386870b013e032c22b84a10ce2599434a88b31c5e03c40ff915b03521c3438595f0819718ac92e86c30d8e16fc2ec958e80bb497402e81f71eb24afc07b40b7813e18ac92e849b2686087411488671d5e46d2055caaf011b076413f4089876607a2023c009008d019e11b83011411012e1d9804b28d1011e0558047011a019c58d8b390da20854451808902ba4db4a3681050d3e4922033c047011a02ac05b8bc92ce221fc3e580ab008e019ca6b8b8702be16240778235019502de0448309008e199c04680671fde21fc44288890f6a1ccc3fc9009016e2eec2c48b71046e048a05bc3091a22011a046c067011a162405b40cb81563f845fd40b7808e001c43f87cb00ce057c0778235016e3f8459540b780ce057c02380ef046a001c43f87cb066e3f8435d86b70de2301a046c047000e22143d4887f0f962b04055808d016e2c24065818b16120cf413c817d1481032e023800711121fe40558b8707ca07744ad88850e661ea443f87cb1582019c0d980ef1722090c11a82130d5e1aa419e82790a060b8409640b7808e001c442873310fe1ed456080cb016e067c07740b7808e02dc065c0ab008e04c459c40b7800e2214399887f0f6a2b040c58122815702ac02380590cfe04e402380890d9a1c0c93e890d042a2c6a055c04700b202ac11a80b716122dec0538e9b16e102fe15f921701ea375a05bc0ab016e197c950809f1ea6405c8e782be816f011c0b680888157011c033815f01de08d404485890ee202ac7f788850e661a9c60381011a3e09b4342841925523072055c0670b12011c0af80ef046a199c5a28ab51655011e02380670b1202aa058c65f1dcd02ae05b8c5b0cfa2d6c60f8df3008e019c05b8c5b038231ecabb8c4301920222023c047183e022403380ab0ee2310c5d383051be602dc2f980b102c21a1436981e48163047433582bf04f602c2055c089174e011c6f980b70be6316c63d93f5007a207c3998dd7091612d420c86290cbe06ac5ad4047816e021402392a90eae0d0a023c0b7010a09ec0448e9d174e058434280ab1886029c02340858cf20afc207849f0046021431740b780ce057c5d3867f011227cca13945f0862473c5ad823502c21454571865f06061a14354886b10da1f2c3d382751bd6022c7f08c1e81170e8c19583d1072a33fc147819901ed01d637088c31cde04dc0e94067816e022c03380750432004203ac22b00ea058c0038089017e2aa406583ab07662f8c56340bf80ce2b0404487030c0a11146db407582c6001c44080bf01121c0c489807513ae304419581b51a162e6a03acac100e9058e56080bf01162b4c0098075824201d207fc1211105032e381887f10fa22244308ed50ff2343466140bf80ce181422280b7017e032cb05843903765a946508c31027610bc2be82110a1a086a065c0ef046a032c07ccb5f02fd032e05b8a6a817f02fc077823516be090c09740bf991e019a05bc067016e03e41ea80b700ce181422280bf15ca160c061c12128f902fe101808b15a6050c05b80670c0a111402c8235017e51f42c18012816f019c05b808b043102de0458c4304062bc2033c089016e030c045806717f60c8c569800918861b344ff8a62818702dc105820e816f022c6208aef040629ea033c0b70196019c5ab80c3294a535c11a84931749030e0458c410f961fd47458fe680cf022438180c30196019c045820b167207b45c38061011626b40f340cb818602dc04580ca80cf030c05b808b00ce032e5e4820b17c9019e06580c3016e081404580ff00ce310207fc6670116527403380ff02c5081604582050185032e06180b70116032c6218bc9188252740b180eb96be03fa065c20b16ad030e05b808b15a62adc0618af11532019e368820d0fee0c24ab580668187022c56980b7156e2bbc54c80890e063a14075823509262aa205bc0b701121c0c0658af115de030c5f18aa901d7022c56980eb12762b72061c3ab0196022c56980890e06030c7be8aa88187242c06142059886082c63d40cb8116032a05bc0b7194e030e19581b4816f02dc5d28aa9293a53245cd40b78cfe044a045c0b7014e4acc04580b7022619fc33e80b70186025cab340c3a566022c04486cd016e2b04061408b840a08cc60f8df301162bc400881431fca1f4ca208f5d18b508165788c7b040a0042119c08b2d2e02da045c0b701162d6c5d3867f121a3cac05b959d014e307a05bd2b304562f9c05b8ba70cfe2d6ca6b8f2b121a022205bc089256608ac1198c5b0cfa2f9c1908af10e062434795824d028e31a419b82351b8a02da126d2b3045608cc62d867d0e0654545f34233a56608ac5f38af1049a022436a8232849b04ec0a381bb18d108ce959822b17ce0c844f9850d183e0efc119827b0cea1a0ca30833884670efc50a422b81121b34381822b0466) (ReplayFast.packedGroup 6 0x21c02385e3273e33b492c9167133a59ec44e8f8903c6139425482e1021624b408a40878036012c2bf919f110203bc01d8703005e010454680871529012e077915b046a00bc0258041010a2c14125865f025d012e01d8a8d152a2a5c3408b5f289d01062e881a100ad00ee0208b05008200bc00d860500863fbc87484310cfe00ec643804680830104021944e808303bc11a801b0e06513c7fc8c310afe10642198b07023e2d0a017c04b008202ac06a802f15824a8411a83df197100be376887f0f9600ba06ac01b1522527459440ab809643a45af80ef046a36bca6a404b809636745af8235025e43a40a88b048097006c2bf86050dca285c594804b158230c432a8431042a463c5a1404b803615fc0b68b548083006c6748041009615fc5948b55086230c40b6404b8082057c3cf843118621bb4760887f0f9619fc02c82dd160101060778235003633a4020857f16522ad45a1404181de08d40208ac122f219f499d8b1680831bb443f87cb1fc22c9c599867d1ff100b644f80468037010400d802d000e21fc3e5804b153602ac124404b803600b40258097191e17ec58281128097012c016800710fe1f2c020882f067a3f9411a8b2900ef514ca44404b803604b2020c02d06561b94020804b00ee10e4b05862f012e1b8c9a496b701aa14847a988de80ef012c03b80ef046a00b4003887f0f960cf4055c143025101de00d802d000e220454d8077152a26142fd804680ef006c6478a9a8097006c01680071102012c03b88e91542243433f850d151901de00d802d01de2a5411a867d0265012e016807701de49740b2804a80ef49742868059009700b4003887f0f9608d409c833d028e2c1a020c0a70059006e00d877100821624020815f005a001c4408ac100ee011c4c28b4d166a012c59340778082006c0af80ef047a08ec67380fc808301040778b05046a04cc0164057874619647904041803600b402083a30a26506ca2f9427047e405c03b801680831e7c016800711021cac33f8b0316224124020401b805a2b0437280571676006ca80810100962d8a00dc01b161600b40778b47046a1a04099401b80ae00b4003887f0f96057c07782350b12006a02bc02d000e21fc3e580a7020200be0908fe0805b00bc016805701560fdc58e810116c60efc10a87e1114659cc2d28cc28157015c0168509026e43a4a2f843129f630c4096936680af00b4017805701560e947ae8aed01de011c11a8dc50a120cdc7958985152a2c9c0418b428157015c0168b1d153604045b1821501d6228c01381e1121a051c34b838480af00b401795770202057c0778057168d00b605580f9036600b207cc0ab005e03e449f8b1d16c61c0c10a918f0a1a2d1a07cc39f1eba03bc11a8aed008e03fc58b867d01f22c8a07fc1fd2d3a24c432f8116815700bc07f80ab073e073409bc0ef160a08d409b94a901f22c445918aa1013a03ac5278cbf16a903e6381814b151e220c07c8b18829708544864137969a2a5458b870301d6220c5a140ff805e1dc4055cb0b163a2d8c3688703041a342a016c589005e23a454d8f5d005a0182017c0ab005e03fc1d4815f0b1203bc11a81370bae049469f827b02962d341518b328297052c4588b1282971b34a52821f2d3903fe0a58a8f042a228c07f8aa0829700bc0b5814b02b905ae4f682d10f3d0576591821501d6463c5aa8b4d028e526c0b881fb1665052e366814b02ba2c4c0258ff1042d057692e849322fa090428682d1046a097458b8c3102dd052e10a815d114651b434d8002826f2c7410a88a316c603fe001815d0d3651b2017c02f02961b941bb8315026e2c7457f8a8f060a19fc64f80ff0e6a2c6209bc31501d604dc671815d16a904de190816b16222a341db8147026d05ae19083050cfe057464f96b1154100be0a58b1516062a4c19080eb0cfe00bc13e8b408297052c055cb1500b208d4b4e80ab1679052e372837702962bfc33f8305164603ec0558b1e824743a42cd812282970c540d9821502962c4402281ac8297085445187f7064203ac1db815d280251b409b94ef0616338c17f84eb03be246c0a540c58586031416441639fc2302a0aac5c1008d04fe17f83ae827b001c6ef40cd8bb643a42a788b7006e033209bc6cd04424d9a098d46b182d038601b80e1036d003600695e6825b076cb6141238bb6075c21980ef23ce3d4c2a78188820b0c8c61640f5828a0d1ca3e40cd84520afa065c5d50eb101462e7804680772c1c0288b0a8017002404f862b202e19d43418c931ea60c4411a925d0196033470296310fde002c0d88a49160a00ec0228b67193e49aa01dd44f1bd20edc01d40cd8196027c31590170cea18a4649958f062208d4b1896a11c3a48fc07a80cd0f3e04fc5a48b0d1e56021a07ac0cd0cc2360c8248eac819b002c52440cb813e18ac80b86750c52563c188800102c2032cb1896a1135e3a2473d86391c2239fc22f8a488197027c31590170cea324c70294a902c258c44d78e891ade198c75f40b78c52109c386870b013e18ac05b86750452032c0d380cd0cea18ac90c92170c5619d415b822914e218a42198cb502aa002c524818f025211b439289e503060642066d2bf047d032e92e86290c5602dc33a82290a4e027c33984a10e160bb40659217019a04f4abc8fde819b55e402e40cb8c56)))) (q (q (ReplayFast.packedGroup 6 0x3da45db40298076006c014866500e6002c002815f01de1b941bb8173110a1ea409282b7056253ec11a829503660c2413c8d6f1122160ca5b403b801601cc002815f01de0c4437283770002006c01482450cca08d400a8bd10d4e2ed2014c00b00e600140af80ef06221b941bb8001024a0adc158801507ae006c2ae807f1cf635dc1348ead0c4e11f42358ea31d52201c7524017861203ea005c00500161dc40398029008605cc43f88430f96016400a87ab008e17746eb848b046a0e9c00b94fb003600ec8b081850cb2405c33a86831d3e3f84080943b170100ee002800b0ee201cc014804302e621f476a887f0f96016400a87ab008e005c8748235004e552c04d86852cf500a60028ce9000a002c3b88073022a05cc442873310fe1ed402c8235002e005400d81c514062fac06b80fd1729002e92e8017002a001403986e500b200a409180411ea60ddc01d80bf0cbe002a020c0430077005c0398173110a1ccc43f87cb0f6a016411a80150076006a014c073002e016411a8015003600a4021817310fe22143da87cb0e6600ee0e280d480531b9400b80050e4601cc02c8235062a00541eb825b00363d4c1bb80bf00024c6412c8ca3005200ec73d826901f25a74075403b802e0054039801b16ee54142ae4029862a0f5c0228e7b1d06312c2ae824500d1005e0148015000a01cc02c803b0bba1eac8ad8041074e47fc0ea9019002e03c43ed81ce808301cc02c915b002a00ec3d580050082008402f805b1bda03c43ed81ca80830054039805900761304768925d0dca18ec80b8675002e0bd403d403b802a061a014c015000a00a40118d9d1b7643a405f4029a4ba00bc6ce4015800a016400a83a30bae16240208029010a0a441e440298bae162402b877124ba0e8c2188ae3009e144c1b7808b28364064112401580b21b94002858924ba01cc0148047002a15f406689b7040e0a62014c059000a1624020401580e6168409e887f105e0054468802929f6030a014c6e5000a162405387232a0205a473c8112802b00ec03980050b1204f443f882f002a0164188801b00964e7c2458419009a19e433986251502406480b84f309ae015497d8029095e12a4043403b82761b94002858924ba01641d1803b1ea6018477584312742554c57185150e4640644a84061800a067438285a100b216241d180850522092c1e4865f0bb639e4760403b80b200142c483a3037e00ea025c13b0b421b94002858900b201cc9cf8419186205cc43f884322c2061402587231dd6021480c81ca8097005402c80050b121b94ae28d0100ad00ee7c981ca802b0164002858924ba40e482a95c901ee04647ff8e19008201cc0408a80800b001492e804b03ae040c03980610036005401d87d31112199c0b9403b81de08d40a986cd02350056025800524ba075c0398061020603bc11d8235002a2a740858173008e21fc01d87cb0145046e077823524f607cc43f87cb1fc2054c19e8703028e463c602410b800a01cc030810301de08d454e817310fe22043e58fe1130a2b0a025c00502a2040c0778235000a01cc00d8061021604540b9887f110a1f2c3998fe10202012ca4e857f0d9a23d456194b704262afa08ac6670035042e002807300c2040c07782350036199c0b9812f10fe4a0473a410380b2001492e90e915f2395428691cf0cbe08d4039817310fe1f2cabc80a281ff178c01640b786f60002051d4a51fc2028a005c0b700150356a528fe116d50016002801b0cce01cc0b988850e6621fc3e587b500b243a411a81c514220cf2002c0d50d9a1c0c002801b0cce01cc0b988850e6621fc3da80ef046a1a9c0e2969d0de22de40538b6e81ab006c33380d521d203bc06b8235025d035600d866700e605cc442873310fe1f2c3da8059046a0714556944b1745001600d866700e605cc44487f9110a1ccc43f87cb0f6a1b9402c8311046a07140028045171a2ec406a83e5066e2dd41d58174800b006c333807302e621fc3da88850e66016411a81c501fe19f400285df154a080c51e400581fe19f400d866700e605cc43f87b5110a1ccc02c8235038a1f2c25b804721d2133c2458005170a512c551400591121fe444287a910fe210c00d866700e63f9c18483b9000a09e4081810b0d0a1c4c88a8b9e821721f476a88850e665084b3d86ad0bd2046c84f40ffa82a006a07ec9d313f63b1207cc30306122e22075d50506122db206ac665048a402c1bc40aba836108c0b340938d92241c12084150742090414594ac80e749740318072810f35741338d7280f31c841bd810c80e701646758227155d00963728fe10049012e566949d183100ee2e585f70b2a495c29487a2805f3d4c100401b807601e459186d100e6016411a802f0036021c61886e910fe2214440881d0e66024c874804a81272c4433f8b4d1a3e1a0c339848b09722a840208c98810f00ec03c8b2300b208d400d84330097012c2bf933a80f301cc01d8b1100b208d40178ac1000e029c43f888502562d02039c02f0742497403c404b96aa00ee017803b05a200ec017801b008e178c8be890704821a0ca10865f012500ee017801b0c0a00ec0258087008e01cc54680431a2d021e025801b0bc6021c874945f28c62d42043c01b0bc615fc8b382652739012e01783810036012c2bf919f10fe21f441788431daa) (q (ReplayFast.packedGroup 6 0x147c045870306560264341808f091619e41488c530cbe076204cceeb013202b62c4812e8133003c0b4801d0a3e16240458ccd011f02dc2f1806480f71acc3bf402b8746003c1958705020e0c147be884907560e5c1ca818504f6458424586730d06374a00ec01b00c2162405f83a3060600ac0a586d30d0a00743b8801329c61b5c1d580d500bb0cac1ca924700f500ae01587710026162405f867f0036003c382925d0746047495484370c32019a015c061001e009c2f18589017e19fc38283a3111e3b54015848b0ce61a0c38a871b2a9a1b541d5818526aa0352015c589017e19fc00787050e121f4c03080270bc6019435f94e100350076013800f00c2178c2c480bf0d0a4ca44528733011e006a007c1a1003900062c483a30002038c00784cf2585003e07185890746125c9614001a94616241d181bf003a49740e8867b00ba3c7400780df015a043c6238413081e120c04c839707360f9c3388dd9224e052c06c801119de0004015863f02ee380204cc3a30b1249740e8867b00ba3c74007801d015a311c20980df038e073ca518f6f26d1003e1d181bf001e02f40c08333016501761d1858924ba19ec0e781d1003a02640e380df079a38dc05e81670666017204cc3a324ba073c33d81bf0132194433c838d0d92036e36f8a8081330e8c92e81d1039e19ec04c811101be06fc1cb83f506664ee40dc8a808133162492e80bd03020ccc30c805d950205f40ab401d831e049c04c80db01ca039c074801d00ba1dc445f41278746063c38881f5024e06d402e84ff0ce507d61d1828f2d460e62093c18f03ce0e8c0df81d1039e19ec423861900720e6c00381271a6a07dc008810f1cde156411c8cf683cf067c0d881ba83b3048493641c5a552052a0bfc50700d5043607d8309008501e632f91d880bb06840c781c4806b55dc1d28f5d02fe07cc02e8079198a49740ff803507dd01e602e862b08de18ba02ec1f302fe3d741d2957700ba079c31785670ce501760f7817f1eba55dc390807900ba070c11a833d0f923b540a580790bc204340ec407982fe1c843108079030d04360bf810c83e7061c963410daaee0e947ae81e70e4208b433b9219021a0fe41aa834b0d9101761d2833f045a017490c83f882ff14440f9817f09de18720f9c4f7171d05fe48380e31eba0e94abb822d04f604b47ae83a503861c8411a8361067a1f243e983f91f8a0eac869944100bd01e60bf803581be0394abb83a51eba079c390822d0ce623ec62380351afe0d841fc83cf00f105feabb83a51eba079c390925d257e07cc45680f702fe04341aa8f5883e73d74390925d0ce64afc4568c4701ee4ba40bf82470219079e534822c83cb1a1406141e3825a020408f8f7c83bf061c3ac409d825e4a2c79581df013a5454381808a83bf243403f41dd8cfe022a0edc16d06710766994806883af051c02241d5a112373a0b0c16101e9070e9cd87710386048a0e9c0bf046e006a0e5c1b700a2337c0dd8155006659320e3c5a10c05011e2e18046838b171402341bb8b8e011a0dbc49b008d06d62508046834b069402341b18946011a0d1c1a3008d06b62d98046835717fc02341a98c02011a0d3c5f7008d06860d08046833f14bc02341918a62011a0c7c5d1008d06262e68046830f172c02341838a52011a06cc2f101b106061cf828081c349740da406da4ba01b2010c02101c105fe071818082fb14942144175a4ba1432031c06319b503fe2f080fe82e74ca4069c0630295001600280d282e30224026416f80c203541df805682db0c8c1908058822f497408b416b8fea1fc2002c0052d1504c60028130820b00140824165800a07d20b1c005113105860028bee80230014008415d800a0a82069c00501a5029600280a480fb001403e4153800a27e20a5c00502c104f60028542827300144cb4137800a2ee2099c00518f104be0028eba825b0014482412b800a26ba094c0050a75048e002861a824300141e3411f800a56c208dc0052dad0466002959a822b00146004113800a3122085c00518ad040e0028bd881fb00145cb40fb800a30ca07cc00518bd03d60028a9e81e3001457040ef800a2bda075c0051555035e0028bce81ab00145f040cd800a2d82061c00516d102fe0028ba0816f00145d5409b800a2e2a045c0051765021e002896a810b00145f64081800a314203fc00518c901ce0028c2c80d700146444069800a2fd2030c00518ed017e0028c0c80b700145bf4059800a2f0202bc005182d01560028b72809f001456b404d800a2b2a025c005166101160028afc808700145a54041800a2c3a01dc005167d00a60028b20804b001455e401b800a2d4a00bc00515d500564208ed529ca21c2005c14528d5001e7d78046800b00140a8800a800b009400380050016057c0778235002a01cc00d81150d4e305401481010ee239d400b801280530094039811502e622143998007002a0014005815f01de08d43538c051ed23052012c007001600140af80ef046a0054039801b0cce05cc43f87cb02a2552a003c029000e21fc3e580050016057c0778235002a00942c180f48053002c002807302be03bc18886e5016e01cca7d801b24f62214399887f0f96199c0058029000a1dc41f0815f01de08d400a81b300d600ec0b1867d24ca04042bf81c6807709147f08bc30202) (ReplayFast.packedGroup 6 0x94046800d0baa0244026804f008a024c31784190246251a049c23502522622033cca504760a240334091804a49740448073022a024c6ed80911caa509a048c09128aa025a049d25d0112147ca12828901320b3c04882350c5e1064049409183e2024204cc28924ba0224a12808f0072025c20c89cd0c5d025e28f809384c20246abc8058811f10ac4e69030811b1754a1281b70c4a19cc33c828900e202340d7819f007102362ea81910346055475980af10b50226a12961701061f240db8fc50cf209ec144916d030a01c60f381bb032200e2006c02500c2004c00b805702320c8c00d83091fce00343fa818d0fbe06dc16094508077056c01d406d8d76075419b403381c200cc120406b8cfa03e2029c18328fd008e1458a7906620ccc8be824109f20e841cc925d00a601ac0d28023016a0b3a011c0bb0046311a035c28b14f20ccc8be824109f20e841cc806d2cbe18540db89ee80a70a2c53c833307420e6412080df0152597c019c1b10c31009601783a1051605d40628091046a009401980d5002607c40304033804a00cc017806080671c0c3958f2b02ea007c362803e804b16242998033004a038418f86c507d20ddc64b4033806619f40ba807e806749742c483a1051619e40ba80710cea5aa406281170066190c34182351caa00fc0e481b11e56261408140478002001200ac051036e1332002c0150cfe00140178133008e01ac0b0801b00a64daa035d25d00d3094c0694047818601ec0ac4015802a029c0024041a8aa4daa00ac0eb0136080c0084005805e005400280eb017e0154045809b1416000c1db8178800b0054017867f004a0104002806b00f601a43c295150e0a060c0c381a702aa06dc023809d198d01ae01780150cfe2434795806b02a601e419e406b8cfe2434795802f0006046c94540418cfe0104012c045004a000c0274005800a1c0c035404180820224381820b0101022633f95150416046a020c20b01ad00560468089005e010433f8107106600549b582350c5e1064afe81d2802b0234020867f0e563cac0448015251601a200ac1df0082005404680890cfe223c76a936b046a18bc03c841901ea033436a84bd011e04e2020c041002b0234044839f005e056405f805501164a2ca8a86d50f921f440978ed51066032c05b808f0a3e178c468801502c62782047c02d036e46fa046c703011a052c045808f1a3a01a2047c7030185023638281830dbe1b241988cea811300bc09b81530cfe058412b870300f5021e085814701e101ee0eb806080cf0b242638678805f259477c813b02a200bcaef818900ce0cf4945807980aa08dc01440678e0a25940a890e9025e1f32017c02f087a4b5c77c402f812e4974017853480cb01340a38056807f024ca928492806f44542d6818d002d00ce33e80fa805719f402f4021804e0704085401d803a19f42ee801d0042000402f832300fe03ec1d9812f024a09ec8698eab0fbe05aa00ec5d7031e1c144478001007e147c00e8081022a044c1918cf5006e1b0411a86d3006500760c785d70e0a223c010802b1daa000400e811f00ca49740b9807280cb1c141d981c100d5007638287090ff21c3c00e83e500e6030c18081e9011500fe2ed80210002063c02b801300c20ecc00e402b831e1c1438487f9111e3f1400085dd00be03ec015807e80670d0c0a5402b99ea0c8c38794512012022414b80fc803b1c144478ed50e321ad400e40218bae063c38280210bc6177407c8001020219f44478fc502260ecc38781bd1dde07a467a8297016d00862ee807f0cfa175c0c78001020a02042ee807f0e0a4abc11a80c30c5605fc03c401d80ca099438d400f80e60404a1d8056800316241d1925d00561dc400785dd0002066421894270a2a2b8c07b80210791003e2c4812f00561dc400e800f011a00cc01480c3019a1b542f18aaf0296079470b4033803a003c382805d006600fc0f681028067162492e800f0cbe18ac04f8033047d00fe2c4812f001e1c14927805d060600ac3b8801d001e1c1477481ed010900ae015803b001e1c1402e802b0cfe007412b80d68057017433f801d001e1c1402e83a30e121f4c015802903d6019a015c589025632b4061805d003a01a42c481dd001e1c1412b401d80ba19fc007870506560e8c00e8397075601742c494a3073609ec015812b1ddd00ae382867f10ea1ee4043401d8b12029c0958185001e01ec00e870500ba00ac01d867f007e519432f80ce805701ec00e802b00b9021e75a803a80f743a42c4807b0ee2176c000800f033a49742ed852101822b54043407b80f605a4647872280f705a4391894302d21c8c92e814d029e003c043842d128100de3828895109201ea019c033006e021e01c82910cea19e427c8c4680bb162404380fd28be16241d1808f0116026c095804102964c9436b83ab00ba0152043c589011e026c33e808700aa000c0454087865619f42c4808f0136010418480870bae0e8c964851d01161c0c007888f1dde21041d58397072a061414885b107924a84773408f8ee2021e04c85010b12022c0078ce9017e023c0538055016e021c09085dd015607e400040998b12022c0078ce9017e02dcb0085e32a66216420c81c4811f1c8c2c4808b013602dc775800f0bc602b404794cb00a9023e2c480871dd602b40078169003a))) (q (ReplayFast.packedGroup 6 0x2c2c4800f0022002c2c4812d000255dc0af803300410046000800b2aee1624006c00728d60404098812d28ae1604008400b808e002c00081c3001a003e0198056801b0034096800702b633d405f80b7046a0704315862f0272058c20c94b5001d00360968007019a012c67a8235007a509c09c400b825a001c0ae4005808e0572001c343255208d420c94128003000c00280010236001ca35802a800b0004001811b000e51ac00540038002001c0098003004a04b438487d30091000e00980030002001c002804501160284441830508321c14036800d00fd00160008013000e33d40018703110600140264013800e00040018235002618bc20c80a1002a0292009c001000e00940968013008a00640b84013800e009409687090fa6000c0a38895106601da001c013000600940e940138026000c0008017000e01840128703017e1c249b58eef041626443de8143077605ea001c0570e0e000c03040138612006a005c0250229000e0098001002e001c05c40018006001c005808b000201cc0ad80c280170094039946b02760ea400e81cf030a45dc13d8124800700c402e8703000e000c02d80bf06461c247838cf50ff21f9c0a4802c8007002c018805d0e06000c003925d005200d40a586852af21dec058804a806b0ea400e81250cd604741a1877b013e0adc03a4029803a0ea4014800b07660a8a014c00b00620174014801d00be03f41d983a9175a1fd47f3804280670514008400b806201740038013022a002c0084031852a011c018803b022900c600080030e06001c1828eef07664974034804a805300a4003818b19e900b604d813f28a203243cc402982be000402d945f00e6052c129804a80070004003816d005a047c01880330006015462780288007047c019800303c6022a019c0d701021b5438380328063047c0168707000e00c406b80810daa00ce38489710fce1a0c15c90d28063047c016801d006200cc14f810280670ea400e82a280630ea400383ad00060a8c03f402d800e045402c800300e500ae0238114802b08dc07a400f836e00b433c8cdf006a2e3a006c1b70ce619e417780510c5e0054269921700020652003d25d001a1814018802b007e00cc0af942502ea001c57c80392af2509c26782350916028c3e48841001e182401b4033a84a014a015c007001a181433e8192800f00c4006925d0cfa013c085807f000e178c0158419273e20b476a8063027900ae33e807f0bc618bc11a802b00be162412080f109161232015c67d0fda3f840a487c90fa22104419885f03364e7a003c67d009e01fc0858031001a19fc92e806700d618bc11a823d006600ac1918fe10f921f443ea885f00fa183c2f285e700e23954003957901e201bc04381030412088c93a822e80fb4974317823d006600ac33e82351fc21f2476a807f0d32078408195791caa01c60d8953e80d7109c20c8067009e00c492e867d00d608f472a8033000e0592035c67d009e00c4033807f24ba124c015862b0086060c031814b08ba037423992bd0205019e2f0804f00620034302925d0cfa00640d581a900ce06b40d888e50e221c8c456806b04f60a2c143802b01ee34e403f806f810e059450a8419077e18bc037810280d701fc8148235047a3954019957900563f8408180ed0f91019e018925d00c62e3a027c03124ba509401f804f00a701440db86730cf201c40478039032204d40aa86c909fe036a027c03102be05d4006804f00a6015c0328c9b00e5014e018815f001a014c03587e10fca212401b85e300fa20c4795803102be05d400b8067273d01f60c684b100c101ae018803f02be50940ba806b059e01f400b88dd2af205ba03ec031001a013c029815f0a3e1e1c02280f3032d01ae006804f00a600c40af867904f645b40c680170a3e1e1c0224053809e00c40af8175001a122c33c827b00a61f943e8916d031a169c00b953300cf106431782350091014e245867904f6013c006883310be183c2f185a70b4645b43f08f2b0062057c0ba8049046a18bc20c853900c1013e018815f02ea14042189427046a01243e8883300a6013c2458d9f0cf1014e02b806511a1013e0188175001a057ca13823500921f24420860b006d01267f08065067900fe00c806680630034302867f025e00c40b191ce806319fc023805b064604bc01f9427046a0cdc3e48ed50296003409781dd0062182c994403fa8be04ba01ac23100a500c607f8858801b19fc00681b3000200c405b87710cfe026c02d81dd006a1f7c3fa812b201100d633f807d03ba026c02d90d304f609ac01a812b29b500d60ee827b04d619fc03e809b025e016c92e8055006a052c0958989046a18bc1b4843b1836372a01ac27b0cf2125c33a867f0c661b4c9928095216a3b44af5810902820bfc11a874f0092355a018c0010cfa057c035807f005655dc07d8125076609ec86980fb0fbe0232006c00d009e0e9492e803102ea0734044802680630034027925d0cfa042c03580f103e6020c01a805f0dbe00fc00f849322fa090401887c90d8e0c7c11a86450916210406891150afa15c2027c67f009d003633f800d009f04bc05f80eb008e016c04181830395003692e802501220034027808981de0404044808300a10246012867d00fe042c01580f101f6585c3e5808d8fea0434804404fa4ba) (q (ReplayFast.packedGroup 3 0x9c0778a0b010900460058007000621844358001008e029c145801100f6054c13586d51c2e25c407f83ab010e008c28392511125004600380030e121f4c0238339063e0382001c0110e06022c00986b90e06002c03d800303dd004e381806080230a54007800b000e0044032812d02b9004614a8046800b000400280110e421c140c38f108023004400080050e42070c00387090fa6076c0638f07063e007a008c0010386003c0058007014e013402b80a1025a0102002c00100220014053812c800b00040e18007000900460078011008e01ca008c7030002070c003936b2a2a01e2007c00b000e048ca35400b8022) (ReplayFast.packedGroup 1 0x9005e003c000800b00ca001400640018002029c00180050016001c38487d30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41480 : (runProg 6 (evenMask 217) (s41480,get4 s41480 0) p41480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h56 h64 h76 h84 h90 h100 h107 h114 h117 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s41480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z768 16),(R Z4671 u127 127),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u1 Z1663 1),Z5519,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2440 107),(R Z7250 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R Z165 u36 36),Z3860,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1046 u53 53),(R Z4884 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1865 100),(R Z5831 u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u62 Z2792 62),(R Z7691 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4082,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R Z5059 u84 84),Z1193,Z1193⟩,⟨Z2030,(R Z6843 u28 28),Z2030,Z2030⟩,(R Z3123 u122 122)⟩,⟨⟨Z561,Z4350,Z561,Z561⟩,⟨Z1447,(R Z5234 u127 127),Z1447,Z1447⟩,⟨Z2255,(R Z6998 u28 28),Z2255,Z2255⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z821 1),(R Z4749 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1738 u36 36) u50 50),(R Z5565 u127 127),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R Z2504 u80 80),Z7365,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨Z269,Z3882,Z269,Z269⟩,⟨Z1088,(R (R Z4920 u84 84) u127 127),Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R Z6551 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2888 56),Z7732,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4130 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5100 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6893,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3306 126)⟩,⟨⟨Z635,(R Z4419 u127 127),Z635,Z635⟩,⟨(R u126 Z1535 126),Z5275,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z7050,Z2295,Z2295⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,(R Z4776 u76 76),Z922,Z922⟩,⟨(R (R Z1787 u36 36) u43 43),Z5625,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2635,Z7518,Z2635,Z2635⟩⟩,⟨⟨Z298,(R Z3983 u76 76),Z298,Z298⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨Z1952,Z6748,Z1952,Z1952⟩,⟨(R (R u57 Z2948 57) u58 58),Z7809,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4170 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1358,(R (R Z5126 u84 84) u127 127),Z1358,Z1358⟩,⟨Z2166,Z6923,Z2166,Z2166⟩,Z3355⟩,⟨⟨Z684,(R Z4467 u127 127),Z684,Z684⟩,⟨Z1571,Z5429,Z1571,Z1571⟩,⟨(R Z2342 u125 125),(R Z7118 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,(R Z4828 u76 76),Z971,Z971⟩,⟨(R u100 Z1849 100),(R Z5737 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2671 56),(R Z7591 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4043 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5010,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z514,Z4227,Z514,Z514⟩,⟨Z1384,(R Z5176 u84 84),Z1384,Z1384⟩,⟨(R u107 Z2225 107),Z6970,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3413⟩,⟨⟨(R u7 Z716 7),Z4582,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨Z2401,Z7158,Z2401,Z2401⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u16 Z773 16),(R Z4707 u127 127),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u1 Z1675 1),Z5535,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u16 Z2461 16),(R Z7256 u28 28),(R u16 Z2461 16),(R u16 Z2461 16)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨(R u117 Z1056 117),(R (R Z4897 u76 76) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1869 100),(R Z5852 u127 127),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u56 Z2832 56),(R Z7695 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4091,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u56 Z1200 56),(R Z5065 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2046 56),Z6852,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z605,(R Z4366 u127 127),Z605,Z605⟩,⟨(R Z1471 u30 30),Z5242,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2265 u43 43),Z7016,(R Z2265 u43 43),(R Z2265 u43 43)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R (R Z4754 u76 76) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5579,Z1743,Z1743⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7384,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1099,Z4929,Z1099,Z1099⟩,⟨Z1925,Z6720,Z1925,Z1925⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7736 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4138 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5105 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6897,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3322⟩,⟨⟨Z646,Z4432,Z646,Z646⟩,⟨(R u126 Z1546 126),(R Z5291 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2316 u46 46),Z7062,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R Z4800 u76 76),Z938,Z938⟩,⟨(R Z1791 u43 43),Z5636,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2647,(R Z7529 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),(R Z3997 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),Z4972,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1963,(R Z6754 u28 28),Z1963,Z1963⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u26 Z460 26),(R Z4183 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1365 u28 28),(R Z5143 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2185 u122 122),Z6929,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3373⟩,⟨⟨Z696,Z4527,Z696,Z696⟩,⟨Z1580,Z5435,Z1580,Z1580⟩,⟨(R Z2347 u125 125),(R Z7130 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R Z4849 u76 76),Z977,Z977⟩,⟨(R u100 Z1853 100),Z5766,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u114 Z2694 114),(R Z7595 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4052 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z5016,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6812,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z531,Z4247,Z531,Z531⟩,⟨Z1389,(R (R Z5192 u84 84) u127 127),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3422⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,(R Z5487 u127 127),Z1634,Z1634⟩,⟨Z2415,Z7184,Z2415,Z2415⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u16 Z778 16),(R Z4734 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u65 Z1694 65),Z5543,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z7328,Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4907 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1894 u53 53),Z6031,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2863 117),Z7713,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4096,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z5072 u84 84) u127 127),Z1222,Z1222⟩,⟨(R u100 Z2061 100),Z6884,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z620,Z4382,Z620,Z620⟩,⟨Z1487,Z5260,Z1487,Z1487⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7023,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z4760 u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 (R u100 Z1750 100) 114),Z5601,(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z7491 u28 28),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨Z290,Z3955,Z290,Z290⟩,⟨Z1103,Z4953,Z1103,Z1103⟩,⟨Z1934,Z6726,Z1934,Z1934⟩,⟨(R u57 Z2938 57),(R Z7742 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4148 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5113 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z6903,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333⟩,⟨⟨Z651,Z4442,Z651,Z651⟩,⟨Z1556,(R Z5306 u127 127),Z1556,Z1556⟩,⟨Z2321,(R Z7085 u28 28),Z2321,Z2321⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z4813 u76 76),Z943,Z943⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z5652 u127 127),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2657,Z7581,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z310 7),(R Z4012 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z4981,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u118 118),Z6775,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4198,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1372,(R Z5152 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2216 107),Z6953,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3380⟩,⟨⟨(R Z702 u80 80),(R Z4551 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1590,(R Z5442 u127 127),Z1590,Z1590⟩,⟨(R u126 Z2384 126),(R Z7134 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R Z4860 u76 76),Z986,Z986⟩,⟨(R u100 Z1857 100),(R Z5773 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u117 Z2761 117),(R Z7646 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4062,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),(R Z6829 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3114⟩,⟨⟨(R u16 Z547 16),Z4318,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨(R u107 Z2236 107),Z6986,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3428⟩,⟨⟨(R u71 Z746 71),Z4643,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,Z5501,Z1643,Z1643⟩,⟨Z2425,(R Z7217 u28 28),Z2425,Z2425⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z783 16),(R Z4741 u76 76),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1712,(R Z5550 u127 127),Z1712,Z1712⟩,⟨Z2497,(R Z7343 u28 28),Z2497,Z2497⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z4913 u84 84),Z1079,Z1079⟩,⟨(R u117 Z1903 117),(R Z6363 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2881 56),Z7718,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4119 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1232 u120 120),(R Z5092 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 Z2074 100),Z6889,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R Z3234 u64 64)⟩,⟨⟨Z628,Z4395,Z628,Z628⟩,⟨(R Z1497 u125 125),(R Z5267 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7036,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u50 50),(R (R (R Z4767 u76 76) u84 84) u127 127),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1755 114),Z5610,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2623,(R Z7502 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z294,(R (R Z3978 u76 76) u84 84),Z294,Z294⟩,⟨Z1110,Z4959,Z1110,Z1110⟩,⟨(R Z1948 u46 46),Z6735,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2943 57),(R Z7753 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z436,(R Z4161 u84 84),Z436,Z436⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5119 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6918,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3341⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨Z1562,Z5421,Z1562,Z1562⟩,⟨Z2332,Z7103,Z2332,Z2332⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z4819 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1845 100),(R Z5716 u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2662 u113 113),Z7587,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4023 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z4990 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z6796 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z491 u90 90),Z4215,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,(R Z5167 u84 84),Z1376,Z1376⟩,⟨(R u107 Z2221 107),Z6964,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3386⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4562,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1602 u127 127),Z5462,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2391 126),Z7141,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3575⟩⟩,⟨⟨⟨Z158,Z3837,Z158,Z158⟩,⟨(R Z996 u28 28),(R (R Z4867 u76 76) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u100 Z1861 100),Z5818,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7650 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4067,Z334,Z334⟩,⟨Z1184,(R Z5041 u127 127),Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6837,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u16 Z553 16),Z4331,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5224,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2240 107),(R Z6993 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3445⟩,⟨⟨(R Z754 u80 80),Z4655,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1656 u80 80),Z5511,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2431,Z7241,Z2431,Z2431⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z770 16),Z4702,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u1 Z1666 1),(R Z5520 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2451 u127 127),(R Z7252 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R Z166 u36 36),Z3861,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1047 u53 53),(R Z4887 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u100 Z1866 100),(R Z5837 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2825,(R Z7692 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4083,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u56 Z1195 56),(R Z5060 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2033 56),(R Z6844 u28 28),(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u16 Z564 16),Z4351,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1461,Z5236,Z1461,Z1461⟩,⟨Z2258,(R Z6999 u28 28),Z2258,Z2258⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R (R Z4750 u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1739 100),Z5567,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2505 u80 80),Z7366,(R Z2505 u80 80),(R Z2505 u80 80)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1089,Z4924,Z1089,Z1089⟩,⟨(R u117 Z1914 117),Z6713,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2891 56),(R Z7733 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4131 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5101 u84 84) u127 127),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2115 121),Z6894,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z638,Z4427,Z638,Z638⟩,⟨(R u126 Z1536 126),(R Z5276 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2306,Z7054,Z2306,Z2306⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R Z4777 u76 76),Z924,Z924⟩,⟨(R Z1788 u36 36),Z5630,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2644,Z7520,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z302 7),(R Z3990 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),Z4968,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1954,Z6750,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z7844,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4171 u84 84),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1360,(R Z5138 u84 84),Z1360,Z1360⟩,⟨Z2171,Z6925,Z2171,Z2171⟩,Z3357⟩,⟨⟨Z686,Z4514,Z686,Z686⟩,⟨Z1574,(R Z5430 u127 127),Z1574,Z1574⟩,⟨(R Z2344 u125 125),Z7124,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3787,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,(R Z4830 u76 76),Z973,Z973⟩,⟨(R u100 Z1850 100),Z5745,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2673 56),(R Z7592 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4044 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5011 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6807,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z515 u43 43),Z4234,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1385,(R (R Z5177 u84 84) u127 127),Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z6972 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3415⟩,⟨⟨(R u7 Z719 7),Z4583,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u16 Z1614 16),(R Z5472 u127 127),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2404,Z7159,Z2404,Z2404⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z774 16),(R Z4730 u127 127),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u1 Z1678 1),Z5537,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u16 Z2463 16),Z7261,(R u16 Z2463 16),(R u16 Z2463 16)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4903 u76 76) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z5868 u127 127),Z1871,Z1871⟩,⟨(R u56 Z2834 56),(R Z7696 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4092,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u56 Z1202 56),(R Z5066 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2052 u36 36),Z6857,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3202 126)⟩,⟨⟨Z606,(R Z4367 u127 127),Z606,Z606⟩,⟨(R Z1472 u30 30),Z5245,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2266 u36 36) u43 43),Z7020,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z4755 u76 76) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1744 114),(R Z5580 u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7390,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z287,Z3898,Z287,Z287⟩,⟨(R Z1100 u30 30),Z4935,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1927,(R Z6721 u28 28),Z1927,Z1927⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7737 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4139 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5107 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6898,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3323⟩,⟨⟨Z647,Z4439,Z647,Z647⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R Z2318 u46 46),Z7064,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R Z4806 u76 76),Z940,Z940⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z5637 u127 127),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2648,Z7552,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z307 7),(R Z3999 u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1128 u118 118),Z4977,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1965,Z6760,Z1965,Z1965⟩,Z3018⟩,⟨⟨Z462,(R (R Z4186 u84 84) u127 127),Z462,Z462⟩,⟨Z1368,(R Z5146 u84 84),Z1368,Z1368⟩,⟨(R Z2186 u122 122),Z6930,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3375⟩,⟨⟨(R Z699 u80 80),Z4535,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1581,Z5436,Z1581,Z1581⟩,⟨(R u126 Z2377 126),(R Z7131 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R Z4851 u76 76),Z980,Z980⟩,⟨(R u100 Z1854 100),(R Z5767 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u114 (R u100 Z2695 100) 114),(R Z7596 u28 28),(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩⟩,⟨⟨(R u71 Z327 71),Z4054,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5019,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6814,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u107 Z535 107),Z4248,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1390,Z5208,Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6979,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3424⟩,⟨⟨(R u7 Z725 7),Z4624,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z5489,Z1637,Z1637⟩,⟨Z2417,Z7203,Z2417,Z2417⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u16 Z779 16),(R Z4736 u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u65 Z1698 65),Z5544,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,Z7337,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z4908 u84 84),Z1070,Z1070⟩,⟨(R Z1897 u53 53),(R Z6063 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2864 117),Z7714,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4103,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),(R Z5088 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2067 100),Z6885,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3231⟩,⟨⟨Z621,Z4383,Z621,Z621⟩,⟨Z1490,Z5261,Z1490,Z1490⟩,⟨(R u107 Z2271 107),Z7024,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z859 u113 113),(R (R Z4761 u76 76) u84 84),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 (R u100 Z1752 100) 114),Z5606,(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨Z2613,Z7494,Z2613,Z2613⟩⟩,⟨⟨Z291,(R Z3974 u76 76),Z291,Z291⟩,⟨Z1105,Z4955,Z1105,Z1105⟩,⟨Z1937,Z6731,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7743 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4150 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5114 u84 84) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6905,Z2136,Z2136⟩,Z3335⟩,⟨⟨Z652,Z4443,Z652,Z652⟩,⟨Z1557,(R Z5312 u127 127),Z1557,Z1557⟩,⟨Z2323,Z7091,Z2323,Z2323⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,(R Z4815 u76 76),Z954,Z954⟩,⟨(R u107 Z1802 107),Z5709,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2658,Z7582,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z4018 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),Z4983,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),Z6793,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z488 u76 76),Z4199,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z5155 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2217 107),Z6959,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3382⟩,⟨⟨Z703,Z4558,Z703,Z703⟩,⟨Z1591,Z5454,Z1591,Z1591⟩,⟨(R u126 Z2386 126),(R Z7135 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R Z4861 u76 76),Z989,Z989⟩,⟨(R u100 Z1858 100),Z5781,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z7647 u28 28),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4063,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R Z5035 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3115⟩,⟨⟨Z548,Z4319,Z548,Z548⟩,⟨Z1427,Z5220,Z1427,Z1427⟩,⟨(R u107 Z2237 107),Z6987,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3430⟩,⟨⟨(R u71 Z748 71),Z4644,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R Z5502 u127 127),Z1650,Z1650⟩,⟨(R Z2426 u43 43),Z7221,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R Z4743 u76 76),Z811,Z811⟩,⟨(R Z1734 u36 36),Z5559,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2501,Z7348,Z2501,Z2501⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1080,(R Z4914 u84 84),Z1080,Z1080⟩,⟨(R u117 Z1905 117),Z6383,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2882 56),Z7723,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4121 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5094 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2080 u120 120),Z6890,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R Z3235 u64 64)⟩,⟨⟨Z629,Z4403,Z629,Z629⟩,⟨(R Z1498 u125 125),Z5269,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u100 Z2279 100),Z7040,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3498⟩⟩,⟨⟨⟨Z35,Z3727,Z35,Z35⟩,⟨(R u114 Z897 114),(R Z4770 u76 76),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1757 114),Z5612,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2629,(R Z7512 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z295,(R (R Z3979 u76 76) u84 84),Z295,Z295⟩,⟨Z1113,Z4961,Z1113,Z1113⟩,⟨(R Z1949 u46 46),(R Z6738 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2944 57),(R Z7754 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z440,(R Z4162 u84 84),Z440,Z440⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5120 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6919,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R u16 Z663 16),Z4462,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1563,Z5423,Z1563,Z1563⟩,⟨Z2334,Z7104,Z2334,Z2334⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z4821 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1846 100),Z5730,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2663 u113 113),(R Z7588 u28 28),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4030 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),Z5002,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6799,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4221,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1378,(R Z5170 u84 84),Z1378,Z1378⟩,⟨(R u107 Z2222 107),Z6965,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3388⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4564,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1603 u127 127),(R Z5463 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2393 126),Z7148,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3579⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨Z1023,(R Z4876 u76 76),Z1023,Z1023⟩,⟨(R u100 Z1862 100),Z5821,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),(R Z7688 u28 28),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4068,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1187,Z5049,Z1187,Z1187⟩,⟨(R u71 Z2021 71),Z6838,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3119 u122 122)⟩,⟨⟨Z555,Z4339,Z555,Z555⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5227,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2241 107),(R Z6995 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3446⟩,⟨⟨(R u16 Z759 16),Z4666,(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R Z1657 u80 80),Z5513,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u107 Z2432 107),Z7244,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z771 16),Z4703,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u1 Z1672 1),Z5532,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,(R Z7253 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u100 Z180 100),Z3862,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1049 u53 53),(R (R Z4888 u76 76) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1867 100),Z5845,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u56 Z2830 56),(R Z7693 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4084,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1197 56),(R Z5062 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2038 56),(R Z6846 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z599,Z4362,Z599,Z599⟩,⟨(R Z1469 u30 30),Z5237,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2261,Z7003,Z2261,Z2261⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z828 1),(R (R Z4751 u76 76) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1740 100),Z5570,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2506 u80 80),Z7379,(R Z2506 u80 80),(R Z2506 u80 80)⟩⟩,⟨⟨Z271,Z3884,Z271,Z271⟩,⟨(R Z1097 u30 30),Z4926,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1919,Z6717,Z1919,Z1919⟩,⟨(R u56 Z2897 56),(R Z7734 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4134 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5102 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u121 Z2117 121),Z6895,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318⟩,⟨⟨Z641,Z4429,Z641,Z641⟩,⟨(R u126 Z1541 126),Z5285,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2308,Z7055,Z2308,Z2308⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R Z4782 u76 76),Z926,Z926⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5631 u127 127),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2645,(R Z7522 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),(R Z3994 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),Z4969,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1955,Z6751,Z1955,Z1955⟩,⟨(R u121 Z2957 121),Z7845,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4172 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1363 u28 28),(R Z5140 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,Z6926,Z2177,Z2177⟩,Z3359⟩,⟨⟨Z687,Z4515,Z687,Z687⟩,⟨Z1578,Z5432,Z1578,Z1578⟩,⟨(R Z2345 u125 125),(R Z7128 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3548⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z974,(R Z4836 u76 76),Z974,Z974⟩,⟨(R u100 Z1851 100),(R Z5752 u127 127),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2675,(R Z7593 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4046 u76 76) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),Z5013,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z6808 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071⟩,⟨⟨(R Z518 u43 43),Z4235,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1386,(R Z5185 u84 84),Z1386,Z1386⟩,⟨(R u107 Z2228 107),Z6975,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3417⟩,⟨⟨(R u7 Z720 7),(R Z4586 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5481,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z7164,Z2409,Z2409⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z775 16),(R Z4731 u127 127),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u16 Z2472 16),Z7316,(R u16 Z2472 16),(R u16 Z2472 16)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R Z4904 u84 84),Z1060,Z1060⟩,⟨Z1876,(R Z5991 u28 28),Z1876,Z1876⟩,⟨Z2842,Z7705,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),Z4093,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,(R Z5068 u84 84),Z1203,Z1203⟩,⟨(R u100 Z2057 100),Z6858,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z3203 126)⟩,⟨⟨Z609,Z4371,Z609,Z609⟩,⟨Z1484,(R Z5246 u127 127),Z1484,Z1484⟩,⟨(R (R Z2267 u36 36) u43 43),Z7021,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4757 u76 76) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1746 114),(R Z5586 u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7391,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z288,(R Z3903 u84 84),Z288,Z288⟩,⟨(R Z1101 u30 30),(R Z4936 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1928,Z6723,Z1928,Z1928⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7739 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4145 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5108 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6899,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3326⟩,⟨⟨Z649,Z4440,Z649,Z649⟩,⟨Z1554,(R Z5297 u127 127),Z1554,Z1554⟩,⟨(R Z2319 u46 46),Z7082,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z941,(R Z4811 u76 76),Z941,Z941⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5645,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2649,(R Z7568 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z308 7),(R Z4006 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z4978 u127 127),Z1129,Z1129⟩,⟨(R Z1971 u118 118),Z6761,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨Z473,(R (R Z4187 u84 84) u127 127),Z473,Z473⟩,⟨Z1369,(R (R Z5147 u84 84) u127 127),Z1369,Z1369⟩,⟨(R Z2187 u122 122),Z6931,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3376⟩,⟨⟨(R Z700 u80 80),Z4546,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1582,Z5438,Z1582,Z1582⟩,⟨(R u126 Z2380 126),(R Z7132 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z4852 u76 76),Z982,Z982⟩,⟨(R u100 Z1855 100),Z5769,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u100 Z2700 100),Z7618,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z328 71),Z4055,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5020 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6816,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u107 Z538 107),(R Z4251 u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z6980,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3425⟩,⟨⟨(R u71 Z742 71),Z4631,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,Z5492,Z1639,Z1639⟩,⟨(R Z2422 u43 43),Z7204,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u16 Z780 16),(R Z4737 u76 76),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u65 Z1703 65),Z5546,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,Z7338,Z2488,Z2488⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z4910 u84 84),Z1076,Z1076⟩,⟨Z1899,Z6079,Z1899,Z1899⟩,⟨(R (R Z2876 u120 120) u127 127),Z7716,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5089 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u100 Z2069 100),Z6887,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R Z3232 u64 64)⟩,⟨⟨Z625,Z4391,Z625,Z625⟩,⟨(R Z1495 u125 125),Z5263,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z7025,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4763 u76 76) u84 84),Z864,Z864⟩,⟨(R u100 Z1753 100),(R Z5607 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2619,Z7497,Z2619,Z2619⟩⟩,⟨⟨Z292,(R Z3975 u76 76),Z292,Z292⟩,⟨Z1107,Z4956,Z1107,Z1107⟩,⟨(R Z1945 u46 46),Z6732,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2940 57),(R Z7747 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4151 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),(R Z5116 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2140,Z6906,Z2140,Z2140⟩,Z3337⟩,⟨⟨(R u16 Z653 16),Z4444,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1558,Z5418,Z1558,Z1558⟩,⟨Z2328,(R Z7097 u28 28),Z2328,Z2328⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z958,(R Z4816 u76 76),Z958,Z958⟩,⟨(R u107 Z1805 107),Z5710,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2660 u113 113),Z7584,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4021 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z4984,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u118 118),Z6794,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4203,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1374,(R (R Z5156 u84 84) u127 127),Z1374,Z1374⟩,⟨(R u107 Z2219 107),(R Z6961 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3384⟩,⟨⟨(R Z704 u80 80),Z4559,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1600,Z5456,Z1600,Z1600⟩,⟨(R u126 Z2388 126),(R Z7136 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z992 u28 28),(R Z4863 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u100 Z1859 100),(R Z5782 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7648 u28 28),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4065,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5037,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3116⟩,⟨⟨Z550,Z4327,Z550,Z550⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5221 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2238 107),Z6988,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3441⟩,⟨⟨(R u71 Z749 71),(R Z4647 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u80 80),(R Z5508 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2427 u43 43),Z7227,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4744 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5561,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R Z2502 u80 80),Z7349,(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1082,(R Z4916 u84 84),Z1082,Z1082⟩,⟨Z1908,(R Z6411 u28 28),Z1908,Z1908⟩,⟨(R u56 Z2884 56),Z7728,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z387,(R Z4122 u84 84),Z387,Z387⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5095 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,(R u126 Z3302 126)⟩,⟨⟨Z631,Z4414,Z631,Z631⟩,⟨(R Z1499 u125 125),Z5270,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2280,(R Z7043 u28 28),Z2280,Z2280⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 Z909 114),(R Z4773 u76 76),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u114 Z1758 114),Z5615,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2630,Z7515,Z2630,Z2630⟩⟩,⟨⟨Z296,(R (R Z3980 u76 76) u84 84),Z296,Z296⟩,⟨Z1114,Z4964,Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z6744,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2946 57),(R Z7759 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z441,(R Z4163 u84 84),Z441,Z441⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5122 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6920,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4463,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,Z5424,Z1564,Z1564⟩,⟨Z2336,(R Z7108 u28 28),Z2336,Z2336⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z968 u84 84),(R Z4824 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1847 100),(R Z5731 u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2665 u113 113),(R Z7589 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4031 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),Z5004,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6800,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z493,Z4223,Z493,Z493⟩,⟨Z1379,(R (R Z5171 u84 84) u127 127),Z1379,Z1379⟩,⟨(R u107 Z2223 107),Z6966,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3390⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4570,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1604 u127 127),Z5466,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2394 126),Z7154,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3589⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3858,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1025,(R Z4881 u76 76),Z1025,Z1025⟩,⟨(R u100 Z1863 100),(R Z5822 u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7689 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4071,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u56 Z1189 56),(R Z5056 u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2022 71),(R Z6839 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u16 Z557 16),Z4342,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5228,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2242,(R Z6996 u28 28),Z2242,Z2242⟩,Z3447⟩,⟨⟨(R u16 Z761 16),Z4667,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R Z1658 u80 80),Z5514,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2434 107),Z7247,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u16 Z772 16),Z4704,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u1 Z1674 1),Z5534,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,(R Z7255 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3863,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1053 117),(R Z4896 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1868 100),(R Z5846 u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u56 Z2831 56),(R Z7694 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4089,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1198 56),(R Z5063 u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u56 Z2044 56),(R Z6847 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z602,Z4363,Z602,Z602⟩,⟨(R Z1470 u30 30),Z5239,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2264 u36 36) u43 43),Z7005,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z4753 u76 76) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 (R u100 Z1741 100) 114),(R Z5571 u127 127),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨(R u114 Z2602 114),Z7383,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨(R Z1098 u30 30),Z4927,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1924,Z6719,Z1924,Z1924⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7735 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4135 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5104 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2119 121),Z6896,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨Z644,Z4431,Z644,Z644⟩,⟨(R u126 Z1542 126),Z5290,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2310,(R Z7058 u28 28),Z2310,Z2310⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z4799 u76 76),Z935,Z935⟩,⟨(R (R Z1790 u36 36) u43 43),Z5633,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2646,(R Z7527 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),(R Z3995 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),Z4971,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1957,Z6753,Z1957,Z1957⟩,⟨(R u121 Z2963 121),Z7851,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4182 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1364 u28 28),(R Z5141 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2183 u122 122),Z6928,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3372⟩,⟨⟨Z695,Z4523,Z695,Z695⟩,⟨Z1579,Z5433,Z1579,Z1579⟩,⟨(R Z2346 u125 125),(R Z7129 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R (R Z4837 u76 76) u127 127),Z976,Z976⟩,⟨(R u100 Z1852 100),Z5761,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2684 56),(R Z7594 u28 28),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4047 u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5014,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6811,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z519 u43 43),Z4246,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1388,(R (R Z5186 u84 84) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z6976,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3420⟩,⟨⟨(R u7 Z722 7),(R Z4587 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,Z5486,Z1633,Z1633⟩,⟨Z2411,Z7179,Z2411,Z2411⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u16 Z777 16),(R (R Z4733 u76 76) u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R u65 Z1692 65),(R Z5541 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7322 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4906 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1893,Z6011,Z1893,Z1893⟩,⟨(R Z2851 u53 53),Z7711,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z361 71),Z4095,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,(R Z5071 u84 84),Z1210,Z1210⟩,⟨Z2058,Z6869,Z2058,Z2058⟩,(R u126 Z3209 126)⟩,⟨⟨Z615,Z4379,Z615,Z615⟩,⟨Z1485,Z5258,Z1485,Z1485⟩,⟨(R u107 Z2269 107),Z7022,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z4758 u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1749 100),Z5598,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7490,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨Z289,Z3947,Z289,Z289⟩,⟨(R Z1102 u30 30),Z4952,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1931,Z6725,Z1931,Z1931⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z7740 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4146 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5110 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3328⟩,⟨⟨Z650,Z4441,Z650,Z650⟩,⟨Z1555,Z5305,Z1555,Z1555⟩,⟨(R Z2320 u46 46),Z7084,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R (R Z4812 u76 76) u127 127),Z942,Z942⟩,⟨(R u100 Z1797 100),(R Z5646 u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2656,(R Z7578 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z309 7),(R Z4010 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),Z4980,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),Z6773,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z3020 57)⟩,⟨⟨Z484,Z4195,Z484,Z484⟩,⟨Z1370,(R Z5150 u84 84),Z1370,Z1370⟩,⟨(R Z2188 u122 122),(R Z6949 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3378⟩,⟨⟨(R Z701 u80 80),Z4547,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1585,Z5441,Z1585,Z1585⟩,⟨(R u126 Z2382 126),(R Z7133 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,(R Z4857 u76 76),Z983,Z983⟩,⟨(R u100 Z1856 100),Z5772,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u114 (R u100 Z2706 100) 114),(R Z7633 u28 28),(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩⟩,⟨⟨(R u71 Z329 71),Z4061,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z5029,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6818,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3104⟩,⟨⟨(R Z540 u76 76),Z4315,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z5211,Z1392,Z1392⟩,⟨(R u107 Z2235 107),(R Z6982 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3427⟩,⟨⟨(R u71 Z745 71),Z4642,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,(R Z5493 u127 127),Z1641,Z1641⟩,⟨(R Z2423 u43 43),Z7211,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u16 Z782 16),(R Z4738 u76 76),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1706 u113 113),Z5549,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2491,Z7339,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z4911 u84 84),Z1077,Z1077⟩,⟨(R u117 Z1900 117),(R Z6131 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 Z2879 56),Z7717,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4115,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5091 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2071,Z6888,Z2071,Z2071⟩,(R Z3233 u64 64)⟩,⟨⟨Z626,Z4394,Z626,Z626⟩,⟨(R Z1496 u125 125),Z5266,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2274 107),Z7026,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z875 26),(R (R Z4766 u76 76) u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u114 (R u100 Z1754 100) 114),Z5609,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨Z2620,Z7499,Z2620,Z2620⟩⟩,⟨⟨Z293,(R Z3976 u76 76),Z293,Z293⟩,⟨Z1108,Z4958,Z1108,Z1108⟩,⟨(R Z1946 u46 46),Z6734,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2941 57),(R Z7752 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4159 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5117 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2151,Z6911,Z2151,Z2151⟩,Z3339⟩,⟨⟨(R u16 Z654 16),Z4450,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1560,Z5420,Z1560,Z1560⟩,⟨Z2330,Z7098,Z2330,Z2330⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u84 84),(R Z4818 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1808 107),Z5715,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2661 u113 113),Z7586,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4022 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z4989,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6795,Z1977,Z1977⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4211,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1375,(R Z5165 u84 84),Z1375,Z1375⟩,⟨(R u107 Z2220 107),Z6962,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3385⟩,⟨⟨Z705,Z4560,Z705,Z705⟩,⟨(R Z1601 u127 127),Z5457,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2390 126),Z7138,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨(R Z995 u28 28),(R Z4866 u76 76),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u100 Z1860 100),(R Z5788 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7649 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4066,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z5040,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3117⟩,⟨⟨(R u16 Z551 16),Z4330,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5222,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2239 107),(R Z6992 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3443⟩,⟨⟨(R u71 Z751 71),Z4654,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u80 80),Z5510,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2428 107),(R Z7238 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z4746 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1736 u36 36) u50 50),Z5564,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R Z2503 u80 80),(R Z7357 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩⟩,⟨⟨Z268,Z3881,Z268,Z268⟩,⟨Z1083,(R Z4919 u84 84),Z1083,Z1083⟩,⟨(R u117 Z1909 117),(R Z6495 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 Z2885 56),Z7729,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4123 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5097 u84 84),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3303 126)⟩,⟨⟨Z632,Z4415,Z632,Z632⟩,⟨(R u126 Z1530 126),Z5272,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u100 Z2285 100),Z7049,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4774 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,(R Z5616 u127 127),Z1765,Z1765⟩,⟨Z2632,Z7516,Z2632,Z2632⟩⟩,⟨⟨Z297,(R Z3982 u76 76),Z297,Z297⟩,⟨Z1116,(R Z4965 u127 127),Z1116,Z1116⟩,⟨Z1951,Z6745,Z1951,Z1951⟩,⟨(R u57 Z2947 57),(R Z7768 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4164 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1341,(R Z5125 u84 84),Z1341,Z1341⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6922 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3353⟩,⟨⟨Z683,(R Z4466 u127 127),Z683,Z683⟩,⟨Z1566,Z5426,Z1566,Z1566⟩,⟨Z2339,Z7114,Z2339,Z2339⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R Z4825 u76 76) u127 127),Z969,Z969⟩,⟨(R u100 Z1848 100),Z5736,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2666,(R Z7590 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z320 71),(R Z4042 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5007,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6802,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z499,Z4226,Z499,Z499⟩,⟨Z1381,(R Z5173 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2224 107),Z6969,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3412⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4571,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1605 u127 127),Z5468,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2396,Z7155,Z2396,Z2396⟩,Z3591⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3859,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1044,(R (R Z4882 u76 76) u127 127),Z1044,Z1044⟩,⟨(R u100 Z1864 100),Z5830,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7690 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4081,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),(R Z5058 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),(R Z6841 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u16 Z559 16),Z4343,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5233,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2254,(R Z6997 u28 28),Z2254,Z2254⟩,Z3449⟩,⟨⟨(R u16 Z764 16),(R Z4670 u127 127),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨Z1659,Z5516,Z1659,Z1659⟩,⟨(R u107 Z2438 107),(R Z7248 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41480 ok41480)
